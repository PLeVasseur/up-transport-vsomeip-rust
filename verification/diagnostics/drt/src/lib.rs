// SPDX-License-Identifier: Apache-2.0
//! Deterministic Rust-vs-Lean Differential Random Testing (DRT) harness for
//! `up-transport-someip-core`.
//!
//! Generates 660 deterministic randomized + adversarial boundary vectors across SOME/IP
//! identifier domain & constructor bounds, identifier translation tables (fault collection,
//! deduplication, capacity bounds, forward/inverse lookup, and `with_direct` deployment),
//! bidirectional `UUri` <-> `ServiceImage` mapping and contract deployment, outbound SOME/IP
//! header construction and wire encoding, inbound SOME/IP header decoding and malformed frame
//! rejections (`length`/`protocol_version`/`interface_version`/`message_type`), and directional
//! TCP magic-cookie framing. Evaluates every vector through `up-transport-someip-core` and
//! cross-checks 100% verdict-for-verdict agreement against the compiled Lean 4
//! `up-transport-someip-drt` oracle (`UPProtocol.Spec.Transport.SomeIp` and
//! `UPProtocol.Spec.Basics.Status`).

use std::fmt::Write as _;
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

use up_core::{AuthorityName, EntityId, UCode, UUri};
use up_transport_someip_core::{
    CLIENT_MAGIC_COOKIE, Carrier, ClientId, CodecError, ConnectionId, Direction, IdentifierField,
    IdentifierRow, IdentifierTable, InstanceId, InterfaceVersion, MappingError, MessageType,
    ResourceId, ResourceKind, ReturnCode, RouteKey, SERVER_MAGIC_COOKIE, SOMEIP_HEADER_LEN,
    ServiceId, ServiceImage, SessionId, SomeIpError, SomeIpHeader, SomeIpMessage, TableError,
    TableFault, UnitContext, UriMapping, checked_wire_length, collect_table_faults, decode_message,
    encode_header_into, encode_message_into, is_magic_cookie, is_source_valid, is_wire_valid,
};

/// Fixed seed (`"UPSOMEIP"`) for reproducible deterministic DRT vector generation.
pub const DEFAULT_SEED: u64 = 0x5550_534F_4D45_4950;

/// Total number of deterministic vectors enforced by the DRT harness (`>= 600`).
pub const TOTAL_VECTORS: usize = 660;

/// Number of perturbed-input live-oracle negative control probes (one per category).
pub const LIVE_NEGATIVE_CONTROLS: usize = 6;

const IDS_VECTORS: usize = 110;
const TABLE_VECTORS: usize = 110;
const MAPPING_VECTORS: usize = 110;
const HEADER_BUILD_VECTORS: usize = 110;
const HEADER_DECODE_VECTORS: usize = 110;
const COOKIE_VECTORS: usize = 110;

const ALL_FIELDS: [IdentifierField; 5] = [
    IdentifierField::Service,
    IdentifierField::InstanceId,
    IdentifierField::Major,
    IdentifierField::Method,
    IdentifierField::Event,
];

const ALL_MESSAGE_TYPES: [MessageType; 10] = [
    MessageType::Request,
    MessageType::RequestNoReturn,
    MessageType::Notification,
    MessageType::Response,
    MessageType::Error,
    MessageType::TpRequest,
    MessageType::TpRequestNoReturn,
    MessageType::TpNotification,
    MessageType::TpResponse,
    MessageType::TpError,
];

const ALL_STD_RETURN_CODES: [ReturnCode; 11] = [
    ReturnCode::E_OK,
    ReturnCode::E_NOT_OK,
    ReturnCode::E_UNKNOWN_SERVICE,
    ReturnCode::E_UNKNOWN_METHOD,
    ReturnCode::E_NOT_READY,
    ReturnCode::E_NOT_REACHABLE,
    ReturnCode::E_TIMEOUT,
    ReturnCode::E_WRONG_PROTOCOL_VERSION,
    ReturnCode::E_WRONG_INTERFACE_VERSION,
    ReturnCode::E_MALFORMED_MESSAGE,
    ReturnCode::E_WRONG_MESSAGE_TYPE,
];

/// Single DRT vector paired with its wire input line and expected Rust verdict line.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DrtCase {
    /// Stable vector identifier (e.g. `ids_000`).
    pub id: String,
    /// Input line sent to the Lean 4 oracle on stdin.
    pub input: String,
    /// Verdict line computed by `up-transport-someip-core`.
    pub rust_verdict: String,
}

/// One verdict mismatch between `up-transport-someip-core` and the Lean 4 oracle.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Divergence {
    /// Zero-based index in the corpus.
    pub index: usize,
    /// Vector identifier.
    pub id: String,
    /// Exact input vector sent to the oracle.
    pub input: String,
    /// Verdict produced by `up-transport-someip-core`.
    pub rust_verdict: String,
    /// Verdict produced by the Lean 4 oracle.
    pub lean_verdict: String,
}

/// Summary of a differential cross-check run.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DrtReport {
    /// Total number of vectors evaluated.
    pub total: usize,
    /// Number of vectors with exact verdict-for-verdict agreement.
    pub matched: usize,
    /// All observed divergences (empty on pass).
    pub divergences: Vec<Divergence>,
}

/// Deterministic SplitMix64 PRNG (zero external dependencies).
#[derive(Debug, Clone)]
struct Rng {
    state: u64,
}

impl Rng {
    fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn next_bool(&mut self) -> bool {
        (self.next_u64() & 1) == 1
    }

    fn next_u8(&mut self) -> u8 {
        u8::try_from(self.next_u64() & 0xff).unwrap_or(0)
    }

    fn next_u16(&mut self) -> u16 {
        u16::try_from(self.next_u64() & 0xffff).unwrap_or(0)
    }

    fn range_u64(&mut self, bound: u64) -> u64 {
        if bound == 0 {
            return 0;
        }
        self.next_u64() % bound
    }

    fn range_usize(&mut self, bound: usize) -> usize {
        if bound == 0 {
            return 0;
        }
        usize::try_from(self.next_u64() % u64::try_from(bound).unwrap_or(1)).unwrap_or(0)
    }

    fn pick_bytes(&mut self, len: usize) -> Vec<u8> {
        let mut out = Vec::with_capacity(len);
        for _ in 0..len {
            out.push(self.next_u8());
        }
        out
    }

    fn pick_field(&mut self) -> IdentifierField {
        let idx = self.range_usize(ALL_FIELDS.len());
        ALL_FIELDS
            .get(idx)
            .copied()
            .unwrap_or(IdentifierField::Service)
    }

    fn pick_boundary_u16(&mut self) -> u16 {
        const BOUNDARIES: [u16; 16] = [
            0x0000, 0x0001, 0x0002, 0x00FD, 0x00FE, 0x00FF, 0x0100, 0x1234, 0x7FFE, 0x7FFF, 0x8000,
            0x8001, 0x8002, 0xFFFD, 0xFFFE, 0xFFFF,
        ];
        if self.range_u64(3) != 0 {
            let idx = self.range_usize(BOUNDARIES.len());
            BOUNDARIES.get(idx).copied().unwrap_or(0x0001)
        } else {
            self.next_u16()
        }
    }

    fn pick_wire_val(&mut self, field: IdentifierField) -> u16 {
        match field {
            IdentifierField::Service => match self.range_u64(5) {
                0 => 0x0001,
                1 => 0xFFFD,
                _ => u16::try_from(1 + self.range_u64(0xFFFD)).unwrap_or(1),
            },
            IdentifierField::InstanceId => match self.range_u64(5) {
                0 => 0x0001,
                1 => 0xFFFE,
                _ => u16::try_from(1 + self.range_u64(0xFFFE)).unwrap_or(1),
            },
            IdentifierField::Major => match self.range_u64(5) {
                0 => 0x0000,
                1 => 0x00FE,
                _ => u16::try_from(self.range_u64(0x00FF)).unwrap_or(0),
            },
            IdentifierField::Method => match self.range_u64(5) {
                0 => 0x0001,
                1 => 0x7FFE,
                _ => u16::try_from(1 + self.range_u64(0x7FFE)).unwrap_or(1),
            },
            IdentifierField::Event => match self.range_u64(5) {
                0 => 0x8001,
                1 => 0xFFFE,
                _ => u16::try_from(0x8001 + self.range_u64(0x7FFE)).unwrap_or(0x8001),
            },
        }
    }

    fn pick_source_only_val(&mut self, field: IdentifierField) -> u16 {
        match field {
            IdentifierField::Service => {
                if self.next_bool() {
                    0x0000
                } else {
                    0xFFFE
                }
            }
            IdentifierField::Method => 0x7FFF,
            IdentifierField::Event => 0x8000,
            IdentifierField::InstanceId | IdentifierField::Major => self.pick_wire_val(field),
        }
    }

    fn pick_valid_authority(&mut self) -> Vec<u8> {
        const PRESETS: [&[u8]; 6] = [
            b"",
            b"ecu1",
            b"adas-ecu.local",
            b"vcu_01.vin~a",
            b"[2001:db8::1]",
            b"[v1.a+b]",
        ];
        let idx = self.range_usize(PRESETS.len());
        PRESETS.get(idx).copied().unwrap_or(b"ecu1").to_vec()
    }

    fn pick_std_msg_type(&mut self) -> MessageType {
        let idx = self.range_usize(ALL_MESSAGE_TYPES.len());
        ALL_MESSAGE_TYPES
            .get(idx)
            .copied()
            .unwrap_or(MessageType::Request)
    }
}

/* -------------------------------------------------------------------------- */
/* Shared formatting helpers                                                  */
/* -------------------------------------------------------------------------- */

fn b_str(b: bool) -> &'static str {
    if b { "1" } else { "0" }
}

fn fmt_hex(bytes: &[u8]) -> String {
    if bytes.is_empty() {
        return "-".to_owned();
    }
    let mut s = String::with_capacity(bytes.len() * 2);
    for b in bytes {
        let _ = write!(s, "{b:02x}");
    }
    s
}

fn field_idx(field: IdentifierField) -> u8 {
    match field {
        IdentifierField::Service => 0,
        IdentifierField::InstanceId => 1,
        IdentifierField::Major => 2,
        IdentifierField::Method => 3,
        IdentifierField::Event => 4,
    }
}

fn field_name(field: IdentifierField) -> &'static str {
    match field {
        IdentifierField::Service => "service",
        IdentifierField::InstanceId => "instance",
        IdentifierField::Major => "major",
        IdentifierField::Method => "method",
        IdentifierField::Event => "event",
    }
}

fn resource_kind_name(kind: ResourceKind) -> &'static str {
    match kind {
        ResourceKind::Method => "method",
        ResourceKind::Event => "event",
    }
}

fn msg_type_name(mt: MessageType) -> &'static str {
    match mt {
        MessageType::Request => "req",
        MessageType::RequestNoReturn => "req_nr",
        MessageType::Notification => "notif",
        MessageType::Response => "resp",
        MessageType::Error => "err",
        MessageType::TpRequest => "tp_req",
        MessageType::TpRequestNoReturn => "tp_req_nr",
        MessageType::TpNotification => "tp_notif",
        MessageType::TpResponse => "tp_resp",
        MessageType::TpError => "tp_err",
    }
}

fn ucode_num(code: UCode) -> u8 {
    match code {
        UCode::Ok => 0,
        UCode::Cancelled => 1,
        UCode::Unknown => 2,
        UCode::InvalidArgument => 3,
        UCode::DeadlineExceeded => 4,
        UCode::NotFound => 5,
        UCode::AlreadyExists => 6,
        UCode::PermissionDenied => 7,
        UCode::ResourceExhausted => 8,
        UCode::FailedPrecondition => 9,
        UCode::Aborted => 10,
        UCode::OutOfRange => 11,
        UCode::Unimplemented => 12,
        UCode::Internal => 13,
        UCode::Unavailable => 14,
        UCode::DataLoss => 15,
        UCode::Unauthenticated => 16,
    }
}

fn fmt_fault(f: TableFault) -> String {
    match f.second {
        None => format!("{}:{}:none", f.first.source, f.first.wire),
        Some(p) => format!(
            "{}:{}:some:{}:{}",
            f.first.source, f.first.wire, p.source, p.wire
        ),
    }
}

fn fmt_rows(rows: &[IdentifierRow]) -> String {
    if rows.is_empty() {
        return "-".to_owned();
    }
    rows.iter()
        .map(|r| format!("{}:{}", r.source, r.wire))
        .collect::<Vec<_>>()
        .join(",")
}

fn fmt_opt_u16(opt: Option<u16>) -> String {
    match opt {
        None => "none".to_owned(),
        Some(v) => v.to_string(),
    }
}

fn fmt_table_err(err: TableError) -> Result<String, String> {
    let ref_u8 = ucode_num(err.refusal_code().code());
    let umbrella = SomeIpError::from(err);
    if ucode_num(umbrella.refusal_code().code()) != ref_u8 {
        return Err("SomeIpError::from(TableError) refusal_code mismatch".to_owned());
    }
    match err {
        TableError::CapacityExceeded {
            field,
            needed,
            capacity,
        } => Ok(format!(
            "cap:{}:{needed}:{capacity}:{ref_u8}",
            field_name(field)
        )),
        TableError::Conflict {
            field,
            first_fault,
            total_faults,
        } => Ok(format!(
            "conflict:{}:{}:{total_faults}:{ref_u8}",
            field_name(field),
            fmt_fault(first_fault)
        )),
    }
}

fn fmt_mapping_err(err: MappingError) -> Result<String, String> {
    let ref_u8 = ucode_num(err.refusal_code().code());
    let umbrella = SomeIpError::from(err);
    if ucode_num(umbrella.refusal_code().code()) != ref_u8 {
        return Err("SomeIpError::from(MappingError) refusal_code mismatch".to_owned());
    }
    Ok(match err {
        MappingError::NonConcreteUri => format!("non_concrete:{ref_u8}"),
        MappingError::InvalidAuthority => format!("invalid_auth:{ref_u8}"),
        MappingError::InvalidResource(r) => format!("invalid_res:{r}:{ref_u8}"),
        MappingError::DuplicateField(f) => format!("dup_field:{}:{ref_u8}", field_name(f)),
        MappingError::NoWireImage { field, value } => {
            format!("no_wire:{}:{value}:{ref_u8}", field_name(field))
        }
        MappingError::UnmappedSource { field, value } => {
            format!("unmapped_src:{}:{value}:{ref_u8}", field_name(field))
        }
        MappingError::UnmappedWire { field, value } => {
            format!("unmapped_wire:{}:{value}:{ref_u8}", field_name(field))
        }
        MappingError::TableDeployment(te) => {
            let te_str = fmt_table_err(te)?;
            format!("tbl_{te_str}")
        }
        MappingError::UriConstruction(_) => format!("uri_ctor:{ref_u8}"),
    })
}

fn fmt_codec_err(err: CodecError) -> Result<String, String> {
    let ref_u8 = ucode_num(err.refusal_code().code());
    let umbrella = SomeIpError::from(err);
    if ucode_num(umbrella.refusal_code().code()) != ref_u8 {
        return Err("SomeIpError::from(CodecError) refusal_code mismatch".to_owned());
    }
    Ok(match err {
        CodecError::InputTooShort { actual, minimum } => {
            format!("short:{actual}:{minimum}:{ref_u8}")
        }
        CodecError::OutputTooSmall { needed } => format!("out_small:{needed}:{ref_u8}"),
        CodecError::PayloadLengthOverflow => format!("overflow:{ref_u8}"),
        CodecError::InvalidLengthField(v) => format!("min_len:{v}:{ref_u8}"),
        CodecError::LengthFieldMismatch { declared, expected } => {
            format!("len_mismatch:{declared}:{expected}:{ref_u8}")
        }
        CodecError::InvalidProtocolVersion(v) => format!("bad_proto:{v}:{ref_u8}"),
        CodecError::InvalidInterfaceVersion(v) => format!("bad_major:{v}:{ref_u8}"),
        CodecError::InvalidMessageType(v) => format!("bad_type:{v}:{ref_u8}"),
        CodecError::RouteKindMismatch { expected, actual } => format!(
            "route_kind:{}:{}:{ref_u8}",
            resource_kind_name(expected),
            resource_kind_name(actual)
        ),
        CodecError::ZeroRequestSession => format!("zero_req_sess:{ref_u8}"),
        CodecError::InvalidAnswerMessageType(v) => format!("bad_ans_type:{v}:{ref_u8}"),
        CodecError::ZeroErrorReturnCode => format!("zero_err_code:{ref_u8}"),
    })
}

/* -------------------------------------------------------------------------- */
/* Category 1: `ids` (110 vectors)                                            */
/* -------------------------------------------------------------------------- */

struct IdsParams {
    field: IdentifierField,
    val: u16,
    svc: u16,
    inst: u16,
    maj: u8,
    res: u16,
    msg_type: u8,
    ret_code: u8,
    session: u16,
}

fn eval_ids_case(id: String, p: &IdsParams) -> Result<DrtCase, String> {
    let input = format!(
        "ids {id} {} {} {} {} {} {} {} {} {}",
        field_idx(p.field),
        p.val,
        p.svc,
        p.inst,
        p.maj,
        p.res,
        p.msg_type,
        p.ret_code,
        p.session
    );

    let src_ok = is_source_valid(p.field, p.val);
    let wire_ok = is_wire_valid(p.field, p.val);

    let svc_s = ServiceId::try_new_source(p.val);
    let svc_s_wire = svc_s.is_some_and(ServiceId::is_wire_valid);
    let svc_w = ServiceId::try_new_wire(p.val);
    let inst_ok = InstanceId::try_new(p.val).is_some();
    let maj_ok = InterfaceVersion::try_new(p.maj).is_some();
    let m_s = ResourceId::try_new_method_source(p.val);
    let m_s_wire = m_s.is_some_and(ResourceId::is_wire_valid);
    let m_w = ResourceId::try_new_method_wire(p.val);
    let e_s = ResourceId::try_new_event_source(p.val);
    let e_s_wire = e_s.is_some_and(ResourceId::is_wire_valid);
    let e_w = ResourceId::try_new_event_wire(p.val);
    let ctors = format!(
        "{}:{}:{}:{}:{}:{}:{}:{}:{}:{}:{}",
        b_str(svc_s.is_some()),
        b_str(svc_s_wire),
        b_str(svc_w.is_some()),
        b_str(inst_ok),
        b_str(maj_ok),
        b_str(m_s.is_some()),
        b_str(m_s_wire),
        b_str(m_w.is_some()),
        b_str(e_s.is_some()),
        b_str(e_s_wire),
        b_str(e_w.is_some()),
    );

    let rk_method = match RouteKey::method(p.svc, p.maj, p.res) {
        Ok(rk) => format!(
            "ok:{}:{}:{}",
            rk.service().get(),
            rk.major().get(),
            rk.resource().get()
        ),
        Err(MappingError::NoWireImage { field, value }) => {
            let ref_u8 = ucode_num(
                MappingError::NoWireImage { field, value }
                    .refusal_code()
                    .code(),
            );
            format!("err:{}:{value}:{ref_u8}", field_name(field))
        }
        Err(other) => return Err(format!("unexpected RouteKey::method error: {other:?}")),
    };

    let rk_event = match RouteKey::event(p.svc, p.maj, p.res) {
        Ok(rk) => format!(
            "ok:{}:{}:{}",
            rk.service().get(),
            rk.major().get(),
            rk.resource().get()
        ),
        Err(MappingError::NoWireImage { field, value }) => {
            let ref_u8 = ucode_num(
                MappingError::NoWireImage { field, value }
                    .refusal_code()
                    .code(),
            );
            format!("err:{}:{value}:{ref_u8}", field_name(field))
        }
        Err(other) => return Err(format!("unexpected RouteKey::event error: {other:?}")),
    };

    let img_new = match (
        ServiceId::try_new_source(p.svc),
        InstanceId::try_new(p.inst),
        InterfaceVersion::try_new(p.maj),
        ResourceId::try_new_method_source(p.res)
            .or_else(|| ResourceId::try_new_event_source(p.res)),
    ) {
        (Some(s), Some(i), Some(m), Some(r)) => {
            let img_res = ServiceImage::try_new(s, i, m, r);
            let rk_res = RouteKey::try_from_parts(s, m, r);
            match (img_res, rk_res) {
                (Ok(img), Ok(rk)) => {
                    if img.route_key() != rk {
                        return Err(format!(
                            "ids {id}: ServiceImage::route_key != RouteKey::try_from_parts"
                        ));
                    }
                    format!(
                        "ok:{}:{}:{}:{}",
                        img.service().get(),
                        img.instance().get(),
                        img.major().get(),
                        img.resource().get()
                    )
                }
                (
                    Err(MappingError::NoWireImage { field, value }),
                    Err(MappingError::NoWireImage {
                        field: f2,
                        value: v2,
                    }),
                ) => {
                    if field != f2 || value != v2 {
                        return Err(format!(
                            "ids {id}: ServiceImage::try_new error disagreed with RouteKey::try_from_parts"
                        ));
                    }
                    let ref_u8 = ucode_num(
                        MappingError::NoWireImage { field, value }
                            .refusal_code()
                            .code(),
                    );
                    format!("err:{}:{value}:{ref_u8}", field_name(field))
                }
                (a, b) => {
                    return Err(format!(
                        "ids {id}: ServiceImage::try_new ({a:?}) vs RouteKey::try_from_parts ({b:?}) mismatch"
                    ));
                }
            }
        }
        _ => "na".to_owned(),
    };

    let mt_verdict = match MessageType::from_u8(p.msg_type) {
        Some(mt) => {
            if mt.as_u8() != p.msg_type {
                return Err(format!(
                    "ids {id}: MessageType::as_u8 round-trip failed for {}",
                    p.msg_type
                ));
            }
            format!("ok:{}:{}", msg_type_name(mt), mt.as_u8())
        }
        None => "none".to_owned(),
    };

    let rc = ReturnCode::new(p.ret_code);
    let rc_is_std = ALL_STD_RETURN_CODES.contains(&rc);
    let rc_verdict = if rc_is_std {
        format!("std:{}", rc.as_u8())
    } else {
        format!("other:{}", rc.as_u8())
    };

    let sess = SessionId::new(p.session);
    let sess_nz = SessionId::try_nonzero(p.session);
    let sess_verdict = if sess.is_zero() {
        if sess_nz.is_some() {
            return Err(format!("ids {id}: SessionId::try_nonzero accepted 0"));
        }
        "zero".to_owned()
    } else {
        let Some(nz) = sess_nz else {
            return Err(format!(
                "ids {id}: SessionId::try_nonzero rejected nonzero {}",
                p.session
            ));
        };
        if nz.get() != p.session {
            return Err(format!("ids {id}: SessionId::get mismatch"));
        }
        format!("nonzero:{}", sess.get())
    };

    let rust_verdict = format!(
        "ids {id} {} {} {ctors} {rk_method} {rk_event} {img_new} {mt_verdict} {rc_verdict} {sess_verdict}",
        b_str(src_ok),
        b_str(wire_ok)
    );
    Ok(DrtCase {
        id,
        input,
        rust_verdict,
    })
}

fn build_ids_cases(rng: &mut Rng) -> Result<Vec<DrtCase>, String> {
    let mut params = Vec::with_capacity(IDS_VECTORS);

    // Deterministic boundary & adversarial coverage across every field, reserved ID,
    // all 10 MessageType values + invalid bytes, all 11 standard ReturnCodes + non-std,
    // and SessionId 0 vs nonzero.
    type IdsRow = (IdentifierField, u16, u16, u16, u8, u16, u8, u8, u16);
    let fixed: &[IdsRow] = &[
        (
            IdentifierField::Service,
            0x0000,
            0x0000,
            1,
            1,
            0x0001,
            0x00,
            0x00,
            0,
        ),
        (
            IdentifierField::Service,
            0x0001,
            0x0001,
            1,
            0,
            0x0001,
            0x01,
            0x01,
            1,
        ),
        (
            IdentifierField::Service,
            0xFFFD,
            0xFFFD,
            0xFFFE,
            0xFE,
            0x7FFE,
            0x02,
            0x02,
            0xFFFF,
        ),
        (
            IdentifierField::Service,
            0xFFFE,
            0xFFFE,
            1,
            1,
            0x0001,
            0x80,
            0x03,
            2,
        ),
        (
            IdentifierField::Service,
            0xFFFF,
            0xFFFF,
            1,
            1,
            0x0001,
            0x81,
            0x04,
            3,
        ),
        (
            IdentifierField::InstanceId,
            0x0000,
            0x1234,
            0,
            1,
            0x0001,
            0x20,
            0x05,
            4,
        ),
        (
            IdentifierField::InstanceId,
            0x0001,
            0x1234,
            1,
            0xFF,
            0x0001,
            0x21,
            0x06,
            5,
        ),
        (
            IdentifierField::InstanceId,
            0xFFFE,
            0x1234,
            0xFFFE,
            1,
            0x7FFF,
            0x22,
            0x07,
            6,
        ),
        (
            IdentifierField::InstanceId,
            0xFFFF,
            0x1234,
            0xFFFF,
            1,
            0x8000,
            0xA0,
            0x08,
            7,
        ),
        (
            IdentifierField::Major,
            0x0000,
            0x1234,
            2,
            0x00,
            0x8001,
            0xA1,
            0x09,
            8,
        ),
        (
            IdentifierField::Major,
            0x00FE,
            0x1234,
            2,
            0xFE,
            0xFFFE,
            0x03,
            0x0A,
            9,
        ),
        (
            IdentifierField::Major,
            0x00FF,
            0x1234,
            2,
            0xFF,
            0xFFFF,
            0x1F,
            0x0B,
            10,
        ),
        (
            IdentifierField::Major,
            0x0100,
            0x1234,
            2,
            0x01,
            0x0000,
            0x23,
            0x20,
            11,
        ),
        (
            IdentifierField::Method,
            0x0000,
            0x1234,
            2,
            0x01,
            0x0001,
            0x7F,
            0x3F,
            12,
        ),
        (
            IdentifierField::Method,
            0x0001,
            0x1234,
            2,
            0x01,
            0x7FFE,
            0x82,
            0x40,
            13,
        ),
        (
            IdentifierField::Method,
            0x7FFE,
            0x1234,
            2,
            0x01,
            0x7FFF,
            0x9F,
            0xFF,
            14,
        ),
        (
            IdentifierField::Method,
            0x7FFF,
            0x1234,
            2,
            0x01,
            0x8000,
            0xA2,
            0x00,
            0,
        ),
        (
            IdentifierField::Method,
            0x8000,
            0x1234,
            2,
            0x01,
            0x8001,
            0xFF,
            0x01,
            1,
        ),
        (
            IdentifierField::Event,
            0x7FFF,
            0x0000,
            2,
            0x01,
            0x8001,
            0x00,
            0x02,
            2,
        ),
        (
            IdentifierField::Event,
            0x8000,
            0xFFFE,
            2,
            0x01,
            0x8001,
            0x02,
            0x03,
            3,
        ),
        (
            IdentifierField::Event,
            0x8001,
            0x1234,
            2,
            0x01,
            0x8000,
            0x80,
            0x04,
            4,
        ),
        (
            IdentifierField::Event,
            0xFFFE,
            0x1234,
            2,
            0x01,
            0xFFFE,
            0x81,
            0x05,
            5,
        ),
        (
            IdentifierField::Event,
            0xFFFF,
            0x1234,
            2,
            0xFF,
            0x8001,
            0x04,
            0x25,
            0,
        ),
    ];

    for &(field, val, svc, inst, maj, res, msg_type, ret_code, session) in fixed {
        params.push(IdsParams {
            field,
            val,
            svc,
            inst,
            maj,
            res,
            msg_type,
            ret_code,
            session,
        });
    }

    while params.len() < IDS_VECTORS {
        let field = rng.pick_field();
        let val = rng.pick_boundary_u16();
        let svc = rng.pick_boundary_u16();
        let inst = rng.pick_boundary_u16();
        let maj = match rng.range_u64(6) {
            0 => 0,
            1 => 0xFE,
            2 => 0xFF,
            _ => rng.next_u8(),
        };
        let res = rng.pick_boundary_u16();
        let msg_type = if rng.next_bool() {
            rng.pick_std_msg_type().as_u8()
        } else {
            rng.next_u8()
        };
        let ret_code = match rng.range_u64(4) {
            0 => {
                let i = rng.range_usize(ALL_STD_RETURN_CODES.len());
                ALL_STD_RETURN_CODES.get(i).map_or(0, |c| c.as_u8())
            }
            1 => u8::try_from(0x20 + rng.range_u64(32)).unwrap_or(0x20),
            _ => rng.next_u8(),
        };
        let session = if rng.range_u64(5) == 0 {
            0
        } else {
            rng.next_u16()
        };
        params.push(IdsParams {
            field,
            val,
            svc,
            inst,
            maj,
            res,
            msg_type,
            ret_code,
            session,
        });
    }

    let mut out = Vec::with_capacity(IDS_VECTORS);
    for (idx, p) in params.iter().enumerate() {
        out.push(eval_ids_case(format!("ids_{idx:03}"), p)?);
    }
    Ok(out)
}

/* -------------------------------------------------------------------------- */
/* Category 2: `table` (110 vectors)                                          */
/* -------------------------------------------------------------------------- */

struct TableFaultsParams {
    field: IdentifierField,
    out_cap: usize,
    rows: Vec<IdentifierRow>,
}

struct TableBuildParams {
    field: IdentifierField,
    cap: usize,
    direct: Vec<u16>,
    exceptions: Vec<(u16, u16)>,
    queries: Vec<u16>,
    deploy_val: Option<u16>,
}

fn eval_table_faults_case(id: String, p: &TableFaultsParams) -> Result<DrtCase, String> {
    let mut input = format!(
        "table {id} faults {} {} {}",
        field_idx(p.field),
        p.out_cap,
        p.rows.len()
    );
    for r in &p.rows {
        let _ = write!(input, " {} {}", r.source, r.wire);
    }

    let mut buf = vec![
        TableFault {
            first: IdentifierRow::ZERO,
            second: None,
        };
        p.out_cap
    ];
    let summary = collect_table_faults(p.field, &p.rows, &mut buf);
    let shown = buf.get(..summary.written).unwrap_or(&[]);
    let csv = if shown.is_empty() {
        "-".to_owned()
    } else {
        shown
            .iter()
            .copied()
            .map(fmt_fault)
            .collect::<Vec<_>>()
            .join(",")
    };
    let rust_verdict = format!(
        "table {id} faults {} {} {csv}",
        summary.written, summary.total
    );
    Ok(DrtCase {
        id,
        input,
        rust_verdict,
    })
}

fn eval_table_build_with_cap<const N: usize>(
    id: &str,
    p: &TableBuildParams,
) -> Result<String, String> {
    match IdentifierTable::<N>::try_from_parts(p.field, &p.direct, &p.exceptions) {
        Err(err) => Ok(format!("table {id} build err:{}", fmt_table_err(err)?)),
        Ok(tbl) => {
            if tbl.field() != p.field {
                return Err(format!("table {id}: tbl.field() mismatch"));
            }
            let fwd = if p.queries.is_empty() {
                "-".to_owned()
            } else {
                p.queries
                    .iter()
                    .map(|&q| fmt_opt_u16(tbl.to_wire(q)))
                    .collect::<Vec<_>>()
                    .join(",")
            };
            let inv = if p.queries.is_empty() {
                "-".to_owned()
            } else {
                p.queries
                    .iter()
                    .map(|&q| fmt_opt_u16(tbl.to_source(q)))
                    .collect::<Vec<_>>()
                    .join(",")
            };
            // Verify exact round-trip for every declared row.
            for row in tbl.rows() {
                if tbl.to_wire(row.source) != Some(row.wire)
                    || tbl.to_source(row.wire) != Some(row.source)
                {
                    return Err(format!(
                        "table {id}: bijection invariant failed on row {row:?}"
                    ));
                }
            }
            let dep_str = match p.deploy_val {
                None => "-".to_owned(),
                Some(dep_v) => match tbl.clone().with_direct(dep_v) {
                    Ok(tbl2) => format!(
                        "dep_ok:{}:{}:{}:{}",
                        tbl2.len(),
                        fmt_rows(tbl2.rows()),
                        fmt_opt_u16(tbl2.to_wire(dep_v)),
                        fmt_opt_u16(tbl2.to_source(dep_v))
                    ),
                    Err(e) => format!("dep_err:{}", fmt_table_err(e)?),
                },
            };
            Ok(format!(
                "table {id} build ok:{}:{}:{} {fwd} {inv} {dep_str}",
                tbl.len(),
                b_str(tbl.is_empty()),
                fmt_rows(tbl.rows())
            ))
        }
    }
}

fn eval_table_build_case(id: String, p: &TableBuildParams) -> Result<DrtCase, String> {
    let mut input = format!(
        "table {id} build {} {} {}",
        field_idx(p.field),
        p.cap,
        p.direct.len()
    );
    for d in &p.direct {
        let _ = write!(input, " {d}");
    }
    let _ = write!(input, " {}", p.exceptions.len());
    for (s, w) in &p.exceptions {
        let _ = write!(input, " {s} {w}");
    }
    let _ = write!(input, " {}", p.queries.len());
    for q in &p.queries {
        let _ = write!(input, " {q}");
    }
    match p.deploy_val {
        None => input.push_str(" 0"),
        Some(v) => {
            let _ = write!(input, " 1 {v}");
        }
    }

    let rust_verdict = match p.cap {
        0 => eval_table_build_with_cap::<0>(&id, p)?,
        1 => eval_table_build_with_cap::<1>(&id, p)?,
        4 => eval_table_build_with_cap::<4>(&id, p)?,
        8 => eval_table_build_with_cap::<8>(&id, p)?,
        16 => eval_table_build_with_cap::<16>(&id, p)?,
        other => return Err(format!("unsupported table cap {other}")),
    };
    Ok(DrtCase {
        id,
        input,
        rust_verdict,
    })
}

fn build_table_cases(rng: &mut Rng) -> Result<Vec<DrtCase>, String> {
    let mut out = Vec::with_capacity(TABLE_VECTORS);
    let mut idx = 0usize;

    // 35 `faults` cases covering empty, clean, range+collision overlap, truncated/exact/wide buffers.
    let fixed_faults: Vec<TableFaultsParams> = vec![
        TableFaultsParams {
            field: IdentifierField::Method,
            out_cap: 0,
            rows: vec![],
        },
        TableFaultsParams {
            field: IdentifierField::Method,
            out_cap: 4,
            rows: vec![IdentifierRow::new(1, 1), IdentifierRow::new(0x7FFF, 2)],
        },
        // Overlapping range fault + collision on the same row.
        TableFaultsParams {
            field: IdentifierField::Method,
            out_cap: 4,
            rows: vec![
                IdentifierRow::new(0x7FFF, 0x7FFF),
                IdentifierRow::new(0x0001, 0x7FFF),
                IdentifierRow::new(0x7FFF, 0x0002),
            ],
        },
        // Truncated witness buffer (out_cap = 1 < total).
        TableFaultsParams {
            field: IdentifierField::Method,
            out_cap: 1,
            rows: vec![
                IdentifierRow::new(0x7FFF, 0x7FFF),
                IdentifierRow::new(0x0001, 0x7FFF),
            ],
        },
        // Zero-cap witness buffer with multiple faults.
        TableFaultsParams {
            field: IdentifierField::Service,
            out_cap: 0,
            rows: vec![
                IdentifierRow::new(0x0000, 0x0000),
                IdentifierRow::new(0xFFFF, 0xFFFE),
                IdentifierRow::new(0x0000, 0xFFFE),
            ],
        },
        TableFaultsParams {
            field: IdentifierField::Event,
            out_cap: 8,
            rows: vec![
                IdentifierRow::new(0x8000, 0x8000),
                IdentifierRow::new(0x8000, 0x8001),
                IdentifierRow::new(0x7FFF, 0x8001),
            ],
        },
        TableFaultsParams {
            field: IdentifierField::Major,
            out_cap: 4,
            rows: vec![
                IdentifierRow::new(0xFF, 0xFF),
                IdentifierRow::new(0x01, 0x01),
                IdentifierRow::new(0x01, 0x02),
            ],
        },
        TableFaultsParams {
            field: IdentifierField::InstanceId,
            out_cap: 4,
            rows: vec![
                IdentifierRow::new(0x0000, 0x0001),
                IdentifierRow::new(0x0002, 0x0001),
            ],
        },
    ];

    for p in &fixed_faults {
        out.push(eval_table_faults_case(format!("table_{idx:03}"), p)?);
        idx += 1;
    }

    while idx < 35 {
        let field = rng.pick_field();
        let n_rows = rng.range_usize(7);
        let mut rows = Vec::with_capacity(n_rows);
        for _ in 0..n_rows {
            let s = if rng.next_bool() {
                rng.pick_wire_val(field)
            } else {
                rng.pick_boundary_u16()
            };
            let w = if rng.next_bool() {
                rng.pick_wire_val(field)
            } else {
                rng.pick_boundary_u16()
            };
            rows.push(IdentifierRow::new(s, w));
        }
        let out_cap = match rng.range_u64(4) {
            0 => 0,
            1 => 1,
            2 => 2,
            _ => 8,
        };
        let p = TableFaultsParams {
            field,
            out_cap,
            rows,
        };
        out.push(eval_table_faults_case(format!("table_{idx:03}"), &p)?);
        idx += 1;
    }

    // 75 `build` cases covering N in {0,1,4,8,16}, direct dedup, capacity exceeded on exceptions
    // and on direct, conflict errors, clean lookup, and `with_direct` (idempotent, fresh add,
    // range conflict, wire collision, capacity overflow).
    let fixed_builds: Vec<TableBuildParams> = vec![
        // N=0 empty ok + deploy cap exceeded
        TableBuildParams {
            field: IdentifierField::Service,
            cap: 0,
            direct: vec![],
            exceptions: vec![],
            queries: vec![0, 1],
            deploy_val: Some(1),
        },
        // N=0 direct cap exceeded
        TableBuildParams {
            field: IdentifierField::Service,
            cap: 0,
            direct: vec![1],
            exceptions: vec![],
            queries: vec![],
            deploy_val: None,
        },
        // N=1 exceptions > N cap exceeded (needed = exceptions.len() = 2)
        TableBuildParams {
            field: IdentifierField::Method,
            cap: 1,
            direct: vec![3],
            exceptions: vec![(0x7FFF, 1), (2, 4)],
            queries: vec![],
            deploy_val: None,
        },
        // N=1 direct dedup collapses [10, 10, 10] -> fits N=1; deploy idempotent 10 succeeds!
        TableBuildParams {
            field: IdentifierField::Method,
            cap: 1,
            direct: vec![10, 10, 10],
            exceptions: vec![],
            queries: vec![10, 11],
            deploy_val: Some(10),
        },
        // N=1 direct overflow after dedup (needed = N+1 = 2)
        TableBuildParams {
            field: IdentifierField::Method,
            cap: 1,
            direct: vec![10, 10, 11],
            exceptions: vec![],
            queries: vec![],
            deploy_val: None,
        },
        // N=4 valid service table remapping 0x0000 and 0xFFFE; deploy fresh 0x1234 succeeds
        TableBuildParams {
            field: IdentifierField::Service,
            cap: 4,
            direct: vec![0x0010],
            exceptions: vec![(0x0000, 0x0030), (0xFFFE, 0x0040)],
            queries: vec![0x0000, 0xFFFE, 0x0010, 0x0030, 0x0099],
            deploy_val: Some(0x1234),
        },
        // N=4 deploy range conflict (0x7FFF has no direct wire image)
        TableBuildParams {
            field: IdentifierField::Method,
            cap: 4,
            direct: vec![1],
            exceptions: vec![(2, 3)],
            queries: vec![1, 2, 3],
            deploy_val: Some(0x7FFF),
        },
        // N=4 deploy wire collision (existing exception 0x7FFF -> 2 blocks direct 2)
        TableBuildParams {
            field: IdentifierField::Method,
            cap: 4,
            direct: vec![1],
            exceptions: vec![(0x7FFF, 2)],
            queries: vec![0x7FFF, 2, 1],
            deploy_val: Some(2),
        },
        // N=4 deploy idempotent on existing exception source (0x7FFF already mapped -> Ok)
        TableBuildParams {
            field: IdentifierField::Method,
            cap: 4,
            direct: vec![1],
            exceptions: vec![(0x7FFF, 2)],
            queries: vec![0x7FFF, 2],
            deploy_val: Some(0x7FFF),
        },
        // N=4 conflict: shared source between exception and direct
        TableBuildParams {
            field: IdentifierField::Method,
            cap: 4,
            direct: vec![1],
            exceptions: vec![(1, 2)],
            queries: vec![],
            deploy_val: None,
        },
        // N=4 conflict: shared wire + bad range
        TableBuildParams {
            field: IdentifierField::Method,
            cap: 4,
            direct: vec![0x7000, 0x7FFF],
            exceptions: vec![(0x7FFF, 0x7000)],
            queries: vec![],
            deploy_val: None,
        },
        // N=4 event remapping 0x8000 -> 0x8010; deploy cap exceeded at 4/4 full
        TableBuildParams {
            field: IdentifierField::Event,
            cap: 4,
            direct: vec![0x8001, 0x8002, 0x8003],
            exceptions: vec![(0x8000, 0x8010)],
            queries: vec![0x8000, 0x8010, 0x8003, 0x9000],
            deploy_val: Some(0x8004),
        },
        // N=16 full 16 direct entries
        TableBuildParams {
            field: IdentifierField::InstanceId,
            cap: 16,
            direct: (1..=16).collect(),
            exceptions: vec![],
            queries: vec![1, 8, 16, 17],
            deploy_val: Some(17),
        },
        // N=8 major version table without deploy
        TableBuildParams {
            field: IdentifierField::Major,
            cap: 8,
            direct: vec![1, 2, 2, 3],
            exceptions: vec![(0, 10)],
            queries: vec![0, 1, 10, 254, 255],
            deploy_val: None,
        },
    ];

    for p in &fixed_builds {
        out.push(eval_table_build_case(format!("table_{idx:03}"), p)?);
        idx += 1;
    }

    const CAPS: [usize; 5] = [0, 1, 4, 8, 16];
    while idx < TABLE_VECTORS {
        let field = rng.pick_field();
        let cap = CAPS.get(rng.range_usize(CAPS.len())).copied().unwrap_or(4);
        let mode = rng.range_u64(5);
        let mut direct = Vec::new();
        let mut exceptions = Vec::new();

        if mode < 2 {
            // Mostly valid table with distinct wire values, possible duplicate directs, and
            // occasional source-only exception remapped to a fresh wire value.
            let target = if cap == 0 {
                0
            } else {
                rng.range_usize(cap.min(6)) + 1
            };
            let mut used_src = Vec::new();
            let mut used_wire = Vec::new();
            if target > 0 && rng.next_bool() {
                let s = rng.pick_source_only_val(field);
                let w = rng.pick_wire_val(field);
                exceptions.push((s, w));
                used_src.push(s);
                used_wire.push(w);
            }
            for _ in 0..target.saturating_sub(exceptions.len()) {
                let v = rng.pick_wire_val(field);
                if !used_src.contains(&v) && !used_wire.contains(&v) {
                    direct.push(v);
                    if rng.range_u64(3) == 0 {
                        direct.push(v); // exercise eraseDups
                    }
                    used_src.push(v);
                    used_wire.push(v);
                }
            }
        } else if mode == 2 {
            // Intentionally adversarial / colliding / out-of-range mix.
            let n_dir = rng.range_usize(5);
            let n_exc = rng.range_usize(4);
            for _ in 0..n_dir {
                direct.push(rng.pick_boundary_u16());
            }
            for _ in 0..n_exc {
                exceptions.push((rng.pick_boundary_u16(), rng.pick_boundary_u16()));
            }
        } else if mode == 3 {
            // Capacity overflow stress.
            let n_dir = cap + 1 + rng.range_usize(3);
            for k in 0..n_dir {
                let base = match field {
                    IdentifierField::Event => 0x8001u16,
                    _ => 1u16,
                };
                direct.push(base.wrapping_add(u16::try_from(k).unwrap_or(0)));
            }
        } else {
            // Clean small table with randomized deploy probe (fresh, existing, colliding, or bad).
            let n_exc = rng.range_usize(2.min(cap + 1));
            let base = match field {
                IdentifierField::Event => 0x8010u16,
                IdentifierField::Major => 10u16,
                _ => 0x0100u16,
            };
            for k in 0..n_exc {
                let k16 = u16::try_from(k).unwrap_or(0);
                exceptions.push((base.wrapping_add(k16), base.wrapping_add(100 + k16)));
            }
            let n_dir = rng.range_usize(3);
            for k in 0..n_dir {
                let k16 = u16::try_from(k).unwrap_or(0);
                direct.push(base.wrapping_add(50 + k16));
            }
        }

        let mut queries = Vec::new();
        for &(s, w) in exceptions.iter().take(2) {
            queries.push(s);
            queries.push(w);
        }
        if let Some(&d) = direct.first() {
            queries.push(d);
        }
        queries.push(rng.pick_boundary_u16());

        let deploy_val = match rng.range_u64(5) {
            0 => None,
            1 => Some(rng.pick_wire_val(field)),
            2 => Some(rng.pick_source_only_val(field)),
            3 => exceptions
                .first()
                .map(|&(_, w)| w)
                .or_else(|| Some(rng.pick_wire_val(field))),
            _ => Some(rng.pick_boundary_u16()),
        };

        let p = TableBuildParams {
            field,
            cap,
            direct,
            exceptions,
            queries,
            deploy_val,
        };
        out.push(eval_table_build_case(format!("table_{idx:03}"), &p)?);
        idx += 1;
    }

    Ok(out)
}

/* -------------------------------------------------------------------------- */
/* Category 3: `mapping` (110 vectors)                                        */
/* -------------------------------------------------------------------------- */

struct RawTableSpec {
    field: IdentifierField,
    direct: Vec<u16>,
    exceptions: Vec<(u16, u16)>,
}

struct MappingParams {
    cap: usize,
    tables: Vec<RawTableSpec>,
    auth: Vec<u8>,
    svc: u16,
    inst: u16,
    maj: u8,
    res: u16,
    do_deploy: bool,
    inv_auth: Vec<u8>,
    probe_img: Option<(u16, u16, u8, u16)>,
}

fn fmt_slot_lens<const N: usize>(m: &UriMapping<N>) -> String {
    let slot = |f: IdentifierField| match m.table(f) {
        None => "none".to_owned(),
        Some(t) => t.len().to_string(),
    };
    format!(
        "{}:{}:{}:{}:{}",
        slot(IdentifierField::Service),
        slot(IdentifierField::InstanceId),
        slot(IdentifierField::Major),
        slot(IdentifierField::Method),
        slot(IdentifierField::Event),
    )
}

fn eval_mapping_with_cap<const N: usize>(id: &str, p: &MappingParams) -> Result<String, String> {
    let mut mapping = UriMapping::<N>::identity();
    for spec in &p.tables {
        let tbl = IdentifierTable::<N>::try_from_parts(spec.field, &spec.direct, &spec.exceptions)
            .map_err(|e| {
                format!(
                    "mapping {id}: invalid setup table for {:?}: {e:?}",
                    spec.field
                )
            })?;
        match mapping.with_table(tbl) {
            Ok(m2) => mapping = m2,
            Err(e) => return Ok(format!("mapping {id} setup_err:{}", fmt_mapping_err(e)?)),
        }
    }

    let auth = match AuthorityName::from_valid_bytes(&p.auth) {
        Ok(a) => a,
        Err(e) => {
            let ref_u8 = ucode_num(e.refusal_code().code());
            return Ok(format!("mapping {id} uuri_err:{ref_u8}"));
        }
    };
    let uri = match UUri::new(auth, EntityId::from_parts(p.svc, p.inst), p.maj, p.res) {
        Ok(u) => u,
        Err(e) => {
            let ref_u8 = ucode_num(e.refusal_code().code());
            return Ok(format!("mapping {id} uuri_err:{ref_u8}"));
        }
    };

    let (dep_verdict, eff_opt) = if !p.do_deploy {
        ("skip".to_owned(), Some(mapping))
    } else {
        match mapping.deploy_for_uri(&uri) {
            Ok(m2) => (format!("dep_ok:{}", fmt_slot_lens(&m2)), Some(m2)),
            Err(e) => (format!("dep_err:{}", fmt_mapping_err(e)?), None),
        }
    };

    let Some(eff) = eff_opt else {
        return Ok(format!("mapping {id} {dep_verdict} - -"));
    };

    let (fwd_verdict, fwd_img) = match eff.to_image(&uri) {
        Ok(img) => (
            format!(
                "fwd_ok:{}:{}:{}:{}",
                img.service().get(),
                img.instance().get(),
                img.major().get(),
                img.resource().get()
            ),
            Some(img),
        ),
        Err(e) => (format!("fwd_err:{}", fmt_mapping_err(e)?), None),
    };

    let target_img = match p.probe_img {
        Some((ps, pi, pm, pr)) => {
            let s = ServiceId::try_new_wire(ps)
                .ok_or_else(|| format!("mapping {id}: invalid probe service {ps}"))?;
            let i = InstanceId::try_new(pi)
                .ok_or_else(|| format!("mapping {id}: invalid probe instance {pi}"))?;
            let m = InterfaceVersion::try_new(pm)
                .ok_or_else(|| format!("mapping {id}: invalid probe major {pm}"))?;
            let r = ResourceId::try_new_method_wire(pr)
                .or_else(|| ResourceId::try_new_event_wire(pr))
                .ok_or_else(|| format!("mapping {id}: invalid probe resource {pr}"))?;
            let img = ServiceImage::try_new(s, i, m, r)
                .map_err(|e| format!("mapping {id}: invalid probe ServiceImage: {e:?}"))?;
            Some(img)
        }
        None => fwd_img,
    };

    let inv_verdict = match target_img {
        None => "-".to_owned(),
        Some(img) => match AuthorityName::from_valid_bytes(&p.inv_auth) {
            Err(e) => format!("inv_auth_err:{}", ucode_num(e.refusal_code().code())),
            Ok(inv_auth) => match eff.to_uri(img, &inv_auth) {
                Ok(uri2) => format!(
                    "inv_ok:{}:{}:{}:{}:{}",
                    fmt_hex(uri2.authority().as_bytes()),
                    uri2.uentity_type_id(),
                    uri2.uentity_instance_id(),
                    uri2.uentity_major_version(),
                    uri2.resource_id()
                ),
                Err(e) => format!("inv_err:{}", fmt_mapping_err(e)?),
            },
        },
    };

    Ok(format!(
        "mapping {id} {dep_verdict} {fwd_verdict} {inv_verdict}"
    ))
}

fn eval_mapping_case(id: String, p: &MappingParams) -> Result<DrtCase, String> {
    let mut input = format!("mapping {id} {} {}", p.cap, p.tables.len());
    for t in &p.tables {
        let _ = write!(input, " {} {}", field_idx(t.field), t.direct.len());
        for d in &t.direct {
            let _ = write!(input, " {d}");
        }
        let _ = write!(input, " {}", t.exceptions.len());
        for (s, w) in &t.exceptions {
            let _ = write!(input, " {s} {w}");
        }
    }
    let _ = write!(
        input,
        " {} {} {} {} {} {} {}",
        fmt_hex(&p.auth),
        p.svc,
        p.inst,
        p.maj,
        p.res,
        b_str(p.do_deploy),
        fmt_hex(&p.inv_auth)
    );
    match p.probe_img {
        None => input.push_str(" 0"),
        Some((ps, pi, pm, pr)) => {
            let _ = write!(input, " 1 {ps} {pi} {pm} {pr}");
        }
    }

    let rust_verdict = match p.cap {
        0 => eval_mapping_with_cap::<0>(&id, p)?,
        4 => eval_mapping_with_cap::<4>(&id, p)?,
        other => return Err(format!("unsupported mapping cap {other}")),
    };
    Ok(DrtCase {
        id,
        input,
        rust_verdict,
    })
}

fn build_mapping_cases(rng: &mut Rng) -> Result<Vec<DrtCase>, String> {
    let mut params = Vec::with_capacity(MAPPING_VECTORS);

    // Canonical contract + adversarial mapping cases covering every MappingError variant,
    // identity mapping, remapped exceptions on all 5 fields, contract deployment, and inverse checks.
    let std_tables = || {
        vec![
            RawTableSpec {
                field: IdentifierField::Service,
                direct: vec![0x1234],
                exceptions: vec![(0x0000, 0x0001), (0xFFFE, 0x0002)],
            },
            RawTableSpec {
                field: IdentifierField::InstanceId,
                direct: vec![2],
                exceptions: vec![(0x2222, 0x4444)],
            },
            RawTableSpec {
                field: IdentifierField::Major,
                direct: vec![1],
                exceptions: vec![(0, 7)],
            },
            RawTableSpec {
                field: IdentifierField::Method,
                direct: vec![0x0001],
                exceptions: vec![(0x7FFF, 0x0002)],
            },
            RawTableSpec {
                field: IdentifierField::Event,
                direct: vec![0x8001],
                exceptions: vec![(0x8000, 0x8002)],
            },
        ]
    };

    // 1. Duplicate field refusal during setup
    params.push(MappingParams {
        cap: 4,
        tables: vec![
            RawTableSpec {
                field: IdentifierField::Method,
                direct: vec![1],
                exceptions: vec![],
            },
            RawTableSpec {
                field: IdentifierField::Method,
                direct: vec![2],
                exceptions: vec![],
            },
        ],
        auth: b"ecu1".to_vec(),
        svc: 0x1234,
        inst: 1,
        maj: 1,
        res: 1,
        do_deploy: false,
        inv_auth: b"ecu1".to_vec(),
        probe_img: None,
    });

    // 2. Invalid authority / zero instance UUri refusal
    params.push(MappingParams {
        cap: 0,
        tables: vec![],
        auth: b"Upper.Invalid".to_vec(),
        svc: 0x1234,
        inst: 1,
        maj: 1,
        res: 1,
        do_deploy: false,
        inv_auth: b"ecu1".to_vec(),
        probe_img: None,
    });
    params.push(MappingParams {
        cap: 0,
        tables: vec![],
        auth: b"ecu1".to_vec(),
        svc: 0x1234,
        inst: 0,
        maj: 1,
        res: 1,
        do_deploy: false,
        inv_auth: b"ecu1".to_vec(),
        probe_img: None,
    });

    // 3. Identity round-trips (empty auth, host auth, IPv6 auth; method & event)
    params.push(MappingParams {
        cap: 0,
        tables: vec![],
        auth: b"".to_vec(),
        svc: 0x0001,
        inst: 1,
        maj: 0,
        res: 0x0001,
        do_deploy: false,
        inv_auth: b"".to_vec(),
        probe_img: None,
    });
    params.push(MappingParams {
        cap: 0,
        tables: vec![],
        auth: b"[2001:db8::1]".to_vec(),
        svc: 0xFFFD,
        inst: 0xFFFE,
        maj: 0xFE,
        res: 0x8001,
        do_deploy: true,
        inv_auth: b"[2001:db8::1]".to_vec(),
        probe_img: None,
    });

    // 4. Wildcard UUri components -> NonConcreteUri on both deploy and to_image
    for &(auth, svc, inst, maj, res, dep) in &[
        (&b"*"[..], 0x1234u16, 1u16, 1u8, 1u16, false),
        (&b"ecu1"[..], 0xFFFF, 1, 1, 1, false),
        (&b"ecu1"[..], 0x1234, 0xFFFF, 1, 1, true),
        (&b"ecu1"[..], 0x1234, 1, 0xFF, 1, false),
        (&b"ecu1"[..], 0x1234, 1, 1, 0xFFFF, true),
    ] {
        params.push(MappingParams {
            cap: 0,
            tables: vec![],
            auth: auth.to_vec(),
            svc,
            inst,
            maj,
            res,
            do_deploy: dep,
            inv_auth: b"ecu1".to_vec(),
            probe_img: None,
        });
    }

    // 5. Resource 0 -> InvalidResource(0) on both deploy and to_image
    for dep in [false, true] {
        params.push(MappingParams {
            cap: 0,
            tables: vec![],
            auth: b"ecu1".to_vec(),
            svc: 0x1234,
            inst: 1,
            maj: 1,
            res: 0,
            do_deploy: dep,
            inv_auth: b"ecu1".to_vec(),
            probe_img: None,
        });
    }

    // 6. Reserved source-only values under identity mapping -> NoWireImage
    for &(svc, res) in &[
        (0x0000u16, 0x0001u16),
        (0xFFFE, 0x0001),
        (0x1234, 0x7FFF),
        (0x1234, 0x8000),
    ] {
        params.push(MappingParams {
            cap: 0,
            tables: vec![],
            auth: b"ecu1".to_vec(),
            svc,
            inst: 2,
            maj: 1,
            res,
            do_deploy: false,
            inv_auth: b"ecu1".to_vec(),
            probe_img: None,
        });
    }

    // 7. Remapped all 5 fields with exception tables -> exact forward + inverse round-trip
    params.push(MappingParams {
        cap: 4,
        tables: std_tables(),
        auth: b"ecu.local".to_vec(),
        svc: 0x0000,
        inst: 0x2222,
        maj: 0,
        res: 0x7FFF,
        do_deploy: false,
        inv_auth: b"ecu.local".to_vec(),
        probe_img: None,
    });
    params.push(MappingParams {
        cap: 4,
        tables: std_tables(),
        auth: b"ecu.local".to_vec(),
        svc: 0xFFFE,
        inst: 0x2222,
        maj: 0,
        res: 0x8000,
        do_deploy: true,
        inv_auth: b"ecu.local".to_vec(),
        probe_img: None,
    });

    // 8. Closed-inventory UnmappedSource (do_deploy = false) vs deploy_for_uri success (do_deploy = true)
    params.push(MappingParams {
        cap: 4,
        tables: std_tables(),
        auth: b"ecu.local".to_vec(),
        svc: 0x1234,
        inst: 2,
        maj: 1,
        res: 0x0321,
        do_deploy: false,
        inv_auth: b"ecu.local".to_vec(),
        probe_img: None,
    });
    params.push(MappingParams {
        cap: 4,
        tables: std_tables(),
        auth: b"ecu.local".to_vec(),
        svc: 0x1234,
        inst: 2,
        maj: 1,
        res: 0x0321,
        do_deploy: true,
        inv_auth: b"ecu.local".to_vec(),
        probe_img: None,
    });
    // Event fresh deployment
    params.push(MappingParams {
        cap: 4,
        tables: std_tables(),
        auth: b"ecu.local".to_vec(),
        svc: 0x1234,
        inst: 2,
        maj: 1,
        res: 0x8321,
        do_deploy: true,
        inv_auth: b"ecu.local".to_vec(),
        probe_img: None,
    });

    // 9. deploy_for_uri TableDeployment(Conflict): method 2 collides with exception (0x7FFF, 2)
    params.push(MappingParams {
        cap: 4,
        tables: std_tables(),
        auth: b"ecu.local".to_vec(),
        svc: 0x1234,
        inst: 2,
        maj: 1,
        res: 2,
        do_deploy: true,
        inv_auth: b"ecu.local".to_vec(),
        probe_img: None,
    });

    // 10. deploy_for_uri TableDeployment(CapacityExceeded): full 4-row service table + fresh service
    params.push(MappingParams {
        cap: 4,
        tables: vec![RawTableSpec {
            field: IdentifierField::Service,
            direct: vec![1, 2, 3, 4],
            exceptions: vec![],
        }],
        auth: b"ecu.local".to_vec(),
        svc: 5,
        inst: 1,
        maj: 1,
        res: 1,
        do_deploy: true,
        inv_auth: b"ecu.local".to_vec(),
        probe_img: None,
    });

    // 11. Inverse errors: wildcard inv_auth -> InvalidAuthority; invalid inv_auth -> inv_auth_err;
    // unmapped wire probe -> UnmappedWire
    params.push(MappingParams {
        cap: 0,
        tables: vec![],
        auth: b"ecu1".to_vec(),
        svc: 0x1234,
        inst: 2,
        maj: 1,
        res: 0x0421,
        do_deploy: false,
        inv_auth: b"*".to_vec(),
        probe_img: None,
    });
    params.push(MappingParams {
        cap: 0,
        tables: vec![],
        auth: b"ecu1".to_vec(),
        svc: 0x1234,
        inst: 2,
        maj: 1,
        res: 0x0421,
        do_deploy: false,
        inv_auth: b"BAD AUTH".to_vec(),
        probe_img: None,
    });
    params.push(MappingParams {
        cap: 4,
        tables: std_tables(),
        auth: b"ecu1".to_vec(),
        svc: 0x1234,
        inst: 2,
        maj: 1,
        res: 0x0001,
        do_deploy: false,
        inv_auth: b"ecu1".to_vec(),
        probe_img: Some((0x5555, 2, 1, 0x0001)),
    });
    params.push(MappingParams {
        cap: 4,
        tables: std_tables(),
        auth: b"ecu1".to_vec(),
        svc: 0x1234,
        inst: 2,
        maj: 1,
        res: 0x8001,
        do_deploy: false,
        inv_auth: b"ecu1".to_vec(),
        probe_img: Some((0x1234, 2, 1, 0x9999)),
    });

    while params.len() < MAPPING_VECTORS {
        let use_tables = rng.next_bool();
        let cap = if use_tables { 4 } else { 0 };
        let tables = if !use_tables {
            vec![]
        } else {
            let mut ts = Vec::new();
            for &f in &ALL_FIELDS {
                if rng.range_u64(3) != 0 {
                    let s_exc = rng.pick_source_only_val(f);
                    let w_exc = rng.pick_wire_val(f);
                    let mut dir = Vec::new();
                    let n_dir = rng.range_usize(3);
                    for _ in 0..n_dir {
                        let v = rng.pick_wire_val(f);
                        if v != s_exc && v != w_exc && !dir.contains(&v) {
                            dir.push(v);
                        }
                    }
                    let exc = if rng.next_bool() {
                        vec![(s_exc, w_exc)]
                    } else {
                        vec![]
                    };
                    ts.push(RawTableSpec {
                        field: f,
                        direct: dir,
                        exceptions: exc,
                    });
                }
            }
            ts
        };

        let auth = match rng.range_u64(10) {
            0 => b"*".to_vec(),
            1 => b"InvalidUpper".to_vec(),
            _ => rng.pick_valid_authority(),
        };
        let pick_from_table = |f: IdentifierField, rng: &mut Rng| -> u16 {
            if let Some(t) = tables.iter().find(|t| t.field == f) {
                if rng.range_u64(3) == 0 {
                    if let Some(&(s, _)) = t.exceptions.first() {
                        return s;
                    }
                }
                if rng.range_u64(2) == 0 {
                    if let Some(&d) = t.direct.first() {
                        return d;
                    }
                }
            }
            if rng.range_u64(5) == 0 {
                rng.pick_boundary_u16()
            } else {
                rng.pick_wire_val(f)
            }
        };

        let svc = pick_from_table(IdentifierField::Service, rng);
        let inst = if rng.range_u64(10) == 0 {
            0
        } else {
            pick_from_table(IdentifierField::InstanceId, rng)
        };
        let maj_u16 = pick_from_table(IdentifierField::Major, rng);
        let maj = if rng.range_u64(10) == 0 {
            0xFF
        } else {
            u8::try_from(maj_u16 & 0xFF).unwrap_or(1)
        };
        let res = match rng.range_u64(8) {
            0 => 0,
            1 => 0xFFFF,
            2..=4 => pick_from_table(IdentifierField::Method, rng),
            _ => pick_from_table(IdentifierField::Event, rng),
        };
        let do_deploy = rng.next_bool();
        let inv_auth = match rng.range_u64(8) {
            0 => b"*".to_vec(),
            1 => b"BAD_AUTH".to_vec(),
            _ => auth.clone(),
        };
        let probe_img = if rng.range_u64(5) == 0 {
            let ps = rng.pick_wire_val(IdentifierField::Service);
            let pi = rng.pick_wire_val(IdentifierField::InstanceId);
            let pm = u8::try_from(rng.pick_wire_val(IdentifierField::Major)).unwrap_or(1);
            let pr = if rng.next_bool() {
                rng.pick_wire_val(IdentifierField::Method)
            } else {
                rng.pick_wire_val(IdentifierField::Event)
            };
            Some((ps, pi, pm, pr))
        } else {
            None
        };

        params.push(MappingParams {
            cap,
            tables,
            auth,
            svc,
            inst,
            maj,
            res,
            do_deploy,
            inv_auth,
            probe_img,
        });
    }

    let mut out = Vec::with_capacity(MAPPING_VECTORS);
    for (idx, p) in params.iter().enumerate() {
        out.push(eval_mapping_case(format!("mapping_{idx:03}"), p)?);
    }
    Ok(out)
}

/* -------------------------------------------------------------------------- */
/* Category 4: `header_build` (110 vectors)                                   */
/* -------------------------------------------------------------------------- */

enum HeaderBuildSpec {
    Req {
        is_event_route: bool,
        svc: u16,
        maj: u8,
        res: u16,
        client: u16,
        session: u16,
        payload: Vec<u8>,
        len_override: Option<u32>,
        out_cap: usize,
    },
    Evt {
        is_event_route: bool,
        svc: u16,
        maj: u8,
        res: u16,
        session: u16,
        payload: Vec<u8>,
        out_cap: usize,
    },
    Ans {
        req_svc: u16,
        req_res: u16,
        req_client: u16,
        req_session: u16,
        req_maj: u8,
        ans_kind: MessageType,
        ret_code: u8,
        payload: Vec<u8>,
        out_cap: usize,
    },
    Len {
        payload_len: u64,
    },
}

fn eval_encode_and_check(
    id: &str,
    hdr: &SomeIpHeader,
    payload: &[u8],
    out_cap: usize,
) -> Result<(String, String), String> {
    let mut hdr_bytes = [0u8; SOMEIP_HEADER_LEN];
    encode_header_into(hdr, &mut hdr_bytes);

    let mut out = vec![0xA5u8; out_cap];
    let enc_str = match encode_message_into(hdr, payload, &mut out) {
        Err(e) => {
            if out.iter().any(|&b| b != 0xA5) {
                return Err(format!(
                    "header_build {id}: encode_message_into mutated buffer on error {e:?}"
                ));
            }
            format!("enc_err:{}", fmt_codec_err(e)?)
        }
        Ok(written) => {
            let written_slice = out
                .get(..written)
                .ok_or_else(|| format!("header_build {id}: written > out_cap"))?;
            let tail = out.get(written..).unwrap_or(&[]);
            if tail.iter().any(|&b| b != 0xA5) {
                return Err(format!(
                    "header_build {id}: encode_message_into clobbered trailing bytes"
                ));
            }
            if written_slice.get(..SOMEIP_HEADER_LEN) != Some(&hdr_bytes[..]) {
                return Err(format!(
                    "header_build {id}: encode_message_into header != encode_header_into"
                ));
            }
            let decoded = decode_message(written_slice).map_err(|e| {
                format!("header_build {id}: decode_message rejected encoded message: {e:?}")
            })?;
            if decoded.header() != hdr || decoded.body() != payload {
                return Err(format!(
                    "header_build {id}: encode/decode round-trip mismatch"
                ));
            }
            format!("enc_ok:{written}:{}", fmt_hex(written_slice))
        }
    };
    Ok((fmt_hex(&hdr_bytes), enc_str))
}

fn eval_header_build_case(id: String, spec: &HeaderBuildSpec) -> Result<DrtCase, String> {
    match spec {
        HeaderBuildSpec::Req {
            is_event_route,
            svc,
            maj,
            res,
            client,
            session,
            payload,
            len_override,
            out_cap,
        } => {
            let (ov_flag, ov_val) = match len_override {
                None => (0u8, 0u32),
                Some(v) => (1u8, *v),
            };
            let input = format!(
                "header_build {id} req {} {svc} {maj} {res} {client} {session} {} {ov_flag} {ov_val} {out_cap}",
                b_str(*is_event_route),
                fmt_hex(payload)
            );
            let route = if *is_event_route {
                RouteKey::event(*svc, *maj, *res)
            } else {
                RouteKey::method(*svc, *maj, *res)
            }
            .map_err(|e| format!("header_build {id} req: invalid test RouteKey: {e:?}"))?;

            let rust_verdict = match SomeIpHeader::request(
                route,
                ClientId::new(*client),
                SessionId::new(*session),
                payload.len(),
            ) {
                Err(e) => format!("header_build {id} req err:{}", fmt_codec_err(e)?),
                Ok(mut hdr) => {
                    if let Some(v) = len_override {
                        hdr = hdr.with_length(*v);
                    }
                    let (hdr_hex, enc_str) = eval_encode_and_check(&id, &hdr, payload, *out_cap)?;
                    format!("header_build {id} req ok:{hdr_hex} {enc_str}")
                }
            };
            Ok(DrtCase {
                id,
                input,
                rust_verdict,
            })
        }

        HeaderBuildSpec::Evt {
            is_event_route,
            svc,
            maj,
            res,
            session,
            payload,
            out_cap,
        } => {
            let input = format!(
                "header_build {id} evt {} {svc} {maj} {res} {session} {} {out_cap}",
                b_str(*is_event_route),
                fmt_hex(payload)
            );
            let route = if *is_event_route {
                RouteKey::event(*svc, *maj, *res)
            } else {
                RouteKey::method(*svc, *maj, *res)
            }
            .map_err(|e| format!("header_build {id} evt: invalid test RouteKey: {e:?}"))?;

            let rust_verdict =
                match SomeIpHeader::event(route, SessionId::new(*session), payload.len()) {
                    Err(e) => format!("header_build {id} evt err:{}", fmt_codec_err(e)?),
                    Ok(hdr) => {
                        let (hdr_hex, enc_str) =
                            eval_encode_and_check(&id, &hdr, payload, *out_cap)?;
                        format!("header_build {id} evt ok:{hdr_hex} {enc_str}")
                    }
                };
            Ok(DrtCase {
                id,
                input,
                rust_verdict,
            })
        }

        HeaderBuildSpec::Ans {
            req_svc,
            req_res,
            req_client,
            req_session,
            req_maj,
            ans_kind,
            ret_code,
            payload,
            out_cap,
        } => {
            let input = format!(
                "header_build {id} ans {req_svc} {req_res} {req_client} {req_session} {req_maj} {} {ret_code} {} {out_cap}",
                ans_kind.as_u8(),
                fmt_hex(payload)
            );
            // Exercise every `with_*` modifier when assembling `req`.
            let base = SomeIpHeader {
                service_id: 0,
                method_or_event_id: 0,
                length: 0,
                client_id: 0,
                session_id: 0,
                protocol_version: 0,
                interface_version: 0,
                message_type: 0xFF,
                return_code: 0xFF,
            };
            let req = base
                .with_service(*req_svc)
                .with_resource(*req_res)
                .with_length(8)
                .with_client(ClientId::new(*req_client))
                .with_session(SessionId::new(*req_session))
                .with_protocol_version(1)
                .with_major(*req_maj)
                .with_message_type(MessageType::Request.as_u8())
                .with_return_code(ReturnCode::E_OK);

            let rust_verdict = match SomeIpHeader::answer_to(
                &req,
                *ans_kind,
                ReturnCode::new(*ret_code),
                payload.len(),
            ) {
                Err(e) => format!("header_build {id} ans err:{}", fmt_codec_err(e)?),
                Ok(hdr) => {
                    let (hdr_hex, enc_str) = eval_encode_and_check(&id, &hdr, payload, *out_cap)?;
                    format!("header_build {id} ans ok:{hdr_hex} {enc_str}")
                }
            };
            Ok(DrtCase {
                id,
                input,
                rust_verdict,
            })
        }

        HeaderBuildSpec::Len { payload_len } => {
            let input = format!("header_build {id} len {payload_len}");
            let len_usize = usize::try_from(*payload_len)
                .map_err(|_| format!("header_build {id} len: payload_len does not fit usize"))?;
            let rust_verdict = match checked_wire_length(len_usize) {
                Ok(wlen) => format!("header_build {id} len ok:{wlen}"),
                Err(e) => format!("header_build {id} len err:{}", fmt_codec_err(e)?),
            };
            Ok(DrtCase {
                id,
                input,
                rust_verdict,
            })
        }
    }
}

fn build_header_build_cases(rng: &mut Rng) -> Result<Vec<DrtCase>, String> {
    let mut specs = Vec::with_capacity(HEADER_BUILD_VECTORS);

    // 1. Boundary `checked_wire_length` cases (12 cases)
    for len in [
        0u64,
        1,
        8,
        1392,
        65_535,
        u64::from(u32::MAX) - 9,
        u64::from(u32::MAX) - 8,
        u64::from(u32::MAX) - 7,
        u64::from(u32::MAX) - 1,
        u64::from(u32::MAX),
        u64::from(u32::MAX) + 1,
        u64::from(u32::MAX) + 1_000_000,
    ] {
        specs.push(HeaderBuildSpec::Len { payload_len: len });
    }

    // 2. Fixed adversarial request / event / answer cases
    // Request with event RouteKey -> RouteKindMismatch
    specs.push(HeaderBuildSpec::Req {
        is_event_route: true,
        svc: 0x1234,
        maj: 1,
        res: 0x8001,
        client: 1,
        session: 1,
        payload: vec![],
        len_override: None,
        out_cap: 32,
    });
    // Request with session = 0 -> ZeroRequestSession
    specs.push(HeaderBuildSpec::Req {
        is_event_route: false,
        svc: 0x1234,
        maj: 1,
        res: 0x0421,
        client: 1,
        session: 0,
        payload: vec![1, 2],
        len_override: None,
        out_cap: 32,
    });
    // Request with OutputTooSmall (15B for 16B empty frame)
    specs.push(HeaderBuildSpec::Req {
        is_event_route: false,
        svc: 0x1234,
        maj: 1,
        res: 0x0421,
        client: 0x0100,
        session: 1,
        payload: vec![],
        len_override: None,
        out_cap: 15,
    });
    // Request with LengthFieldMismatch via with_length override
    specs.push(HeaderBuildSpec::Req {
        is_event_route: false,
        svc: 0x1234,
        maj: 1,
        res: 0x0421,
        client: 0x0100,
        session: 1,
        payload: b"hello".to_vec(),
        len_override: Some(8),
        out_cap: 32,
    });
    // Request exact fit & oversized buffer
    specs.push(HeaderBuildSpec::Req {
        is_event_route: false,
        svc: 0x1234,
        maj: 1,
        res: 0x0421,
        client: 0x0102,
        session: 0x0304,
        payload: b"ping".to_vec(),
        len_override: None,
        out_cap: 20,
    });
    specs.push(HeaderBuildSpec::Req {
        is_event_route: false,
        svc: 0xFFFD,
        maj: 0xFE,
        res: 0x7FFE,
        client: 0xFFFF,
        session: 0xFFFF,
        payload: vec![],
        len_override: None,
        out_cap: 32,
    });
    // Event with method RouteKey -> RouteKindMismatch
    specs.push(HeaderBuildSpec::Evt {
        is_event_route: false,
        svc: 0x1234,
        maj: 1,
        res: 0x0001,
        session: 0,
        payload: vec![],
        out_cap: 32,
    });
    // Event with session = 0 (allowed!) + OutputTooSmall + exact fit
    specs.push(HeaderBuildSpec::Evt {
        is_event_route: true,
        svc: 0x2200,
        maj: 0,
        res: 0x8001,
        session: 0,
        payload: b"evt".to_vec(),
        out_cap: 18,
    });
    specs.push(HeaderBuildSpec::Evt {
        is_event_route: true,
        svc: 0x2200,
        maj: 0xFE,
        res: 0xFFFE,
        session: 0,
        payload: b"evt".to_vec(),
        out_cap: 24,
    });
    // Answer: Response E_OK, Response E_NOT_OK, Error nonzero, Error E_OK (refused!),
    // plus all 8 invalid answer MessageTypes.
    specs.push(HeaderBuildSpec::Ans {
        req_svc: 0x1234,
        req_res: 0x0421,
        req_client: 0x00AA,
        req_session: 0x0007,
        req_maj: 3,
        ans_kind: MessageType::Response,
        ret_code: 0x00,
        payload: b"ok".to_vec(),
        out_cap: 24,
    });
    specs.push(HeaderBuildSpec::Ans {
        req_svc: 0x1234,
        req_res: 0x0421,
        req_client: 0x00AA,
        req_session: 0x0007,
        req_maj: 3,
        ans_kind: MessageType::Response,
        ret_code: 0x01,
        payload: vec![],
        out_cap: 16,
    });
    specs.push(HeaderBuildSpec::Ans {
        req_svc: 0x1234,
        req_res: 0x0421,
        req_client: 0x00AA,
        req_session: 0x0007,
        req_maj: 3,
        ans_kind: MessageType::Error,
        ret_code: 0x01,
        payload: b"err".to_vec(),
        out_cap: 24,
    });
    specs.push(HeaderBuildSpec::Ans {
        req_svc: 0x1234,
        req_res: 0x0421,
        req_client: 0x00AA,
        req_session: 0x0007,
        req_maj: 3,
        ans_kind: MessageType::Error,
        ret_code: 0x00,
        payload: vec![],
        out_cap: 16,
    });
    for mt in [
        MessageType::Request,
        MessageType::RequestNoReturn,
        MessageType::Notification,
        MessageType::TpRequest,
        MessageType::TpRequestNoReturn,
        MessageType::TpNotification,
        MessageType::TpResponse,
        MessageType::TpError,
    ] {
        specs.push(HeaderBuildSpec::Ans {
            req_svc: 0x1234,
            req_res: 0x0421,
            req_client: 1,
            req_session: 1,
            req_maj: 1,
            ans_kind: mt,
            ret_code: 0x01,
            payload: vec![],
            out_cap: 16,
        });
    }

    while specs.len() < HEADER_BUILD_VECTORS {
        match rng.range_u64(4) {
            0 => {
                let is_event_route = rng.range_u64(5) == 0;
                let svc = rng.pick_wire_val(IdentifierField::Service);
                let maj = u8::try_from(rng.pick_wire_val(IdentifierField::Major)).unwrap_or(1);
                let res = if is_event_route {
                    rng.pick_wire_val(IdentifierField::Event)
                } else {
                    rng.pick_wire_val(IdentifierField::Method)
                };
                let client = rng.next_u16();
                let session = if rng.range_u64(5) == 0 {
                    0
                } else {
                    rng.next_u16().max(1)
                };
                let plen = rng.range_usize(24);
                let payload = rng.pick_bytes(plen);
                let len_override = if rng.range_u64(6) == 0 {
                    Some(u32::try_from(plen).unwrap_or(0).wrapping_add(7))
                } else {
                    None
                };
                let out_cap = if rng.range_u64(5) == 0 {
                    (SOMEIP_HEADER_LEN + plen).saturating_sub(1 + rng.range_usize(8))
                } else {
                    SOMEIP_HEADER_LEN + plen + rng.range_usize(12)
                };
                specs.push(HeaderBuildSpec::Req {
                    is_event_route,
                    svc,
                    maj,
                    res,
                    client,
                    session,
                    payload,
                    len_override,
                    out_cap,
                });
            }
            1 => {
                let is_event_route = rng.range_u64(5) != 0;
                let svc = rng.pick_wire_val(IdentifierField::Service);
                let maj = u8::try_from(rng.pick_wire_val(IdentifierField::Major)).unwrap_or(1);
                let res = if is_event_route {
                    rng.pick_wire_val(IdentifierField::Event)
                } else {
                    rng.pick_wire_val(IdentifierField::Method)
                };
                let session = if rng.range_u64(3) == 0 {
                    0
                } else {
                    rng.next_u16()
                };
                let plen = rng.range_usize(24);
                let payload = rng.pick_bytes(plen);
                let out_cap = if rng.range_u64(5) == 0 {
                    (SOMEIP_HEADER_LEN + plen).saturating_sub(1 + rng.range_usize(8))
                } else {
                    SOMEIP_HEADER_LEN + plen + rng.range_usize(12)
                };
                specs.push(HeaderBuildSpec::Evt {
                    is_event_route,
                    svc,
                    maj,
                    res,
                    session,
                    payload,
                    out_cap,
                });
            }
            2 => {
                let req_svc = rng.pick_wire_val(IdentifierField::Service);
                let req_res = rng.pick_wire_val(IdentifierField::Method);
                let req_client = rng.next_u16();
                let req_session = rng.next_u16().max(1);
                let req_maj = u8::try_from(rng.pick_wire_val(IdentifierField::Major)).unwrap_or(1);
                let ans_kind = match rng.range_u64(5) {
                    0 | 1 => MessageType::Response,
                    2 | 3 => MessageType::Error,
                    _ => rng.pick_std_msg_type(),
                };
                let ret_code = if rng.range_u64(4) == 0 {
                    0
                } else {
                    rng.next_u8()
                };
                let plen = rng.range_usize(20);
                let payload = rng.pick_bytes(plen);
                let out_cap = if rng.range_u64(5) == 0 {
                    (SOMEIP_HEADER_LEN + plen).saturating_sub(1)
                } else {
                    SOMEIP_HEADER_LEN + plen + rng.range_usize(8)
                };
                specs.push(HeaderBuildSpec::Ans {
                    req_svc,
                    req_res,
                    req_client,
                    req_session,
                    req_maj,
                    ans_kind,
                    ret_code,
                    payload,
                    out_cap,
                });
            }
            _ => {
                let payload_len = if rng.next_bool() {
                    u64::from(u32::MAX).saturating_sub(rng.range_u64(32))
                } else {
                    u64::from(u32::MAX).saturating_add(rng.range_u64(1024))
                };
                specs.push(HeaderBuildSpec::Len { payload_len });
            }
        }
    }

    let mut out = Vec::with_capacity(HEADER_BUILD_VECTORS);
    for (idx, s) in specs.iter().enumerate() {
        out.push(eval_header_build_case(format!("hbuild_{idx:03}"), s)?);
    }
    Ok(out)
}

/* -------------------------------------------------------------------------- */
/* Category 5: `header_decode` (110 vectors)                                  */
/* -------------------------------------------------------------------------- */

fn make_raw_frame(hdr: SomeIpHeader, body: &[u8]) -> Vec<u8> {
    let mut bytes = [0u8; SOMEIP_HEADER_LEN];
    encode_header_into(&hdr, &mut bytes);
    let mut out = Vec::with_capacity(SOMEIP_HEADER_LEN + body.len());
    out.extend_from_slice(&bytes);
    out.extend_from_slice(body);
    out
}

fn hdr_parts(
    service_id: u16,
    method_or_event_id: u16,
    length: u32,
    client_id: u16,
    session_id: u16,
    [
        protocol_version,
        interface_version,
        message_type,
        return_code,
    ]: [u8; 4],
) -> SomeIpHeader {
    SomeIpHeader {
        service_id,
        method_or_event_id,
        length,
        client_id,
        session_id,
        protocol_version,
        interface_version,
        message_type,
        return_code,
    }
}

fn eval_header_decode_case(id: String, wire: &[u8]) -> Result<DrtCase, String> {
    let input = format!("header_decode {id} {}", fmt_hex(wire));
    let rust_verdict = match decode_message(wire) {
        Err(e) => format!("header_decode {id} err:{}", fmt_codec_err(e)?),
        Ok(msg) => {
            let hdr = msg.header();
            let mut re = [0u8; SOMEIP_HEADER_LEN];
            encode_header_into(hdr, &mut re);
            if wire.get(..SOMEIP_HEADER_LEN) != Some(&re[..]) {
                return Err(format!(
                    "header_decode {id}: encode_header_into failed to match original 16B header"
                ));
            }
            let Some(mt) = hdr.parsed_message_type() else {
                return Err(format!(
                    "header_decode {id}: decode_message accepted unparseable message_type {}",
                    hdr.message_type
                ));
            };
            format!(
                "header_decode {id} ok:{}:{}:{}:{}:{}:{}:{}:{}:{}:{}:{}",
                hdr.service_id,
                hdr.method_or_event_id,
                hdr.length,
                hdr.client_id,
                hdr.session_id,
                hdr.protocol_version,
                hdr.interface_version,
                hdr.message_type,
                msg_type_name(mt),
                hdr.return_code,
                fmt_hex(msg.body())
            )
        }
    };
    Ok(DrtCase {
        id,
        input,
        rust_verdict,
    })
}

fn build_header_decode_cases(rng: &mut Rng) -> Result<Vec<DrtCase>, String> {
    let mut wires: Vec<Vec<u8>> = Vec::with_capacity(HEADER_DECODE_VECTORS);

    // 1. InputTooShort boundaries (0, 1, 7, 8, 15 bytes)
    for len in [0usize, 1, 7, 8, 15] {
        wires.push(vec![0x12u8; len]);
    }

    // 2. All 10 standard MessageType golden frames (empty and with body)
    for &mt in &ALL_MESSAGE_TYPES {
        wires.push(make_raw_frame(
            hdr_parts(
                0x1234,
                0x0421,
                8,
                0x00AA,
                0x0001,
                [1, 0x00, mt.as_u8(), 0x00],
            ),
            &[],
        ));
        wires.push(make_raw_frame(
            hdr_parts(
                0xFFFD,
                0x8001,
                12,
                0xBEEF,
                0xCAFE,
                [1, 0xFE, mt.as_u8(), 0x01],
            ),
            b"body",
        ));
    }

    // 3. Magic cookies & SD-prefixed valid frame
    wires.push(CLIENT_MAGIC_COOKIE.to_vec());
    wires.push(SERVER_MAGIC_COOKIE.to_vec());
    wires.push(make_raw_frame(
        hdr_parts(0xFFFF, 0x8100, 12, 0x0000, 0x0001, [1, 1, 0x02, 0]),
        &[0xC0, 0x00, 0x00, 0x00],
    ));

    // 4. InvalidLengthField (< 8) including precedence over bad_proto/bad_major/bad_type
    for bad_len in [0u32, 1, 4, 7] {
        wires.push(make_raw_frame(
            hdr_parts(0x1234, 1, bad_len, 1, 1, [99, 0xFF, 0x99, 0]),
            &[],
        ));
    }

    // 5. LengthFieldMismatch (too short, too long, u32::MAX) with precedence checks
    wires.push(make_raw_frame(
        hdr_parts(0x1234, 1, 8, 1, 1, [1, 1, 0, 0]),
        &[0xAA],
    ));
    wires.push(make_raw_frame(
        hdr_parts(0x1234, 1, 9, 1, 1, [1, 1, 0, 0]),
        &[],
    ));
    wires.push(make_raw_frame(
        hdr_parts(0x1234, 1, u32::MAX, 1, 1, [99, 0xFF, 0x99, 0]),
        b"abc",
    ));

    // 6. InvalidProtocolVersion (0, 2, 0xFF) with precedence over bad_major/bad_type
    for bad_proto in [0u8, 2, 0xFF] {
        wires.push(make_raw_frame(
            hdr_parts(0x1234, 1, 8, 1, 1, [bad_proto, 0xFF, 0x99, 0]),
            &[],
        ));
    }

    // 7. InvalidInterfaceVersion (0xFF) with precedence over bad_type
    wires.push(make_raw_frame(
        hdr_parts(0x1234, 1, 8, 1, 1, [1, 0xFF, 0x99, 0]),
        &[],
    ));
    wires.push(make_raw_frame(
        hdr_parts(0x1234, 1, 11, 1, 1, [1, 0xFF, 0x00, 0]),
        b"xyz",
    ));

    // 8. InvalidMessageType bytes (near every valid type + high bit / TP bit edges)
    for bad_mt in [
        0x03u8, 0x10, 0x1F, 0x23, 0x40, 0x7F, 0x82, 0x9F, 0xA2, 0xFE, 0xFF,
    ] {
        wires.push(make_raw_frame(
            hdr_parts(0x1234, 1, 8, 1, 1, [1, 1, bad_mt, 0]),
            &[],
        ));
    }

    // Fill remainder with randomized valid and malformed frames.
    while wires.len() < HEADER_DECODE_VECTORS {
        let mode = rng.range_u64(8);
        let wire = match mode {
            0 => {
                let len = rng.range_usize(16);
                rng.pick_bytes(len)
            } // InputTooShort
            1 => {
                // Valid randomized frame
                let plen = rng.range_usize(48);
                let body = rng.pick_bytes(plen);
                let len = u32::try_from(plen + 8).unwrap_or(8);
                let maj = u8::try_from(rng.range_u64(255)).unwrap_or(0);
                make_raw_frame(
                    hdr_parts(
                        rng.next_u16(),
                        rng.next_u16(),
                        len,
                        rng.next_u16(),
                        rng.next_u16(),
                        [1, maj, rng.pick_std_msg_type().as_u8(), rng.next_u8()],
                    ),
                    &body,
                )
            }
            2 => {
                // InvalidLengthField (< 8)
                let bad_len = u32::try_from(rng.range_u64(8)).unwrap_or(0);
                let plen = rng.range_usize(8);
                let body = rng.pick_bytes(plen);
                make_raw_frame(
                    hdr_parts(
                        rng.next_u16(),
                        rng.next_u16(),
                        bad_len,
                        rng.next_u16(),
                        rng.next_u16(),
                        [1, 1, 0, 0],
                    ),
                    &body,
                )
            }
            3 => {
                // LengthFieldMismatch
                let plen = rng.range_usize(16);
                let body = rng.pick_bytes(plen);
                let delta = 1 + u32::try_from(rng.range_u64(16)).unwrap_or(1);
                let bad_len = if rng.next_bool() {
                    u32::try_from(plen + 8).unwrap_or(8).wrapping_add(delta)
                } else {
                    8u32.max(u32::try_from(plen + 8).unwrap_or(8).saturating_sub(delta))
                };
                let final_len = if bad_len == u32::try_from(plen + 8).unwrap_or(8) {
                    bad_len.wrapping_add(1)
                } else {
                    bad_len
                };
                make_raw_frame(
                    hdr_parts(
                        rng.next_u16(),
                        rng.next_u16(),
                        final_len,
                        rng.next_u16(),
                        rng.next_u16(),
                        [1, 1, 0, 0],
                    ),
                    &body,
                )
            }
            4 => {
                // Bad protocol version
                let plen = rng.range_usize(12);
                let body = rng.pick_bytes(plen);
                let mut p = rng.next_u8();
                if p == 1 {
                    p = 2;
                }
                make_raw_frame(
                    hdr_parts(
                        rng.next_u16(),
                        rng.next_u16(),
                        u32::try_from(plen + 8).unwrap_or(8),
                        rng.next_u16(),
                        rng.next_u16(),
                        [p, 1, 0, 0],
                    ),
                    &body,
                )
            }
            5 => {
                // Bad interface version (0xFF)
                let plen = rng.range_usize(12);
                let body = rng.pick_bytes(plen);
                make_raw_frame(
                    hdr_parts(
                        rng.next_u16(),
                        rng.next_u16(),
                        u32::try_from(plen + 8).unwrap_or(8),
                        rng.next_u16(),
                        rng.next_u16(),
                        [1, 0xFF, rng.pick_std_msg_type().as_u8(), rng.next_u8()],
                    ),
                    &body,
                )
            }
            6 => {
                // Bad message type
                let plen = rng.range_usize(12);
                let body = rng.pick_bytes(plen);
                let mut mt = rng.next_u8();
                while MessageType::from_u8(mt).is_some() {
                    mt = mt.wrapping_add(1);
                }
                make_raw_frame(
                    hdr_parts(
                        rng.next_u16(),
                        rng.next_u16(),
                        u32::try_from(plen + 8).unwrap_or(8),
                        rng.next_u16(),
                        rng.next_u16(),
                        [
                            1,
                            u8::try_from(rng.range_u64(255)).unwrap_or(1),
                            mt,
                            rng.next_u8(),
                        ],
                    ),
                    &body,
                )
            }
            _ => {
                // Completely random raw bytes >= 16
                let len = 16 + rng.range_usize(24);
                rng.pick_bytes(len)
            }
        };
        wires.push(wire);
    }

    let mut out = Vec::with_capacity(HEADER_DECODE_VECTORS);
    for (idx, w) in wires.iter().enumerate() {
        out.push(eval_header_decode_case(format!("hdecode_{idx:03}"), w)?);
    }
    Ok(out)
}

/* -------------------------------------------------------------------------- */
/* Category 6: `cookie` (110 vectors)                                         */
/* -------------------------------------------------------------------------- */

enum CookieSpec {
    Raw {
        is_tcp: bool,
        conn_id: u64,
        from_server: bool,
        wire: Vec<u8>,
    },
    Hdr {
        is_tcp: bool,
        conn_id: u64,
        from_server: bool,
        hdr: SomeIpHeader,
        body: Vec<u8>,
    },
}

fn make_ctx(is_tcp: bool, conn_id: u64, from_server: bool) -> UnitContext {
    let carrier = if is_tcp {
        Carrier::Tcp(ConnectionId::new(conn_id))
    } else {
        Carrier::Udp
    };
    let direction = if from_server {
        Direction::FromServer
    } else {
        Direction::FromClient
    };
    UnitContext::new(carrier, direction)
}

fn eval_cookie_case(id: String, spec: &CookieSpec) -> Result<DrtCase, String> {
    match spec {
        CookieSpec::Raw {
            is_tcp,
            conn_id,
            from_server,
            wire,
        } => {
            let input = format!(
                "cookie {id} raw {} {conn_id} {} {}",
                b_str(*is_tcp),
                b_str(*from_server),
                fmt_hex(wire)
            );
            let ctx = make_ctx(*is_tcp, *conn_id, *from_server);
            let rust_verdict = match decode_message(wire) {
                Err(e) => format!("cookie {id} raw decode_err:{}", fmt_codec_err(e)?),
                Ok(msg) => format!("cookie {id} raw ok:{}", b_str(is_magic_cookie(ctx, &msg))),
            };
            Ok(DrtCase {
                id,
                input,
                rust_verdict,
            })
        }
        CookieSpec::Hdr {
            is_tcp,
            conn_id,
            from_server,
            hdr,
            body,
        } => {
            let input = format!(
                "cookie {id} hdr {} {conn_id} {} {} {} {} {} {} {} {} {} {} {}",
                b_str(*is_tcp),
                b_str(*from_server),
                hdr.service_id,
                hdr.method_or_event_id,
                hdr.length,
                hdr.client_id,
                hdr.session_id,
                hdr.protocol_version,
                hdr.interface_version,
                hdr.message_type,
                hdr.return_code,
                fmt_hex(body)
            );
            let ctx = make_ctx(*is_tcp, *conn_id, *from_server);
            let msg = SomeIpMessage::new(*hdr, body);
            let rust_verdict = format!("cookie {id} hdr ok:{}", b_str(is_magic_cookie(ctx, &msg)));
            Ok(DrtCase {
                id,
                input,
                rust_verdict,
            })
        }
    }
}

fn build_cookie_cases(rng: &mut Rng) -> Result<Vec<DrtCase>, String> {
    let mut specs = Vec::with_capacity(COOKIE_VECTORS);

    // 1. All 4 (UDP|TCP) x (FromClient|FromServer) contexts on both exact cookies (8 cases)
    for (wire, conn) in [
        (CLIENT_MAGIC_COOKIE.to_vec(), 0u64),
        (SERVER_MAGIC_COOKIE.to_vec(), u64::MAX),
    ] {
        for is_tcp in [false, true] {
            for from_server in [false, true] {
                specs.push(CookieSpec::Raw {
                    is_tcp,
                    conn_id: conn,
                    from_server,
                    wire: wire.clone(),
                });
            }
        }
    }

    // 2. Every single one of the 16 byte offsets flipped on BOTH client and server cookies (32 cases)
    for (base, from_server) in [(CLIENT_MAGIC_COOKIE, false), (SERVER_MAGIC_COOKIE, true)] {
        for byte_idx in 0..SOMEIP_HEADER_LEN {
            let mut mutated = base;
            if let Some(slot) = mutated.get_mut(byte_idx) {
                *slot ^= 0x01;
            }
            specs.push(CookieSpec::Raw {
                is_tcp: true,
                conn_id: 7,
                from_server,
                wire: mutated.to_vec(),
            });
        }
    }

    // 3. Non-empty body with valid length=9 on both cookies (2 cases) + truncated cookie (1 case)
    for (base, from_server) in [(CLIENT_MAGIC_COOKIE, false), (SERVER_MAGIC_COOKIE, true)] {
        let mut with_body = base.to_vec();
        if let Some(len_lo) = with_body.get_mut(7) {
            *len_lo = 9;
        }
        with_body.push(0x00);
        specs.push(CookieSpec::Raw {
            is_tcp: true,
            conn_id: 42,
            from_server,
            wire: with_body,
        });
    }
    specs.push(CookieSpec::Raw {
        is_tcp: true,
        conn_id: 42,
        from_server: false,
        wire: CLIENT_MAGIC_COOKIE.get(..15).unwrap_or(&[]).to_vec(),
    });

    // 4. Direct SomeIpMessage header field-by-field mutations (every single field + body + ctx)
    let client_hdr = SomeIpHeader {
        service_id: 0xFFFF,
        method_or_event_id: 0x0000,
        length: 8,
        client_id: 0xDEAD,
        session_id: 0xBEEF,
        protocol_version: 1,
        interface_version: 1,
        message_type: 0x01,
        return_code: 0x00,
    };
    let server_hdr = client_hdr.with_resource(0x8000).with_message_type(0x02);

    // Exact valid hdr cookies + wrong direction + UDP
    specs.push(CookieSpec::Hdr {
        is_tcp: true,
        conn_id: 1,
        from_server: false,
        hdr: client_hdr,
        body: vec![],
    });
    specs.push(CookieSpec::Hdr {
        is_tcp: true,
        conn_id: 2,
        from_server: true,
        hdr: server_hdr,
        body: vec![],
    });
    specs.push(CookieSpec::Hdr {
        is_tcp: false,
        conn_id: 0,
        from_server: false,
        hdr: client_hdr,
        body: vec![],
    });
    specs.push(CookieSpec::Hdr {
        is_tcp: true,
        conn_id: 1,
        from_server: true,
        hdr: client_hdr,
        body: vec![],
    });
    specs.push(CookieSpec::Hdr {
        is_tcp: true,
        conn_id: 1,
        from_server: false,
        hdr: server_hdr,
        body: vec![],
    });
    // Non-empty body on direct header cookie (even with length=8)
    specs.push(CookieSpec::Hdr {
        is_tcp: true,
        conn_id: 1,
        from_server: false,
        hdr: client_hdr,
        body: vec![0x00],
    });
    specs.push(CookieSpec::Hdr {
        is_tcp: true,
        conn_id: 1,
        from_server: true,
        hdr: server_hdr,
        body: vec![0xFF],
    });

    // Single-field mutations on client_hdr (9 cases) and server_hdr (9 cases)
    for (base_hdr, from_server) in [(client_hdr, false), (server_hdr, true)] {
        let muts = [
            base_hdr.with_service(0xFFFE),
            base_hdr.with_resource(base_hdr.method_or_event_id ^ 0x0001),
            base_hdr.with_length(9),
            base_hdr.with_client(ClientId::new(0xDEAE)),
            base_hdr.with_session(SessionId::new(0xBEEE)),
            base_hdr.with_protocol_version(2),
            base_hdr.with_major(2),
            base_hdr.with_message_type(0x00),
            base_hdr.with_return_code(ReturnCode::E_NOT_OK),
        ];
        for hdr in muts {
            specs.push(CookieSpec::Hdr {
                is_tcp: true,
                conn_id: 99,
                from_server,
                hdr,
                body: vec![],
            });
        }
    }

    // Randomized remaining cookie cases (raw + hdr)
    while specs.len() < COOKIE_VECTORS {
        let is_tcp = rng.next_bool();
        let conn_id = rng.next_u64();
        let from_server = rng.next_bool();
        if rng.next_bool() {
            let wire = match rng.range_u64(4) {
                0 => CLIENT_MAGIC_COOKIE.to_vec(),
                1 => SERVER_MAGIC_COOKIE.to_vec(),
                2 => {
                    let mut w = if from_server {
                        SERVER_MAGIC_COOKIE
                    } else {
                        CLIENT_MAGIC_COOKIE
                    };
                    let idx = rng.range_usize(SOMEIP_HEADER_LEN);
                    if let Some(slot) = w.get_mut(idx) {
                        *slot ^= 0x80;
                    }
                    w.to_vec()
                }
                _ => {
                    let plen = rng.range_usize(8);
                    let body = rng.pick_bytes(plen);
                    make_raw_frame(
                        hdr_parts(
                            rng.next_u16(),
                            rng.next_u16(),
                            u32::try_from(plen + 8).unwrap_or(8),
                            rng.next_u16(),
                            rng.next_u16(),
                            [1, 1, rng.pick_std_msg_type().as_u8(), 0],
                        ),
                        &body,
                    )
                }
            };
            specs.push(CookieSpec::Raw {
                is_tcp,
                conn_id,
                from_server,
                wire,
            });
        } else {
            let hdr = if rng.range_u64(3) == 0 {
                if from_server { server_hdr } else { client_hdr }
            } else {
                SomeIpHeader {
                    service_id: rng.next_u16(),
                    method_or_event_id: rng.next_u16(),
                    length: u32::from(rng.next_u16()),
                    client_id: rng.next_u16(),
                    session_id: rng.next_u16(),
                    protocol_version: rng.next_u8(),
                    interface_version: rng.next_u8(),
                    message_type: rng.next_u8(),
                    return_code: rng.next_u8(),
                }
            };
            let body = if rng.range_u64(3) == 0 {
                let len = 1 + rng.range_usize(4);
                rng.pick_bytes(len)
            } else {
                vec![]
            };
            specs.push(CookieSpec::Hdr {
                is_tcp,
                conn_id,
                from_server,
                hdr,
                body,
            });
        }
    }

    let mut out = Vec::with_capacity(COOKIE_VECTORS);
    for (idx, s) in specs.iter().enumerate() {
        out.push(eval_cookie_case(format!("cookie_{idx:03}"), s)?);
    }
    Ok(out)
}

/* -------------------------------------------------------------------------- */
/* Corpus generation, Lean invocation, comparator, and negative controls      */
/* -------------------------------------------------------------------------- */

/// Generate the full deterministic 660-vector DRT corpus and compute Rust verdicts.
///
/// # Errors
///
/// Returns an error if any internal invariant fails during corpus construction.
pub fn generate_corpus(seed: u64) -> Result<Vec<DrtCase>, String> {
    let mut rng = Rng::new(seed);
    let mut cases = Vec::with_capacity(TOTAL_VECTORS);
    cases.extend(build_ids_cases(&mut rng)?);
    cases.extend(build_table_cases(&mut rng)?);
    cases.extend(build_mapping_cases(&mut rng)?);
    cases.extend(build_header_build_cases(&mut rng)?);
    cases.extend(build_header_decode_cases(&mut rng)?);
    cases.extend(build_cookie_cases(&mut rng)?);
    if cases.len() != TOTAL_VECTORS {
        return Err(format!(
            "internal DRT corpus size mismatch: expected {TOTAL_VECTORS}, got {}",
            cases.len()
        ));
    }
    Ok(cases)
}

/// Invoke the compiled Lean 4 `up-transport-someip-drt` oracle on a batch of input lines.
///
/// # Errors
///
/// Returns an error if the binary cannot be spawned, returns a non-zero exit status, or emits
/// a different number of verdict lines than input lines.
pub fn invoke_lean_oracle(oracle_bin: &Path, inputs: &[&str]) -> Result<Vec<String>, String> {
    let mut child = Command::new(oracle_bin)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("failed to spawn Lean oracle {}: {e}", oracle_bin.display()))?;

    {
        let mut stdin = child
            .stdin
            .take()
            .ok_or_else(|| "failed to open Lean oracle stdin".to_owned())?;
        for line in inputs {
            writeln!(stdin, "{line}")
                .map_err(|e| format!("failed writing to Lean oracle stdin: {e}"))?;
        }
    }

    let output = child
        .wait_with_output()
        .map_err(|e| format!("failed waiting on Lean oracle: {e}"))?;

    if !output.status.success() {
        let stderr = String::from_utf8_lossy(&output.stderr);
        return Err(format!(
            "Lean oracle exited with status {}: {}",
            output.status,
            stderr.trim()
        ));
    }

    let stdout = String::from_utf8(output.stdout)
        .map_err(|e| format!("Lean oracle emitted non-UTF-8 stdout: {e}"))?;
    let lines: Vec<String> = stdout
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .map(ToOwned::to_owned)
        .collect();

    if lines.len() != inputs.len() {
        return Err(format!(
            "Lean oracle verdict count mismatch: sent {}, received {}",
            inputs.len(),
            lines.len()
        ));
    }
    Ok(lines)
}

/// Compare Rust verdicts against Lean oracle verdicts line-for-line.
///
/// # Errors
///
/// Returns an error if `cases.len() != lean_verdicts.len()`.
pub fn compare_verdicts(cases: &[DrtCase], lean_verdicts: &[String]) -> Result<DrtReport, String> {
    if cases.len() != lean_verdicts.len() {
        return Err(format!(
            "verdict slice length mismatch: rust={}, lean={}",
            cases.len(),
            lean_verdicts.len()
        ));
    }
    let mut matched = 0usize;
    let mut divergences = Vec::new();
    for (index, (case, lean)) in cases.iter().zip(lean_verdicts.iter()).enumerate() {
        if case.rust_verdict == *lean {
            matched += 1;
        } else {
            divergences.push(Divergence {
                index,
                id: case.id.clone(),
                input: case.input.clone(),
                rust_verdict: case.rust_verdict.clone(),
                lean_verdict: lean.clone(),
            });
        }
    }
    Ok(DrtReport {
        total: cases.len(),
        matched,
        divergences,
    })
}

/// Negative-control self-check #1: mutate a single verdict and verify `compare_verdicts`
/// catches the exact divergence instead of silently passing.
///
/// # Errors
///
/// Returns an error if the comparator fails to detect the injected mutation.
pub fn verify_comparator_negative_control(cases: &[DrtCase]) -> Result<(), String> {
    if cases.is_empty() {
        return Err("negative control requires non-empty corpus".to_owned());
    }
    let mut mutated: Vec<String> = cases.iter().map(|c| c.rust_verdict.clone()).collect();
    let target_idx = cases.len() / 2;
    let target_slot = mutated
        .get_mut(target_idx)
        .ok_or_else(|| "negative control target index out of bounds".to_owned())?;
    target_slot.push_str(" MUTATED_VERDICT");

    let report = compare_verdicts(cases, &mutated)?;
    if report.divergences.len() != 1 {
        return Err(format!(
            "comparator negative control expected 1 divergence, got {}",
            report.divergences.len()
        ));
    }
    let div = report
        .divergences
        .first()
        .ok_or_else(|| "missing divergence entry".to_owned())?;
    if div.index != target_idx {
        return Err(format!(
            "comparator negative control reported index {}, expected {target_idx}",
            div.index
        ));
    }
    Ok(())
}

/// Negative-control self-check #2: feed 6 deliberately perturbed adversarial inputs (one per
/// category) to the LIVE Lean oracle vs unperturbed Rust evaluations and verify all 6 diverge,
/// proving the live Lean oracle actively computes spec verdicts rather than rubber-stamping.
///
/// # Errors
///
/// Returns an error if the live Lean oracle fails to diverge on any of the 6 perturbed probes.
pub fn verify_live_oracle_negative_controls(oracle_bin: &Path) -> Result<usize, String> {
    // 1. ids: valid wire method 0x7FFE in Rust vs reserved 0x7FFF in Lean.
    let c_ids = eval_ids_case(
        "neg_ids".to_owned(),
        &IdsParams {
            field: IdentifierField::Method,
            val: 0x7FFE,
            svc: 0x1234,
            inst: 1,
            maj: 1,
            res: 0x7FFE,
            msg_type: 0x00,
            ret_code: 0x00,
            session: 1,
        },
    )?;
    let bad_ids = "ids neg_ids 3 32767 4660 1 1 32767 0 0 1".to_owned();

    // 2. table: valid non-colliding method table in Rust vs shared-wire collision in Lean.
    let c_table = eval_table_build_case(
        "neg_table".to_owned(),
        &TableBuildParams {
            field: IdentifierField::Method,
            cap: 4,
            direct: vec![1],
            exceptions: vec![(0x7FFF, 2)],
            queries: vec![0x7FFF],
            deploy_val: Some(3),
        },
    )?;
    let bad_table = "table neg_table build 3 4 1 2 1 32767 2 1 32767 1 3".to_owned();

    // 3. mapping: identity mapping for concrete method 0x0421 in Rust vs reserved 0x7FFF in Lean.
    let c_mapping = eval_mapping_case(
        "neg_mapping".to_owned(),
        &MappingParams {
            cap: 0,
            tables: vec![],
            auth: b"ecu1".to_vec(),
            svc: 0x1234,
            inst: 2,
            maj: 1,
            res: 0x0421,
            do_deploy: false,
            inv_auth: b"ecu1".to_vec(),
            probe_img: None,
        },
    )?;
    let bad_mapping = format!(
        "mapping neg_mapping 0 0 {} 4660 2 1 32767 0 {} 0",
        fmt_hex(b"ecu1"),
        fmt_hex(b"ecu1")
    );

    // 4. header_build: ERROR answer with E_NOT_OK (1) in Rust vs forbidden E_OK (0) in Lean.
    let c_hbuild = eval_header_build_case(
        "neg_hbuild".to_owned(),
        &HeaderBuildSpec::Ans {
            req_svc: 0x1234,
            req_res: 0x0421,
            req_client: 1,
            req_session: 1,
            req_maj: 1,
            ans_kind: MessageType::Error,
            ret_code: 1,
            payload: vec![],
            out_cap: 16,
        },
    )?;
    let bad_hbuild = "header_build neg_hbuild ans 4660 1057 1 1 1 129 0 - 16".to_owned();

    // 5. header_decode: valid proto=1 frame in Rust vs perturbed proto=2 in Lean.
    let valid_wire = make_raw_frame(hdr_parts(0x1234, 0x0421, 8, 1, 1, [1, 1, 0, 0]), &[]);
    let bad_proto_wire = make_raw_frame(hdr_parts(0x1234, 0x0421, 8, 1, 1, [2, 1, 0, 0]), &[]);
    let c_hdecode = eval_header_decode_case("neg_hdecode".to_owned(), &valid_wire)?;
    let bad_hdecode = format!("header_decode neg_hdecode {}", fmt_hex(&bad_proto_wire));

    // 6. cookie: TCP client magic cookie in Rust vs UDP carrier in Lean.
    let c_cookie = eval_cookie_case(
        "neg_cookie".to_owned(),
        &CookieSpec::Raw {
            is_tcp: true,
            conn_id: 7,
            from_server: false,
            wire: CLIENT_MAGIC_COOKIE.to_vec(),
        },
    )?;
    let bad_cookie = format!(
        "cookie neg_cookie raw 0 7 0 {}",
        fmt_hex(&CLIENT_MAGIC_COOKIE)
    );

    let rust_cases = [c_ids, c_table, c_mapping, c_hbuild, c_hdecode, c_cookie];
    let perturbed: [&str; LIVE_NEGATIVE_CONTROLS] = [
        &bad_ids,
        &bad_table,
        &bad_mapping,
        &bad_hbuild,
        &bad_hdecode,
        &bad_cookie,
    ];
    let lean_out = invoke_lean_oracle(oracle_bin, &perturbed)?;
    let report = compare_verdicts(&rust_cases, &lean_out)?;
    if report.divergences.len() != rust_cases.len() {
        return Err(format!(
            "live oracle negative control expected {}/{} divergences, got {}",
            rust_cases.len(),
            rust_cases.len(),
            report.divergences.len()
        ));
    }
    Ok(report.divergences.len())
}

/// Resolve the default path to the compiled Lean oracle binary
/// (`proofs/.lake/build/bin/up-transport-someip-drt`).
#[must_use]
pub fn default_oracle_path() -> PathBuf {
    if let Ok(from_env) = std::env::var("UP_TRANSPORT_SOMEIP_DRT_BIN") {
        let trimmed = from_env.trim();
        if !trimmed.is_empty() {
            return PathBuf::from(trimmed);
        }
    }
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../../proofs/.lake/build/bin/up-transport-someip-drt")
}

/// Run the full 660-vector Rust-vs-Lean DRT cross-check plus both negative-control self-checks.
///
/// # Errors
///
/// Returns a detailed diagnostic error on any divergence, oracle error, or failed negative control.
pub fn run_full_drt(oracle_bin: &Path, seed: u64) -> Result<(DrtReport, usize), String> {
    let corpus = generate_corpus(seed)?;
    verify_comparator_negative_control(&corpus)?;
    let inputs: Vec<&str> = corpus.iter().map(|c| c.input.as_str()).collect();
    let lean_verdicts = invoke_lean_oracle(oracle_bin, &inputs)?;
    let report = compare_verdicts(&corpus, &lean_verdicts)?;
    if !report.divergences.is_empty() {
        let mut msg = format!(
            "DRT FAILED: {}/{} vectors diverged against Lean oracle {}",
            report.divergences.len(),
            report.total,
            oracle_bin.display()
        );
        for d in report.divergences.iter().take(5) {
            let _ = write!(
                msg,
                "\n  [{}] id={}\n    input: {}\n    rust : {}\n    lean : {}",
                d.index, d.id, d.input, d.rust_verdict, d.lean_verdict
            );
        }
        return Err(msg);
    }
    let live_neg = verify_live_oracle_negative_controls(oracle_bin)?;
    Ok((report, live_neg))
}
