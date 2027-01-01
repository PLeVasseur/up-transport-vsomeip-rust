// SPDX-License-Identifier: Apache-2.0
//! Bare-metal ELF audit probe for `up-transport-someip-core` C2.
//! Exercises every public entry point across identifier bounds, const-generic tables,
//! contract URI deployment, `UUri` <-> `ServiceImage` mapping, validated `ServiceImage`/`RouteKey`
//! constructors, 16-byte big-endian SOME/IP headers, TCP-only magic cookies, and refusal-code
//! projections with zero `unsafe`, zero division, and scalar `black_box` observations (avoiding
//! aggregate copies through `memcpy`).

use core::hint::black_box;
use up_core::{AuthorityName, EntityId, UUri};
use up_transport_someip_core::{
    checked_wire_length, collect_table_faults, decode_message, encode_header_into,
    encode_message_into, is_magic_cookie, is_source_valid, is_wire_valid, Carrier, ClientId,
    ConnectionId, Direction, IdentifierField, IdentifierRow, IdentifierTable, InstanceId,
    InterfaceVersion, MessageType, ResourceId, ReturnCode, RouteKey, ServiceId, ServiceImage,
    SessionId, SomeIpError, SomeIpHeader, SomeIpMessage, TableFault, UnitContext, UriMapping,
    CLIENT_MAGIC_COOKIE, SERVER_MAGIC_COOKIE,
};

#[inline(never)]
fn audit_ids(v16: u16, v8: u8, v64: u64) -> u64 {
    let mut acc = 0u64;
    for field in [
        IdentifierField::Service,
        IdentifierField::InstanceId,
        IdentifierField::Major,
        IdentifierField::Method,
        IdentifierField::Event,
    ] {
        acc ^= u64::from(is_source_valid(field, black_box(v16)));
        acc ^= u64::from(is_wire_valid(field, black_box(v16))) << 1;
    }
    if let Some(s) = ServiceId::try_new_source(black_box(v16)) {
        acc ^= u64::from(s.get()) ^ u64::from(s.is_wire_valid());
    }
    if let Some(s) = ServiceId::try_new_wire(black_box(v16)) {
        acc ^= u64::from(s.get()) ^ u64::from(s.is_wire_valid());
    }
    if let Some(i) = InstanceId::try_new(black_box(v16)) {
        acc ^= u64::from(i.get());
    }
    if let Some(m) = InterfaceVersion::try_new(black_box(v8)) {
        acc ^= u64::from(m.get());
    }
    if let Some(r) = ResourceId::try_new_method_source(black_box(v16)) {
        acc ^= u64::from(r.get()) ^ (r.kind() as u64) ^ u64::from(r.is_wire_valid());
    }
    if let Some(r) = ResourceId::try_new_method_wire(black_box(v16)) {
        acc ^= u64::from(r.get()) ^ (r.kind() as u64) ^ u64::from(r.is_wire_valid());
    }
    if let Some(r) = ResourceId::try_new_event_source(black_box(v16)) {
        acc ^= u64::from(r.get()) ^ (r.kind() as u64) ^ u64::from(r.is_wire_valid());
    }
    if let Some(r) = ResourceId::try_new_event_wire(black_box(v16)) {
        acc ^= u64::from(r.get()) ^ (r.kind() as u64) ^ u64::from(r.is_wire_valid());
    }
    acc ^= u64::from(ClientId::new(black_box(v16)).get());
    let sess = SessionId::new(black_box(v16));
    acc ^= u64::from(sess.is_zero()) ^ u64::from(sess.get());
    if let Some(nz) = SessionId::try_nonzero(black_box(v16)) {
        acc ^= u64::from(nz.get());
    }
    acc ^= ConnectionId::new(black_box(v64)).get();
    if let Some(mt) = MessageType::from_u8(black_box(v8)) {
        acc ^= u64::from(mt.as_u8());
    }
    acc ^ u64::from(ReturnCode::new(black_box(v8)).as_u8())
}

#[inline(never)]
fn audit_table(
    field: IdentifierField,
    direct: &[u16],
    exceptions: &[(u16, u16)],
    probe_val: u16,
) -> u64 {
    let mut acc = 0u64;
    let rows_in = [
        IdentifierRow::new(0x0001, 0x0001),
        IdentifierRow::new(0x7FFF, 0x0002),
    ];
    let mut faults = [
        TableFault {
            first: IdentifierRow::ZERO,
            second: None,
        },
        TableFault {
            first: IdentifierRow::ZERO,
            second: None,
        },
    ];
    let summary = collect_table_faults(field, &rows_in, &mut faults);
    acc ^= (summary.written as u64) ^ (summary.total as u64) ^ ((summary.total >> 64) as u64);
    acc ^= u64::from(faults[0].first.source);

    match IdentifierTable::<8>::try_from_parts(field, direct, exceptions) {
        Ok(tbl) => match tbl.with_direct(black_box(0x0321)) {
            Ok(deployed) => {
                acc ^= (deployed.field() as u64)
                    ^ (deployed.len() as u64)
                    ^ u64::from(deployed.is_empty());
                acc ^= deployed.rows().len() as u64;
                acc ^= u64::from(deployed.to_wire(probe_val).unwrap_or(0));
                acc ^= u64::from(deployed.to_source(probe_val).unwrap_or(0));
                acc ^= u64::from(deployed == deployed);
            }
            Err(e) => {
                acc ^= e.refusal_code().code().to_i32() as u64;
            }
        },
        Err(e) => {
            acc ^= e.refusal_code().code().to_i32() as u64;
            acc ^= SomeIpError::from(e).refusal_code().code().to_i32() as u64;
        }
    }
    acc
}

#[inline(never)]
fn audit_mapping(auth_bytes: &[u8]) -> u64 {
    let mut acc = 0u64;
    let Ok(auth) = AuthorityName::from_valid_bytes(auth_bytes) else {
        return 1;
    };
    let Ok(uri) = UUri::new(auth.clone(), EntityId::from_parts(0x1234, 1), 1, 0x7FFF) else {
        return 2;
    };
    let mut map = UriMapping::<4>::identity();
    if let Ok(tbl) = IdentifierTable::<4>::try_from_parts(
        IdentifierField::Method,
        black_box(&[0x0001]),
        black_box(&[(0x7FFF, 0x0002)]),
    ) {
        match map.with_table(tbl) {
            Ok(updated) => {
                map = updated;
            }
            Err(e) => {
                acc ^= e.refusal_code().code().to_i32() as u64;
                map = UriMapping::<4>::identity();
            }
        }
    }
    match map.deploy_for_uri(&uri) {
        Ok(deployed) => {
            if let Some(t) = deployed.table(IdentifierField::Method) {
                acc ^= t.len() as u64;
            }
            match deployed.to_image(&uri) {
                Ok(img) => {
                    acc ^= u64::from(img.service().get())
                        ^ u64::from(img.instance().get())
                        ^ u64::from(img.major().get())
                        ^ u64::from(img.resource().get());
                    let rk = img.route_key();
                    acc ^= u64::from(rk.service().get());
                    match deployed.to_uri(img, &auth) {
                        Ok(roundtrip) => {
                            acc ^= u64::from(roundtrip.resource_id());
                        }
                        Err(e) => {
                            acc ^= e.refusal_code().code().to_i32() as u64;
                            acc ^= SomeIpError::from(e).refusal_code().code().to_i32() as u64;
                        }
                    }
                }
                Err(e) => {
                    acc ^= e.refusal_code().code().to_i32() as u64;
                    acc ^= SomeIpError::from(e).refusal_code().code().to_i32() as u64;
                }
            }
        }
        Err(e) => {
            acc ^= e.refusal_code().code().to_i32() as u64;
        }
    }
    if let Ok(rk) = RouteKey::method(0x1234, 1, 0x0001) {
        acc ^= u64::from(rk.resource().get());
    }
    if let Ok(rk) = RouteKey::event(0x1234, 1, 0x8001) {
        acc ^= u64::from(rk.resource().get());
    }
    if let (Some(svc), Some(inst), Some(maj), Some(res)) = (
        ServiceId::try_new_source(black_box(0x1234)),
        InstanceId::try_new(black_box(1)),
        InterfaceVersion::try_new(black_box(1)),
        ResourceId::try_new_method_source(black_box(0x0001)),
    ) {
        match ServiceImage::try_new(svc, inst, maj, res) {
            Ok(img) => acc ^= u64::from(img.route_key().resource().get()),
            Err(e) => acc ^= e.refusal_code().code().to_i32() as u64,
        }
        match RouteKey::try_from_parts(svc, maj, res) {
            Ok(rk) => acc ^= u64::from(rk.service().get()),
            Err(e) => acc ^= e.refusal_code().code().to_i32() as u64,
        }
    }
    acc
}

#[inline(never)]
fn audit_header_and_cookie(payload: &[u8], out: &mut [u8], wire_in: &[u8]) -> u64 {
    let mut acc = u64::from(checked_wire_length(payload.len()).unwrap_or(0));
    if let Ok(route) = RouteKey::method(0x1234, 1, 0x0001) {
        match SomeIpHeader::request(
            route,
            ClientId::new(0x0010),
            SessionId::new(0x0001),
            payload.len(),
        ) {
            Ok(hdr) => {
                let hdr = hdr
                    .with_service(0x1234)
                    .with_resource(0x0001)
                    .with_major(1)
                    .with_session(SessionId::new(1))
                    .with_client(ClientId::new(0x0010))
                    .with_return_code(ReturnCode::new(0))
                    .with_protocol_version(1)
                    .with_message_type(0)
                    .with_length(hdr.length);
                if let Some(mt) = hdr.parsed_message_type() {
                    acc ^= u64::from(mt.as_u8());
                }
                let mut hbuf = [0u8; 16];
                encode_header_into(&hdr, &mut hbuf);
                acc ^= u64::from(hbuf[0]) ^ u64::from(hbuf[15]);
                match encode_message_into(&hdr, payload, out) {
                    Ok(n) => {
                        acc ^= n as u64;
                    }
                    Err(e) => {
                        acc ^= e.refusal_code().code().to_i32() as u64;
                        acc ^= SomeIpError::from(e).refusal_code().code().to_i32() as u64;
                    }
                }
                if let Ok(ans) = SomeIpHeader::answer_to(
                    &hdr,
                    MessageType::Response,
                    ReturnCode::E_OK,
                    payload.len(),
                ) {
                    acc ^= u64::from(ans.message_type);
                }
                if let Err(e) = SomeIpHeader::answer_to(
                    &hdr,
                    MessageType::Error,
                    ReturnCode::E_OK,
                    payload.len(),
                ) {
                    acc ^= e.refusal_code().code().to_i32() as u64;
                }
            }
            Err(e) => {
                acc ^= e.refusal_code().code().to_i32() as u64;
            }
        }
        if let Err(e) = SomeIpHeader::event(route, SessionId::new(0), payload.len()) {
            acc ^= e.refusal_code().code().to_i32() as u64;
        }
    }
    if let Ok(eroute) = RouteKey::event(0x1234, 1, 0x8001) {
        if let Ok(ehdr) = SomeIpHeader::event(eroute, SessionId::new(0), payload.len()) {
            acc ^= u64::from(ehdr.message_type);
        }
        if let Err(e) =
            SomeIpHeader::request(eroute, ClientId::new(1), SessionId::new(1), payload.len())
        {
            acc ^= e.refusal_code().code().to_i32() as u64;
        }
    }
    match decode_message(wire_in) {
        Ok(msg) => {
            acc ^= u64::from(msg.header().service_id) ^ (msg.body().len() as u64);
            let tcp_c = UnitContext::new(Carrier::Tcp(ConnectionId::new(1)), Direction::FromClient);
            let tcp_s = UnitContext::new(Carrier::Tcp(ConnectionId::new(1)), Direction::FromServer);
            let udp_c = UnitContext::new(Carrier::Udp, Direction::FromClient);
            acc ^= u64::from(is_magic_cookie(tcp_c, &msg));
            acc ^= u64::from(is_magic_cookie(tcp_s, &msg)) << 1;
            acc ^= u64::from(is_magic_cookie(udp_c, &msg)) << 2;
        }
        Err(e) => {
            acc ^= e.refusal_code().code().to_i32() as u64;
        }
    }
    acc ^= u64::from(CLIENT_MAGIC_COOKIE[0]) ^ u64::from(SERVER_MAGIC_COOKIE[2]);
    if let Ok(cmsg) = decode_message(black_box(&CLIENT_MAGIC_COOKIE)) {
        let rebuilt = SomeIpMessage::new(*cmsg.header(), cmsg.body());
        acc ^= u64::from(rebuilt.header().client_id);
    }
    acc
}

/// Harness audit entry point; scalar `black_box` observations keep every C2 path live.
pub fn up_audit_entry() {
    let mut acc = audit_ids(black_box(0x1234), black_box(1), black_box(42));
    let direct = [0x0001u16, 0x0002];
    let exc = [(0x7FFFu16, 0x0003u16)];
    acc ^= audit_table(
        black_box(IdentifierField::Method),
        black_box(&direct),
        black_box(&exc),
        black_box(0x7FFF),
    );
    acc ^= audit_mapping(black_box(b"ecu.local"));
    let payload = [0xAAu8, 0xBB, 0xCC, 0xDD];
    let mut out = [0u8; 32];
    acc ^= audit_header_and_cookie(
        black_box(&payload),
        black_box(&mut out),
        black_box(&CLIENT_MAGIC_COOKIE),
    );
    black_box(acc);
}
