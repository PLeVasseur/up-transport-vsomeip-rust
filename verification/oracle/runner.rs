// SPDX-License-Identifier: Apache-2.0
//! G10 Rust differential runner for `up-transport-someip-core` C2.
//! Reads harness vectors (`<case-id>\t<op>\t<arg>...`) on stdin and emits one
//! tab-separated observation line per case matching `oracle/lean/Oracle.lean` field for field.

#![forbid(unsafe_code)]

use std::io::{self, BufRead, Write};
use up_core::{AuthorityName, EntityId, UUri};
use up_transport_someip_core::{
    checked_wire_length, collect_table_faults, decode_message, encode_message_into,
    is_magic_cookie, is_source_valid, is_wire_valid, Carrier, CodecError, ConnectionId, Direction,
    IdentifierField, IdentifierRow, IdentifierTable, MappingError, TableError, TableFault,
    UnitContext, UriMapping, CLIENT_MAGIC_COOKIE, SERVER_MAGIC_COOKIE,
};

fn parse_bytes(s: &str) -> Vec<u8> {
    if s == "-" {
        return Vec::new();
    }
    (0..s.len() / 2)
        .map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap_or(0))
        .collect()
}

fn hex_of(xs: &[u8]) -> String {
    if xs.is_empty() {
        return "-".into();
    }
    xs.iter().map(|b| format!("{b:02x}")).collect()
}

fn num(s: &str) -> u64 {
    s.parse().unwrap_or(0)
}

fn field_of(idx: u64) -> IdentifierField {
    match idx {
        0 => IdentifierField::Service,
        1 => IdentifierField::InstanceId,
        2 => IdentifierField::Major,
        3 => IdentifierField::Method,
        _ => IdentifierField::Event,
    }
}

fn u16_list(bs: &[u8]) -> Vec<u16> {
    bs.chunks_exact(2)
        .map(|c| u16::from_be_bytes([c[0], c[1]]))
        .collect()
}

fn pair_list(bs: &[u8]) -> Vec<(u16, u16)> {
    bs.chunks_exact(4)
        .map(|c| {
            (
                u16::from_be_bytes([c[0], c[1]]),
                u16::from_be_bytes([c[2], c[3]]),
            )
        })
        .collect()
}

fn fmt_opt_u16(v: Option<u16>) -> String {
    match v {
        Some(n) => n.to_string(),
        None => "none".into(),
    }
}

fn fmt_fault(f: TableFault) -> String {
    match f.second {
        None => format!("{}:{}/none", f.first.source, f.first.wire),
        Some(s) => format!(
            "{}:{}/{}:{}",
            f.first.source, f.first.wire, s.source, s.wire
        ),
    }
}

fn op_domain_bounds(f_idx: u64, val: u64) -> String {
    let f = field_of(f_idx);
    let v = val as u16;
    let s = is_source_valid(f, v);
    let w = is_wire_valid(f, v);
    let br = if w {
        "both_valid"
    } else if s {
        "source_only"
    } else {
        "neither"
    };
    format!("source={s}\twire={w}\tbranch={br}")
}

fn try_table_with_cap(
    field: IdentifierField,
    cap: usize,
    direct: &[u16],
    exceptions: &[(u16, u16)],
) -> Result<usize, TableError> {
    match cap {
        0 => IdentifierTable::<0>::try_from_parts(field, direct, exceptions).map(|t| t.len()),
        1 => IdentifierTable::<1>::try_from_parts(field, direct, exceptions).map(|t| t.len()),
        2 => IdentifierTable::<2>::try_from_parts(field, direct, exceptions).map(|t| t.len()),
        3 => IdentifierTable::<3>::try_from_parts(field, direct, exceptions).map(|t| t.len()),
        4 => IdentifierTable::<4>::try_from_parts(field, direct, exceptions).map(|t| t.len()),
        5 => IdentifierTable::<5>::try_from_parts(field, direct, exceptions).map(|t| t.len()),
        _ => IdentifierTable::<6>::try_from_parts(field, direct, exceptions).map(|t| t.len()),
    }
}

fn op_table_validate(f_idx: u64, cap: u64, dir_hex: &str, exc_hex: &str) -> String {
    let f = field_of(f_idx);
    let direct = u16_list(&parse_bytes(dir_hex));
    let exceptions = pair_list(&parse_bytes(exc_hex));
    let mut rows: Vec<IdentifierRow> = exceptions
        .iter()
        .map(|&(s, w)| IdentifierRow::new(s, w))
        .collect();
    for (idx, &v) in direct.iter().enumerate() {
        if !direct[..idx].contains(&v) {
            rows.push(IdentifierRow::new(v, v));
        }
    }
    let mut fbuf = [TableFault {
        first: IdentifierRow::ZERO,
        second: None,
    }; 64];
    let summary = collect_table_faults(f, &rows, &mut fbuf);

    match try_table_with_cap(f, cap as usize, &direct, &exceptions) {
        Ok(len) => format!(
            "status=ok\trows={len}\tfaults={}\tfirst=none\tbranch=ok",
            summary.total
        ),
        Err(TableError::CapacityExceeded { needed, .. }) => format!(
            "status=capacity\trows={needed}\tfaults={}\tfirst=none\tbranch=capacity",
            summary.total
        ),
        Err(TableError::Conflict {
            first_fault,
            total_faults,
            ..
        }) => {
            let br = if first_fault.second.is_none() {
                "conflict_range"
            } else {
                "conflict_collision"
            };
            format!(
                "status=conflict\trows={}\tfaults={total_faults}\tfirst={}\tbranch={br}",
                rows.len(),
                fmt_fault(first_fault)
            )
        }
    }
}

fn op_table_translate(f_idx: u64, s0: u64, w0: u64, d0: u64, probe: u64) -> String {
    let f = field_of(f_idx);
    let direct = [d0 as u16];
    let exc = [(s0 as u16, w0 as u16)];
    let p = probe as u16;
    match IdentifierTable::<4>::try_from_parts(f, &direct, &exc) {
        Err(_) => "fwd=none\tinv=none\trt_fwd=none\trt_inv=none\tbranch=conflict".into(),
        Ok(tbl) => {
            let fwd = tbl.to_wire(p);
            let inv = tbl.from_wire(p);
            let rt_fwd = fwd.and_then(|w| tbl.from_wire(w));
            let rt_inv = inv.and_then(|s| tbl.to_wire(s));
            let br = match (fwd, inv) {
                (Some(_), Some(_)) => "ok_both",
                (Some(_), None) => "ok_fwd_only",
                (None, Some(_)) => "ok_inv_only",
                (None, None) => "ok_neither",
            };
            format!(
                "fwd={}\tinv={}\trt_fwd={}\trt_inv={}\tbranch={br}",
                fmt_opt_u16(fwd),
                fmt_opt_u16(inv),
                fmt_opt_u16(rt_fwd),
                fmt_opt_u16(rt_inv)
            )
        }
    }
}

fn build_remap() -> UriMapping<4> {
    let svc = IdentifierTable::<4>::try_from_parts(
        IdentifierField::Service,
        &[0x1234],
        &[(0, 1), (0xFFFE, 2)],
    )
    .expect("valid svc remap");
    let instance =
        IdentifierTable::<4>::try_from_parts(IdentifierField::InstanceId, &[1], &[(0xFFFE, 7)])
            .expect("valid instance remap");
    let major = IdentifierTable::<4>::try_from_parts(IdentifierField::Major, &[1], &[(254, 0)])
        .expect("valid major remap");
    let mth = IdentifierTable::<4>::try_from_parts(
        IdentifierField::Method,
        &[0x0001],
        &[(0x7FFF, 0x0002)],
    )
    .expect("valid method remap");
    let evt = IdentifierTable::<4>::try_from_parts(
        IdentifierField::Event,
        &[0x8001],
        &[(0x8000, 0x8002)],
    )
    .expect("valid event remap");
    UriMapping::<4>::identity()
        .with_table(svc)
        .expect("install svc")
        .with_table(instance)
        .expect("install instance")
        .with_table(major)
        .expect("install major")
        .with_table(mth)
        .expect("install method")
        .with_table(evt)
        .expect("install event")
}

fn op_uri_map(svc: u64, inst: u64, maj: u64, res: u64, mode: u64) -> String {
    let auth = if mode == 2 {
        AuthorityName::wildcard()
    } else if mode == 3 {
        AuthorityName::empty()
    } else {
        AuthorityName::from_valid_bytes(b"ecu.local").expect("concrete authority")
    };
    let map = if mode == 1 || mode == 3 {
        build_remap()
    } else {
        UriMapping::<4>::identity()
    };
    let uri = match UUri::new(
        auth.clone(),
        EntityId::from_parts(svc as u16, inst as u16),
        maj as u8,
        res as u16,
    ) {
        Ok(u) => u,
        Err(_) => return "img=none\trt=none\tbranch=non_concrete".into(),
    };
    let deployed = match map.deploy_for_uri(&uri) {
        Ok(d) => d,
        Err(MappingError::NonConcreteUri | MappingError::InvalidAuthority) => {
            return "img=none\trt=none\tbranch=non_concrete".into();
        }
        Err(MappingError::InvalidResource(_)) => {
            return "img=none\trt=none\tbranch=invalid_resource".into();
        }
        Err(MappingError::TableDeployment(TableError::Conflict { field, .. })) => {
            let branch = match field {
                IdentifierField::InstanceId => "instance_conflict",
                IdentifierField::Major => "major_conflict",
                _ => "deploy_conflict",
            };
            return format!("img=none\trt=none\tbranch={branch}");
        }
        Err(_) => return "img=none\trt=none\tbranch=other".into(),
    };
    match deployed.to_image(&uri) {
        Ok(img) => {
            let rt = match deployed.to_uri(img, &auth) {
                Ok(back) => format!(
                    "{}/{}/{}/{}/{}",
                    back.authority().as_str(),
                    back.uentity_type_id(),
                    back.uentity_instance_id(),
                    back.uentity_major_version(),
                    back.resource_id()
                ),
                Err(_) => "none".into(),
            };
            let br = match (auth.is_empty(), img.resource().get() < 32768) {
                (true, true) => "ok_local_method",
                (true, false) => "ok_local_event",
                (false, true) => "ok_method",
                (false, false) => "ok_event",
            };
            format!(
                "img={}/{}/{}/{}\trt={rt}\tbranch={br}",
                img.service().get(),
                img.instance().get(),
                img.major().get(),
                img.resource().get()
            )
        }
        Err(MappingError::NonConcreteUri | MappingError::InvalidAuthority) => {
            "img=none\trt=none\tbranch=non_concrete".into()
        }
        Err(MappingError::InvalidResource(_)) => {
            "img=none\trt=none\tbranch=invalid_resource".into()
        }
        Err(MappingError::NoWireImage { .. }) => "img=none\trt=none\tbranch=no_wire_image".into(),
        Err(MappingError::TableDeployment(_)) => "img=none\trt=none\tbranch=deploy_conflict".into(),
        Err(_) => "img=none\trt=none\tbranch=other".into(),
    }
}

fn op_header_encode_decode(bs_hex: &str, out_cap: u64, fix_len: u64) -> String {
    let mut bs = parse_bytes(bs_hex);
    if fix_len == 1 && bs.len() >= 16 {
        let len_field = (8 + (bs.len() - 16)) as u32;
        bs[4..8].copy_from_slice(&len_field.to_be_bytes());
    }
    match decode_message(&bs) {
        Err(_) => "parsed=none\tenc=none\tuntouched=true\tbranch=short".into(),
        Ok(msg) => {
            let h = *msg.header();
            let hdr = format!(
                "{}:{}:{}:{}:{}:{}:{}:{}:{}",
                h.service_id,
                h.method_or_event_id,
                h.length,
                h.client_id,
                h.session_id,
                h.protocol_version,
                h.interface_version,
                h.message_type,
                h.return_code
            );
            let mut out = vec![0xA5u8; out_cap as usize];
            match encode_message_into(&h, msg.body(), &mut out) {
                Ok(n) => {
                    let rt_ok = match decode_message(&out[..n]) {
                        Ok(back) => *back.header() == h && back.body() == msg.body(),
                        Err(_) => false,
                    };
                    format!(
                        "parsed={hdr}\tenc={}\tuntouched={rt_ok}\tbranch=ok_encode",
                        hex_of(&out[..n])
                    )
                }
                Err(CodecError::LengthFieldMismatch { .. }) => {
                    let untouched = out.iter().all(|&b| b == 0xA5);
                    format!("parsed={hdr}\tenc=none\tuntouched={untouched}\tbranch=length_mismatch")
                }
                Err(CodecError::OutputTooSmall { .. }) => {
                    let untouched = out.iter().all(|&b| b == 0xA5);
                    format!(
                        "parsed={hdr}\tenc=none\tuntouched={untouched}\tbranch=output_too_small"
                    )
                }
                Err(_) => {
                    let untouched = out.iter().all(|&b| b == 0xA5);
                    format!("parsed={hdr}\tenc=none\tuntouched={untouched}\tbranch=other")
                }
            }
        }
    }
}

fn cookie_wire(variant: u64) -> Vec<u8> {
    let mut b = CLIENT_MAGIC_COOKIE.to_vec();
    match variant {
        0 => b,
        1 => SERVER_MAGIC_COOKIE.to_vec(),
        2 => {
            b.push(0x42);
            b
        }
        3 => {
            b[1] = 0xFE;
            b
        }
        4 => {
            b[7] = 0x09;
            b
        }
        5 => {
            b[9] = 0xAC;
            b
        }
        6 => {
            b[11] = 0xEE;
            b
        }
        7 => {
            b[12] = 0x02;
            b
        }
        8 => {
            b[13] = 0x02;
            b
        }
        _ => {
            b[15] = 0x01;
            b
        }
    }
}

fn op_magic_cookie(carrier: u64, dir: u64, variant: u64) -> String {
    let c = if carrier == 0 {
        Carrier::Udp
    } else {
        Carrier::Tcp(ConnectionId::new(carrier))
    };
    let d = if dir == 1 {
        Direction::FromServer
    } else {
        Direction::FromClient
    };
    let ctx = UnitContext::new(c, d);
    let wire = cookie_wire(variant);
    let msg = decode_message(&wire).expect("16+ byte cookie wire");
    let is_c = is_magic_cookie(ctx, &msg);
    let br = if carrier == 0 {
        "udp_refused"
    } else if is_c && dir == 0 {
        "cookie_client"
    } else if is_c && dir == 1 {
        "cookie_server"
    } else if (variant == 0 && dir == 1) || (variant == 1 && dir == 0) {
        "dir_mismatch"
    } else {
        "field_mismatch"
    };
    format!("cookie={is_c}\tbranch={br}")
}

fn op_wire_length_boundary(len: u64) -> String {
    match checked_wire_length(len as usize) {
        Ok(n) => format!("len={n}\tbranch=ok"),
        Err(CodecError::PayloadLengthOverflow) => "len=overflow\tbranch=overflow".into(),
        Err(_) => "len=other\tbranch=other".into(),
    }
}

fn run_line(line: &str) -> Option<String> {
    let parts: Vec<&str> = line.split('\t').collect();
    if parts.len() < 2 {
        return None;
    }
    let cid = parts[0];
    let op = parts[1];
    let obs = match (op, &parts[2..]) {
        ("domain_bounds", [f, v]) => op_domain_bounds(num(f), num(v)),
        ("table_validate_and_faults", [f, cap, d, e]) => op_table_validate(num(f), num(cap), d, e),
        ("table_translate_roundtrip", [f, s0, w0, d0, p]) => {
            op_table_translate(num(f), num(s0), num(w0), num(d0), num(p))
        }
        ("uri_map_roundtrip", [s, i, m, r, mode]) => {
            op_uri_map(num(s), num(i), num(m), num(r), num(mode))
        }
        ("header_encode_decode", [bs, cap, fl]) => op_header_encode_decode(bs, num(cap), num(fl)),
        ("magic_cookie", [c, d, v]) => op_magic_cookie(num(c), num(d), num(v)),
        ("wire_length_boundary", [l]) => op_wire_length_boundary(num(l)),
        _ => "invalid=vector\tbranch=invalid".into(),
    };
    Some(format!("{cid}\t{op}\t{obs}"))
}

fn main() {
    let stdin = io::stdin();
    let stdout = io::stdout();
    let mut out = io::BufWriter::new(stdout.lock());
    for line in stdin.lock().lines().map_while(Result::ok) {
        if let Some(row) = run_line(&line) {
            let _ = writeln!(out, "{row}");
        }
    }
    let _ = out.flush();
}
