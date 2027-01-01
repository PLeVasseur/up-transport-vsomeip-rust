// SPDX-License-Identifier: Apache-2.0
//! Bare-metal QEMU smoke suite for `up-transport-someip-core` C2 (`QEMU_EMULATED_ONLY`).
//! Exercises domain bounds, const-generic tables, contract deployment, UUri<->ServiceImage
//! mapping, wire-domain key guards, cross-kind header guards, Error+E_OK refusal, 16-byte
//! big-endian header encode/decode, atomic refusal, and TCP-only directional magic cookies
//! in strict `#![no_std]` `#![forbid(unsafe_code)]`.
//!
//! Every expected-success prerequisite records an explicit failed `check(..., false)` on
//! unexpected `Err`/`None` so setup errors can never silently skip assertion groups.

use core::hint::black_box;
use up_core::{AuthorityName, EntityId, UUri};
use up_transport_someip_core::{
    checked_wire_length, collect_table_faults, decode_message, encode_header_into,
    encode_message_into, is_magic_cookie, is_source_valid, is_wire_valid, Carrier, ClientId,
    CodecError, ConnectionId, Direction, IdentifierField, IdentifierRow, IdentifierTable,
    InstanceId, InterfaceVersion, MappingError, MessageType, ResourceId, ResourceKind, ReturnCode,
    RouteKey, ServiceId, ServiceImage, SessionId, SomeIpHeader, TableError, TableFault,
    UnitContext, UriMapping, CLIENT_MAGIC_COOKIE, SERVER_MAGIC_COOKIE, SOMEIP_HEADER_LEN,
};

pub fn up_smoke(check: &mut dyn FnMut(&'static str, bool)) {
    // 1. Domain bounds (source vs wire)
    check(
        "service source 0 valid",
        is_source_valid(IdentifierField::Service, black_box(0)),
    );
    check(
        "service wire 0 refused",
        !is_wire_valid(IdentifierField::Service, black_box(0)),
    );
    check(
        "service wire 0xFFFD valid",
        is_wire_valid(IdentifierField::Service, black_box(0xFFFD)),
    );
    check(
        "service wire 0xFFFE refused",
        !is_wire_valid(IdentifierField::Service, black_box(0xFFFE)),
    );
    check(
        "service source 0xFFFF refused",
        !is_source_valid(IdentifierField::Service, black_box(0xFFFF)),
    );
    check(
        "method source 0x7FFF valid",
        is_source_valid(IdentifierField::Method, black_box(0x7FFF)),
    );
    check(
        "method wire 0x7FFF refused",
        !is_wire_valid(IdentifierField::Method, black_box(0x7FFF)),
    );
    check(
        "event source 0x8000 valid",
        is_source_valid(IdentifierField::Event, black_box(0x8000)),
    );
    check(
        "event wire 0x8000 refused",
        !is_wire_valid(IdentifierField::Event, black_box(0x8000)),
    );
    check(
        "event wire 0x8001 valid",
        is_wire_valid(IdentifierField::Event, black_box(0x8001)),
    );
    check(
        "ServiceId wire 0 none",
        ServiceId::try_new_wire(black_box(0)).is_none(),
    );
    check(
        "ResourceId method wire 0x7FFF none",
        ResourceId::try_new_method_wire(black_box(0x7FFF)).is_none(),
    );

    // 1b. Wire-domain enforcement on ServiceImage::try_new and RouteKey::try_from_parts
    match (
        ServiceId::try_new_source(black_box(0x0000)),
        ServiceId::try_new_source(black_box(0xFFFE)),
        ServiceId::try_new_wire(black_box(0x1234)),
        InstanceId::try_new(black_box(7)),
        InterfaceVersion::try_new(black_box(1)),
        ResourceId::try_new_method_source(black_box(0x7FFF)),
        ResourceId::try_new_event_source(black_box(0x8000)),
        ResourceId::try_new_method_wire(black_box(0x0042)),
    ) {
        (
            Some(svc0),
            Some(svc_fffe),
            Some(svc_ok),
            Some(inst_ok),
            Some(maj_ok),
            Some(m_7fff),
            Some(e_8000),
            Some(m_ok),
        ) => {
            check(
                "RouteKey::try_from_parts refuses service 0x0000",
                matches!(
                    RouteKey::try_from_parts(svc0, maj_ok, m_ok),
                    Err(MappingError::NoWireImage {
                        field: IdentifierField::Service,
                        value: 0x0000
                    })
                ),
            );
            check(
                "RouteKey::try_from_parts refuses service 0xFFFE",
                matches!(
                    RouteKey::try_from_parts(svc_fffe, maj_ok, m_ok),
                    Err(MappingError::NoWireImage {
                        field: IdentifierField::Service,
                        value: 0xFFFE
                    })
                ),
            );
            check(
                "RouteKey::try_from_parts refuses method 0x7FFF",
                matches!(
                    RouteKey::try_from_parts(svc_ok, maj_ok, m_7fff),
                    Err(MappingError::NoWireImage {
                        field: IdentifierField::Method,
                        value: 0x7FFF
                    })
                ),
            );
            check(
                "RouteKey::try_from_parts refuses event 0x8000",
                matches!(
                    RouteKey::try_from_parts(svc_ok, maj_ok, e_8000),
                    Err(MappingError::NoWireImage {
                        field: IdentifierField::Event,
                        value: 0x8000
                    })
                ),
            );
            check(
                "ServiceImage::try_new refuses method 0x7FFF",
                matches!(
                    ServiceImage::try_new(svc_ok, inst_ok, maj_ok, m_7fff),
                    Err(MappingError::NoWireImage {
                        field: IdentifierField::Method,
                        value: 0x7FFF
                    })
                ),
            );
            check(
                "ServiceImage::try_new accepts wire parts",
                ServiceImage::try_new(svc_ok, inst_ok, maj_ok, m_ok).is_ok(),
            );
        }
        _ => {
            check("wire-domain part setup ok", false);
        }
    }

    // 2. Const-generic IdentifierTable & fault collection
    match IdentifierTable::<4>::try_from_parts(
        IdentifierField::Method,
        black_box(&[0x0001, 0x0001]),
        black_box(&[(0x7FFF, 0x0002)]),
    ) {
        Ok(t) => {
            check("table dedups direct and maps 0x7FFF", true);
            check("table len 2", t.len() == 2);
            check("table to_wire 0x7FFF", t.to_wire(0x7FFF) == Some(0x0002));
            check(
                "table to_source 0x0002",
                t.to_source(0x0002) == Some(0x7FFF),
            );
            check("table eq reflexivity", t == t);
            check("table to_wire 0x0001", t.to_wire(0x0001) == Some(0x0001));
        }
        Err(_) => {
            check("table dedups direct and maps 0x7FFF", false);
        }
    }
    let bad_tbl = IdentifierTable::<4>::try_from_parts(
        IdentifierField::Method,
        black_box(&[0x0002]),
        black_box(&[(0x7FFF, 0x0002)]),
    );
    check(
        "table rejects wire collision",
        matches!(
            bad_tbl,
            Err(TableError::Conflict {
                total_faults: 1,
                ..
            })
        ),
    );
    let cap_tbl = IdentifierTable::<1>::try_from_parts(
        IdentifierField::Method,
        black_box(&[0x0001, 0x0002]),
        black_box(&[]),
    );
    check(
        "table rejects capacity overflow",
        matches!(
            cap_tbl,
            Err(TableError::CapacityExceeded {
                needed: 2,
                capacity: 1,
                ..
            })
        ),
    );
    let rows_fault = [
        IdentifierRow::new(0x7FFF, 0x7FFF),
        IdentifierRow::new(0x0001, 0x7FFF),
    ];
    let mut fbuf = [TableFault {
        first: IdentifierRow::ZERO,
        second: None,
    }; 4];
    let fsum = collect_table_faults(IdentifierField::Method, &rows_fault, &mut fbuf);
    check(
        "collect_table_faults reports all 3 faults",
        fsum.written == 3 && fsum.total == 3,
    );

    // 3. UUri <-> ServiceImage round-trip, deployment, and refusals
    match AuthorityName::from_valid_bytes(b"ecu.local") {
        Ok(auth) => {
            let id_map = UriMapping::<4>::identity();
            match UUri::new(auth.clone(), EntityId::from_parts(0x1234, 1), 1, 0x7FFF) {
                Ok(uri_res) => {
                    check(
                        "identity mapping refuses 0x7FFF",
                        matches!(
                            id_map.to_image(&uri_res),
                            Err(MappingError::NoWireImage {
                                field: IdentifierField::Method,
                                value: 0x7FFF
                            })
                        ),
                    );
                }
                Err(_) => {
                    check("reserved method UUri setup ok", false);
                }
            }
            match (
                IdentifierTable::<4>::try_from_parts(
                    IdentifierField::Method,
                    &[0x0001],
                    &[(0x7FFF, 0x0002)],
                ),
                UUri::new(auth.clone(), EntityId::from_parts(0x1234, 1), 1, 0x7FFF),
                UUri::new(auth.clone(), EntityId::from_parts(0x1234, 7), 1, 801),
                UUri::new(auth.clone(), EntityId::from_parts(0x1234, 7), 1, 2),
            ) {
                (Ok(mtbl), Ok(uri_m), Ok(uri_direct), Ok(uri_collide)) => {
                    match id_map.with_table(mtbl) {
                        Ok(map) => {
                            // Explicit exception mapping
                            match map.to_image(&uri_m) {
                                Ok(img) => {
                                    check(
                                        "mapped method wire 0x0002",
                                        img.resource().get() == 0x0002,
                                    );
                                    match map.to_uri(img, &auth) {
                                        Ok(back) => {
                                            check(
                                                "mapped round-trip equals original UUri",
                                                back == uri_m,
                                            );
                                        }
                                        Err(_) => {
                                            check("mapped round-trip equals original UUri", false);
                                        }
                                    }
                                }
                                Err(_) => {
                                    check("mapped to_image ok", false);
                                }
                            }
                            // Contract deployment: direct 801 succeeds; colliding 2 fails
                            match map.clone().deploy_for_uri(&uri_direct) {
                                Ok(deployed) => match deployed.to_image(&uri_direct) {
                                    Ok(dimg) => {
                                        check(
                                            "deployed direct method 801",
                                            dimg.resource().get() == 801,
                                        );
                                        match deployed.to_uri(dimg, &auth) {
                                            Ok(dback) => {
                                                check(
                                                    "deployed direct round-trip ok",
                                                    dback == uri_direct,
                                                );
                                            }
                                            Err(_) => {
                                                check("deployed direct round-trip ok", false);
                                            }
                                        }
                                    }
                                    Err(_) => {
                                        check("deployed direct to_image ok", false);
                                    }
                                },
                                Err(_) => {
                                    check("deploy_for_uri direct 801 ok", false);
                                }
                            }
                            check(
                                "deploy_for_uri rejects colliding method 2",
                                matches!(
                                    map.deploy_for_uri(&uri_collide),
                                    Err(MappingError::TableDeployment(TableError::Conflict {
                                        field: IdentifierField::Method,
                                        total_faults: 1,
                                        ..
                                    }))
                                ),
                            );
                        }
                        Err(_) => {
                            check("with_table setup ok", false);
                        }
                    }
                }
                _ => {
                    check("mapping table and URI setup ok", false);
                }
            }
        }
        Err(_) => {
            check("authority setup ok", false);
        }
    }

    // 4. 16-byte big-endian header encode/decode + cross-kind + Error+E_OK + atomic refusal
    check(
        "checked_wire_length 0 == 8",
        checked_wire_length(0) == Ok(8),
    );
    match (
        RouteKey::method(0x1234, 1, 0x0042),
        RouteKey::event(0x1234, 1, 0x8042),
    ) {
        (Ok(route), Ok(eroute)) => {
            check(
                "request rejects event route",
                matches!(
                    SomeIpHeader::request(eroute, ClientId::new(1), SessionId::new(1), 0),
                    Err(CodecError::RouteKindMismatch {
                        expected: ResourceKind::Method,
                        actual: ResourceKind::Event
                    })
                ),
            );
            check(
                "event rejects method route",
                matches!(
                    SomeIpHeader::event(route, SessionId::new(0), 0),
                    Err(CodecError::RouteKindMismatch {
                        expected: ResourceKind::Event,
                        actual: ResourceKind::Method
                    })
                ),
            );
            check(
                "event accepts event route with session 0",
                SomeIpHeader::event(eroute, SessionId::new(0), 0).is_ok(),
            );
            check(
                "request rejects session 0",
                matches!(
                    SomeIpHeader::request(route, ClientId::new(1), SessionId::new(0), 0),
                    Err(CodecError::ZeroRequestSession)
                ),
            );
            match SomeIpHeader::request(route, ClientId::new(0x00AB), SessionId::new(7), 4) {
                Ok(hdr) => {
                    let mut h16 = [0u8; SOMEIP_HEADER_LEN];
                    encode_header_into(&hdr, &mut h16);
                    check("header BE service bytes", h16[0] == 0x12 && h16[1] == 0x34);
                    check("header BE length bytes", h16[4] == 0 && h16[7] == 12);
                    let payload = [0xDEu8, 0xAD, 0xBE, 0xEF];
                    let mut short_out = [0xA5u8; 19];
                    let res_short = encode_message_into(&hdr, &payload, &mut short_out);
                    check(
                        "short out refused",
                        matches!(res_short, Err(CodecError::OutputTooSmall { needed: 20 })),
                    );
                    check("short out untouched", short_out.iter().all(|b| *b == 0xA5));
                    let mut wire = [0u8; 24];
                    match encode_message_into(&hdr, &payload, &mut wire) {
                        Ok(n) => {
                            check("encoded len 20", n == 20);
                            match decode_message(&wire[..n]) {
                                Ok(dec) => {
                                    check("decoded header eq", *dec.header() == hdr);
                                    check("decoded body eq", dec.body() == payload);
                                }
                                Err(_) => {
                                    check("decode ok", false);
                                }
                            }
                        }
                        Err(_) => {
                            check("encode ok", false);
                        }
                    }
                    let ans =
                        SomeIpHeader::answer_to(&hdr, MessageType::Response, ReturnCode::E_OK, 0);
                    check("answer_to response ok", ans.is_ok());
                    let err_ok =
                        SomeIpHeader::answer_to(&hdr, MessageType::Error, ReturnCode::E_OK, 0);
                    check(
                        "answer_to error E_OK refused",
                        matches!(err_ok, Err(CodecError::ZeroErrorReturnCode)),
                    );
                    let err_nok =
                        SomeIpHeader::answer_to(&hdr, MessageType::Error, ReturnCode::E_NOT_OK, 0);
                    check("answer_to error E_NOT_OK ok", err_nok.is_ok());
                    let bad_ans =
                        SomeIpHeader::answer_to(&hdr, MessageType::Request, ReturnCode::E_OK, 0);
                    check(
                        "answer_to request refused",
                        matches!(bad_ans, Err(CodecError::InvalidAnswerMessageType(0))),
                    );
                }
                Err(_) => {
                    check("valid request header setup ok", false);
                }
            }
        }
        _ => {
            check("method and event route setup ok", false);
        }
    }

    // 5. Fail-closed decode_message checks + TCP-only directional magic cookies
    let mut bad_proto = CLIENT_MAGIC_COOKIE;
    bad_proto[12] = 2;
    check(
        "decode_message rejects bad protocol version",
        matches!(
            decode_message(black_box(&bad_proto)),
            Err(CodecError::InvalidProtocolVersion(2))
        ),
    );
    let mut bad_len = CLIENT_MAGIC_COOKIE;
    bad_len[7] = 4;
    check(
        "decode_message rejects length below 8",
        matches!(
            decode_message(black_box(&bad_len)),
            Err(CodecError::InvalidLengthField(4))
        ),
    );
    let mut bad_major = CLIENT_MAGIC_COOKIE;
    bad_major[13] = 0xFF;
    check(
        "decode_message rejects interface version 0xFF",
        matches!(
            decode_message(black_box(&bad_major)),
            Err(CodecError::InvalidInterfaceVersion(0xFF))
        ),
    );
    let mut bad_type = CLIENT_MAGIC_COOKIE;
    bad_type[14] = 0x03;
    check(
        "decode_message rejects unknown message type",
        matches!(
            decode_message(black_box(&bad_type)),
            Err(CodecError::InvalidMessageType(0x03))
        ),
    );

    let tcp_c = UnitContext::new(Carrier::Tcp(ConnectionId::new(7)), Direction::FromClient);
    let tcp_s = UnitContext::new(Carrier::Tcp(ConnectionId::new(7)), Direction::FromServer);
    let udp_c = UnitContext::new(Carrier::Udp, Direction::FromClient);
    let udp_s = UnitContext::new(Carrier::Udp, Direction::FromServer);
    match (
        decode_message(black_box(&CLIENT_MAGIC_COOKIE)),
        decode_message(black_box(&SERVER_MAGIC_COOKIE)),
    ) {
        (Ok(cmsg), Ok(smsg)) => {
            check(
                "client cookie on TCP FromClient",
                is_magic_cookie(tcp_c, &cmsg),
            );
            check(
                "client cookie refused on TCP FromServer",
                !is_magic_cookie(tcp_s, &cmsg),
            );
            check(
                "client cookie refused on UDP",
                !is_magic_cookie(udp_c, &cmsg),
            );
            check(
                "server cookie on TCP FromServer",
                is_magic_cookie(tcp_s, &smsg),
            );
            check(
                "server cookie refused on TCP FromClient",
                !is_magic_cookie(tcp_c, &smsg),
            );
            check(
                "server cookie refused on UDP",
                !is_magic_cookie(udp_s, &smsg),
            );
        }
        _ => {
            check("magic cookies decode", false);
        }
    }
}
