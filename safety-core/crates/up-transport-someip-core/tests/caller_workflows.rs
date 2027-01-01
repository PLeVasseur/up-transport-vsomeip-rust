// SPDX-License-Identifier: Apache-2.0
//! Five canonical caller workflows for `up-transport-someip-core` (C2).
//!
//! Uses only public root exports of `up_transport_someip_core` and `up_core`.

use std::collections::{BTreeMap, HashMap};
use up_core::platform::u32_to_usize;
use up_core::{AuthorityName, EntityId, UCode, UUri};
use up_transport_someip_core::{
    checked_wire_length, collect_table_faults, decode_message, encode_header_into,
    encode_message_into, is_magic_cookie, Carrier, ClientId, CodecError, ConnectionId, Direction,
    IdentifierField, IdentifierRow, IdentifierTable, MappingError, MessageType, ReturnCode,
    RouteKey, ServiceImage, SessionId, SomeIpError, SomeIpHeader, SomeIpMessage, TableError,
    TableFault, UnitContext, UriMapping, CLIENT_MAGIC_COOKIE, SERVER_MAGIC_COOKIE,
    SOMEIP_HEADER_LEN,
};

#[test]
fn caller_1_uuri_to_someip_image_and_back() -> Result<(), SomeIpError> {
    let authority = AuthorityName::from_valid_bytes(b"ecu1")?;
    let uri = UUri::new(authority, EntityId::from_parts(0x1234, 2), 1, 0x0421)?;

    // Identity mapping carries concrete stock-valid identifiers unchanged and preserves instance 2.
    let direct = UriMapping::<0>::identity();
    let image = direct.to_image(&uri)?;
    assert_eq!(image.service().get(), 0x1234);
    assert_eq!(image.instance().get(), 2);
    assert_eq!(image.major().get(), 1);
    assert_eq!(image.resource().get(), 0x0421);
    assert_eq!(direct.to_uri(image, uri.authority())?, uri);

    // 0x7FFF (method) and 0x8000 (event) are valid uProtocol sources but reserved on SOME/IP wire.
    let reserved_method = UUri::new(
        AuthorityName::from_valid_bytes(b"ecu1")?,
        EntityId::from_parts(0x1234, 2),
        1,
        0x7FFF,
    )?;
    assert_eq!(
        direct.to_image(&reserved_method),
        Err(MappingError::NoWireImage {
            field: IdentifierField::Method,
            value: 0x7FFF,
        })
    );

    let reserved_event = UUri::new(
        AuthorityName::from_valid_bytes(b"ecu1")?,
        EntityId::from_parts(0x1234, 2),
        1,
        0x8000,
    )?;
    assert_eq!(
        direct.to_image(&reserved_event),
        Err(MappingError::NoWireImage {
            field: IdentifierField::Event,
            value: 0x8000,
        })
    );

    // Explicit exception table remaps 0x7FFF -> 0x7000 and round-trips cleanly.
    let methods = IdentifierTable::<4>::try_from_parts(
        IdentifierField::Method,
        &[0x0421],
        &[(0x7FFF, 0x7000)],
    )?;
    let events = IdentifierTable::<4>::try_from_parts(
        IdentifierField::Event,
        &[0x8001],
        &[(0x8000, 0x8010)],
    )?;
    let mapping = UriMapping::<4>::identity()
        .with_table(methods)?
        .with_table(events)?;

    let mapped_method = mapping.to_image(&reserved_method)?;
    assert_eq!(mapped_method.resource().get(), 0x7000);
    assert_eq!(mapped_method.instance().get(), 2);
    assert_eq!(
        mapping.to_uri(mapped_method, reserved_method.authority())?,
        reserved_method
    );

    let mapped_event = mapping.to_image(&reserved_event)?;
    assert_eq!(mapped_event.resource().get(), 0x8010);
    assert_eq!(mapped_event.instance().get(), 2);
    assert_eq!(
        mapping.to_uri(mapped_event, reserved_event.authority())?,
        reserved_event
    );

    // Contract deployment (`deploy_for_uri`) merges a fresh direct method into the effective map.
    let fresh_method = UUri::new(
        AuthorityName::from_valid_bytes(b"ecu1")?,
        EntityId::from_parts(0x1234, 2),
        1,
        0x0321,
    )?;
    let deployed = mapping.deploy_for_uri(&fresh_method)?;
    let deployed_img = deployed.to_image(&fresh_method)?;
    assert_eq!(deployed_img.resource().get(), 0x0321);
    assert_eq!(
        deployed.to_uri(deployed_img, fresh_method.authority())?,
        fresh_method
    );
    Ok(())
}

#[test]
fn caller_2_refusal_untouched_buffer_and_retry() -> Result<(), SomeIpError> {
    // Shared wire image plus an invalid range row: both faults are counted in traversal order.
    let conflict = IdentifierTable::<4>::try_from_parts(
        IdentifierField::Method,
        &[0x7000, 0x7FFF],
        &[(0x7FFF, 0x7000)],
    );
    assert_eq!(
        conflict,
        Err(TableError::Conflict {
            field: IdentifierField::Method,
            first_fault: TableFault {
                first: IdentifierRow::new(0x7FFF, 0x7000),
                second: Some(IdentifierRow::new(0x7000, 0x7000)),
            },
            total_faults: 3,
        })
    );

    // Full fault collection into caller slice verifies traversal order without allocation.
    let row0 = IdentifierRow::new(0x7FFF, 0x7000);
    let row1 = IdentifierRow::new(0x7000, 0x7000);
    let row2 = IdentifierRow::new(0x7FFF, 0x7FFF);
    let rows = [row0, row1, row2];
    let mut witness_buf = [TableFault {
        first: IdentifierRow::ZERO,
        second: None,
    }; 4];
    let summary = collect_table_faults(IdentifierField::Method, &rows, &mut witness_buf);
    assert_eq!(summary.written, 3);
    assert_eq!(summary.total, 3);
    assert_eq!(
        witness_buf.first().copied(),
        Some(TableFault {
            first: row0,
            second: Some(row1),
        })
    );
    assert_eq!(
        witness_buf.get(1).copied(),
        Some(TableFault {
            first: row0,
            second: Some(row2),
        })
    );
    assert_eq!(
        witness_buf.get(2).copied(),
        Some(TableFault {
            first: row2,
            second: None,
        })
    );

    // Stock wire-image refusal for service 0x0000.
    let bad_service = UUri::new(
        AuthorityName::from_valid_bytes(b"ecu1")?,
        EntityId::from_parts(0x0000, 1),
        1,
        0x0001,
    )?;
    assert_eq!(
        UriMapping::<0>::identity().to_image(&bad_service),
        Err(MappingError::NoWireImage {
            field: IdentifierField::Service,
            value: 0x0000,
        })
    );

    // OutputTooSmall must leave a 0xA5-filled 15-byte buffer completely untouched; retry succeeds.
    let route = RouteKey::method(0x1234, 1, 0x0421)?;
    let header = SomeIpHeader::request(route, ClientId::new(0x0100), SessionId::new(1), 0)?;
    let mut short_buf = [0xA5u8; 15];
    assert_eq!(
        encode_message_into(&header, &[], &mut short_buf),
        Err(CodecError::OutputTooSmall { needed: 16 })
    );
    assert_eq!(short_buf, [0xA5u8; 15]);

    let mut exact_buf = [0xA5u8; SOMEIP_HEADER_LEN];
    let written = encode_message_into(&header, &[], &mut exact_buf)?;
    assert_eq!(written, 16);
    let decoded = decode_message(&exact_buf)?;
    assert_eq!(decoded.header(), &header);
    assert!(decoded.body().is_empty());
    Ok(())
}

#[test]
fn caller_3_const_generic_capacities_including_zero() -> Result<(), SomeIpError> {
    // N = 0: empty table succeeds; 1 row fails with CapacityExceeded.
    let empty_zero = IdentifierTable::<0>::try_from_parts(IdentifierField::Service, &[], &[])?;
    assert!(empty_zero.is_empty());
    assert_eq!(empty_zero.len(), 0);
    assert_eq!(empty_zero.to_wire(0x1234), None);
    assert_eq!(
        IdentifierTable::<0>::try_from_parts(IdentifierField::Service, &[0x1234], &[]),
        Err(TableError::CapacityExceeded {
            field: IdentifierField::Service,
            needed: 1,
            capacity: 0,
        })
    );

    // N = 1: exact fit (with duplicate direct entries collapsed by eraseDups), N+1 refused.
    let cap_one =
        IdentifierTable::<1>::try_from_parts(IdentifierField::Method, &[0x0010, 0x0010], &[])?;
    assert_eq!(cap_one.len(), 1);
    assert_eq!(cap_one.to_wire(0x0010), Some(0x0010));
    assert_eq!(
        IdentifierTable::<1>::try_from_parts(IdentifierField::Method, &[0x0010, 0x0011], &[]),
        Err(TableError::CapacityExceeded {
            field: IdentifierField::Method,
            needed: 2,
            capacity: 1,
        })
    );

    // N = 4 and N = 16: exact fit and N+1 refusal.
    let cap_four =
        IdentifierTable::<4>::try_from_parts(IdentifierField::Major, &[1, 2, 3], &[(0, 4)])?;
    assert_eq!(cap_four.len(), 4);
    assert_eq!(cap_four.to_wire(0), Some(4));
    assert_eq!(cap_four.to_source(4), Some(0));
    assert_eq!(
        IdentifierTable::<4>::try_from_parts(IdentifierField::Major, &[1, 2, 3, 4], &[(0, 5)]),
        Err(TableError::CapacityExceeded {
            field: IdentifierField::Major,
            needed: 5,
            capacity: 4,
        })
    );

    let sixteen_direct: [u16; 16] = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16];
    let cap_sixteen =
        IdentifierTable::<16>::try_from_parts(IdentifierField::InstanceId, &sixteen_direct, &[])?;
    assert_eq!(cap_sixteen.len(), 16);
    assert_eq!(cap_sixteen.rows().len(), 16);

    // Zero-capacity identity UriMapping vs N=4 mapping with duplicate-field guard.
    let uri = UUri::new(
        AuthorityName::empty(),
        EntityId::from_parts(0x0100, 3),
        1,
        0x0001,
    )?;
    let id_map = UriMapping::<0>::identity();
    let img = id_map.to_image(&uri)?;
    assert_eq!(id_map.to_uri(img, uri.authority())?, uri);

    let map4 = UriMapping::<4>::identity().with_table(cap_four.clone())?;
    assert_eq!(
        map4.with_table(cap_four),
        Err(MappingError::DuplicateField(IdentifierField::Major))
    );
    Ok(())
}

#[test]
fn caller_4_zero_body_vs_payload_and_magic_cookies() -> Result<(), SomeIpError> {
    let route = RouteKey::method(0x1234, 1, 0x0421)?;

    // Zero-byte body (Length = 8) vs 5-byte payload (Length = 13).
    let req_empty = SomeIpHeader::request(route, ClientId::new(0x0102), SessionId::new(0x0304), 0)?;
    assert_eq!(req_empty.length, 8);
    let mut raw_empty = [0u8; 16];
    assert_eq!(encode_message_into(&req_empty, &[], &mut raw_empty)?, 16);
    assert_eq!(
        raw_empty,
        [
            0x12, 0x34, 0x04, 0x21, 0x00, 0x00, 0x00, 0x08, 0x01, 0x02, 0x03, 0x04, 0x01, 0x01,
            0x00, 0x00
        ]
    );
    let dec_empty = decode_message(&raw_empty)?;
    assert_eq!(dec_empty.header(), &req_empty);
    assert_eq!(dec_empty.body(), &[]);

    let req_body = SomeIpHeader::request(route, ClientId::new(0x0102), SessionId::new(0x0304), 5)?;
    assert_eq!(req_body.length, 13);
    let mut raw_body = [0xAAu8; 24];
    let n = encode_message_into(&req_body, b"hello", &mut raw_body)?;
    assert_eq!(n, 21);
    assert_eq!(raw_body.get(21..), Some(&[0xAA, 0xAA, 0xAA][..]));
    let dec_body = decode_message(raw_body.get(..n).unwrap_or(&[]))?;
    assert_eq!(dec_body.header(), &req_body);
    assert_eq!(dec_body.body(), b"hello");

    // Golden big-endian vectors for all 10 standard MessageType values.
    let all_types = [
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
    for kind in all_types {
        let hdr = SomeIpHeader {
            service_id: 0xABCD,
            method_or_event_id: 0x0123,
            length: 8,
            client_id: 0x4567,
            session_id: 0x89EF,
            protocol_version: 1,
            interface_version: 2,
            message_type: kind.as_u8(),
            return_code: ReturnCode::E_OK.as_u8(),
        };
        let mut bytes = [0u8; 16];
        encode_header_into(&hdr, &mut bytes);
        assert_eq!(bytes.get(14).copied(), Some(kind.as_u8()));
        let parsed = decode_message(&bytes)?;
        assert_eq!(parsed.header(), &hdr);
        assert_eq!(parsed.header().parsed_message_type(), Some(kind));
    }

    // Length boundary without 4 GiB allocation.
    let max_ok = u32_to_usize(u32::MAX).wrapping_sub(8);
    assert_eq!(checked_wire_length(max_ok), Ok(u32::MAX));
    assert_eq!(
        checked_wire_length(max_ok.wrapping_add(1)),
        Err(CodecError::PayloadLengthOverflow)
    );

    // Magic cookies over TCP vs UDP, both directions, and every 1-bit flip.
    let tcp = Carrier::Tcp(ConnectionId::new(7));
    let client_ctx = UnitContext::new(tcp, Direction::FromClient);
    let server_ctx = UnitContext::new(tcp, Direction::FromServer);
    let udp_client = UnitContext::new(Carrier::Udp, Direction::FromClient);
    let udp_server = UnitContext::new(Carrier::Udp, Direction::FromServer);

    let client_msg = decode_message(&CLIENT_MAGIC_COOKIE)?;
    let server_msg = decode_message(&SERVER_MAGIC_COOKIE)?;
    assert!(is_magic_cookie(client_ctx, &client_msg));
    assert!(is_magic_cookie(server_ctx, &server_msg));
    assert!(!is_magic_cookie(server_ctx, &client_msg));
    assert!(!is_magic_cookie(client_ctx, &server_msg));
    assert!(!is_magic_cookie(udp_client, &client_msg));
    assert!(!is_magic_cookie(udp_server, &server_msg));

    // Non-empty body stops it being a cookie.
    let non_empty_client = SomeIpMessage::new(*client_msg.header(), &[0x00]);
    assert!(!is_magic_cookie(client_ctx, &non_empty_client));

    // Flipping any single bit across all 16 bytes either fails decode_message or stops cookie recognition.
    let mut byte_idx: usize = 0;
    while byte_idx < SOMEIP_HEADER_LEN {
        let mut bit: u8 = 0;
        while bit < 8 {
            let mut mutated = CLIENT_MAGIC_COOKIE;
            if let Some(slot) = mutated.get_mut(byte_idx) {
                *slot ^= 1u8.wrapping_shl(u32::from(bit));
            }
            if let Ok(decoded) = decode_message(&mutated) {
                assert!(!is_magic_cookie(client_ctx, &decoded));
            }
            bit = bit.wrapping_add(1);
        }
        byte_idx = byte_idx.wrapping_add(1);
    }
    Ok(())
}

#[test]
fn caller_5_downstream_nostd_composition() -> Result<(), SomeIpError> {
    // Compose `?` across UUriError, TableError, MappingError, CodecError into SomeIpError.
    let build_and_encode =
        |raw_auth: &[u8], out: &mut [u8]| -> Result<(ServiceImage, usize), SomeIpError> {
            let auth = AuthorityName::from_valid_bytes(raw_auth)?;
            let uri = UUri::new(auth, EntityId::from_parts(0x2200, 4), 1, 0x8001)?;
            let events = IdentifierTable::<2>::try_from_parts(
                IdentifierField::Event,
                &[0x8001],
                &[(0x8000, 0x8002)],
            )?;
            let mapping = UriMapping::<2>::identity().with_table(events)?;
            let image = mapping.to_image(&uri)?;
            let hdr = SomeIpHeader::event(image.route_key(), SessionId::new(9), 3)?;
            let n = encode_message_into(&hdr, b"evt", out)?;
            Ok((image, n))
        };

    let mut wire = [0u8; 32];
    let (image, n) = build_and_encode(b"adas-ecu", &mut wire)?;
    assert_eq!(n, 19);

    // ServiceImage and RouteKey work as BTreeMap and HashMap keys.
    let mut by_image: BTreeMap<ServiceImage, usize> = BTreeMap::new();
    let _ = by_image.insert(image, n);
    assert_eq!(by_image.get(&image), Some(&19));

    let mut by_route: HashMap<RouteKey, &'static str> = HashMap::new();
    let _ = by_route.insert(image.route_key(), "adas-event");
    assert_eq!(by_route.get(&image.route_key()), Some(&"adas-event"));

    // Borrowed SomeIpMessage<'a> view and non-Ok refusal codes.
    let decoded = decode_message(wire.get(..n).unwrap_or(&[]))?;
    assert_eq!(decoded.body(), b"evt");

    let Err(err) = build_and_encode(b"Upper.Invalid", &mut wire) else {
        panic!("expected InvalidAuthority error for uppercase authority");
    };
    assert_ne!(err.refusal_code().code(), UCode::Ok);
    Ok(())
}
