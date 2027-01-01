// SPDX-License-Identifier: Apache-2.0
use up_transport_someip_core::{
    encode_header_into, is_magic_cookie, Carrier, ClientId, ConnectionId, Direction,
    IdentifierField, IdentifierTable, InstanceId, InterfaceVersion, MessageType, ResourceId,
    RouteKey, ServiceId, ServiceImage, SessionId, SomeIpHeader, UnitContext, UriMapping,
};

fn check_type_safety() {
    let svc = ServiceId::try_new_wire(0x1234).unwrap();
    let inst = InstanceId::try_new(1).unwrap();
    let ver = InterfaceVersion::try_new(1).unwrap();
    let res = ResourceId::try_new_method_wire(1).unwrap();
    let rk = RouteKey::method(0x1234, 1, 1).unwrap();
    let hdr = SomeIpHeader::request(rk, ClientId::new(1), SessionId::new(1), 0).unwrap();

    // Distinct identifier newtypes cannot be substituted with raw integers or each other.
    let _ = SomeIpHeader::request(rk, 0x0100u16, SessionId::new(1), 0);
    let _ = SomeIpHeader::request(rk, SessionId::new(1), ClientId::new(1), 0);
    let _ = SomeIpHeader::answer_to(&hdr, MessageType::Response, 0u8, 0);
    let _ = ServiceImage::try_new(inst, svc, ver, res);
    let _ = RouteKey::try_from_parts(inst, ver, res);
    let _ = Carrier::Tcp(1u64);

    // Const-generic table capacities must match.
    let tbl_cap_2 =
        IdentifierTable::<2>::try_from_parts(IdentifierField::Method, &[1], &[]).unwrap();
    let tbl_cap_4 =
        IdentifierTable::<4>::try_from_parts(IdentifierField::Method, &[1], &[]).unwrap();
    let _ = UriMapping::<4>::identity().with_table(tbl_cap_2);
    let _ = tbl_cap_2 == tbl_cap_4;

    // Header encoding enforces exact 16-byte array size at compile time.
    let mut short_buf = [0u8; 15];
    let mut long_buf = [0u8; 17];
    encode_header_into(&hdr, &mut short_buf);
    encode_header_into(&hdr, &mut long_buf);

    // Magic-cookie recognition requires a framed SomeIpMessage, not a bare SomeIpHeader.
    let ctx = UnitContext::new(Carrier::Tcp(ConnectionId::new(1)), Direction::FromClient);
    let _ = is_magic_cookie(ctx, &hdr);
}

fn main() {
    check_type_safety();
}
