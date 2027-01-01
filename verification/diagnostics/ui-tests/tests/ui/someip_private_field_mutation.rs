// SPDX-License-Identifier: Apache-2.0
use up_transport_someip_core::{
    ClientId, ConnectionId, IdentifierField, IdentifierRow, IdentifierTable, InstanceId,
    InterfaceVersion, ResourceId, ReturnCode, RouteKey, ServiceId, ServiceImage, SessionId,
    SomeIpHeader, SomeIpMessage, UriMapping,
};

fn mutate_private_fields() {
    let mut svc = ServiceId::try_new_wire(0x1234).unwrap();
    let mut inst = InstanceId::try_new(1).unwrap();
    let mut ver = InterfaceVersion::try_new(1).unwrap();
    let mut res = ResourceId::try_new_method_wire(1).unwrap();
    let mut client = ClientId::new(1);
    let mut session = SessionId::new(1);
    let mut conn = ConnectionId::new(1);
    let mut rc = ReturnCode::E_OK;

    svc.raw = 0xFFFF;
    inst.raw = 0;
    ver.raw = 0xFF;
    res.raw = 0;
    client.raw = 2;
    session.raw = 0;
    conn.raw = 2;
    rc.raw = 9;

    let mut route = RouteKey::method(0x1234, 1, 1).unwrap();
    route.service = svc;
    route.major = ver;
    route.resource = res;

    let mut img = ServiceImage::try_new(svc, inst, ver, res).unwrap();
    img.service = svc;
    img.instance = inst;
    img.major = ver;
    img.resource = res;

    let hdr = SomeIpHeader::request(route, client, session, 0).unwrap();
    let mut msg = SomeIpMessage::new(hdr, &[]);
    msg.header.service_id = 0xFFFF;
    msg.body = &[1, 2, 3];

    let mut tbl = IdentifierTable::<2>::try_from_parts(IdentifierField::Method, &[1], &[]).unwrap();
    tbl.field = IdentifierField::Event;
    tbl.rows[0] = IdentifierRow::new(0x7FFF, 0x7FFF);
    tbl.len = 99;

    let mut mapping = UriMapping::<2>::identity();
    mapping.service = None;
    mapping.method = Some(tbl);
    let _ = mapping.map_to_wire(IdentifierField::Service, 1);
    let _ = mapping.map_to_source(IdentifierField::Service, 1);

    let _ = (conn, rc, img, msg);
}

fn main() {
    mutate_private_fields();
}
