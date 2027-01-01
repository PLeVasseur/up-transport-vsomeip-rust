// SPDX-License-Identifier: Apache-2.0
use up_transport_someip_core::{
    ClientId, ConnectionId, IdentifierField, IdentifierRow, IdentifierTable, InstanceId,
    InterfaceVersion, ResourceId, ReturnCode, RouteKey, ServiceId, ServiceImage, SessionId,
    SomeIpHeader, SomeIpMessage, UriMapping,
};

fn forge_all() {
    let svc = ServiceId::try_new_wire(0x1234).unwrap();
    let inst = InstanceId::try_new(1).unwrap();
    let ver = InterfaceVersion::try_new(1).unwrap();
    let res = ResourceId::try_new_method_wire(1).unwrap();
    let hdr = SomeIpHeader {
        service_id: 0x1234,
        method_or_event_id: 1,
        length: 8,
        client_id: 1,
        session_id: 1,
        protocol_version: 1,
        interface_version: 1,
        message_type: 0,
        return_code: 0,
    };

    let _bad_svc = ServiceId { raw: 0xFFFF };
    let _bad_inst = InstanceId { raw: 0 };
    let _bad_ver = InterfaceVersion { raw: 0xFF };
    let _bad_res = ResourceId { raw: 0 };
    let _bad_client = ClientId { raw: 1 };
    let _bad_session = SessionId { raw: 0 };
    let _bad_conn = ConnectionId { raw: 1 };
    let _bad_rc = ReturnCode { raw: 0 };
    let _bad_msg = SomeIpMessage {
        header: hdr,
        body: &[],
    };
    let _bad_table = IdentifierTable::<2> {
        field: IdentifierField::Method,
        rows: [IdentifierRow::ZERO; 2],
        len: 2,
    };
    let _bad_image = ServiceImage {
        service: svc,
        instance: inst,
        major: ver,
        resource: res,
    };
    let _bad_route = RouteKey {
        service: svc,
        major: ver,
        resource: res,
    };
    let _bad_mapping = UriMapping::<2> {
        service: None,
        instance: None,
        major: None,
        method: None,
        event: None,
    };
}

fn main() {
    forge_all();
}
