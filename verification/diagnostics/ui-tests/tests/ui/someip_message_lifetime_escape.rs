// SPDX-License-Identifier: Apache-2.0
use up_transport_someip_core::{
    decode_message, ClientId, RouteKey, SessionId, SomeIpHeader, SomeIpMessage,
    CLIENT_MAGIC_COOKIE,
};

fn decoded_message_outlives_input() {
    let escaped = {
        let raw = CLIENT_MAGIC_COOKIE;
        decode_message(&raw).unwrap()
    };
    let _ = escaped.body();
}

fn decoded_body_outlives_input() {
    let escaped = {
        let raw = CLIENT_MAGIC_COOKIE;
        decode_message(&raw).unwrap().body()
    };
    let _ = escaped;
}

fn constructed_message_outlives_buffer() {
    let route = RouteKey::method(0x1234, 1, 1).unwrap();
    let hdr = SomeIpHeader::request(route, ClientId::new(1), SessionId::new(1), 4).unwrap();
    let escaped = {
        let buf = [1u8, 2, 3, 4];
        SomeIpMessage::new(hdr, &buf)
    };
    let _ = escaped.body();
}

fn mutate_input_while_body_live() {
    let mut raw = CLIENT_MAGIC_COOKIE;
    let msg = decode_message(&raw).unwrap();
    let body = msg.body();
    raw[0] = 0x00;
    let _ = (body, raw);
}

fn header_ref_outlives_message() {
    let escaped = {
        let msg = decode_message(&CLIENT_MAGIC_COOKIE).unwrap();
        msg.header()
    };
    let _ = escaped.service_id;
}

fn main() {
    decoded_message_outlives_input();
    decoded_body_outlives_input();
    constructed_message_outlives_buffer();
    mutate_input_while_body_live();
    header_ref_outlives_message();
}
