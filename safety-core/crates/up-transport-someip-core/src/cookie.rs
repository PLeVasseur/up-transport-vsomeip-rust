// SPDX-License-Identifier: Apache-2.0
//! Directional TCP SOME/IP magic cookies (`UPProtocol.Spec.Transport.SomeIp.cookie`).

use crate::header::{SomeIpMessage, SOMEIP_HEADER_LEN};
use crate::ids::{Carrier, Direction, UnitContext};

/// Exact 16-byte client-to-server TCP SOME/IP magic cookie:
/// `FFFF 0000 00000008 DEAD BEEF 01 01 01 00`.
pub const CLIENT_MAGIC_COOKIE: [u8; SOMEIP_HEADER_LEN] = [
    0xFF, 0xFF, 0x00, 0x00, 0x00, 0x00, 0x00, 0x08, 0xDE, 0xAD, 0xBE, 0xEF, 0x01, 0x01, 0x01, 0x00,
];

/// Exact 16-byte server-to-client TCP SOME/IP magic cookie:
/// `FFFF 8000 00000008 DEAD BEEF 01 01 02 00`.
pub const SERVER_MAGIC_COOKIE: [u8; SOMEIP_HEADER_LEN] = [
    0xFF, 0xFF, 0x80, 0x00, 0x00, 0x00, 0x00, 0x08, 0xDE, 0xAD, 0xBE, 0xEF, 0x01, 0x01, 0x02, 0x00,
];

/// True iff `msg` is an exact SOME/IP magic cookie matching `ctx.direction` over an active TCP
/// association (`SomeIp.cookie`).
///
/// Over [`Carrier::Udp`], in the wrong direction, with a non-empty body, or with any 1-bit
/// header difference, this returns `false`.
///
/// ```
/// use up_transport_someip_core::{
///     decode_message, is_magic_cookie, Carrier, ConnectionId, Direction, UnitContext,
///     CLIENT_MAGIC_COOKIE, SERVER_MAGIC_COOKIE,
/// };
///
/// let client_msg = decode_message(&CLIENT_MAGIC_COOKIE).unwrap();
/// let server_msg = decode_message(&SERVER_MAGIC_COOKIE).unwrap();
/// let tcp = Carrier::Tcp(ConnectionId::new(1));
///
/// assert!(is_magic_cookie(UnitContext::new(tcp, Direction::FromClient), &client_msg));
/// assert!(is_magic_cookie(UnitContext::new(tcp, Direction::FromServer), &server_msg));
/// assert!(!is_magic_cookie(UnitContext::new(Carrier::Udp, Direction::FromClient), &client_msg));
/// assert!(!is_magic_cookie(UnitContext::new(tcp, Direction::FromServer), &client_msg));
/// ```
#[must_use]
pub fn is_magic_cookie(ctx: UnitContext, msg: &SomeIpMessage<'_>) -> bool {
    match ctx.carrier {
        Carrier::Udp => return false,
        Carrier::Tcp(_) => {}
    }
    if !msg.body().is_empty() {
        return false;
    }
    let hdr = msg.header();
    if hdr.service_id != 0xFFFF
        || hdr.length != 8
        || hdr.client_id != 0xDEAD
        || hdr.session_id != 0xBEEF
        || hdr.protocol_version != 1
        || hdr.interface_version != 1
        || hdr.return_code != 0
    {
        return false;
    }
    match ctx.direction {
        Direction::FromClient => hdr.method_or_event_id == 0x0000 && hdr.message_type == 0x01,
        Direction::FromServer => hdr.method_or_event_id == 0x8000 && hdr.message_type == 0x02,
    }
}
