// SPDX-License-Identifier: Apache-2.0
//! 16-byte big-endian SOME/IP header codec and borrowed framed message view
//! (`UPProtocol.Spec.Transport.SomeIp` `Wire`, `Wire.bytes`, `number`, `parse`, `answerSlot`).

use crate::error::CodecError;
use crate::ids::{
    is_wire_valid, ClientId, IdentifierField, MessageType, ResourceKind, ReturnCode, SessionId,
};
use crate::mapping::RouteKey;
#[cfg(not(charon))]
use core::fmt;

/// Fixed SOME/IP header length in octets.
pub const SOMEIP_HEADER_LEN: usize = 16;

/// Stock SOME/IP protocol version octet (`0x01`).
pub const SOMEIP_PROTOCOL_VERSION: u8 = 1;

/// Minimum valid SOME/IP `Length` field (8 bytes: RequestID + protocol/interface/type/code).
pub const SOMEIP_MIN_LENGTH_FIELD: u32 = 8;

/// 16-byte SOME/IP header in host-order numeric fields (`SomeIp.Wire` header portion).
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq, Hash))]
pub struct SomeIpHeader {
    /// Bytes `0..2`: Service ID.
    pub service_id: u16,
    /// Bytes `2..4`: Method ID (`0x0001..=0x7FFE`) or Event ID (`0x8001..=0xFFFE`).
    pub method_or_event_id: u16,
    /// Bytes `4..8`: Length of payload plus the trailing 8 header bytes.
    pub length: u32,
    /// Bytes `8..10`: Client ID (high half of Request ID).
    pub client_id: u16,
    /// Bytes `10..12`: Session ID (low half of Request ID).
    pub session_id: u16,
    /// Byte `12`: Protocol Version (stock `0x01`).
    pub protocol_version: u8,
    /// Byte `13`: Interface Version (`UUri` major version).
    pub interface_version: u8,
    /// Byte `14`: Message Type octet.
    pub message_type: u8,
    /// Byte `15`: Return Code octet.
    pub return_code: u8,
}

impl SomeIpHeader {
    /// Construct a validated outbound SOME/IP `REQUEST` (`0x00`) header.
    ///
    /// # Errors
    ///
    /// * [`CodecError::RouteKindMismatch`] if `route.resource().kind()` is not
    ///   [`ResourceKind::Method`].
    /// * [`CodecError::ZeroRequestSession`] if `session.is_zero()`.
    /// * [`CodecError::PayloadLengthOverflow`] if `payload_len + 8 > u32::MAX`.
    pub const fn request(
        route: RouteKey,
        client: ClientId,
        session: SessionId,
        payload_len: usize,
    ) -> Result<Self, CodecError> {
        let actual_kind = route.resource().kind();
        if !matches!(actual_kind, ResourceKind::Method) {
            return Err(CodecError::RouteKindMismatch {
                expected: ResourceKind::Method,
                actual: actual_kind,
            });
        }
        if session.is_zero() {
            return Err(CodecError::ZeroRequestSession);
        }
        let length = match checked_wire_length(payload_len) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        Ok(Self {
            service_id: route.service().get(),
            method_or_event_id: route.resource().get(),
            length,
            client_id: client.get(),
            session_id: session.get(),
            protocol_version: SOMEIP_PROTOCOL_VERSION,
            interface_version: route.major().get(),
            message_type: MessageType::Request.as_u8(),
            return_code: ReturnCode::E_OK.as_u8(),
        })
    }

    /// Construct a validated outbound SOME/IP `NOTIFICATION` (`0x02`) event header.
    ///
    /// # Errors
    ///
    /// * [`CodecError::RouteKindMismatch`] if `route.resource().kind()` is not
    ///   [`ResourceKind::Event`].
    /// * [`CodecError::PayloadLengthOverflow`] if `payload_len + 8 > u32::MAX`.
    pub const fn event(
        route: RouteKey,
        session: SessionId,
        payload_len: usize,
    ) -> Result<Self, CodecError> {
        let actual_kind = route.resource().kind();
        if !matches!(actual_kind, ResourceKind::Event) {
            return Err(CodecError::RouteKindMismatch {
                expected: ResourceKind::Event,
                actual: actual_kind,
            });
        }
        let length = match checked_wire_length(payload_len) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        Ok(Self {
            service_id: route.service().get(),
            method_or_event_id: route.resource().get(),
            length,
            client_id: 0,
            session_id: session.get(),
            protocol_version: SOMEIP_PROTOCOL_VERSION,
            interface_version: route.major().get(),
            message_type: MessageType::Notification.as_u8(),
            return_code: ReturnCode::E_OK.as_u8(),
        })
    }

    /// Construct a SOME/IP `RESPONSE` (`0x80`) or `ERROR` (`0x81`) header echoing `req`'s
    /// service, method, client, session, and interface version.
    ///
    /// Enforces `SomeIp.answerSlot` (`error_zero_refused`): `MessageType::Error` (`0x81`) cannot
    /// carry `ReturnCode::E_OK` (`0x00`).
    ///
    /// # Errors
    ///
    /// * [`CodecError::InvalidAnswerMessageType`] if `kind` is neither [`MessageType::Response`]
    ///   nor [`MessageType::Error`].
    /// * [`CodecError::ZeroErrorReturnCode`] if `kind` is [`MessageType::Error`] and
    ///   `code == ReturnCode::E_OK`.
    /// * [`CodecError::PayloadLengthOverflow`] if `payload_len + 8 > u32::MAX`.
    pub const fn answer_to(
        req: &Self,
        kind: MessageType,
        code: ReturnCode,
        payload_len: usize,
    ) -> Result<Self, CodecError> {
        match kind {
            MessageType::Response => {}
            MessageType::Error => {
                if code.as_u8() == ReturnCode::E_OK.as_u8() {
                    return Err(CodecError::ZeroErrorReturnCode);
                }
            }
            _ => return Err(CodecError::InvalidAnswerMessageType(kind.as_u8())),
        }
        let length = match checked_wire_length(payload_len) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        Ok(Self {
            service_id: req.service_id,
            method_or_event_id: req.method_or_event_id,
            length,
            client_id: req.client_id,
            session_id: req.session_id,
            protocol_version: SOMEIP_PROTOCOL_VERSION,
            interface_version: req.interface_version,
            message_type: kind.as_u8(),
            return_code: code.as_u8(),
        })
    }

    /// Parsed [`MessageType`], if `self.message_type` is a standard SOME/IP type.
    #[must_use]
    pub const fn parsed_message_type(self) -> Option<MessageType> {
        MessageType::from_u8(self.message_type)
    }

    /// Return a copy of this header with `service_id` replaced.
    #[must_use = "returns the modified header without mutating the original"]
    pub const fn with_service(mut self, service_id: u16) -> Self {
        self.service_id = service_id;
        self
    }

    /// Return a copy of this header with `method_or_event_id` replaced.
    #[must_use = "returns the modified header without mutating the original"]
    pub const fn with_resource(mut self, resource_id: u16) -> Self {
        self.method_or_event_id = resource_id;
        self
    }

    /// Return a copy of this header with `interface_version` replaced.
    #[must_use = "returns the modified header without mutating the original"]
    pub const fn with_major(mut self, interface_version: u8) -> Self {
        self.interface_version = interface_version;
        self
    }

    /// Return a copy of this header with `session_id` replaced.
    #[must_use = "returns the modified header without mutating the original"]
    pub const fn with_session(mut self, session: SessionId) -> Self {
        self.session_id = session.get();
        self
    }

    /// Return a copy of this header with `client_id` replaced.
    #[must_use = "returns the modified header without mutating the original"]
    pub const fn with_client(mut self, client: ClientId) -> Self {
        self.client_id = client.get();
        self
    }

    /// Return a copy of this header with `return_code` replaced.
    #[must_use = "returns the modified header without mutating the original"]
    pub const fn with_return_code(mut self, code: ReturnCode) -> Self {
        self.return_code = code.as_u8();
        self
    }

    /// Return a copy of this header with `protocol_version` replaced.
    #[must_use = "returns the modified header without mutating the original"]
    pub const fn with_protocol_version(mut self, protocol_version: u8) -> Self {
        self.protocol_version = protocol_version;
        self
    }

    /// Return a copy of this header with `message_type` replaced.
    #[must_use = "returns the modified header without mutating the original"]
    pub const fn with_message_type(mut self, message_type: u8) -> Self {
        self.message_type = message_type;
        self
    }

    /// Return a copy of this header with `length` replaced.
    #[must_use = "returns the modified header without mutating the original"]
    pub const fn with_length(mut self, length: u32) -> Self {
        self.length = length;
        self
    }
}

/// Borrowed SOME/IP header + payload view (`SomeIp.Wire`), lifetime-bound to the decoded bytes.
///
/// Outside `--cfg charon`, `Debug` prints only `body_len` and never emits payload byte contents.
///
/// A decoded message cannot outlive the buffer it borrows:
///
/// ```compile_fail,E0597
/// use up_transport_someip_core::decode_message;
///
/// let leaked = {
///     let raw = [0u8; 16];
///     decode_message(&raw).unwrap()
/// };
/// let _ = leaked.body();
/// ```
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(PartialEq, Eq))]
pub struct SomeIpMessage<'a> {
    header: SomeIpHeader,
    body: &'a [u8],
}

impl<'a> SomeIpMessage<'a> {
    /// Pair a header with its borrowed payload slice.
    pub const fn new(hdr: SomeIpHeader, body: &'a [u8]) -> Self {
        Self { header: hdr, body }
    }

    /// The decoded 16-byte SOME/IP header.
    #[must_use = "borrows the decoded header without side effects"]
    pub const fn header(&self) -> &SomeIpHeader {
        &self.header
    }

    /// The borrowed payload bytes following the 16-byte header.
    #[must_use]
    pub const fn body(&self) -> &'a [u8] {
        self.body
    }
}

#[cfg(not(charon))]
impl fmt::Debug for SomeIpMessage<'_> {
    #[inline]
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SomeIpMessage")
            .field("header", &self.header)
            .field("body_len", &self.body.len())
            .finish()
    }
}

/// Compute the 32-bit SOME/IP `Length` field (`payload_len + 8`), refusing overflow past `u32::MAX`.
///
/// # Errors
///
/// Returns [`CodecError::PayloadLengthOverflow`] when `payload_len > u32::MAX - 8`.
pub const fn checked_wire_length(payload_len: usize) -> Result<u32, CodecError> {
    match up_core::platform::usize_to_u32(payload_len) {
        Some(len32) => match len32.checked_add(SOMEIP_MIN_LENGTH_FIELD) {
            Some(total) => Ok(total),
            None => Err(CodecError::PayloadLengthOverflow),
        },
        None => Err(CodecError::PayloadLengthOverflow),
    }
}

fn write_slice_byte(out: &mut [u8], idx: usize, val: u8) {
    if let Some(slot) = out.get_mut(idx) {
        *slot = val;
    }
}

fn read_byte_or_zero(input: &[u8], idx: usize) -> u8 {
    match input.get(idx) {
        Some(&val) => val,
        None => 0,
    }
}

fn read_be_u16(input: &[u8], offset: usize) -> u16 {
    u16::from_be_bytes([
        read_byte_or_zero(input, offset),
        read_byte_or_zero(input, offset.wrapping_add(1)),
    ])
}

fn read_be_u32(input: &[u8], offset: usize) -> u32 {
    u32::from_be_bytes([
        read_byte_or_zero(input, offset),
        read_byte_or_zero(input, offset.wrapping_add(1)),
        read_byte_or_zero(input, offset.wrapping_add(2)),
        read_byte_or_zero(input, offset.wrapping_add(3)),
    ])
}

/// Serialize `hdr` into exact 16-byte big-endian network order (`SomeIp.Wire.bytes` header).
pub fn encode_header_into(hdr: &SomeIpHeader, out: &mut [u8; SOMEIP_HEADER_LEN]) {
    let [s0, s1] = hdr.service_id.to_be_bytes();
    let [r0, r1] = hdr.method_or_event_id.to_be_bytes();
    let [l0, l1, l2, l3] = hdr.length.to_be_bytes();
    let [c0, c1] = hdr.client_id.to_be_bytes();
    let [se0, se1] = hdr.session_id.to_be_bytes();
    *out = [
        s0,
        s1,
        r0,
        r1,
        l0,
        l1,
        l2,
        l3,
        c0,
        c1,
        se0,
        se1,
        hdr.protocol_version,
        hdr.interface_version,
        hdr.message_type,
        hdr.return_code,
    ];
}

/// Validate and serialize `hdr` + `payload` into `out` (`SomeIp.Wire.bytes`), returning the
/// exact number of bytes written (`16 + payload.len()`).
///
/// All validation finishes before the first byte is written: on any `Err`, `out` is completely
/// unchanged. On `Ok(n)`, any tail `out[n..]` beyond the message is left untouched.
///
/// ```
/// use up_core::platform::u32_to_usize;
/// use up_transport_someip_core::{
///     checked_wire_length, encode_message_into, ClientId, CodecError, RouteKey, SessionId,
///     SomeIpHeader,
/// };
///
/// assert_eq!(checked_wire_length(u32_to_usize(u32::MAX).wrapping_sub(8)), Ok(u32::MAX));
/// assert_eq!(
///     checked_wire_length(u32_to_usize(u32::MAX).wrapping_sub(7)),
///     Err(CodecError::PayloadLengthOverflow)
/// );
///
/// let route = RouteKey::method(0x1234, 1, 0x0421).unwrap();
/// let header = SomeIpHeader::request(route, ClientId::new(1), SessionId::new(1), 0).unwrap();
/// let mut short = [0xA5u8; 15];
/// assert_eq!(
///     encode_message_into(&header, &[], &mut short),
///     Err(CodecError::OutputTooSmall { needed: 16 })
/// );
/// assert_eq!(short, [0xA5u8; 15]);
/// ```
///
/// # Errors
///
/// * [`CodecError::PayloadLengthOverflow`] if `payload.len() + 8 > u32::MAX` or
///   `16 + payload.len()` overflows `usize`.
/// * [`CodecError::LengthFieldMismatch`] if `hdr.length != payload.len() + 8`.
/// * [`CodecError::OutputTooSmall`] if `out.len() < 16 + payload.len()`.
pub fn encode_message_into(
    hdr: &SomeIpHeader,
    payload: &[u8],
    out: &mut [u8],
) -> Result<usize, CodecError> {
    let expected = match checked_wire_length(payload.len()) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    if hdr.length != expected {
        return Err(CodecError::LengthFieldMismatch {
            declared: hdr.length,
            expected,
        });
    }
    let needed = match SOMEIP_HEADER_LEN.checked_add(payload.len()) {
        Some(n) => n,
        None => return Err(CodecError::PayloadLengthOverflow),
    };
    if out.len() < needed {
        return Err(CodecError::OutputTooSmall { needed });
    }

    let mut hdr_bytes = [0u8; SOMEIP_HEADER_LEN];
    encode_header_into(hdr, &mut hdr_bytes);

    let mut h_idx: usize = 0;
    while h_idx < SOMEIP_HEADER_LEN {
        write_slice_byte(out, h_idx, read_byte_or_zero(hdr_bytes.as_slice(), h_idx));
        h_idx = h_idx.wrapping_add(1);
    }

    let mut p_idx: usize = 0;
    while p_idx < payload.len() {
        write_slice_byte(
            out,
            SOMEIP_HEADER_LEN.wrapping_add(p_idx),
            read_byte_or_zero(payload, p_idx),
        );
        p_idx = p_idx.wrapping_add(1);
    }

    Ok(needed)
}

/// Decode and validate one framed SOME/IP header and borrowed payload view (`SomeIp.parse`
/// plus framing, protocol-version, interface-version, and message-type validation).
///
/// # Errors
///
/// * [`CodecError::InputTooShort`] when `input.len() < 16`.
/// * [`CodecError::InvalidLengthField`] when `header.length < 8`.
/// * [`CodecError::PayloadLengthOverflow`] when `(input.len() - 16) + 8 > u32::MAX`.
/// * [`CodecError::LengthFieldMismatch`] when `header.length != (input.len() - 16) + 8`.
/// * [`CodecError::InvalidProtocolVersion`] when `header.protocol_version != 1`.
/// * [`CodecError::InvalidInterfaceVersion`] when `header.interface_version == 0xFF`.
/// * [`CodecError::InvalidMessageType`] when `header.message_type` is not a standard
///   [`MessageType`].
pub fn decode_message(input: &[u8]) -> Result<SomeIpMessage<'_>, CodecError> {
    if input.len() < SOMEIP_HEADER_LEN {
        return Err(CodecError::InputTooShort {
            actual: input.len(),
            minimum: SOMEIP_HEADER_LEN,
        });
    }

    let header = SomeIpHeader {
        service_id: read_be_u16(input, 0),
        method_or_event_id: read_be_u16(input, 2),
        length: read_be_u32(input, 4),
        client_id: read_be_u16(input, 8),
        session_id: read_be_u16(input, 10),
        protocol_version: read_byte_or_zero(input, 12),
        interface_version: read_byte_or_zero(input, 13),
        message_type: read_byte_or_zero(input, 14),
        return_code: read_byte_or_zero(input, 15),
    };
    let tail = match input.get(SOMEIP_HEADER_LEN..) {
        Some(tail) => tail,
        None => {
            return Err(CodecError::InputTooShort {
                actual: input.len(),
                minimum: SOMEIP_HEADER_LEN,
            });
        }
    };
    if header.length < SOMEIP_MIN_LENGTH_FIELD {
        return Err(CodecError::InvalidLengthField(header.length));
    }
    let expected = match checked_wire_length(tail.len()) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    if header.length != expected {
        return Err(CodecError::LengthFieldMismatch {
            declared: header.length,
            expected,
        });
    }
    if header.protocol_version != SOMEIP_PROTOCOL_VERSION {
        return Err(CodecError::InvalidProtocolVersion(header.protocol_version));
    }
    if !is_wire_valid(IdentifierField::Major, u16::from(header.interface_version)) {
        return Err(CodecError::InvalidInterfaceVersion(
            header.interface_version,
        ));
    }
    if header.parsed_message_type().is_none() {
        return Err(CodecError::InvalidMessageType(header.message_type));
    }
    Ok(SomeIpMessage::new(header, tail))
}
