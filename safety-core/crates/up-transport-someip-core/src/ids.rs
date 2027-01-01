// SPDX-License-Identifier: Apache-2.0
//! Typed SOME/IP identifiers, domain predicates, protocol enums, and unit context
//! (`UPProtocol.Spec.Transport.SomeIp` `Field`, `sourceDomain`, `wireDomain`, `Context`).

/// Identifier domain selector (`SomeIp.Field`).
///
/// Identifier fields remain disjoint even when numeric values coincide.
#[must_use]
#[derive(Copy, Clone, PartialEq, Eq)]
#[cfg_attr(not(charon), derive(Debug, Hash))]
pub enum IdentifierField {
    /// SOME/IP Service ID / `UUri` entity type ID.
    Service,
    /// SOME/IP discovery Instance ID / `UUri` entity instance ID.
    InstanceId,
    /// SOME/IP Interface Version / `UUri` major version.
    Major,
    /// SOME/IP Method ID / `UUri` RPC method resource ID (`1..=0x7FFF`).
    Method,
    /// SOME/IP Event ID / `UUri` topic/event resource ID (`0x8000..=0xFFFE`).
    Event,
}

/// Discriminator between RPC method and event resource ranges.
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq, Hash))]
pub enum ResourceKind {
    /// RPC method identifier (`1..=0x7FFF` source, `1..=0x7FFE` wire).
    Method,
    /// Event/topic identifier (`0x8000..=0xFFFE` source, `0x8001..=0xFFFE` wire).
    Event,
}

/// Whether `value` lies in the uProtocol source domain for `field` (`SomeIp.sourceDomain`).
///
/// * `Service`: `0..=0xFFFE` (`value < 0xFFFF`)
/// * `InstanceId`: `1..=0xFFFE` (`0 < value && value < 0xFFFF`)
/// * `Major`: `0..=0xFE` (`value < 0xFF`)
/// * `Method`: `1..=0x7FFF` (`0 < value && value < 0x8000`)
/// * `Event`: `0x8000..=0xFFFE` (`0x8000 <= value && value < 0xFFFF`)
#[must_use]
pub const fn is_source_valid(field: IdentifierField, value: u16) -> bool {
    let mut min = 0x0000u16;
    let mut max = 0xFFFEu16;
    if matches!(field, IdentifierField::InstanceId) {
        min = 0x0001;
    }
    if matches!(field, IdentifierField::Major) {
        max = 0x00FE;
    }
    if matches!(field, IdentifierField::Method) {
        min = 0x0001;
        max = 0x7FFF;
    }
    if matches!(field, IdentifierField::Event) {
        min = 0x8000;
    }
    value >= min && value <= max
}

/// Whether `value` lies in the stock SOME/IP wire domain for `field` (`SomeIp.wireDomain`).
///
/// Excludes reserved SOME/IP identifiers:
/// * `Service`: `1..=0xFFFD` (excludes `0x0000`, `0xFFFE`, `0xFFFF`)
/// * `InstanceId`: `1..=0xFFFE`
/// * `Major`: `0..=0xFE`
/// * `Method`: `1..=0x7FFE` (excludes `0x7FFF`)
/// * `Event`: `0x8001..=0xFFFE` (excludes `0x8000`)
#[must_use]
pub const fn is_wire_valid(field: IdentifierField, value: u16) -> bool {
    let mut min = 0x0001u16;
    let mut max = 0xFFFDu16;
    if matches!(field, IdentifierField::InstanceId) {
        max = 0xFFFE;
    }
    if matches!(field, IdentifierField::Major) {
        min = 0x0000;
        max = 0x00FE;
    }
    if matches!(field, IdentifierField::Method) {
        max = 0x7FFE;
    }
    if matches!(field, IdentifierField::Event) {
        min = 0x8001;
        max = 0xFFFE;
    }
    value >= min && value <= max
}

/// Validated SOME/IP Service ID (`0..=0xFFFE` source, `1..=0xFFFD` wire).
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq, Hash, PartialOrd, Ord))]
pub struct ServiceId {
    raw: u16,
}

impl ServiceId {
    /// Construct a service identifier in the uProtocol source domain (`0..=0xFFFE`).
    #[must_use]
    pub const fn try_new_source(value: u16) -> Option<Self> {
        if is_source_valid(IdentifierField::Service, value) {
            Some(Self { raw: value })
        } else {
            None
        }
    }

    /// Construct a service identifier in the stock SOME/IP wire domain (`1..=0xFFFD`).
    #[must_use]
    pub const fn try_new_wire(value: u16) -> Option<Self> {
        if is_wire_valid(IdentifierField::Service, value) {
            Some(Self { raw: value })
        } else {
            None
        }
    }

    /// True iff this service identifier lies in the stock SOME/IP wire domain (`1..=0xFFFD`).
    #[must_use]
    pub const fn is_wire_valid(self) -> bool {
        is_wire_valid(IdentifierField::Service, self.raw)
    }

    /// The underlying 16-bit identifier.
    #[must_use]
    pub const fn get(self) -> u16 {
        self.raw
    }
}

/// Validated SOME/IP discovery Instance ID (`1..=0xFFFE`).
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq, Hash, PartialOrd, Ord))]
pub struct InstanceId {
    raw: u16,
}

impl InstanceId {
    /// Construct an instance identifier in `1..=0xFFFE`.
    #[must_use]
    pub const fn try_new(value: u16) -> Option<Self> {
        if is_wire_valid(IdentifierField::InstanceId, value) {
            Some(Self { raw: value })
        } else {
            None
        }
    }

    /// The underlying 16-bit identifier.
    #[must_use]
    pub const fn get(self) -> u16 {
        self.raw
    }
}

/// Validated SOME/IP Interface Version / `UUri` major version (`0..=0xFE`).
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq, Hash, PartialOrd, Ord))]
pub struct InterfaceVersion {
    raw: u8,
}

impl InterfaceVersion {
    /// Construct an interface version in `0..=0xFE`.
    #[must_use]
    pub const fn try_new(value: u8) -> Option<Self> {
        if is_wire_valid(IdentifierField::Major, u16::from_be_bytes([0, value])) {
            Some(Self { raw: value })
        } else {
            None
        }
    }

    /// The underlying 8-bit interface version.
    #[must_use]
    pub const fn get(self) -> u8 {
        self.raw
    }
}

/// Validated SOME/IP Method or Event resource identifier.
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq, Hash, PartialOrd, Ord))]
pub struct ResourceId {
    raw: u16,
}

impl ResourceId {
    /// Construct a method identifier in the uProtocol source domain (`1..=0x7FFF`).
    #[must_use]
    pub const fn try_new_method_source(value: u16) -> Option<Self> {
        if is_source_valid(IdentifierField::Method, value) {
            Some(Self { raw: value })
        } else {
            None
        }
    }

    /// Construct a method identifier in the stock SOME/IP wire domain (`1..=0x7FFE`).
    #[must_use]
    pub const fn try_new_method_wire(value: u16) -> Option<Self> {
        if is_wire_valid(IdentifierField::Method, value) {
            Some(Self { raw: value })
        } else {
            None
        }
    }

    /// Construct an event identifier in the uProtocol source domain (`0x8000..=0xFFFE`).
    #[must_use]
    pub const fn try_new_event_source(value: u16) -> Option<Self> {
        if is_source_valid(IdentifierField::Event, value) {
            Some(Self { raw: value })
        } else {
            None
        }
    }

    /// Construct an event identifier in the stock SOME/IP wire domain (`0x8001..=0xFFFE`).
    #[must_use]
    pub const fn try_new_event_wire(value: u16) -> Option<Self> {
        if is_wire_valid(IdentifierField::Event, value) {
            Some(Self { raw: value })
        } else {
            None
        }
    }

    /// Whether this resource is a method (`< 0x8000`) or an event (`>= 0x8000`).
    pub const fn kind(self) -> ResourceKind {
        if self.raw < 0x8000 {
            ResourceKind::Method
        } else {
            ResourceKind::Event
        }
    }

    /// True iff this resource identifier lies in the stock SOME/IP wire domain for its kind
    /// (`1..=0x7FFE` for methods, `0x8001..=0xFFFE` for events).
    #[must_use]
    pub const fn is_wire_valid(self) -> bool {
        match self.kind() {
            ResourceKind::Method => is_wire_valid(IdentifierField::Method, self.raw),
            ResourceKind::Event => is_wire_valid(IdentifierField::Event, self.raw),
        }
    }

    /// The underlying 16-bit resource identifier.
    #[must_use]
    pub const fn get(self) -> u16 {
        self.raw
    }
}

/// SOME/IP 16-bit Client ID (high half of Request ID).
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq, Hash, PartialOrd, Ord))]
pub struct ClientId {
    raw: u16,
}

impl ClientId {
    /// Wrap a 16-bit Client ID.
    pub const fn new(value: u16) -> Self {
        Self { raw: value }
    }

    /// The underlying 16-bit Client ID.
    #[must_use]
    pub const fn get(self) -> u16 {
        self.raw
    }
}

/// SOME/IP 16-bit Session ID (low half of Request ID).
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq, Hash, PartialOrd, Ord))]
pub struct SessionId {
    raw: u16,
}

impl SessionId {
    /// Wrap any 16-bit Session ID (including `0`, permitted on inactive-session events).
    pub const fn new(value: u16) -> Self {
        Self { raw: value }
    }

    /// Construct a nonzero Session ID (`1..=0xFFFF`), required for requests.
    #[must_use]
    pub const fn try_nonzero(value: u16) -> Option<Self> {
        if value != 0 {
            Some(Self { raw: value })
        } else {
            None
        }
    }

    /// True iff this Session ID is zero.
    #[must_use]
    pub const fn is_zero(self) -> bool {
        self.raw == 0
    }

    /// The underlying 16-bit Session ID.
    #[must_use]
    pub const fn get(self) -> u16 {
        self.raw
    }
}

/// Opaque 64-bit identifier of an active TCP transport association.
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq, Hash, PartialOrd, Ord))]
pub struct ConnectionId {
    raw: u64,
}

impl ConnectionId {
    /// Wrap a 64-bit TCP connection identifier.
    pub const fn new(value: u64) -> Self {
        Self { raw: value }
    }

    /// The underlying 64-bit connection identifier.
    #[must_use]
    pub const fn get(self) -> u64 {
        self.raw
    }
}

/// Standard SOME/IP message types (both unsegmented and SOME/IP-TP segmented).
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq, Hash))]
pub enum MessageType {
    /// `0x00`: request expecting a response (`REQUEST`).
    Request,
    /// `0x01`: fire-and-forget request (`REQUEST_NO_RETURN`).
    RequestNoReturn,
    /// `0x02`: event / notification (`NOTIFICATION`).
    Notification,
    /// `0x80`: successful or status response (`RESPONSE`).
    Response,
    /// `0x81`: error response (`ERROR`).
    Error,
    /// `0x20`: SOME/IP-TP segmented request (`TP_REQUEST`).
    TpRequest,
    /// `0x21`: SOME/IP-TP segmented fire-and-forget request (`TP_REQUEST_NO_RETURN`).
    TpRequestNoReturn,
    /// `0x22`: SOME/IP-TP segmented notification (`TP_NOTIFICATION`).
    TpNotification,
    /// `0xA0`: SOME/IP-TP segmented response (`TP_RESPONSE`).
    TpResponse,
    /// `0xA1`: SOME/IP-TP segmented error response (`TP_ERROR`).
    TpError,
}

impl MessageType {
    /// Decode a wire message-type octet into a standard [`MessageType`].
    #[must_use]
    pub const fn from_u8(raw: u8) -> Option<Self> {
        let is_tp = (raw & 0x20) != 0;
        let base = raw & 0xDF;
        if (base & 0x80) == 0 {
            if base == 0x00 {
                if is_tp {
                    Some(Self::TpRequest)
                } else {
                    Some(Self::Request)
                }
            } else if base == 0x01 {
                if is_tp {
                    Some(Self::TpRequestNoReturn)
                } else {
                    Some(Self::RequestNoReturn)
                }
            } else if base == 0x02 {
                if is_tp {
                    Some(Self::TpNotification)
                } else {
                    Some(Self::Notification)
                }
            } else {
                None
            }
        } else if base == 0x80 {
            if is_tp {
                Some(Self::TpResponse)
            } else {
                Some(Self::Response)
            }
        } else if base == 0x81 {
            if is_tp {
                Some(Self::TpError)
            } else {
                Some(Self::Error)
            }
        } else {
            None
        }
    }

    /// The wire octet of this message type.
    #[must_use]
    pub const fn as_u8(self) -> u8 {
        let mut out = 0x00u8;
        if matches!(self, Self::RequestNoReturn) {
            out = 0x01;
        }
        if matches!(self, Self::Notification) {
            out = 0x02;
        }
        if matches!(self, Self::Response) {
            out = 0x80;
        }
        if matches!(self, Self::Error) {
            out = 0x81;
        }
        if matches!(self, Self::TpRequest) {
            out = 0x20;
        }
        if matches!(self, Self::TpRequestNoReturn) {
            out = 0x21;
        }
        if matches!(self, Self::TpNotification) {
            out = 0x22;
        }
        if matches!(self, Self::TpResponse) {
            out = 0xA0;
        }
        if matches!(self, Self::TpError) {
            out = 0xA1;
        }
        out
    }
}

/// SOME/IP 8-bit Return Code with standard AUTOSAR constants.
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq, Hash, PartialOrd, Ord))]
pub struct ReturnCode {
    raw: u8,
}

impl ReturnCode {
    /// `0x00`: no error occurred (`E_OK`).
    pub const E_OK: Self = Self { raw: 0x00 };
    /// `0x01`: unspecified error (`E_NOT_OK`).
    pub const E_NOT_OK: Self = Self { raw: 0x01 };
    /// `0x02`: requested service ID is unknown (`E_UNKNOWN_SERVICE`).
    pub const E_UNKNOWN_SERVICE: Self = Self { raw: 0x02 };
    /// `0x03`: requested method ID is unknown (`E_UNKNOWN_METHOD`).
    pub const E_UNKNOWN_METHOD: Self = Self { raw: 0x03 };
    /// `0x04`: application not running (`E_NOT_READY`).
    pub const E_NOT_READY: Self = Self { raw: 0x04 };
    /// `0x05`: system running service is not reachable (`E_NOT_REACHABLE`).
    pub const E_NOT_REACHABLE: Self = Self { raw: 0x05 };
    /// `0x06`: timeout occurred (`E_TIMEOUT`).
    pub const E_TIMEOUT: Self = Self { raw: 0x06 };
    /// `0x07`: version of SOME/IP protocol not supported (`E_WRONG_PROTOCOL_VERSION`).
    pub const E_WRONG_PROTOCOL_VERSION: Self = Self { raw: 0x07 };
    /// `0x08`: interface version mismatch (`E_WRONG_INTERFACE_VERSION`).
    pub const E_WRONG_INTERFACE_VERSION: Self = Self { raw: 0x08 };
    /// `0x09`: deserialization error (`E_MALFORMED_MESSAGE`).
    pub const E_MALFORMED_MESSAGE: Self = Self { raw: 0x09 };
    /// `0x0A`: unexpected message type received (`E_WRONG_MESSAGE_TYPE`).
    pub const E_WRONG_MESSAGE_TYPE: Self = Self { raw: 0x0A };

    /// Wrap any 8-bit SOME/IP return code (including interface-specific `0x20..=0x3F`).
    pub const fn new(value: u8) -> Self {
        Self { raw: value }
    }

    /// The underlying 8-bit return code.
    #[must_use]
    pub const fn as_u8(self) -> u8 {
        self.raw
    }
}

/// Transport carrier carrying a framed SOME/IP unit (`Context.association`).
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq, Hash))]
pub enum Carrier {
    /// Connectionless UDP datagram (no TCP association).
    Udp,
    /// Connection-oriented TCP association with explicit connection identity.
    Tcp(ConnectionId),
}

/// Direction of an inbound SOME/IP unit for magic-cookie recognition (`Context.fromServer`).
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq, Hash))]
pub enum Direction {
    /// Unit sent by a client to a server (`fromServer = false`).
    FromClient,
    /// Unit sent by a server to a client (`fromServer = true`).
    FromServer,
}

/// Carrier and direction context of one framed SOME/IP unit (`SomeIp.Context`).
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq, Hash))]
pub struct UnitContext {
    /// Whether the unit arrived over UDP or a TCP association.
    pub carrier: Carrier,
    /// Whether the unit arrived from a client or from a server.
    pub direction: Direction,
}

impl UnitContext {
    /// Construct a [`UnitContext`] from its carrier and direction.
    pub const fn new(carrier: Carrier, direction: Direction) -> Self {
        Self { carrier, direction }
    }
}
