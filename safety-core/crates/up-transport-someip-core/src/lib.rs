// SPDX-License-Identifier: Apache-2.0
//! Allocation-free, pure-Rust SOME/IP core for uProtocol (`UPProtocol.Spec.Transport.SomeIp`).
//!
//! `up-transport-someip-core` is `#![no_std]`, forbids `unsafe` code, and depends
//! only on `up-core` (`default-features = false`) with zero third-party or wire
//! dependencies. It provides:
//!
//! * Typed SOME/IP identifiers and exact source/wire domain bounds ([`ServiceId`],
//!   [`InstanceId`], [`InterfaceVersion`], [`ResourceId`], [`ClientId`], [`SessionId`],
//!   [`ConnectionId`], [`is_source_valid`], [`is_wire_valid`]).
//! * Const-generic identifier translation tables ([`IdentifierTable`]) and
//!   traversal-order fault collection ([`collect_table_faults`]).
//! * Bidirectional `UUri` to [`ServiceImage`] mapping ([`UriMapping`], [`RouteKey`]).
//! * 16-byte big-endian SOME/IP header encoding and zero-copy borrowed decoding
//!   ([`SomeIpHeader`], [`SomeIpMessage`], [`checked_wire_length`],
//!   [`encode_header_into`], [`encode_message_into`], [`decode_message`]).
//! * Exact directional TCP magic cookie recognition ([`CLIENT_MAGIC_COOKIE`],
//!   [`SERVER_MAGIC_COOKIE`], [`is_magic_cookie`]).
//!
//! All error types expose `refusal_code()` and `From` conversions into
//! [`SomeIpError`], and [`IdentifierTable`] implements `PartialEq`/`Eq`
//! unconditionally (including under `--cfg charon`). Outside `--cfg charon`,
//! all public types implement `Debug`, `PartialEq`, and `Eq`, and all errors
//! implement `Display` and `core::error::Error`.
//! [`SomeIpMessage`] redacts payload bytes in `Debug`, printing only the body length.
//!
//! # Quickstart
//!
//! ```
//! use up_core::{AuthorityName, EntityId, UUri};
//! use up_transport_someip_core::{
//!     decode_message, encode_message_into, ClientId, SessionId, SomeIpError, SomeIpHeader,
//!     UriMapping,
//! };
//!
//! let authority = AuthorityName::from_valid_bytes(b"ecu1")?;
//! let uri = UUri::new(authority, EntityId::from_parts(0x1234, 2), 1, 0x0421)?;
//! let mapping = UriMapping::<0>::identity();
//! let image = mapping.to_image(&uri)?;
//! let header = SomeIpHeader::request(
//!     image.route_key(),
//!     ClientId::new(0x0100),
//!     SessionId::new(1),
//!     4,
//! )?;
//! let mut wire = [0u8; 20];
//! let written = encode_message_into(&header, b"ping", &mut wire)?;
//! assert_eq!(written, 20);
//! let decoded = decode_message(&wire[..written])?;
//! assert_eq!(decoded.header(), &header);
//! assert_eq!(decoded.body(), b"ping");
//! assert_eq!(mapping.to_uri(image, uri.authority())?, uri);
//! # Ok::<(), SomeIpError>(())
//! ```
#![no_std]
#![forbid(unsafe_code)]
#![cfg_attr(not(charon), deny(missing_debug_implementations))]

mod cookie;
mod error;
mod header;
mod ids;
mod mapping;
mod table;

pub use cookie::{is_magic_cookie, CLIENT_MAGIC_COOKIE, SERVER_MAGIC_COOKIE};
pub use error::{CodecError, MappingError, SomeIpError, TableError};
pub use header::{
    checked_wire_length, decode_message, encode_header_into, encode_message_into, SomeIpHeader,
    SomeIpMessage, SOMEIP_HEADER_LEN, SOMEIP_MIN_LENGTH_FIELD, SOMEIP_PROTOCOL_VERSION,
};
pub use ids::{
    is_source_valid, is_wire_valid, Carrier, ClientId, ConnectionId, Direction, IdentifierField,
    InstanceId, InterfaceVersion, MessageType, ResourceId, ResourceKind, ReturnCode, ServiceId,
    SessionId, UnitContext,
};
pub use mapping::{RouteKey, ServiceImage, UriMapping};
pub use table::{collect_table_faults, FaultSummary, IdentifierRow, IdentifierTable, TableFault};
