// SPDX-License-Identifier: Apache-2.0
//! Bounded typed errors for SOME/IP tables, identifier mapping, and header encoding/decoding.

use crate::ids::{IdentifierField, ResourceKind};
use crate::table::TableFault;
#[cfg(not(charon))]
use core::fmt;
use up_core::UUriError;
#[cfg(not(charon))]
use up_core::{RefusalCode, UCode};

#[cfg(not(charon))]
const fn const_refusal(code: UCode) -> RefusalCode {
    match RefusalCode::from_code(code) {
        Some(refusal) => refusal,
        None => {
            let mut wait: u8 = 0;
            loop {
                wait = wait.wrapping_add(1);
                if wait == 0 {
                    // Unreachable: called only with non-Ok UCode constants at compile time.
                }
            }
        }
    }
}

#[cfg(not(charon))]
const REFUSAL_INVALID_ARGUMENT: RefusalCode = const_refusal(UCode::InvalidArgument);

#[cfg(not(charon))]
const REFUSAL_OUT_OF_RANGE: RefusalCode = const_refusal(UCode::OutOfRange);

#[cfg(not(charon))]
const REFUSAL_RESOURCE_EXHAUSTED: RefusalCode = const_refusal(UCode::ResourceExhausted);

/// Why constructing or deploying an [`IdentifierTable`](crate::IdentifierTable) was refused.
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq))]
pub enum TableError {
    /// Merged direct and exception rows exceed the const-generic capacity `N`.
    CapacityExceeded {
        /// Identifier field of the table being built.
        field: IdentifierField,
        /// Merged row count after deduplicating `direct`, saturated at `usize::MAX`.
        needed: usize,
        /// Const-generic capacity `N` of the table.
        capacity: usize,
    },
    /// At least one row has an out-of-range endpoint or shares a source or wire value.
    Conflict {
        /// Identifier field of the table being built.
        field: IdentifierField,
        /// First fault in canonical Lean `tableFaults` traversal order.
        first_fault: TableFault,
        /// Exact unclipped total fault count across the merged row list.
        total_faults: u128,
    },
}

#[cfg(not(charon))]
impl TableError {
    /// Canonical non-`Ok` uProtocol refusal code for this error.
    pub const fn refusal_code(&self) -> RefusalCode {
        match self {
            Self::CapacityExceeded { .. } => REFUSAL_RESOURCE_EXHAUSTED,
            Self::Conflict { .. } => REFUSAL_INVALID_ARGUMENT,
        }
    }
}

#[cfg(not(charon))]
impl fmt::Display for TableError {
    #[inline]
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.pad(match self {
            Self::CapacityExceeded { .. } => "SOME/IP identifier table capacity exceeded",
            Self::Conflict { .. } => "SOME/IP identifier table contains range or collision fault",
        })
    }
}

#[cfg(not(charon))]
impl core::error::Error for TableError {}

/// Why installing a table, deploying a contract URI, constructing wire keys, or translating
/// between `UUri` and [`ServiceImage`](crate::ServiceImage) was refused.
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq))]
pub enum MappingError {
    /// Input `UUri` is invalid or contains a wildcard component.
    NonConcreteUri,
    /// Supplied authority is invalid or is the wildcard `"*"`.
    InvalidAuthority,
    /// Resource identifier is neither a method (`1..=0x7FFF`) nor an event (`0x8000..=0xFFFE`).
    InvalidResource(u16),
    /// A table was already installed for this identifier field.
    DuplicateField(IdentifierField),
    /// Identifier lies outside the stock SOME/IP wire domain for `field`.
    NoWireImage {
        /// Identifier field whose wire domain rejected `value`.
        field: IdentifierField,
        /// Rejected identifier value.
        value: u16,
    },
    /// With a closed-inventory table installed for `field`, `value` is absent from the declared
    /// source domain.
    UnmappedSource {
        /// Identifier field whose table did not contain `value`.
        field: IdentifierField,
        /// Unmapped source identifier value.
        value: u16,
    },
    /// With a closed-inventory table installed for `field`, `value` is absent from the declared
    /// wire domain.
    UnmappedWire {
        /// Identifier field whose table did not contain wire `value`.
        field: IdentifierField,
        /// Unmapped wire identifier value.
        value: u16,
    },
    /// Deploying a concrete `UUri`'s direct uses into an installed table failed with a range,
    /// collision, or capacity error (`SomeIp.deployed`).
    TableDeployment(TableError),
    /// Reconstructing a validated `UUri` failed in `up-core`.
    UriConstruction(UUriError),
}

#[cfg(not(charon))]
impl MappingError {
    /// Canonical non-`Ok` uProtocol refusal code for this error.
    pub const fn refusal_code(&self) -> RefusalCode {
        match self {
            Self::NoWireImage { .. } | Self::UnmappedSource { .. } | Self::UnmappedWire { .. } => {
                REFUSAL_OUT_OF_RANGE
            }
            Self::TableDeployment(err) => err.refusal_code(),
            Self::NonConcreteUri
            | Self::InvalidAuthority
            | Self::InvalidResource(_)
            | Self::DuplicateField(_)
            | Self::UriConstruction(_) => REFUSAL_INVALID_ARGUMENT,
        }
    }
}

#[cfg(not(charon))]
impl fmt::Display for MappingError {
    #[inline]
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.pad(match self {
            Self::NonConcreteUri => "UUri is invalid or contains a wildcard component",
            Self::InvalidAuthority => "authority is invalid or is a wildcard",
            Self::InvalidResource(_) => "resource identifier is neither a method nor an event",
            Self::DuplicateField(_) => "duplicate identifier table for SOME/IP field",
            Self::NoWireImage { .. } => "identifier has no direct stock SOME/IP wire image",
            Self::UnmappedSource { .. } => "source identifier is not declared in translation table",
            Self::UnmappedWire { .. } => "wire identifier is not declared in translation table",
            Self::TableDeployment(err) => return err.fmt(f),
            Self::UriConstruction(err) => return err.fmt(f),
        })
    }
}

#[cfg(not(charon))]
impl core::error::Error for MappingError {
    #[inline]
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            Self::TableDeployment(err) => Some(err),
            Self::UriConstruction(err) => Some(err),
            Self::NonConcreteUri
            | Self::InvalidAuthority
            | Self::InvalidResource(_)
            | Self::DuplicateField(_)
            | Self::NoWireImage { .. }
            | Self::UnmappedSource { .. }
            | Self::UnmappedWire { .. } => None,
        }
    }
}

/// Why encoding or decoding a SOME/IP header or framed message was refused.
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq))]
pub enum CodecError {
    /// Input buffer is shorter than the 16-byte fixed SOME/IP header.
    InputTooShort {
        /// Actual byte length of the input slice.
        actual: usize,
        /// Minimum required header byte length (`16`).
        minimum: usize,
    },
    /// Caller output buffer cannot hold the 16-byte header plus payload.
    OutputTooSmall {
        /// Required output buffer length in bytes (`16 + payload.len()`).
        needed: usize,
    },
    /// `payload_len + 8` does not fit in a 32-bit SOME/IP Length field.
    PayloadLengthOverflow,
    /// Header `length` field disagrees with `payload.len() + 8`.
    LengthFieldMismatch {
        /// Declared `length` field inside the header.
        declared: u32,
        /// Expected `length` field (`payload.len() + 8`).
        expected: u32,
    },
    /// Outbound request/event constructor received a [`RouteKey`](crate::RouteKey) of the opposite
    /// resource kind (e.g., an event key for a request or a method key for a notification).
    RouteKindMismatch {
        /// Resource kind required by the header constructor.
        expected: ResourceKind,
        /// Resource kind carried by the supplied [`RouteKey`](crate::RouteKey).
        actual: ResourceKind,
    },
    /// Request header attempted to use forbidden Session ID `0`.
    ZeroRequestSession,
    /// Answer header constructor received a message type other than `Response` or `Error`.
    InvalidAnswerMessageType(u8),
    /// `ERROR` (`0x81`) answer header attempted to use `ReturnCode::E_OK` (`0x00`), forbidden by
    /// `SomeIp.answerSlot` (`error_zero_refused`).
    ZeroErrorReturnCode,
}

#[cfg(not(charon))]
impl CodecError {
    /// Canonical non-`Ok` uProtocol refusal code for this error.
    pub const fn refusal_code(&self) -> RefusalCode {
        match self {
            Self::OutputTooSmall { .. } => REFUSAL_RESOURCE_EXHAUSTED,
            Self::PayloadLengthOverflow => REFUSAL_OUT_OF_RANGE,
            Self::InputTooShort { .. }
            | Self::LengthFieldMismatch { .. }
            | Self::RouteKindMismatch { .. }
            | Self::ZeroRequestSession
            | Self::InvalidAnswerMessageType(_)
            | Self::ZeroErrorReturnCode => REFUSAL_INVALID_ARGUMENT,
        }
    }
}

#[cfg(not(charon))]
impl fmt::Display for CodecError {
    #[inline]
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.pad(match self {
            Self::InputTooShort { .. } => "SOME/IP input is shorter than the 16-byte header",
            Self::OutputTooSmall { .. } => "SOME/IP output buffer is too small",
            Self::PayloadLengthOverflow => "SOME/IP payload length overflows 32-bit Length field",
            Self::LengthFieldMismatch { .. } => "SOME/IP header Length disagrees with payload size",
            Self::RouteKindMismatch { .. } => {
                "SOME/IP route resource kind disagrees with outbound message type"
            }
            Self::ZeroRequestSession => "SOME/IP request Session ID must be nonzero",
            Self::InvalidAnswerMessageType(_) => "SOME/IP answer must be Response or Error",
            Self::ZeroErrorReturnCode => "SOME/IP ERROR answer must not use ReturnCode::E_OK",
        })
    }
}

#[cfg(not(charon))]
impl core::error::Error for CodecError {}

/// Umbrella error for composing `?` across `up-transport-someip-core` and `up-core` in `#![no_std]`.
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq))]
pub enum SomeIpError {
    /// Identifier translation table construction error.
    Table(TableError),
    /// Bidirectional `UUri` ↔ `ServiceImage` mapping error.
    Mapping(MappingError),
    /// Header/message encoding or decoding error.
    Codec(CodecError),
    /// Underlying `up-core` URI error.
    Uri(UUriError),
}

#[cfg(not(charon))]
impl SomeIpError {
    /// Canonical non-`Ok` uProtocol refusal code for this error.
    pub const fn refusal_code(&self) -> RefusalCode {
        match self {
            Self::Table(err) => err.refusal_code(),
            Self::Mapping(err) => err.refusal_code(),
            Self::Codec(err) => err.refusal_code(),
            Self::Uri(_) => REFUSAL_INVALID_ARGUMENT,
        }
    }
}

#[cfg(not(charon))]
impl From<TableError> for SomeIpError {
    fn from(err: TableError) -> Self {
        Self::Table(err)
    }
}

#[cfg(not(charon))]
impl From<MappingError> for SomeIpError {
    fn from(err: MappingError) -> Self {
        Self::Mapping(err)
    }
}

#[cfg(not(charon))]
impl From<CodecError> for SomeIpError {
    fn from(err: CodecError) -> Self {
        Self::Codec(err)
    }
}

#[cfg(not(charon))]
impl From<UUriError> for SomeIpError {
    fn from(err: UUriError) -> Self {
        Self::Uri(err)
    }
}

#[cfg(not(charon))]
impl fmt::Display for SomeIpError {
    #[inline]
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Table(err) => err.fmt(f),
            Self::Mapping(err) => err.fmt(f),
            Self::Codec(err) => err.fmt(f),
            Self::Uri(err) => err.fmt(f),
        }
    }
}

#[cfg(not(charon))]
impl core::error::Error for SomeIpError {
    #[inline]
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            Self::Table(err) => Some(err),
            Self::Mapping(err) => Some(err),
            Self::Codec(err) => Some(err),
            Self::Uri(err) => Some(err),
        }
    }
}
