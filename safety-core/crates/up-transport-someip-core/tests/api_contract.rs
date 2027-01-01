// SPDX-License-Identifier: Apache-2.0
//! Compile-time and runtime API contract for `up-transport-someip-core` (C2).
//!
//! Covers all C2 trait/size/signature assertions and runtime invariants R1-R6, R8, R19-R21
//! from `API_CONTRACT_SPEC.md`, plus R3 adversarial regressions for wire-domain constructors,
//! cross-kind header guards, Error+E_OK refusal, contract deployment (`SomeIp.deployed`),
//! unclipped `u128` fault totals, `IdentifierTable` `Debug`, and `Error::source()` chaining.

use core::error::Error;
use core::fmt::{Debug, Display};
use core::hash::Hash;
use core::mem::size_of;
use up_core::platform::u32_to_usize;
use up_core::uri::UUriError;
use up_core::{AuthorityName, EntityId, UCode, UUri};
use up_transport_someip_core::{
    checked_wire_length, collect_table_faults, decode_message, encode_header_into,
    encode_message_into, is_magic_cookie, is_source_valid, is_wire_valid, Carrier, ClientId,
    CodecError, ConnectionId, Direction, FaultSummary, IdentifierField, IdentifierRow,
    IdentifierTable, InstanceId, InterfaceVersion, MappingError, MessageType, ResourceId,
    ResourceKind, ReturnCode, RouteKey, ServiceId, ServiceImage, SessionId, SomeIpError,
    SomeIpHeader, SomeIpMessage, TableError, TableFault, UnitContext, UriMapping,
    CLIENT_MAGIC_COOKIE, SERVER_MAGIC_COOKIE, SOMEIP_HEADER_LEN,
};

macro_rules! assert_impl {
    ($($ty:ty),+ $(,)? => $($bound:tt)+) => {
        const _: () = {
            const fn check<T: $($bound)+>() {}
            $(check::<$ty>();)+
        };
    };
}

macro_rules! assert_not_impl {
    ($($ty:ty),+ $(,)? => $bound:path) => {
        $(const _: () = {
            trait Ambiguous<Tag> {
                fn check() {}
            }
            struct Implemented;
            impl<T: ?Sized> Ambiguous<()> for T {}
            impl<T: ?Sized + $bound> Ambiguous<Implemented> for T {}
            let _ = <$ty as Ambiguous<_>>::check;
        };)+
    };
}

macro_rules! assert_small_copy {
    ($($ty:ty),+ $(,)?) => {
        const _: () = {
            const fn check<T: Copy>() {
                assert!(size_of::<T>() <= 64);
            }
            $(check::<$ty>();)+
        };
    };
}

// ============================================================================
// 1. Compile-time contract
// ============================================================================

assert_small_copy!(
    ServiceId,
    InstanceId,
    InterfaceVersion,
    ResourceId,
    ClientId,
    SessionId,
    ConnectionId,
    IdentifierField,
    ResourceKind,
    MessageType,
    ReturnCode,
    ServiceImage,
    RouteKey,
    SomeIpHeader,
    Carrier,
    Direction,
    UnitContext,
    IdentifierRow,
    TableFault,
    FaultSummary,
    SomeIpMessage<'static>,
);

assert_impl!(
    ServiceId,
    InstanceId,
    InterfaceVersion,
    ResourceId,
    ClientId,
    SessionId,
    ConnectionId,
    ServiceImage,
    RouteKey,
    IdentifierRow,
    ReturnCode
    => Send + Sync + Debug + PartialEq + Eq + Hash + Ord
);

assert_impl!(
    IdentifierField,
    ResourceKind,
    MessageType,
    Carrier,
    Direction,
    UnitContext,
    SomeIpHeader
    => Send + Sync + Debug + PartialEq + Eq + Hash
);

assert_impl!(
    TableFault,
    FaultSummary,
    SomeIpMessage<'static>,
    IdentifierTable<4>,
    UriMapping<4>
    => Send + Sync + Debug + PartialEq + Eq
);

assert_impl!(IdentifierTable<4>, UriMapping<4> => Clone);
assert_not_impl!(IdentifierTable<4>, UriMapping<4> => Copy);
const _: () = assert!(size_of::<UriMapping<4>>() > 64);

assert_impl!(
    TableError,
    MappingError,
    CodecError,
    SomeIpError
    => Send + Sync + Debug + PartialEq + Eq + Display + Error
);
assert_impl!(
    SomeIpError
    => From<TableError> + From<MappingError> + From<CodecError> + From<UUriError>
);

const _: () = {
    assert!(size_of::<TableError>() <= 128);
    assert!(size_of::<MappingError>() <= 128);
    assert!(size_of::<CodecError>() <= 128);
    assert!(size_of::<SomeIpError>() <= 128);
};

// Exact signature witnesses.
const _: () = {
    type DecodeMsgFn = for<'a> fn(&'a [u8]) -> Result<SomeIpMessage<'a>, CodecError>;
    type EncodeMsgFn = fn(&SomeIpHeader, &[u8], &mut [u8]) -> Result<usize, CodecError>;
    type EncodeHdrFn = fn(&SomeIpHeader, &mut [u8; 16]);
    type DeployUriFn = fn(UriMapping<4>, &UUri) -> Result<UriMapping<4>, MappingError>;
    type ToImageFn = fn(&UriMapping<4>, &UUri) -> Result<ServiceImage, MappingError>;
    type ToUriFn = fn(&UriMapping<4>, ServiceImage, &AuthorityName) -> Result<UUri, MappingError>;
    type TryNewImgFn = fn(
        ServiceId,
        InstanceId,
        InterfaceVersion,
        ResourceId,
    ) -> Result<ServiceImage, MappingError>;
    type TryFromPartsFn =
        fn(ServiceId, InterfaceVersion, ResourceId) -> Result<RouteKey, MappingError>;

    let _: DecodeMsgFn = decode_message;
    let _: EncodeMsgFn = encode_message_into;
    let _: EncodeHdrFn = encode_header_into;
    let _: fn(usize) -> Result<u32, CodecError> = checked_wire_length;
    let _: DeployUriFn = UriMapping::<4>::deploy_for_uri;
    let _: ToImageFn = UriMapping::<4>::to_image;
    let _: ToUriFn = UriMapping::<4>::to_uri;
    let _: TryNewImgFn = ServiceImage::try_new;
    let _: TryFromPartsFn = RouteKey::try_from_parts;
    let _: fn(UnitContext, &SomeIpMessage<'_>) -> bool = is_magic_cookie;
};
const _: [u8; 16] = CLIENT_MAGIC_COOKIE;
const _: [u8; 16] = SERVER_MAGIC_COOKIE;

// ============================================================================
// 2. Runtime contract (R1-R6, R8, R19-R21) + Wave-1 blocker regressions
// ============================================================================

/// R1: Every boundary plus one step past it for all five identifier fields, plus wire-domain
/// constructor enforcement on `ServiceImage::try_new` and `RouteKey::try_from_parts`.
#[test]
fn r1_identifier_boundaries() {
    // Service: source 0..=0xFFFE, wire 1..=0xFFFD
    assert!(is_source_valid(IdentifierField::Service, 0x0000));
    assert!(!is_wire_valid(IdentifierField::Service, 0x0000));
    assert!(is_wire_valid(IdentifierField::Service, 0x0001));
    assert!(is_wire_valid(IdentifierField::Service, 0xFFFD));
    assert!(is_source_valid(IdentifierField::Service, 0xFFFE));
    assert!(!is_wire_valid(IdentifierField::Service, 0xFFFE));
    assert!(!is_source_valid(IdentifierField::Service, 0xFFFF));
    assert!(!is_wire_valid(IdentifierField::Service, 0xFFFF));
    assert!(ServiceId::try_new_source(0x0000).is_some());
    assert!(ServiceId::try_new_wire(0x0000).is_none());
    assert!(ServiceId::try_new_wire(0xFFFE).is_none());
    assert!(ServiceId::try_new_source(0xFFFF).is_none());

    // InstanceId: source & wire 1..=0xFFFE
    assert!(!is_source_valid(IdentifierField::InstanceId, 0x0000));
    assert!(!is_wire_valid(IdentifierField::InstanceId, 0x0000));
    assert!(is_wire_valid(IdentifierField::InstanceId, 0x0001));
    assert!(is_wire_valid(IdentifierField::InstanceId, 0xFFFE));
    assert!(!is_source_valid(IdentifierField::InstanceId, 0xFFFF));
    assert!(InstanceId::try_new(0).is_none());
    assert!(InstanceId::try_new(1).is_some());
    assert!(InstanceId::try_new(0xFFFE).is_some());
    assert!(InstanceId::try_new(0xFFFF).is_none());

    // Major: source & wire 0..=0xFE
    assert!(is_wire_valid(IdentifierField::Major, 0x0000));
    assert!(is_wire_valid(IdentifierField::Major, 0x00FE));
    assert!(!is_source_valid(IdentifierField::Major, 0x00FF));
    assert!(!is_wire_valid(IdentifierField::Major, 0x00FF));
    assert!(!is_source_valid(IdentifierField::Major, 0x0100));
    assert!(InterfaceVersion::try_new(0).is_some());
    assert!(InterfaceVersion::try_new(0xFE).is_some());
    assert!(InterfaceVersion::try_new(0xFF).is_none());

    // Method: source 1..=0x7FFF, wire 1..=0x7FFE (0x7FFF has no direct wire image)
    assert!(!is_source_valid(IdentifierField::Method, 0x0000));
    assert!(is_wire_valid(IdentifierField::Method, 0x0001));
    assert!(is_wire_valid(IdentifierField::Method, 0x7FFE));
    assert!(is_source_valid(IdentifierField::Method, 0x7FFF));
    assert!(!is_wire_valid(IdentifierField::Method, 0x7FFF));
    assert!(!is_source_valid(IdentifierField::Method, 0x8000));
    assert!(ResourceId::try_new_method_source(0x7FFF).is_some());
    assert!(ResourceId::try_new_method_wire(0x7FFF).is_none());
    let Some(m) = ResourceId::try_new_method_wire(0x7FFE) else {
        panic!("expected 0x7FFE to be a wire-valid method resource");
    };
    assert_eq!(m.kind(), ResourceKind::Method);
    assert!(m.is_wire_valid());

    // Event: source 0x8000..=0xFFFE, wire 0x8001..=0xFFFE (0x8000 has no direct wire image)
    assert!(!is_source_valid(IdentifierField::Event, 0x7FFF));
    assert!(is_source_valid(IdentifierField::Event, 0x8000));
    assert!(!is_wire_valid(IdentifierField::Event, 0x8000));
    assert!(is_wire_valid(IdentifierField::Event, 0x8001));
    assert!(is_wire_valid(IdentifierField::Event, 0xFFFE));
    assert!(!is_source_valid(IdentifierField::Event, 0xFFFF));
    assert!(ResourceId::try_new_event_source(0x8000).is_some());
    assert!(ResourceId::try_new_event_wire(0x8000).is_none());
    let Some(e) = ResourceId::try_new_event_wire(0x8001) else {
        panic!("expected 0x8001 to be a wire-valid event resource");
    };
    assert_eq!(e.kind(), ResourceKind::Event);
    assert!(e.is_wire_valid());

    // All four source-only reserved values refused one at a time on BOTH ServiceImage::try_new
    // and RouteKey::try_from_parts, with all other fields valid.
    let (
        Some(svc_ok),
        Some(svc_0),
        Some(svc_fffe),
        Some(inst_ok),
        Some(maj_ok),
        Some(meth_ok),
        Some(evt_ok),
        Some(meth_7fff),
        Some(evt_8000),
    ) = (
        ServiceId::try_new_wire(0x1234),
        ServiceId::try_new_source(0x0000),
        ServiceId::try_new_source(0xFFFE),
        InstanceId::try_new(7),
        InterfaceVersion::try_new(0xFE),
        ResourceId::try_new_method_wire(0x0421),
        ResourceId::try_new_event_wire(0x8001),
        ResourceId::try_new_method_source(0x7FFF),
        ResourceId::try_new_event_source(0x8000),
    )
    else {
        panic!("expected all valid boundary identifier parts to construct");
    };

    assert!(!svc_0.is_wire_valid());
    assert!(!svc_fffe.is_wire_valid());
    assert!(svc_ok.is_wire_valid());
    assert!(!meth_7fff.is_wire_valid());
    assert!(!evt_8000.is_wire_valid());

    assert_eq!(
        RouteKey::try_from_parts(svc_0, maj_ok, meth_ok),
        Err(MappingError::NoWireImage {
            field: IdentifierField::Service,
            value: 0x0000,
        })
    );
    assert_eq!(
        RouteKey::try_from_parts(svc_fffe, maj_ok, meth_ok),
        Err(MappingError::NoWireImage {
            field: IdentifierField::Service,
            value: 0xFFFE,
        })
    );
    assert_eq!(
        RouteKey::try_from_parts(svc_ok, maj_ok, meth_7fff),
        Err(MappingError::NoWireImage {
            field: IdentifierField::Method,
            value: 0x7FFF,
        })
    );
    assert_eq!(
        RouteKey::try_from_parts(svc_ok, maj_ok, evt_8000),
        Err(MappingError::NoWireImage {
            field: IdentifierField::Event,
            value: 0x8000,
        })
    );

    assert_eq!(
        ServiceImage::try_new(svc_0, inst_ok, maj_ok, meth_ok),
        Err(MappingError::NoWireImage {
            field: IdentifierField::Service,
            value: 0x0000,
        })
    );
    assert_eq!(
        ServiceImage::try_new(svc_fffe, inst_ok, maj_ok, meth_ok),
        Err(MappingError::NoWireImage {
            field: IdentifierField::Service,
            value: 0xFFFE,
        })
    );
    assert_eq!(
        ServiceImage::try_new(svc_ok, inst_ok, maj_ok, meth_7fff),
        Err(MappingError::NoWireImage {
            field: IdentifierField::Method,
            value: 0x7FFF,
        })
    );
    assert_eq!(
        ServiceImage::try_new(svc_ok, inst_ok, maj_ok, evt_8000),
        Err(MappingError::NoWireImage {
            field: IdentifierField::Event,
            value: 0x8000,
        })
    );

    // Wire-valid parts succeed and project cleanly via route_key().
    let Ok(img) = ServiceImage::try_new(svc_ok, inst_ok, maj_ok, evt_ok) else {
        panic!("expected wire-valid ServiceImage to construct");
    };
    assert_eq!(
        Ok(img.route_key()),
        RouteKey::try_from_parts(svc_ok, maj_ok, evt_ok)
    );
}

/// R2: Tables round-trip declared values, refuse shared source/wire/bad range, report unclipped
/// u128 totals, format Debug without unused ZERO tail slots, and support `with_direct`.
#[test]
fn r2_tables_round_trip_or_refuse() -> Result<(), TableError> {
    let table = IdentifierTable::<4>::try_from_parts(
        IdentifierField::Service,
        &[0x0010, 0x0020],
        &[(0x0000, 0x0030), (0xFFFE, 0x0040)],
    )?;
    for (src, wire) in [
        (0x0000, 0x0030),
        (0xFFFE, 0x0040),
        (0x0010, 0x0010),
        (0x0020, 0x0020),
    ] {
        assert_eq!(table.to_wire(src), Some(wire));
        assert_eq!(table.to_source(wire), Some(src));
    }
    assert_eq!(table.to_wire(0x0099), None);
    assert_eq!(table.to_source(0x0099), None);

    // Custom Debug shows only active rows(), omitting unused ZERO tail slots.
    let sparse = IdentifierTable::<4>::try_from_parts(IdentifierField::Method, &[0x0042], &[])?;
    let dbg = format!("{sparse:?}");
    assert!(dbg.contains("66"));
    assert!(!dbg.contains("source: 0"));

    // Shared source
    assert_eq!(
        IdentifierTable::<4>::try_from_parts(IdentifierField::Method, &[1], &[(1, 2)]),
        Err(TableError::Conflict {
            field: IdentifierField::Method,
            first_fault: TableFault {
                first: IdentifierRow::new(1, 2),
                second: Some(IdentifierRow::new(1, 1)),
            },
            total_faults: 1,
        })
    );

    // Shared wire image
    assert_eq!(
        IdentifierTable::<4>::try_from_parts(IdentifierField::Method, &[2], &[(1, 2)]),
        Err(TableError::Conflict {
            field: IdentifierField::Method,
            first_fault: TableFault {
                first: IdentifierRow::new(1, 2),
                second: Some(IdentifierRow::new(2, 2)),
            },
            total_faults: 1,
        })
    );

    // Bad range does not hide later collision on the same row; second row's range fault also counts.
    let bad0 = IdentifierRow::new(0x7FFF, 0x7FFF);
    let bad1 = IdentifierRow::new(0x0001, 0x7FFF);
    let rows = [bad0, bad1];
    let mut out = [TableFault {
        first: IdentifierRow::ZERO,
        second: None,
    }; 1];
    let summary = collect_table_faults(IdentifierField::Method, &rows, &mut out);
    assert_eq!(summary.written, 1);
    assert_eq!(summary.total, 3u128);
    assert_eq!(
        out.first().copied(),
        Some(TableFault {
            first: bad0,
            second: None,
        })
    );

    // Exact 32-bit threshold counts fit comfortably in u128 without saturation:
    // n = 92_681 => n*(n+1)/2 = 4_294_930_221 <= u32::MAX
    // n = 92_682 => n*(n+1)/2 = 4_295_022_903 > u32::MAX
    let n_fit: u128 = 92_681;
    let n_over: u128 = 92_682;
    assert!(n_fit.wrapping_mul(n_fit.wrapping_add(1)) / 2 <= u128::from(u32::MAX));
    assert_eq!(
        n_over.wrapping_mul(n_over.wrapping_add(1)) / 2,
        4_295_022_903u128
    );

    // with_direct deploys fresh wire-valid values, preserves exceptions, and refuses collisions.
    let base = IdentifierTable::<4>::try_from_parts(IdentifierField::Method, &[1], &[(0x7FFF, 2)])?;
    let with_837 = base.clone().with_direct(837)?;
    assert_eq!(with_837.to_wire(837), Some(837));
    assert_eq!(with_837.to_source(837), Some(837));
    assert_eq!(with_837.to_wire(0x7FFF), Some(2));
    assert_eq!(
        base.clone().with_direct(2),
        Err(TableError::Conflict {
            field: IdentifierField::Method,
            first_fault: TableFault {
                first: IdentifierRow::new(0x7FFF, 2),
                second: Some(IdentifierRow::new(2, 2)),
            },
            total_faults: 1,
        })
    );
    Ok(())
}

/// R3: UUri round-trip preserves authority and recovers original fields (including remapped
/// instance IDs) via inverse translation; `deploy_for_uri` implements `SomeIp.deployed`.
#[test]
fn r3_uuri_round_trip() -> Result<(), SomeIpError> {
    let mapping = UriMapping::<0>::identity();
    for (auth_bytes, svc, inst, maj, res) in [
        (&b""[..], 0x0001u16, 1u16, 0u8, 0x0001u16),
        (&b"ecu-a"[..], 0x1234, 7, 2, 0x7FFE),
        (&b"[2001:db8::1]"[..], 0xFFFD, 0xFFFE, 0xFE, 0x8001),
        (&b"vcu.vin_1"[..], 0x4321, 42, 9, 0xFFFE),
    ] {
        let auth = AuthorityName::from_valid_bytes(auth_bytes)?;
        let uri = UUri::new(auth, EntityId::from_parts(svc, inst), maj, res)?;
        let img = mapping.to_image(&uri)?;
        assert_eq!(img.instance().get(), inst);
        let back = mapping.to_uri(img, uri.authority())?;
        assert_eq!(back, uri);
    }

    // Instance table exception 0x2222 -> 0x4444 translates forward and restores 0x2222 on inverse.
    let inst_tbl = IdentifierTable::<2>::try_from_parts(
        IdentifierField::InstanceId,
        &[],
        &[(0x2222, 0x4444)],
    )?;
    let inst_map = UriMapping::<2>::identity().with_table(inst_tbl)?;
    let inst_uri = UUri::new(
        AuthorityName::from_valid_bytes(b"ecu.local")?,
        EntityId::from_parts(0x1234, 0x2222),
        1,
        0x0001,
    )?;
    let inst_img = inst_map.to_image(&inst_uri)?;
    assert_eq!(inst_img.instance().get(), 0x4444);
    assert_eq!(inst_map.to_uri(inst_img, inst_uri.authority())?, inst_uri);

    // Contract deployment (`SomeIp.deployed`): fresh direct method 801/837/99 and event 32817
    // succeed after `deploy_for_uri`, while closed inventory refuses them and method 2 collides.
    let svc_tbl = IdentifierTable::<4>::try_from_parts(
        IdentifierField::Service,
        &[0x1234],
        &[(0, 1), (0xFFFE, 2)],
    )?;
    let mth_tbl = IdentifierTable::<4>::try_from_parts(
        IdentifierField::Method,
        &[0x0001],
        &[(0x7FFF, 0x0002)],
    )?;
    let evt_tbl = IdentifierTable::<4>::try_from_parts(
        IdentifierField::Event,
        &[0x8001],
        &[(0x8000, 0x8002)],
    )?;
    let mode1 = UriMapping::<4>::identity()
        .with_table(svc_tbl)?
        .with_table(mth_tbl)?
        .with_table(evt_tbl)?;

    let ecu = AuthorityName::from_valid_bytes(b"ecu.local")?;
    for fresh_res in [801u16, 837, 99, 32817] {
        let uri = UUri::new(ecu.clone(), EntityId::from_parts(4660, 7), 254, fresh_res)?;
        assert!(matches!(
            mode1.to_image(&uri),
            Err(MappingError::UnmappedSource { .. })
        ));
        let deployed = mode1.clone().deploy_for_uri(&uri)?;
        let img = deployed.to_image(&uri)?;
        assert_eq!(img.service().get(), 4660);
        assert_eq!(img.instance().get(), 7);
        assert_eq!(img.major().get(), 254);
        assert_eq!(img.resource().get(), fresh_res);
        assert_eq!(deployed.to_uri(img, &ecu)?, uri);
    }

    // Controls: 0x7FFF maps to 2 via exception; method 2 collides with 0x7FFF -> 2.
    let exc_uri = UUri::new(ecu.clone(), EntityId::from_parts(4660, 7), 254, 0x7FFF)?;
    let deployed_exc = mode1.clone().deploy_for_uri(&exc_uri)?;
    let exc_img = deployed_exc.to_image(&exc_uri)?;
    assert_eq!(exc_img.resource().get(), 2);
    assert_eq!(deployed_exc.to_uri(exc_img, &ecu)?, exc_uri);

    let collide_uri = UUri::new(ecu.clone(), EntityId::from_parts(4660, 7), 254, 2)?;
    assert_eq!(
        mode1.clone().deploy_for_uri(&collide_uri),
        Err(MappingError::TableDeployment(TableError::Conflict {
            field: IdentifierField::Method,
            first_fault: TableFault {
                first: IdentifierRow::new(0x7FFF, 2),
                second: Some(IdentifierRow::new(2, 2)),
            },
            total_faults: 1,
        }))
    );

    // Wildcard URI and wildcard authority refused.
    assert_eq!(
        mapping.to_image(&UUri::any()),
        Err(MappingError::NonConcreteUri)
    );
    let sample = mapping.to_image(&UUri::new(
        AuthorityName::empty(),
        EntityId::from_parts(1, 2),
        1,
        1,
    )?)?;
    assert_eq!(
        mapping.to_uri(sample, &AuthorityName::wildcard()),
        Err(MappingError::InvalidAuthority)
    );
    Ok(())
}

/// R4: One fixed 16-byte golden big-endian vector per message type, both directions.
#[test]
fn r4_header_golden_bytes() -> Result<(), CodecError> {
    let cases: [(MessageType, [u8; 16]); 10] = [
        (
            MessageType::Request,
            [
                0x12, 0x34, 0x00, 0x01, 0x00, 0x00, 0x00, 0x08, 0x00, 0xAA, 0x00, 0x01, 0x01, 0x03,
                0x00, 0x00,
            ],
        ),
        (
            MessageType::RequestNoReturn,
            [
                0x12, 0x34, 0x00, 0x02, 0x00, 0x00, 0x00, 0x08, 0x00, 0xAA, 0x00, 0x02, 0x01, 0x03,
                0x01, 0x00,
            ],
        ),
        (
            MessageType::Notification,
            [
                0x12, 0x34, 0x80, 0x01, 0x00, 0x00, 0x00, 0x08, 0x00, 0x00, 0x00, 0x03, 0x01, 0x03,
                0x02, 0x00,
            ],
        ),
        (
            MessageType::Response,
            [
                0x12, 0x34, 0x00, 0x01, 0x00, 0x00, 0x00, 0x08, 0x00, 0xAA, 0x00, 0x01, 0x01, 0x03,
                0x80, 0x00,
            ],
        ),
        (
            MessageType::Error,
            [
                0x12, 0x34, 0x00, 0x01, 0x00, 0x00, 0x00, 0x08, 0x00, 0xAA, 0x00, 0x01, 0x01, 0x03,
                0x81, 0x01,
            ],
        ),
        (
            MessageType::TpRequest,
            [
                0x12, 0x34, 0x00, 0x01, 0x00, 0x00, 0x00, 0x08, 0x00, 0xAA, 0x00, 0x01, 0x01, 0x03,
                0x20, 0x00,
            ],
        ),
        (
            MessageType::TpRequestNoReturn,
            [
                0x12, 0x34, 0x00, 0x02, 0x00, 0x00, 0x00, 0x08, 0x00, 0xAA, 0x00, 0x02, 0x01, 0x03,
                0x21, 0x00,
            ],
        ),
        (
            MessageType::TpNotification,
            [
                0x12, 0x34, 0x80, 0x01, 0x00, 0x00, 0x00, 0x08, 0x00, 0x00, 0x00, 0x03, 0x01, 0x03,
                0x22, 0x00,
            ],
        ),
        (
            MessageType::TpResponse,
            [
                0x12, 0x34, 0x00, 0x01, 0x00, 0x00, 0x00, 0x08, 0x00, 0xAA, 0x00, 0x01, 0x01, 0x03,
                0xA0, 0x00,
            ],
        ),
        (
            MessageType::TpError,
            [
                0x12, 0x34, 0x00, 0x01, 0x00, 0x00, 0x00, 0x08, 0x00, 0xAA, 0x00, 0x01, 0x01, 0x03,
                0xA1, 0x01,
            ],
        ),
    ];

    for (expected_kind, golden) in cases {
        let msg = decode_message(&golden)?;
        assert_eq!(msg.header().parsed_message_type(), Some(expected_kind));
        assert!(msg.body().is_empty());
        let mut reencoded = [0u8; 16];
        encode_header_into(msg.header(), &mut reencoded);
        assert_eq!(reencoded, golden);
    }
    Ok(())
}

/// R5: All-or-nothing encode leaves 0xA5 buffer untouched for every short length 0..needed,
/// and preserves trailing bytes on oversized output buffers.
#[test]
fn r5_encode_is_all_or_nothing() -> Result<(), SomeIpError> {
    let route = RouteKey::method(0x1234, 1, 0x0421)?;
    let payload = b"01234567";
    let header = SomeIpHeader::request(route, ClientId::new(1), SessionId::new(2), payload.len())?;
    let needed = SOMEIP_HEADER_LEN.wrapping_add(payload.len());

    let mut short_len: usize = 0;
    while short_len < needed {
        let mut buf = [0xA5u8; 32];
        let slice = buf.get_mut(..short_len).unwrap_or(&mut []);
        assert_eq!(
            encode_message_into(&header, payload, slice),
            Err(CodecError::OutputTooSmall { needed })
        );
        assert_eq!(buf, [0xA5u8; 32]);
        short_len = short_len.wrapping_add(1);
    }

    // Mismatched declared Length also leaves output untouched.
    let bad_len = header.with_length(8);
    let mut untouched = [0xA5u8; 32];
    assert_eq!(
        encode_message_into(&bad_len, payload, &mut untouched),
        Err(CodecError::LengthFieldMismatch {
            declared: 8,
            expected: 16,
        })
    );
    assert_eq!(untouched, [0xA5u8; 32]);

    // Oversized buffer keeps its 0xA5 tail.
    let mut wide = [0xA5u8; 32];
    let written = encode_message_into(&header, payload, &mut wide)?;
    assert_eq!(written, needed);
    assert_eq!(wide.get(needed..), Some(&[0xA5u8; 8][..]));
    Ok(())
}

/// R6: Magic cookies require exact TCP association, exact direction, empty body, and all 16 bytes.
#[test]
fn r6_cookies_need_exact_context() -> Result<(), CodecError> {
    let tcp = Carrier::Tcp(ConnectionId::new(99));
    let c_msg = decode_message(&CLIENT_MAGIC_COOKIE)?;
    let s_msg = decode_message(&SERVER_MAGIC_COOKIE)?;

    assert!(is_magic_cookie(
        UnitContext::new(tcp, Direction::FromClient),
        &c_msg
    ));
    assert!(!is_magic_cookie(
        UnitContext::new(tcp, Direction::FromServer),
        &c_msg
    ));
    assert!(!is_magic_cookie(
        UnitContext::new(Carrier::Udp, Direction::FromClient),
        &c_msg
    ));
    assert!(!is_magic_cookie(
        UnitContext::new(Carrier::Udp, Direction::FromServer),
        &c_msg
    ));

    assert!(is_magic_cookie(
        UnitContext::new(tcp, Direction::FromServer),
        &s_msg
    ));
    assert!(!is_magic_cookie(
        UnitContext::new(tcp, Direction::FromClient),
        &s_msg
    ));
    assert!(!is_magic_cookie(
        UnitContext::new(Carrier::Udp, Direction::FromServer),
        &s_msg
    ));
    assert!(!is_magic_cookie(
        UnitContext::new(Carrier::Udp, Direction::FromClient),
        &s_msg
    ));

    // Mutate every one of the 16 bytes on both cookies. Header mutations that violate framing,
    // protocol version, interface version, or message type fail closed at decode_message; all
    // other mutations decode cleanly and are rejected by is_magic_cookie.
    for (base, dir) in [
        (CLIENT_MAGIC_COOKIE, Direction::FromClient),
        (SERVER_MAGIC_COOKIE, Direction::FromServer),
    ] {
        let ctx = UnitContext::new(tcp, dir);
        let mut idx: usize = 0;
        while idx < 16 {
            let mut changed = base;
            if let Some(slot) = changed.get_mut(idx) {
                *slot ^= 0x01;
            }
            if let Ok(decoded) = decode_message(&changed) {
                assert!(!is_magic_cookie(ctx, &decoded));
            }
            idx = idx.wrapping_add(1);
        }
    }

    // Directly check is_magic_cookie rejects every field difference even on pre-built headers.
    let base_hdr = *c_msg.header();
    for mutated_hdr in [
        base_hdr.with_service(0xFFFE),
        base_hdr.with_resource(0x0001),
        base_hdr.with_length(9),
        base_hdr.with_client(ClientId::new(0xDEAE)),
        base_hdr.with_session(SessionId::new(0xBEEE)),
        base_hdr.with_protocol_version(2),
        base_hdr.with_major(2),
        base_hdr.with_message_type(0x00),
        base_hdr.with_return_code(ReturnCode::E_NOT_OK),
    ] {
        let msg = SomeIpMessage::new(mutated_hdr, &[]);
        assert!(!is_magic_cookie(
            UnitContext::new(tcp, Direction::FromClient),
            &msg
        ));
    }
    Ok(())
}

/// R8: Length does not wrap at u32::MAX / u32::MAX + 1.
#[test]
fn r8_length_does_not_wrap() {
    let max_payload = u32_to_usize(u32::MAX).wrapping_sub(8);
    assert_eq!(checked_wire_length(0), Ok(8));
    assert_eq!(checked_wire_length(max_payload), Ok(u32::MAX));
    assert_eq!(
        checked_wire_length(max_payload.wrapping_add(1)),
        Err(CodecError::PayloadLengthOverflow)
    );
    assert_eq!(
        checked_wire_length(usize::MAX),
        Err(CodecError::PayloadLengthOverflow)
    );
}

/// R19: Debug hides payload bytes on SomeIpMessage (equal-length payloads print identically).
#[test]
fn r19_debug_hides_bytes() -> Result<(), SomeIpError> {
    let route = RouteKey::method(0x1234, 1, 0x0421)?;
    let header = SomeIpHeader::request(route, ClientId::new(1), SessionId::new(1), 6)?;
    let msg_a = SomeIpMessage::new(header, b"SECRET");
    let msg_b = SomeIpMessage::new(header, b"PUBLIC");

    let compact_a = format!("{msg_a:?}");
    let compact_b = format!("{msg_b:?}");
    assert!(compact_a == compact_b);
    assert!(!compact_a.contains("SECRET"));
    assert!(!compact_b.contains("PUBLIC"));

    let pretty_a = format!("{msg_a:#?}");
    let pretty_b = format!("{msg_b:#?}");
    assert!(pretty_a == pretty_b);
    assert!(!pretty_a.contains("SECRET"));
    Ok(())
}

/// R20: Every error variant displays non-empty text, never prints payload,
/// maps to a non-Ok refusal_code(), and exposes nested `Error::source()` cleanly.
#[test]
fn r20_errors_display_and_refusal_codes() {
    let sample_fault = TableFault {
        first: IdentifierRow::new(1, 1),
        second: None,
    };
    let conflict_err = TableError::Conflict {
        field: IdentifierField::Method,
        first_fault: sample_fault,
        total_faults: 1,
    };
    let all_errors: [SomeIpError; 24] = [
        SomeIpError::from(TableError::CapacityExceeded {
            field: IdentifierField::Service,
            needed: 2,
            capacity: 1,
        }),
        SomeIpError::from(conflict_err),
        SomeIpError::from(MappingError::NonConcreteUri),
        SomeIpError::from(MappingError::InvalidAuthority),
        SomeIpError::from(MappingError::InvalidResource(0)),
        SomeIpError::from(MappingError::DuplicateField(IdentifierField::Event)),
        SomeIpError::from(MappingError::NoWireImage {
            field: IdentifierField::Method,
            value: 0x7FFF,
        }),
        SomeIpError::from(MappingError::UnmappedSource {
            field: IdentifierField::Service,
            value: 0x0010,
        }),
        SomeIpError::from(MappingError::UnmappedWire {
            field: IdentifierField::Service,
            value: 0x0010,
        }),
        SomeIpError::from(MappingError::TableDeployment(conflict_err)),
        SomeIpError::from(MappingError::UriConstruction(UUriError::ZeroInstanceId)),
        SomeIpError::from(CodecError::InputTooShort {
            actual: 3,
            minimum: 16,
        }),
        SomeIpError::from(CodecError::OutputTooSmall { needed: 16 }),
        SomeIpError::from(CodecError::PayloadLengthOverflow),
        SomeIpError::from(CodecError::InvalidLengthField(4)),
        SomeIpError::from(CodecError::LengthFieldMismatch {
            declared: 8,
            expected: 10,
        }),
        SomeIpError::from(CodecError::InvalidProtocolVersion(2)),
        SomeIpError::from(CodecError::InvalidInterfaceVersion(0xFF)),
        SomeIpError::from(CodecError::InvalidMessageType(0x03)),
        SomeIpError::from(CodecError::RouteKindMismatch {
            expected: ResourceKind::Method,
            actual: ResourceKind::Event,
        }),
        SomeIpError::from(CodecError::ZeroRequestSession),
        SomeIpError::from(CodecError::InvalidAnswerMessageType(0x00)),
        SomeIpError::from(CodecError::ZeroErrorReturnCode),
        SomeIpError::from(UUriError::InvalidAuthority),
    ];

    for err in all_errors {
        let text = format!("{err}");
        assert!(!text.is_empty());
        assert_ne!(err.refusal_code().code(), UCode::Ok);
        // Every SomeIpError variant wraps an inner Error accessible via Error::source().
        assert!(err.source().is_some());
    }

    // MappingError::source() exposes TableDeployment and UriConstruction while leaf variants return None.
    assert!(MappingError::TableDeployment(conflict_err)
        .source()
        .is_some());
    assert!(MappingError::UriConstruction(UUriError::ZeroInstanceId)
        .source()
        .is_some());
    assert!(MappingError::NonConcreteUri.source().is_none());
    let cause = UUriError::ZeroInstanceId;
    let wrapped = MappingError::UriConstruction(cause);
    assert_eq!(format!("{wrapped}"), format!("{cause}"));
    let deployed = MappingError::TableDeployment(conflict_err);
    assert_eq!(format!("{deployed}"), format!("{conflict_err}"));
}

/// R21: Extreme inputs (N=0, every input length 0..=32, zero session, crossed route kinds,
/// bad answer types, and Error+E_OK) never panic and refuse with exact typed errors.
#[test]
fn r21_extreme_inputs_do_not_panic() {
    let raw = [0xFFu8; 32];
    let mut len: usize = 0;
    while len <= 32 {
        let slice = raw.get(..len).unwrap_or(&[]);
        let res = decode_message(slice);
        if len < 16 {
            assert_eq!(
                res,
                Err(CodecError::InputTooShort {
                    actual: len,
                    minimum: 16,
                })
            );
        } else {
            let expected = u32::try_from(len - 8).expect("len - 8 fits in u32");
            assert_eq!(
                res,
                Err(CodecError::LengthFieldMismatch {
                    declared: u32::MAX,
                    expected,
                })
            );
        }
        len = len.wrapping_add(1);
    }

    // Crossed method/event routes, zero request session, zero-session event, bad answer types,
    // and Error + E_OK refusal.
    let (Ok(mroute), Ok(eroute)) = (
        RouteKey::method(0x37B2, 0xD1, 0x6A55),
        RouteKey::event(0x37B2, 0xD1, 0x8123),
    ) else {
        panic!("expected valid method and event routes");
    };
    assert_eq!(
        SomeIpHeader::request(eroute, ClientId::new(0x4422), SessionId::new(0x1020), 1),
        Err(CodecError::RouteKindMismatch {
            expected: ResourceKind::Method,
            actual: ResourceKind::Event,
        })
    );
    assert_eq!(
        SomeIpHeader::event(mroute, SessionId::new(9), 1),
        Err(CodecError::RouteKindMismatch {
            expected: ResourceKind::Event,
            actual: ResourceKind::Method,
        })
    );
    // Legal controls: zero-session event and nonzero-session request.
    assert!(SomeIpHeader::event(eroute, SessionId::new(0), 1).is_ok());
    assert_eq!(
        SomeIpHeader::request(mroute, ClientId::new(1), SessionId::new(0), 0),
        Err(CodecError::ZeroRequestSession)
    );
    let Ok(req) = SomeIpHeader::request(mroute, ClientId::new(1), SessionId::new(1), 0) else {
        panic!("expected valid request header");
    };
    assert_eq!(
        SomeIpHeader::answer_to(&req, MessageType::Request, ReturnCode::E_OK, 0),
        Err(CodecError::InvalidAnswerMessageType(0x00))
    );
    assert_eq!(
        SomeIpHeader::answer_to(&req, MessageType::Error, ReturnCode::E_OK, 0),
        Err(CodecError::ZeroErrorReturnCode)
    );
    assert!(SomeIpHeader::answer_to(&req, MessageType::Response, ReturnCode::E_OK, 0).is_ok());
    assert!(SomeIpHeader::answer_to(&req, MessageType::Error, ReturnCode::E_NOT_OK, 0).is_ok());

    // N = 0 empty table and empty collect_table_faults slices.
    let mut empty_out: [TableFault; 0] = [];
    let summary = collect_table_faults(IdentifierField::Service, &[], &mut empty_out);
    assert_eq!(
        summary,
        FaultSummary {
            written: 0,
            total: 0
        }
    );
}

#[test]
fn decode_message_rejects_malformed_frames() {
    let valid_base: [u8; 16] = [
        0x12, 0x34, 0x00, 0x01, 0x00, 0x00, 0x00, 0x08, 0x00, 0xAA, 0x00, 0x01, 0x01, 0x03, 0x00,
        0x00,
    ];
    assert!(decode_message(&valid_base).is_ok());

    // Length < 8 fails closed with InvalidLengthField.
    for bad_len in [0u8, 1, 7] {
        let mut frame = valid_base;
        frame[7] = bad_len;
        assert_eq!(
            decode_message(&frame),
            Err(CodecError::InvalidLengthField(u32::from(bad_len)))
        );
    }

    // Truncated body (declared length > actual body + 8).
    let mut truncated = valid_base;
    truncated[7] = 12;
    assert_eq!(
        decode_message(&truncated),
        Err(CodecError::LengthFieldMismatch {
            declared: 12,
            expected: 8,
        })
    );

    // Trailing garbage (declared length < actual body + 8).
    let mut trailing = [0u8; 20];
    trailing[..16].copy_from_slice(&valid_base);
    trailing[16..20].copy_from_slice(&[0xDE, 0xAD, 0xBE, 0xEF]);
    assert_eq!(
        decode_message(&trailing),
        Err(CodecError::LengthFieldMismatch {
            declared: 8,
            expected: 12,
        })
    );

    // Protocol version != 1 fails closed.
    for bad_proto in [0u8, 2, 0xFF] {
        let mut frame = valid_base;
        frame[12] = bad_proto;
        assert_eq!(
            decode_message(&frame),
            Err(CodecError::InvalidProtocolVersion(bad_proto))
        );
    }

    // Interface version 0xFF (outside wire major domain 0..=0xFE) fails closed.
    let mut bad_major = valid_base;
    bad_major[13] = 0xFF;
    assert_eq!(
        decode_message(&bad_major),
        Err(CodecError::InvalidInterfaceVersion(0xFF))
    );

    // Unrecognized message type fails closed.
    for bad_type in [0x03u8, 0x10, 0x23, 0x40, 0x7F, 0x82, 0xA2, 0xFF] {
        let mut frame = valid_base;
        frame[14] = bad_type;
        assert_eq!(
            decode_message(&frame),
            Err(CodecError::InvalidMessageType(bad_type))
        );
    }
}

#[test]
fn try_from_parts_bounds_capacity_and_equality() -> Result<(), TableError> {
    // Exceptions exceeding N fail immediately before inspecting direct.
    let many_direct = [0x0042u16; 4096];
    let too_many_exc = [(1u16, 1u16), (2u16, 2u16), (3u16, 3u16)];
    assert_eq!(
        IdentifierTable::<2>::try_from_parts(IdentifierField::Method, &many_direct, &too_many_exc),
        Err(TableError::CapacityExceeded {
            field: IdentifierField::Method,
            needed: 3,
            capacity: 2,
        })
    );

    // Large duplicate direct slice collapses cleanly in O(D * N) into N=1.
    let collapsed =
        IdentifierTable::<1>::try_from_parts(IdentifierField::Method, &many_direct, &[])?;
    assert_eq!(collapsed.len(), 1);
    assert_eq!(collapsed.to_wire(0x0042), Some(0x0042));
    assert_eq!(collapsed.to_source(0x0042), Some(0x0042));

    // Distinct direct entries stop immediately upon encountering the (N + 1)-th unique row.
    let distinct_over = [1u16, 2, 3, 4, 5];
    assert_eq!(
        IdentifierTable::<2>::try_from_parts(IdentifierField::Method, &distinct_over, &[]),
        Err(TableError::CapacityExceeded {
            field: IdentifierField::Method,
            needed: 3,
            capacity: 2,
        })
    );

    // PartialEq compares field and active rows.
    let same = IdentifierTable::<1>::try_from_parts(IdentifierField::Method, &[0x0042], &[])?;
    let other_field =
        IdentifierTable::<1>::try_from_parts(IdentifierField::Service, &[0x0042], &[])?;
    assert_eq!(collapsed, same);
    assert_ne!(collapsed, other_field);
    Ok(())
}

#[test]
fn installation_preserves_unrelated_slots_and_refuses_replacement() -> Result<(), SomeIpError> {
    let method =
        IdentifierTable::<1>::try_from_parts(IdentifierField::Method, &[], &[(32767, 77)])?;
    let old = IdentifierTable::<1>::try_from_parts(IdentifierField::Service, &[], &[(0, 17)])?;
    let new = IdentifierTable::<1>::try_from_parts(IdentifierField::Service, &[], &[(0, 18)])?;
    let vacant = UriMapping::identity().with_table(method.clone())?;
    let installed = vacant.clone().with_table(new.clone())?;
    assert_eq!(installed.table(IdentifierField::Service), Some(&new));
    assert_eq!(installed.table(IdentifierField::Method), Some(&method));
    assert_eq!(
        vacant.with_table(old)?.with_table(new),
        Err(MappingError::DuplicateField(IdentifierField::Service))
    );
    Ok(())
}

#[test]
fn constructor_and_deployment_have_distinct_refusal_order() -> Result<(), SomeIpError> {
    let field = IdentifierField::Major;
    let major = IdentifierTable::<1>::try_from_parts(field, &[], &[(253, 17)])?;
    let capacity = TableError::CapacityExceeded {
        field,
        needed: 2,
        capacity: 1,
    };
    assert_eq!(
        IdentifierTable::<1>::try_from_parts(field, &[17, 17], &[(253, 17)]),
        Err(capacity)
    );
    assert_eq!(major.clone().with_direct(18), Err(capacity));
    let conflict = TableError::Conflict {
        field,
        first_fault: TableFault {
            first: IdentifierRow::new(253, 17),
            second: Some(IdentifierRow::new(17, 17)),
        },
        total_faults: 1,
    };
    assert_eq!(major.clone().with_direct(17), Err(conflict));

    let service = IdentifierTable::<1>::try_from_parts(IdentifierField::Service, &[], &[(0, 17)])?;
    let event =
        IdentifierTable::<1>::try_from_parts(IdentifierField::Event, &[], &[(32768, 33860)])?;
    let mapping = UriMapping::identity()
        .with_table(event)?
        .with_table(major)?
        .with_table(service)?;
    let uri = |svc, maj, res| {
        UUri::new(
            AuthorityName::empty(),
            EntityId::from_parts(svc, 9),
            maj,
            res,
        )
    };
    for (res, expected) in [
        (0xFFFF, MappingError::NonConcreteUri),
        (0, MappingError::InvalidResource(0)),
    ] {
        let invalid = uri(1, 17, res)?;
        assert_eq!(mapping.to_image(&invalid), Err(expected));
        assert_eq!(mapping.clone().deploy_for_uri(&invalid), Err(expected));
    }
    // The full service slot is checked before both colliding later slots.
    assert_eq!(
        mapping.clone().deploy_for_uri(&uri(1, 17, 33860)?),
        Err(MappingError::TableDeployment(
            TableError::CapacityExceeded {
                field: IdentifierField::Service,
                needed: 2,
                capacity: 1,
            }
        ))
    );
    assert_eq!(
        mapping.clone().deploy_for_uri(&uri(0, 17, 33860)?),
        Err(MappingError::TableDeployment(conflict))
    );
    assert_eq!(
        mapping.deploy_for_uri(&uri(0, 253, 33860)?),
        Err(MappingError::TableDeployment(TableError::Conflict {
            field: IdentifierField::Event,
            first_fault: TableFault {
                first: IdentifierRow::new(32768, 33860),
                second: Some(IdentifierRow::new(33860, 33860)),
            },
            total_faults: 1,
        }))
    );
    Ok(())
}
