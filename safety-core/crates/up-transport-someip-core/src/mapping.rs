// SPDX-License-Identifier: Apache-2.0
//! Bidirectional `UUri` ↔ `ServiceImage` mapping, contract deployment, and `RouteKey`
//! (`UPProtocol.Spec.Transport.SomeIp` `Image`, `deployed`, `mapped`, `image`).

use crate::error::MappingError;
use crate::ids::{
    is_wire_valid, IdentifierField, InstanceId, InterfaceVersion, ResourceId, ResourceKind,
    ServiceId,
};
use crate::table::IdentifierTable;
use up_core::{AuthorityName, EntityId, UUri};

/// One service instance's discovery identity and SOME/IP wire header identifiers (`SomeIp.Image`).
///
/// Every public constructor verifies that all four identifiers lie inside their stock SOME/IP wire
/// domains (`1..=0xFFFD` service, `1..=0xFFFE` instance, `0..=0xFE` major, `1..=0x7FFE` method or
/// `0x8001..=0xFFFE` event). Private fields prevent bypassing wire-domain validation:
///
/// ```compile_fail,E0451
/// use up_transport_someip_core::{
///     InstanceId, InterfaceVersion, ResourceId, ServiceId, ServiceImage,
/// };
///
/// let _forged = ServiceImage {
///     service: ServiceId::try_new_source(0x0000).unwrap(),
///     instance: InstanceId::try_new(1).unwrap(),
///     major: InterfaceVersion::try_new(1).unwrap(),
///     resource: ResourceId::try_new_method_source(0x7FFF).unwrap(),
/// };
/// ```
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq, Hash, PartialOrd, Ord))]
pub struct ServiceImage {
    service: ServiceId,
    instance: InstanceId,
    major: InterfaceVersion,
    resource: ResourceId,
}

impl ServiceImage {
    /// Validate and assemble a wire-domain [`ServiceImage`] from its four identifier parts.
    ///
    /// # Errors
    ///
    /// Returns [`MappingError::NoWireImage`] when `service`, `instance`, `major`, or `resource`
    /// lies outside its stock SOME/IP wire domain (for example, source-only reserved values
    /// `0x0000`, `0xFFFE`, `0x7FFF`, or `0x8000`).
    pub const fn try_new(
        service: ServiceId,
        instance: InstanceId,
        major: InterfaceVersion,
        resource: ResourceId,
    ) -> Result<Self, MappingError> {
        if !is_wire_valid(IdentifierField::Service, service.get()) {
            return Err(MappingError::NoWireImage {
                field: IdentifierField::Service,
                value: service.get(),
            });
        }
        if !is_wire_valid(IdentifierField::InstanceId, instance.get()) {
            return Err(MappingError::NoWireImage {
                field: IdentifierField::InstanceId,
                value: instance.get(),
            });
        }
        let major_u16 = u16::from_be_bytes([0, major.get()]);
        if !is_wire_valid(IdentifierField::Major, major_u16) {
            return Err(MappingError::NoWireImage {
                field: IdentifierField::Major,
                value: major_u16,
            });
        }
        let res_field = match resource.kind() {
            ResourceKind::Method => IdentifierField::Method,
            ResourceKind::Event => IdentifierField::Event,
        };
        if !is_wire_valid(res_field, resource.get()) {
            return Err(MappingError::NoWireImage {
                field: res_field,
                value: resource.get(),
            });
        }
        Ok(Self {
            service,
            instance,
            major,
            resource,
        })
    }

    /// Wire Service ID (`1..=0xFFFD`).
    pub const fn service(self) -> ServiceId {
        self.service
    }

    /// Discovery Instance ID (`1..=0xFFFE`, never defaulted; translated through any installed
    /// `InstanceId` table or carried directly from `UUri`).
    pub const fn instance(self) -> InstanceId {
        self.instance
    }

    /// Wire Interface Version (`UUri` major version, `0..=0xFE`).
    pub const fn major(self) -> InterfaceVersion {
        self.major
    }

    /// Wire Method (`1..=0x7FFE`) or Event (`0x8001..=0xFFFE`) ID.
    pub const fn resource(self) -> ResourceId {
        self.resource
    }

    /// Extract the on-wire [`RouteKey`] (service, interface version, method/event).
    pub const fn route_key(self) -> RouteKey {
        RouteKey {
            service: self.service,
            major: self.major,
            resource: self.resource,
        }
    }
}

/// On-wire SOME/IP routing key: `(ServiceId, InterfaceVersion, ResourceId)` (excludes discovery
/// `InstanceId`, which is not carried in a SOME/IP message header).
///
/// Every public constructor enforces the stock SOME/IP wire domain on all three fields.
#[must_use]
#[derive(Copy, Clone)]
#[cfg_attr(not(charon), derive(Debug, PartialEq, Eq, Hash, PartialOrd, Ord))]
pub struct RouteKey {
    service: ServiceId,
    major: InterfaceVersion,
    resource: ResourceId,
}

impl RouteKey {
    /// Construct a validated wire [`RouteKey`] for an RPC method.
    ///
    /// # Errors
    ///
    /// Returns [`MappingError::NoWireImage`] when `service`, `major`, or `method_id` lies
    /// outside its stock SOME/IP wire domain.
    pub const fn method(service: u16, major: u8, method_id: u16) -> Result<Self, MappingError> {
        let svc = match ServiceId::try_new_wire(service) {
            Some(val) => val,
            None => {
                return Err(MappingError::NoWireImage {
                    field: IdentifierField::Service,
                    value: service,
                });
            }
        };
        let maj = match InterfaceVersion::try_new(major) {
            Some(val) => val,
            None => {
                return Err(MappingError::NoWireImage {
                    field: IdentifierField::Major,
                    value: u16::from_be_bytes([0, major]),
                });
            }
        };
        let res = match ResourceId::try_new_method_wire(method_id) {
            Some(val) => val,
            None => {
                return Err(MappingError::NoWireImage {
                    field: IdentifierField::Method,
                    value: method_id,
                });
            }
        };
        Ok(Self {
            service: svc,
            major: maj,
            resource: res,
        })
    }

    /// Construct a validated wire [`RouteKey`] for an event/notification.
    ///
    /// # Errors
    ///
    /// Returns [`MappingError::NoWireImage`] when `service`, `major`, or `event_id` lies
    /// outside its stock SOME/IP wire domain.
    pub const fn event(service: u16, major: u8, event_id: u16) -> Result<Self, MappingError> {
        let svc = match ServiceId::try_new_wire(service) {
            Some(val) => val,
            None => {
                return Err(MappingError::NoWireImage {
                    field: IdentifierField::Service,
                    value: service,
                });
            }
        };
        let maj = match InterfaceVersion::try_new(major) {
            Some(val) => val,
            None => {
                return Err(MappingError::NoWireImage {
                    field: IdentifierField::Major,
                    value: u16::from_be_bytes([0, major]),
                });
            }
        };
        let res = match ResourceId::try_new_event_wire(event_id) {
            Some(val) => val,
            None => {
                return Err(MappingError::NoWireImage {
                    field: IdentifierField::Event,
                    value: event_id,
                });
            }
        };
        Ok(Self {
            service: svc,
            major: maj,
            resource: res,
        })
    }

    /// Validate and assemble a wire [`RouteKey`] from typed identifier parts.
    ///
    /// # Errors
    ///
    /// Returns [`MappingError::NoWireImage`] when `service`, `major`, or `resource` lies outside
    /// its stock SOME/IP wire domain (rejecting source-only reserved values `0x0000`, `0xFFFE`,
    /// `0x7FFF`, and `0x8000`).
    pub const fn try_from_parts(
        service: ServiceId,
        major: InterfaceVersion,
        resource: ResourceId,
    ) -> Result<Self, MappingError> {
        if !is_wire_valid(IdentifierField::Service, service.get()) {
            return Err(MappingError::NoWireImage {
                field: IdentifierField::Service,
                value: service.get(),
            });
        }
        let major_u16 = u16::from_be_bytes([0, major.get()]);
        if !is_wire_valid(IdentifierField::Major, major_u16) {
            return Err(MappingError::NoWireImage {
                field: IdentifierField::Major,
                value: major_u16,
            });
        }
        let res_field = match resource.kind() {
            ResourceKind::Method => IdentifierField::Method,
            ResourceKind::Event => IdentifierField::Event,
        };
        if !is_wire_valid(res_field, resource.get()) {
            return Err(MappingError::NoWireImage {
                field: res_field,
                value: resource.get(),
            });
        }
        Ok(Self {
            service,
            major,
            resource,
        })
    }

    /// Wire Service ID (`1..=0xFFFD`).
    pub const fn service(self) -> ServiceId {
        self.service
    }

    /// Wire Interface Version (`0..=0xFE`).
    pub const fn major(self) -> InterfaceVersion {
        self.major
    }

    /// Wire Method (`1..=0x7FFE`) or Event (`0x8001..=0xFFFE`) ID.
    pub const fn resource(self) -> ResourceId {
        self.resource
    }
}

fn deploy_slot<const N: usize>(
    slot: Option<IdentifierTable<N>>,
    value: u16,
) -> Result<Option<IdentifierTable<N>>, MappingError> {
    match slot {
        Some(tbl) => match tbl.with_direct(value) {
            Ok(updated) => Ok(Some(updated)),
            Err(err) => Err(MappingError::TableDeployment(err)),
        },
        None => Ok(None),
    }
}

/// Bidirectional `UUri` ↔ [`ServiceImage`] mapper holding up to five optional per-field
/// [`IdentifierTable`]s of caller-chosen capacity `N`.
///
/// Installed tables act as a closed finite inventory for [`UriMapping::to_image`] and
/// [`UriMapping::to_uri`]. To apply contract-level mandatory direct-use deployment
/// (`SomeIp.deployed`) before forward/inverse translation, call [`UriMapping::deploy_for_uri`]
/// first and retain the returned effective mapping.
///
/// Strictly `!Copy` so large mappings are never silently duplicated on the stack:
///
/// ```compile_fail,E0382
/// use up_transport_someip_core::UriMapping;
///
/// let mapping = UriMapping::<4>::identity();
/// let moved = mapping;
/// let _ = mapping.table(up_transport_someip_core::IdentifierField::Method);
/// let _ = moved;
/// ```
#[must_use]
#[cfg_attr(not(charon), derive(Debug, Clone, PartialEq, Eq))]
pub struct UriMapping<const N: usize> {
    service: Option<IdentifierTable<N>>,
    instance: Option<IdentifierTable<N>>,
    major: Option<IdentifierTable<N>>,
    method: Option<IdentifierTable<N>>,
    event: Option<IdentifierTable<N>>,
}

impl<const N: usize> UriMapping<N> {
    /// Identity mapping with no installed field tables; accepts stock wire-valid identifiers
    /// directly without masking or truncation.
    pub const fn identity() -> Self {
        Self {
            service: None,
            instance: None,
            major: None,
            method: None,
            event: None,
        }
    }

    /// Install a validated [`IdentifierTable`] for its field, refusing duplicate declarations
    /// (`SomeIp.SetupError.duplicateField`).
    ///
    /// # Errors
    ///
    /// Returns [`MappingError::DuplicateField`] if a table was already installed for
    /// `tbl.field()`.
    pub fn with_table(mut self, tbl: IdentifierTable<N>) -> Result<Self, MappingError> {
        let field = tbl.field();
        match field {
            IdentifierField::Service => {
                if self.service.is_some() {
                    return Err(MappingError::DuplicateField(field));
                }
                self.service = Some(tbl);
            }
            IdentifierField::InstanceId => {
                if self.instance.is_some() {
                    return Err(MappingError::DuplicateField(field));
                }
                self.instance = Some(tbl);
            }
            IdentifierField::Major => {
                if self.major.is_some() {
                    return Err(MappingError::DuplicateField(field));
                }
                self.major = Some(tbl);
            }
            IdentifierField::Method => {
                if self.method.is_some() {
                    return Err(MappingError::DuplicateField(field));
                }
                self.method = Some(tbl);
            }
            IdentifierField::Event => {
                if self.event.is_some() {
                    return Err(MappingError::DuplicateField(field));
                }
                self.event = Some(tbl);
            }
        }
        Ok(self)
    }

    /// Prepare the effective deployed mapping for one concrete contract `uri` (`SomeIp.deployed`).
    ///
    /// For each applicable field (`Service`, `InstanceId`, `Major`, and either `Method` or `Event`
    /// according to `uri.resource_id()`), if a table is installed in that slot, merges `uri`'s
    /// field value as a mandatory direct use via [`IdentifierTable::with_direct`] (unless already
    /// bound by an exception or direct row), validating domain bounds, wire-collision freedom,
    /// and table capacity `N`. Retain the returned mapping for both [`UriMapping::to_image`] and
    /// [`UriMapping::to_uri`].
    ///
    /// # Errors
    ///
    /// * [`MappingError::NonConcreteUri`] takes precedence for invalid URIs or any wildcard,
    ///   including resource `0xFFFF`.
    /// * [`MappingError::InvalidResource`] for resource `0` on an otherwise concrete URI.
    /// * [`MappingError::TableDeployment`] for the first failed field in service, instance,
    ///   major, then method or event order. A row conflict precedes capacity in each field.
    pub fn deploy_for_uri(self, uri: &UUri) -> Result<Self, MappingError> {
        if !uri.is_valid() || !uri.is_concrete() {
            return Err(MappingError::NonConcreteUri);
        }
        let raw_res = uri.resource_id();
        let is_method = if uri.is_rpc_method() {
            true
        } else if uri.is_event() {
            false
        } else {
            return Err(MappingError::InvalidResource(raw_res));
        };

        let Self {
            service,
            instance,
            major,
            method,
            event,
        } = self;

        let service = match deploy_slot(service, uri.uentity_type_id()) {
            Ok(slot) => slot,
            Err(err) => return Err(err),
        };
        let instance = match deploy_slot(instance, uri.uentity_instance_id()) {
            Ok(slot) => slot,
            Err(err) => return Err(err),
        };
        let major = match deploy_slot(major, u16::from(uri.uentity_major_version())) {
            Ok(slot) => slot,
            Err(err) => return Err(err),
        };
        let (method, event) = if is_method {
            let method = match deploy_slot(method, raw_res) {
                Ok(slot) => slot,
                Err(err) => return Err(err),
            };
            (method, event)
        } else {
            let event = match deploy_slot(event, raw_res) {
                Ok(slot) => slot,
                Err(err) => return Err(err),
            };
            (method, event)
        };

        Ok(Self {
            service,
            instance,
            major,
            method,
            event,
        })
    }

    /// Inspect the installed table for `field`, if any.
    #[must_use]
    pub const fn table(&self, field: IdentifierField) -> Option<&IdentifierTable<N>> {
        let mut slot = &self.service;
        if matches!(field, IdentifierField::InstanceId) {
            slot = &self.instance;
        }
        if matches!(field, IdentifierField::Major) {
            slot = &self.major;
        }
        if matches!(field, IdentifierField::Method) {
            slot = &self.method;
        }
        if matches!(field, IdentifierField::Event) {
            slot = &self.event;
        }
        match slot {
            Some(tbl) => Some(tbl),
            None => None,
        }
    }

    #[inline(always)]
    fn map_to_wire(&self, field: IdentifierField, value: u16) -> Result<u16, MappingError> {
        match self.table(field) {
            Some(tbl) => match tbl.to_wire(value) {
                Some(wire) => Ok(wire),
                None => Err(MappingError::UnmappedSource { field, value }),
            },
            None => {
                if is_wire_valid(field, value) {
                    Ok(value)
                } else {
                    Err(MappingError::NoWireImage { field, value })
                }
            }
        }
    }

    #[inline(always)]
    fn map_to_source(&self, field: IdentifierField, value: u16) -> Result<u16, MappingError> {
        match self.table(field) {
            Some(tbl) => match tbl.to_source(value) {
                Some(source) => Ok(source),
                None => Err(MappingError::UnmappedWire { field, value }),
            },
            None => {
                if is_wire_valid(field, value) {
                    Ok(value)
                } else {
                    Err(MappingError::NoWireImage { field, value })
                }
            }
        }
    }

    /// Translate a concrete method or event `UUri` to its SOME/IP [`ServiceImage`] over the
    /// currently installed closed-inventory tables (or direct stock wire identity for fields with
    /// no installed table). Call [`UriMapping::deploy_for_uri`] first when applying contract-level
    /// mandatory direct-use deployment (`SomeIp.deployed` / `SomeIp.image`). Never masks, offsets,
    /// or truncates identifiers.
    ///
    /// # Errors
    ///
    /// * [`MappingError::NonConcreteUri`] takes precedence for invalid URIs or any wildcard,
    ///   including resource `0xFFFF`.
    /// * [`MappingError::InvalidResource`] for resource `0` on an otherwise concrete URI.
    /// * [`MappingError::NoWireImage`] or [`MappingError::UnmappedSource`] if any of the four
    ///   identifier fields has no valid wire image in this mapping.
    pub fn to_image(&self, uri: &UUri) -> Result<ServiceImage, MappingError> {
        if !uri.is_valid() || !uri.is_concrete() {
            return Err(MappingError::NonConcreteUri);
        }
        let raw_res = uri.resource_id();
        let res_field = if uri.is_rpc_method() {
            IdentifierField::Method
        } else if uri.is_event() {
            IdentifierField::Event
        } else {
            return Err(MappingError::InvalidResource(raw_res));
        };

        let svc_wire = match self.map_to_wire(IdentifierField::Service, uri.uentity_type_id()) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        let inst_wire =
            match self.map_to_wire(IdentifierField::InstanceId, uri.uentity_instance_id()) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
        let maj_wire = match self.map_to_wire(
            IdentifierField::Major,
            u16::from(uri.uentity_major_version()),
        ) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        let res_wire = match self.map_to_wire(res_field, raw_res) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };

        let svc = match ServiceId::try_new_wire(svc_wire) {
            Some(v) => v,
            None => {
                return Err(MappingError::NoWireImage {
                    field: IdentifierField::Service,
                    value: svc_wire,
                });
            }
        };
        let inst = match InstanceId::try_new(inst_wire) {
            Some(v) => v,
            None => {
                return Err(MappingError::NoWireImage {
                    field: IdentifierField::InstanceId,
                    value: inst_wire,
                });
            }
        };
        let [maj_hi, maj_lo] = maj_wire.to_be_bytes();
        if maj_hi != 0 || maj_lo > 0xFE {
            return Err(MappingError::NoWireImage {
                field: IdentifierField::Major,
                value: maj_wire,
            });
        }
        let maj = match InterfaceVersion::try_new(maj_lo) {
            Some(v) => v,
            None => {
                return Err(MappingError::NoWireImage {
                    field: IdentifierField::Major,
                    value: maj_wire,
                });
            }
        };
        let res = match res_field {
            IdentifierField::Method => match ResourceId::try_new_method_wire(res_wire) {
                Some(v) => v,
                None => {
                    return Err(MappingError::NoWireImage {
                        field: IdentifierField::Method,
                        value: res_wire,
                    });
                }
            },
            _ => match ResourceId::try_new_event_wire(res_wire) {
                Some(v) => v,
                None => {
                    return Err(MappingError::NoWireImage {
                        field: IdentifierField::Event,
                        value: res_wire,
                    });
                }
            },
        };

        Ok(ServiceImage {
            service: svc,
            instance: inst,
            major: maj,
            resource: res,
        })
    }

    /// Translate a SOME/IP [`ServiceImage`] and deployment [`AuthorityName`] back to a validated
    /// concrete `UUri`, preserving `authority` verbatim and recovering the original `UUri`
    /// service, instance, major version, and resource via inverse translation through each
    /// installed field table (or direct wire identity when no table is installed for a field).
    ///
    /// For an image produced by [`UriMapping::to_image`] on the same mapping (including an
    /// effective mapping returned by [`UriMapping::deploy_for_uri`]), round-trip translation
    /// recovers the exact source `UUri` even when an `InstanceId` or other field table remaps
    /// numeric values.
    ///
    /// # Errors
    ///
    /// * [`MappingError::InvalidAuthority`] if `authority` is invalid or is `"*"`.
    /// * [`MappingError::InvalidResource`] if `image.resource()` is `0` or `0xFFFF`.
    /// * [`MappingError::NoWireImage`] or [`MappingError::UnmappedWire`] if any wire field
    ///   cannot be mapped back.
    /// * [`MappingError::UriConstruction`] if `UUri::new` rejects the reconstructed fields.
    pub fn to_uri(
        &self,
        image: ServiceImage,
        authority: &AuthorityName,
    ) -> Result<UUri, MappingError> {
        if !authority.is_valid() || authority.is_wildcard() {
            return Err(MappingError::InvalidAuthority);
        }
        let raw_res = image.resource().get();
        let res_field = if raw_res > 0 && raw_res < 0x8000 {
            IdentifierField::Method
        } else if raw_res >= 0x8000 && raw_res < 0xFFFF {
            IdentifierField::Event
        } else {
            return Err(MappingError::InvalidResource(raw_res));
        };

        let svc_src = match self.map_to_source(IdentifierField::Service, image.service().get()) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        let inst_src = match self.map_to_source(IdentifierField::InstanceId, image.instance().get())
        {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        let maj_src =
            match self.map_to_source(IdentifierField::Major, u16::from(image.major().get())) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
        let res_src = match self.map_to_source(res_field, raw_res) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };

        let [maj_hi, maj_lo] = maj_src.to_be_bytes();
        if maj_hi != 0 || maj_lo > 0xFE {
            return Err(MappingError::NoWireImage {
                field: IdentifierField::Major,
                value: maj_src,
            });
        }

        match UUri::new(
            authority.clone(),
            EntityId::from_parts(svc_src, inst_src),
            maj_lo,
            res_src,
        ) {
            Ok(uri) => Ok(uri),
            Err(err) => Err(MappingError::UriConstruction(err)),
        }
    }
}
