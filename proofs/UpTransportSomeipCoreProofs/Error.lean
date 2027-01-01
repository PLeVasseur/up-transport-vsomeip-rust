-- SPDX-License-Identifier: Apache-2.0
import UpTransportSomeipCoreProofs.Common

/-!
# Error refusal-code and `From` conversion proofs

Refines every extracted `error::*::refusal_code` method and `From<*> for SomeIpError`
conversion against live `UPProtocol.Spec.Basics.Status.refusal?`.
-/

open Aeneas Aeneas.Std Result
open UpTransportSomeipCore

namespace UpTransportSomeipCoreProofs

/-- Expected canonical non-`Ok` `UPProtocol.UCode` for a `TableError`. -/
def tableErrorCode : error.TableError → UPProtocol.UCode
  | .CapacityExceeded _ _ _ => .resourceExhausted
  | .Conflict _ _ _ => .invalidArgument

/-- Expected canonical non-`Ok` `UPProtocol.UCode` for a `MappingError`. -/
def mappingErrorCode : error.MappingError → UPProtocol.UCode
  | .NoWireImage _ _ | .UnmappedSource _ _ | .UnmappedWire _ _ => .outOfRange
  | .TableDeployment err => tableErrorCode err
  | .NonConcreteUri | .InvalidAuthority | .InvalidResource _
  | .DuplicateField _ | .UriConstruction _ => .invalidArgument

/-- Expected canonical non-`Ok` `UPProtocol.UCode` for a `CodecError`. -/
def codecErrorCode : error.CodecError → UPProtocol.UCode
  | .OutputTooSmall _ => .resourceExhausted
  | .PayloadLengthOverflow => .outOfRange
  | .InputTooShort _ _ | .InvalidLengthField _ | .LengthFieldMismatch _ _
  | .InvalidProtocolVersion _ | .InvalidInterfaceVersion _ | .InvalidMessageType _
  | .RouteKindMismatch _ _ | .ZeroRequestSession | .InvalidAnswerMessageType _
  | .ZeroErrorReturnCode => .invalidArgument

/-- Expected canonical non-`Ok` `UPProtocol.UCode` for a `SomeIpError`. -/
def someIpErrorCode : error.SomeIpError → UPProtocol.UCode
  | .Table err => tableErrorCode err
  | .Mapping err => mappingErrorCode err
  | .Codec err => codecErrorCode err
  | .Uri _ => .invalidArgument

/-- `error::TableError::refusal_code` produces a non-`Ok` `UPProtocol.Basics.RefusalCode`
    matching `tableErrorCode`. -/
theorem table_error_refusal_code_refines (err : error.TableError) :
    ∃ r, error.TableError.impl.refusal_code err = ok r ∧
      absUCode r.refused_code = tableErrorCode err ∧
      absRefusal? r = UPProtocol.Basics.refusal? (tableErrorCode err) ∧
      (absRefusal? r).isSome = true := by
  cases err <;>
    exact ⟨_, rfl,
      by simp [absUCode, tableErrorCode,
        up_core.status.RefusalCode.impl.RESOURCE_EXHAUSTED,
        up_core.status.RefusalCode.impl.INVALID_ARGUMENT],
      by simp [absRefusal?, absUCode, tableErrorCode,
        up_core.status.RefusalCode.impl.RESOURCE_EXHAUSTED,
        up_core.status.RefusalCode.impl.INVALID_ARGUMENT],
      by simp [absRefusal?, absUCode, up_core.status.RefusalCode.impl.RESOURCE_EXHAUSTED,
        up_core.status.RefusalCode.impl.INVALID_ARGUMENT, UPProtocol.Basics.refusal?]⟩

/-- `error::MappingError::refusal_code` produces a non-`Ok` `UPProtocol.Basics.RefusalCode`
    matching `mappingErrorCode`. -/
theorem mapping_error_refusal_code_refines (err : error.MappingError) :
    ∃ r, error.MappingError.impl.refusal_code err = ok r ∧
      absUCode r.refused_code = mappingErrorCode err ∧
      absRefusal? r = UPProtocol.Basics.refusal? (mappingErrorCode err) ∧
      (absRefusal? r).isSome = true := by
  cases err with
  | TableDeployment te =>
    simpa [error.MappingError.impl.refusal_code, mappingErrorCode] using
      table_error_refusal_code_refines te
  | NonConcreteUri | InvalidAuthority | InvalidResource _ | DuplicateField _
  | NoWireImage _ _ | UnmappedSource _ _ | UnmappedWire _ _ | UriConstruction _ =>
    exact ⟨_, rfl,
      by simp [absUCode, mappingErrorCode,
        up_core.status.RefusalCode.impl.OUT_OF_RANGE,
        up_core.status.RefusalCode.impl.INVALID_ARGUMENT],
      by simp [absRefusal?, absUCode, mappingErrorCode,
        up_core.status.RefusalCode.impl.OUT_OF_RANGE,
        up_core.status.RefusalCode.impl.INVALID_ARGUMENT],
      by simp [absRefusal?, absUCode, up_core.status.RefusalCode.impl.OUT_OF_RANGE,
        up_core.status.RefusalCode.impl.INVALID_ARGUMENT, UPProtocol.Basics.refusal?]⟩

/-- `error::CodecError::refusal_code` produces a non-`Ok` `UPProtocol.Basics.RefusalCode`
    matching `codecErrorCode`. -/
theorem codec_error_refusal_code_refines (err : error.CodecError) :
    ∃ r, error.CodecError.impl.refusal_code err = ok r ∧
      absUCode r.refused_code = codecErrorCode err ∧
      absRefusal? r = UPProtocol.Basics.refusal? (codecErrorCode err) ∧
      (absRefusal? r).isSome = true := by
  cases err <;>
    exact ⟨_, rfl,
      by simp [absUCode, codecErrorCode,
        up_core.status.RefusalCode.impl.RESOURCE_EXHAUSTED,
        up_core.status.RefusalCode.impl.OUT_OF_RANGE,
        up_core.status.RefusalCode.impl.INVALID_ARGUMENT],
      by simp [absRefusal?, absUCode, codecErrorCode,
        up_core.status.RefusalCode.impl.RESOURCE_EXHAUSTED,
        up_core.status.RefusalCode.impl.OUT_OF_RANGE,
        up_core.status.RefusalCode.impl.INVALID_ARGUMENT],
      by simp [absRefusal?, absUCode, up_core.status.RefusalCode.impl.RESOURCE_EXHAUSTED,
        up_core.status.RefusalCode.impl.OUT_OF_RANGE,
        up_core.status.RefusalCode.impl.INVALID_ARGUMENT, UPProtocol.Basics.refusal?]⟩

/-- `error::SomeIpError::refusal_code` produces a non-`Ok` `UPProtocol.Basics.RefusalCode`
    matching `someIpErrorCode` (including `UUriError::refusal_code`). -/
theorem someip_error_refusal_code_refines (err : error.SomeIpError) :
    ∃ r, error.SomeIpError.impl.refusal_code err = ok r ∧
      absUCode r.refused_code = someIpErrorCode err ∧
      absRefusal? r = UPProtocol.Basics.refusal? (someIpErrorCode err) ∧
      (absRefusal? r).isSome = true := by
  cases err with
  | Table te =>
    simpa [error.SomeIpError.impl.refusal_code, someIpErrorCode] using
      table_error_refusal_code_refines te
  | Mapping me =>
    simpa [error.SomeIpError.impl.refusal_code, someIpErrorCode] using
      mapping_error_refusal_code_refines me
  | Codec ce =>
    simpa [error.SomeIpError.impl.refusal_code, someIpErrorCode] using
      codec_error_refusal_code_refines ce
  | Uri ue =>
    refine ⟨up_core.status.RefusalCode.impl.INVALID_ARGUMENT, ?_, ?_, ?_, ?_⟩
    · simp [error.SomeIpError.impl.refusal_code, up_core.uri.UUriError.impl.refusal_code]
    · simp [absUCode, someIpErrorCode, up_core.status.RefusalCode.impl.INVALID_ARGUMENT]
    · simp [absRefusal?, absUCode, someIpErrorCode,
        up_core.status.RefusalCode.impl.INVALID_ARGUMENT]
    · simp [absRefusal?, absUCode, up_core.status.RefusalCode.impl.INVALID_ARGUMENT,
        UPProtocol.Basics.refusal?]

/-- `From<TableError> for SomeIpError` wraps the table error and preserves its spec refusal code. -/
theorem someip_error_from_table_refines (err : error.TableError) :
    ∃ se, error.SomeIpError.Insts.CoreConvertFromTableError.from err = ok se ∧
      se = .Table err ∧
      UPProtocol.Basics.refusal? (someIpErrorCode se) =
        UPProtocol.Basics.refusal? (tableErrorCode err) := by
  exact ⟨.Table err, rfl, rfl, rfl⟩

/-- `From<MappingError> for SomeIpError` wraps the mapping error and preserves its spec refusal code. -/
theorem someip_error_from_mapping_refines (err : error.MappingError) :
    ∃ se, error.SomeIpError.Insts.CoreConvertFromMappingError.from err = ok se ∧
      se = .Mapping err ∧
      UPProtocol.Basics.refusal? (someIpErrorCode se) =
        UPProtocol.Basics.refusal? (mappingErrorCode err) := by
  exact ⟨.Mapping err, rfl, rfl, rfl⟩

/-- `From<CodecError> for SomeIpError` wraps the codec error and preserves its spec refusal code. -/
theorem someip_error_from_codec_refines (err : error.CodecError) :
    ∃ se, error.SomeIpError.Insts.CoreConvertFromCodecError.from err = ok se ∧
      se = .Codec err ∧
      UPProtocol.Basics.refusal? (someIpErrorCode se) =
        UPProtocol.Basics.refusal? (codecErrorCode err) := by
  exact ⟨.Codec err, rfl, rfl, rfl⟩

/-- `From<UUriError> for SomeIpError` wraps the URI error with `UCode.invalidArgument` refusal. -/
theorem someip_error_from_uuri_refines (err : up_core.uri.UUriError) :
    ∃ se, error.SomeIpError.Insts.CoreConvertFromUUriError.from err = ok se ∧
      se = .Uri err ∧
      UPProtocol.Basics.refusal? (someIpErrorCode se) =
        UPProtocol.Basics.refusal? .invalidArgument := by
  exact ⟨.Uri err, rfl, rfl, rfl⟩

end UpTransportSomeipCoreProofs
