-- SPDX-License-Identifier: Apache-2.0
import UpTransportSomeipCoreProofs.Common
import UpTransportSomeipCoreProofs.Error
import UpTransportSomeipCoreProofs.Ids
import UpTransportSomeipCoreProofs.Cookie
import UpTransportSomeipCoreProofs.Header
import UpTransportSomeipCoreProofs.Table
import UpTransportSomeipCoreProofs.Mapping

/-!
# Concrete closed witnesses for `up-transport-someip-core`

Every witness is a closed theorem (0 binders) applying its public refinement theorem to
concrete arguments. Companion regression lemmas also test refusal predicates directly.
-/

open Aeneas Aeneas.Std Result
open UPProtocol.Transport
open UpTransportSomeipCore
open UpTransportSomeipCoreProofs

namespace UpTransportSomeipCoreProofs.Witness

private def sampleEp : SomeIp.Endpoint := { host := "127.0.0.1", port := 30490 }

private def sampleHdr : header.SomeIpHeader :=
  { service_id := 4660#u16
    method_or_event_id := 1#u16
    length := 8#u32
    client_id := 16#u16
    session_id := 1#u16
    protocol_version := 1#u8
    interface_version := 1#u8
    message_type := 0#u8
    return_code := 0#u8 }

private def sampleMethodRoute : mapping.RouteKey :=
  { service := { raw := 4660#u16 }
    major := { raw := 1#u8 }
    resource := { raw := 1#u16 } }

private theorem sampleMethodRoute_wf : RouteKeyWf sampleMethodRoute := by
  refine ⟨by decide, by decide, Or.inl (by decide)⟩

private def sampleEventRoute : mapping.RouteKey :=
  { service := { raw := 4660#u16 }
    major := { raw := 1#u8 }
    resource := { raw := 32769#u16 } }

private theorem sampleEventRoute_wf : RouteKeyWf sampleEventRoute := by
  refine ⟨by decide, by decide, Or.inr (by decide)⟩

private def sampleEmptySlice : Slice U8 :=
  Array.to_slice (Std.Array.empty U8)

private def sampleRowSlice : Slice table.IdentifierRow :=
  Array.to_slice (Std.Array.empty table.IdentifierRow)

private def sampleFaultSlice : Slice table.TableFault :=
  Array.to_slice (Std.Array.empty table.TableFault)

private def sampleEmptyU16Slice : Slice U16 :=
  Array.to_slice (Std.Array.empty U16)

private def sampleEmptyPairSlice : Slice (U16 × U16) :=
  Array.to_slice (Std.Array.empty (U16 × U16))

private def sampleEmptyTable : table.IdentifierTable 4#usize :=
  { field := .Method
    rows := Array.repeat 4#usize table.IdentifierRow.impl.ZERO
    len := 0#usize }

private theorem sampleEmptyTable_wf : TableWf sampleEmptyTable := by
  refine ⟨by decide, ?_⟩
  simp [sampleEmptyTable, SomeIp.conflict, SomeIp.tableFaults]

private def sampleIdMap : mapping.UriMapping 4#usize :=
  { service := none, «instance» := none, major := none, method := none, event := none }

private theorem sampleIdMap_wf : MappingWf sampleIdMap :=
  ⟨(by intro t h; cases h), (by intro t h; cases h), (by intro t h; cases h),
   (by intro t h; cases h), (by intro t h; cases h)⟩

private def sampleAuth : up_core.uri.AuthorityName :=
  { octets := Array.repeat 128#usize 0#u8
    byte_len := 0#u8 }

private theorem sampleAuth_valid :
    up_core.uri.authority.AuthorityName.impl.is_valid sampleAuth = ok true := by
  unfold up_core.uri.authority.AuthorityName.impl.is_valid sampleAuth
  have hcast : (UScalar.cast .Usize 0#u8) = 0#usize := by
    apply UScalar.eq_of_val_eq; scalar_tac
  simp [lift, bind_ok, hcast, up_core.uri.MAX_AUTHORITY_LEN]

private theorem sampleAuth_not_wild :
    up_core.uri.authority.AuthorityName.impl.is_wildcard sampleAuth = ok false := by
  unfold up_core.uri.authority.AuthorityName.impl.is_wildcard sampleAuth
  simp

private def sampleUri : up_core.uri.UUri :=
  { authority_field := sampleAuth
    entity_field := { packed := 65537#u32 }
    major_field := 1#u8
    resource_field := 1#u16 }

private theorem sampleUri_valid :
    up_core.uri.UUri.impl.is_valid sampleUri = ok true := by
  unfold up_core.uri.UUri.impl.is_valid sampleUri
  rw [sampleAuth_valid]
  simp only [bind_ok, ↓reduceIte, up_core.uri.EntityId.impl.is_valid,
    up_core.uri.EntityId.impl.instance_id, lift]
  congr 1

private theorem sampleUri_concrete :
    up_core.uri.UUri.impl.is_concrete sampleUri = ok true := by
  unfold up_core.uri.UUri.impl.is_concrete up_core.uri.UUri.impl.is_wildcard
    up_core.uri.UUri.impl.has_wildcard_authority up_core.uri.UUri.impl.has_wildcard_entity_type
    up_core.uri.UUri.impl.has_wildcard_entity_instance up_core.uri.UUri.impl.has_wildcard_version
    up_core.uri.UUri.impl.has_wildcard_resource_id sampleUri
  rw [sampleAuth_not_wild]
  simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, up_core.uri.EntityId.impl.has_wildcard_type,
    up_core.uri.EntityId.impl.has_wildcard_instance, up_core.uri.EntityId.impl.type_id,
    up_core.uri.EntityId.impl.instance_id, up_core.uri.WILDCARD_ENTITY_TYPE_ID,
    up_core.uri.WILDCARD_ENTITY_INSTANCE_ID, up_core.uri.WILDCARD_VERSION_MAJOR,
    up_core.uri.WILDCARD_RESOURCE_ID, lift]
  have h1 : (UScalar.cast .U16 (65537#u32 &&& 65535#u32) = 65535#u16) = false := by decide
  have h2 : (UScalar.cast .U16 (core.num.U32.wrapping_shr 65537#u32 16#u32) = 65535#u16) = false := by decide
  simp [h1, h2]

private def sampleImage : mapping.ServiceImage :=
  { service := { raw := 1#u16 }
    «instance» := { raw := 1#u16 }
    major := { raw := 1#u8 }
    resource := { raw := 1#u16 } }

private theorem sampleImage_wf : ServiceImageWf sampleImage := by
  refine ⟨by decide, by decide, by decide, Or.inl (by decide)⟩

/-! ## Error witnesses -/

theorem table_error_refusal_code_w :
    ∃ r, error.TableError.impl.refusal_code (.CapacityExceeded .Service 5#usize 4#usize) = ok r ∧
      absUCode r.refused_code = .resourceExhausted ∧
      absRefusal? r = UPProtocol.Basics.refusal? .resourceExhausted ∧
      (absRefusal? r).isSome = true :=
  table_error_refusal_code_refines (.CapacityExceeded .Service 5#usize 4#usize)

theorem mapping_error_refusal_code_w :
    ∃ r, error.MappingError.impl.refusal_code (.NoWireImage .Service 0#u16) = ok r ∧
      absUCode r.refused_code = .outOfRange ∧
      absRefusal? r = UPProtocol.Basics.refusal? .outOfRange ∧
      (absRefusal? r).isSome = true :=
  mapping_error_refusal_code_refines (.NoWireImage .Service 0#u16)

theorem codec_error_refusal_code_w :
    ∃ r, error.CodecError.impl.refusal_code (.InvalidProtocolVersion 2#u8) = ok r ∧
      absUCode r.refused_code = .invalidArgument ∧
      absRefusal? r = UPProtocol.Basics.refusal? .invalidArgument ∧
      (absRefusal? r).isSome = true :=
  codec_error_refusal_code_refines (.InvalidProtocolVersion 2#u8)

theorem someip_error_refusal_code_w :
    ∃ r, error.SomeIpError.impl.refusal_code (.Uri .ZeroInstanceId) = ok r ∧
      absUCode r.refused_code = .invalidArgument ∧
      absRefusal? r = UPProtocol.Basics.refusal? .invalidArgument ∧
      (absRefusal? r).isSome = true :=
  someip_error_refusal_code_refines (.Uri .ZeroInstanceId)

theorem someip_error_from_table_w :
    ∃ se, error.SomeIpError.Insts.CoreConvertFromTableError.from
        (.CapacityExceeded .Service 5#usize 4#usize) = ok se ∧
      se = .Table (.CapacityExceeded .Service 5#usize 4#usize) ∧
      UPProtocol.Basics.refusal? (someIpErrorCode se) =
        UPProtocol.Basics.refusal? .resourceExhausted :=
  someip_error_from_table_refines (.CapacityExceeded .Service 5#usize 4#usize)

theorem someip_error_from_mapping_w :
    ∃ se, error.SomeIpError.Insts.CoreConvertFromMappingError.from .NonConcreteUri = ok se ∧
      se = .Mapping .NonConcreteUri ∧
      UPProtocol.Basics.refusal? (someIpErrorCode se) =
        UPProtocol.Basics.refusal? .invalidArgument :=
  someip_error_from_mapping_refines .NonConcreteUri

theorem someip_error_from_codec_w :
    ∃ se, error.SomeIpError.Insts.CoreConvertFromCodecError.from .PayloadLengthOverflow = ok se ∧
      se = .Codec .PayloadLengthOverflow ∧
      UPProtocol.Basics.refusal? (someIpErrorCode se) =
        UPProtocol.Basics.refusal? .outOfRange :=
  someip_error_from_codec_refines .PayloadLengthOverflow

theorem someip_error_from_uuri_w :
    ∃ se, error.SomeIpError.Insts.CoreConvertFromUUriError.from .ZeroInstanceId = ok se ∧
      se = .Uri .ZeroInstanceId ∧
      UPProtocol.Basics.refusal? (someIpErrorCode se) =
        UPProtocol.Basics.refusal? .invalidArgument :=
  someip_error_from_uuri_refines .ZeroInstanceId

/-! ## Identifier witnesses -/

theorem identifier_field_eq_w :
    ∃ r, ids.IdentifierField.Insts.CoreCmpPartialEqIdentifierField.eq .Service .Service = ok r ∧
      core.cmp.PartialEq.eq ids.IdentifierField.Insts.CoreCmpPartialEqIdentifierField .Service .Service = ok r ∧
      r = (absField .Service == absField .Service) :=
  identifier_field_eq_refines .Service .Service

theorem is_source_valid_w :
    ∃ r, ids.is_source_valid .Method 32767#u16 = ok r ∧
      r = SomeIp.sourceDomain (absField .Method) (32767#u16).val :=
  is_source_valid_refines .Method 32767#u16

theorem is_wire_valid_w :
    ∃ r, ids.is_wire_valid .Method 32767#u16 = ok r ∧
      r = SomeIp.wireDomain (absField .Method) (32767#u16).val :=
  is_wire_valid_refines .Method 32767#u16

theorem service_id_try_new_source_w :
    ∃ r, ids.ServiceId.impl.try_new_source 0#u16 = ok r ∧
      r = if SomeIp.sourceDomain .service (0#u16).val then some { raw := 0#u16 } else none :=
  service_id_try_new_source_refines 0#u16

theorem service_id_try_new_wire_w :
    ∃ r, ids.ServiceId.impl.try_new_wire 0#u16 = ok r ∧
      r = if SomeIp.wireDomain .service (0#u16).val then some { raw := 0#u16 } else none :=
  service_id_try_new_wire_refines 0#u16

theorem service_id_is_wire_valid_w :
    ∃ r, ids.ServiceId.impl.is_wire_valid { raw := 4660#u16 } = ok r ∧
      r = SomeIp.wireDomain .service (4660#u16).val :=
  service_id_is_wire_valid_refines { raw := 4660#u16 }

theorem instance_id_try_new_w :
    ∃ r, ids.InstanceId.impl.try_new 1#u16 = ok r ∧
      r = if SomeIp.wireDomain .instanceId (1#u16).val then some { raw := 1#u16 } else none :=
  instance_id_try_new_refines 1#u16

theorem interface_version_try_new_w :
    ∃ r, ids.InterfaceVersion.impl.try_new 1#u8 = ok r ∧
      r = if SomeIp.wireDomain .major (1#u8).val then some { raw := 1#u8 } else none :=
  interface_version_try_new_refines 1#u8

theorem resource_id_try_new_method_source_w :
    ∃ r, ids.ResourceId.impl.try_new_method_source 32767#u16 = ok r ∧
      r = if SomeIp.sourceDomain .method (32767#u16).val then some { raw := 32767#u16 } else none :=
  resource_id_try_new_method_source_refines 32767#u16

theorem resource_id_try_new_method_wire_w :
    ∃ r, ids.ResourceId.impl.try_new_method_wire 32767#u16 = ok r ∧
      r = if SomeIp.wireDomain .method (32767#u16).val then some { raw := 32767#u16 } else none :=
  resource_id_try_new_method_wire_refines 32767#u16

theorem resource_id_try_new_event_source_w :
    ∃ r, ids.ResourceId.impl.try_new_event_source 32768#u16 = ok r ∧
      r = if SomeIp.sourceDomain .event (32768#u16).val then some { raw := 32768#u16 } else none :=
  resource_id_try_new_event_source_refines 32768#u16

theorem resource_id_try_new_event_wire_w :
    ∃ r, ids.ResourceId.impl.try_new_event_wire 32768#u16 = ok r ∧
      r = if SomeIp.wireDomain .event (32768#u16).val then some { raw := 32768#u16 } else none :=
  resource_id_try_new_event_wire_refines 32768#u16

theorem resource_id_is_wire_valid_w :
    ∃ r, ids.ResourceId.impl.is_wire_valid { raw := 1#u16 } = ok r ∧
      r = if (1#u16).val < 32768 then SomeIp.wireDomain .method (1#u16).val
          else SomeIp.wireDomain .event (1#u16).val :=
  resource_id_is_wire_valid_refines { raw := 1#u16 }

theorem message_type_as_u8_w :
    ∃ raw, ids.MessageType.impl.as_u8 .Request = ok raw ∧
      UInt8.ofNat raw.val = absMessageTypeByte .Request ∧
      isStandardMessageTypeByte (UInt8.ofNat raw.val) = true :=
  message_type_as_u8_refines .Request

theorem message_type_from_u8_w :
    ∃ r, ids.MessageType.impl.from_u8 0#u8 = ok r ∧
      match r with
      | some mt =>
        UInt8.ofNat (0#u8).val = absMessageTypeByte mt ∧
        isStandardMessageTypeByte (UInt8.ofNat (0#u8).val) = true ∧
        ids.MessageType.impl.as_u8 mt = ok 0#u8
      | none => isStandardMessageTypeByte (UInt8.ofNat (0#u8).val) = false :=
  message_type_from_u8_refines 0#u8

theorem client_id_new_get_w :
    ∃ c v, ids.ClientId.impl.new 16#u16 = ok c ∧
      ids.ClientId.impl.get c = ok v ∧
      UInt16.ofNat v.val = UInt16.ofNat (16#u16).val ∧
      v = 16#u16 :=
  client_id_new_get_refines 16#u16

theorem session_id_new_get_w :
    ∃ s v z, ids.SessionId.impl.new 1#u16 = ok s ∧
      ids.SessionId.impl.get s = ok v ∧
      ids.SessionId.impl.is_zero s = ok z ∧
      v = 1#u16 ∧ z = (UInt16.ofNat (1#u16).val == 0) :=
  session_id_new_get_refines 1#u16

theorem session_id_try_nonzero_w :
    ∃ r, ids.SessionId.impl.try_nonzero 1#u16 = ok r ∧
      r = if UInt16.ofNat (1#u16).val != 0 then some { raw := 1#u16 } else none :=
  session_id_try_nonzero_refines 1#u16

theorem connection_id_new_get_w :
    ∃ c v, ids.ConnectionId.impl.new 7#u64 = ok c ∧
      ids.ConnectionId.impl.get c = ok v ∧
      v = 7#u64 ∧
      (absContext sampleEp sampleEp { carrier := .Tcp c, direction := .FromClient }).association =
        some (7#u64).val :=
  connection_id_new_get_refines sampleEp sampleEp 7#u64

theorem return_code_new_as_u8_w :
    ∃ rc raw, ids.ReturnCode.impl.new 0#u8 = ok rc ∧
      ids.ReturnCode.impl.as_u8 rc = ok raw ∧
      raw = 0#u8 ∧
      SomeIp.unlisted (UInt8.ofNat raw.val) = SomeIp.unlisted (UInt8.ofNat (0#u8).val) :=
  return_code_new_as_u8_refines 0#u8

private def sampleContract : SomeIp.Contract := uriDeployContract 1 1 1 1 true

theorem return_code_constants_w :
    SomeIp.decodeCode sampleContract (UInt8.ofNat ids.ReturnCode.impl.E_OK.raw.val) = .ok ∧
    SomeIp.decodeCode sampleContract (UInt8.ofNat ids.ReturnCode.impl.E_NOT_OK.raw.val) = .unknown ∧
    SomeIp.decodeCode sampleContract (UInt8.ofNat ids.ReturnCode.impl.E_UNKNOWN_SERVICE.raw.val) = .notFound ∧
    SomeIp.decodeCode sampleContract (UInt8.ofNat ids.ReturnCode.impl.E_UNKNOWN_METHOD.raw.val) = .invalidArgument ∧
    SomeIp.decodeCode sampleContract (UInt8.ofNat ids.ReturnCode.impl.E_NOT_READY.raw.val) = .unavailable ∧
    SomeIp.decodeCode sampleContract (UInt8.ofNat ids.ReturnCode.impl.E_NOT_REACHABLE.raw.val) = .internal ∧
    SomeIp.decodeCode sampleContract (UInt8.ofNat ids.ReturnCode.impl.E_TIMEOUT.raw.val) = .deadlineExceeded ∧
    SomeIp.decodeCode sampleContract (UInt8.ofNat ids.ReturnCode.impl.E_WRONG_PROTOCOL_VERSION.raw.val) = .failedPrecondition ∧
    SomeIp.decodeCode sampleContract (UInt8.ofNat ids.ReturnCode.impl.E_WRONG_INTERFACE_VERSION.raw.val) = .failedPrecondition ∧
    SomeIp.decodeCode sampleContract (UInt8.ofNat ids.ReturnCode.impl.E_MALFORMED_MESSAGE.raw.val) = .dataLoss ∧
    SomeIp.decodeCode sampleContract (UInt8.ofNat ids.ReturnCode.impl.E_WRONG_MESSAGE_TYPE.raw.val) = .invalidArgument ∧
    SomeIp.unlisted (UInt8.ofNat ids.ReturnCode.impl.E_OK.raw.val) = false ∧
    SomeIp.unlisted (UInt8.ofNat ids.ReturnCode.impl.E_NOT_OK.raw.val) = false ∧
    SomeIp.unlisted (UInt8.ofNat ids.ReturnCode.impl.E_UNKNOWN_SERVICE.raw.val) = false ∧
    SomeIp.unlisted (UInt8.ofNat ids.ReturnCode.impl.E_UNKNOWN_METHOD.raw.val) = false ∧
    SomeIp.unlisted (UInt8.ofNat ids.ReturnCode.impl.E_NOT_READY.raw.val) = false ∧
    SomeIp.unlisted (UInt8.ofNat ids.ReturnCode.impl.E_NOT_REACHABLE.raw.val) = false ∧
    SomeIp.unlisted (UInt8.ofNat ids.ReturnCode.impl.E_TIMEOUT.raw.val) = false ∧
    SomeIp.unlisted (UInt8.ofNat ids.ReturnCode.impl.E_WRONG_PROTOCOL_VERSION.raw.val) = false ∧
    SomeIp.unlisted (UInt8.ofNat ids.ReturnCode.impl.E_WRONG_INTERFACE_VERSION.raw.val) = false ∧
    SomeIp.unlisted (UInt8.ofNat ids.ReturnCode.impl.E_MALFORMED_MESSAGE.raw.val) = false ∧
    SomeIp.unlisted (UInt8.ofNat ids.ReturnCode.impl.E_WRONG_MESSAGE_TYPE.raw.val) = false :=
  return_code_constants_refines sampleContract rfl

theorem unit_context_new_w :
    ∃ ctx, ids.UnitContext.impl.new .Udp .FromClient = ok ctx ∧
      absContext sampleEp sampleEp ctx =
        { server := sampleEp, remote := sampleEp, association := none, fromServer := false } :=
  unit_context_new_refines sampleEp sampleEp .Udp .FromClient

/-! ## Magic cookie witnesses -/

theorem is_magic_cookie_w :
    ∃ r, cookie.is_magic_cookie { carrier := .Udp, direction := .FromClient }
        { header := sampleHdr, body := sampleEmptySlice } = ok r ∧
      r = SomeIp.cookie (absContext sampleEp sampleEp { carrier := .Udp, direction := .FromClient })
        (absMsg { header := sampleHdr, body := sampleEmptySlice }) :=
  is_magic_cookie_refines sampleEp sampleEp
    { carrier := .Udp, direction := .FromClient }
    { header := sampleHdr, body := sampleEmptySlice }

theorem client_magic_cookie_w :
    ∃ w, SomeIp.parse (absArr cookie.CLIENT_MAGIC_COOKIE) = some w ∧
      w.bytes = absArr cookie.CLIENT_MAGIC_COOKIE ∧
      SomeIp.cookie { server := sampleEp, remote := sampleEp, association := some 1, fromServer := false } w = true ∧
      SomeIp.cookie { server := sampleEp, remote := sampleEp, association := none, fromServer := false } w = false :=
  client_magic_cookie_refines sampleEp sampleEp 1

theorem server_magic_cookie_w :
    ∃ w, SomeIp.parse (absArr cookie.SERVER_MAGIC_COOKIE) = some w ∧
      w.bytes = absArr cookie.SERVER_MAGIC_COOKIE ∧
      SomeIp.cookie { server := sampleEp, remote := sampleEp, association := some 1, fromServer := true } w = true ∧
      SomeIp.cookie { server := sampleEp, remote := sampleEp, association := none, fromServer := true } w = false :=
  server_magic_cookie_refines sampleEp sampleEp 1

/-! ## Header & codec witnesses -/

theorem checked_wire_length_w :
    ∃ r, header.checked_wire_length 0#usize = ok r ∧
      (match r with
       | .Ok len => (0#usize).val + 8 < 2 ^ 32 ∧ len.val = (0#usize).val + 8 ∧
           (absWire { service_id := 1#u16, method_or_event_id := 1#u16, length := len,
                      client_id := 0#u16, session_id := 1#u16, protocol_version := 1#u8,
                      interface_version := 1#u8, message_type := 0#u8, return_code := 0#u8 } []).length.toNat =
             (0#usize).val + 8
       | .Err e => e = .PayloadLengthOverflow ∧ ¬ ((0#usize).val + 8 < 2 ^ 32)) :=
  checked_wire_length_refines 0#usize

theorem encode_header_into_w :
    ∃ res, header.encode_header_into sampleHdr (Array.repeat 16#usize 0#u8) = ok res ∧
      absArr res = (absWire sampleHdr []).bytes :=
  encode_header_into_refines sampleHdr (Array.repeat 16#usize 0#u8)

theorem encode_message_into_w :
    ∃ r, header.encode_message_into sampleHdr sampleEmptySlice sampleEmptySlice = ok r ∧
      (match r with
       | (.Ok n, out') =>
         n.val = 16 + sampleEmptySlice.length ∧
         n.val ≤ sampleEmptySlice.length ∧
         out'.length = sampleEmptySlice.length ∧
         sampleHdr.length.val = sampleEmptySlice.length + 8 ∧
         (absBytes out').take n.val = (absWire sampleHdr (absBytes sampleEmptySlice)).bytes ∧
         (absBytes out').drop n.val = (absBytes sampleEmptySlice).drop n.val
       | (.Err _, out') =>
         out' = sampleEmptySlice ∧
         (¬ (sampleEmptySlice.length + 8 < 2 ^ 32) ∨
          sampleHdr.length.val ≠ sampleEmptySlice.length + 8 ∨
          sampleEmptySlice.length < 16 + sampleEmptySlice.length)) :=
  encode_message_into_refines sampleHdr sampleEmptySlice sampleEmptySlice

theorem decode_message_w :
    ∃ r, header.decode_message sampleEmptySlice = ok r ∧
      (match r with
       | .Ok msg =>
         SomeIp.parse (absBytes sampleEmptySlice) = some (absMsg msg) ∧
         8 ≤ (absMsg msg).length.toNat ∧
         (absBytes sampleEmptySlice).length = (absMsg msg).length.toNat + 8 ∧
         (absMsg msg).protocol = 1 ∧
         SomeIp.wireDomain .major (absMsg msg).major.toNat = true ∧
         isStandardMessageTypeByte (absMsg msg).kind = true
       | .Err e =>
         match SomeIp.parse (absBytes sampleEmptySlice) with
         | none => e = .InputTooShort (Slice.len sampleEmptySlice) 16#usize
         | some w =>
           (w.length.toNat < 8 ∧ ∃ d, e = .InvalidLengthField d ∧ d.val = w.length.toNat) ∨
           (8 ≤ w.length.toNat ∧ ¬ (w.body.length + 8 < 2 ^ 32) ∧ e = .PayloadLengthOverflow) ∨
           (8 ≤ w.length.toNat ∧ w.body.length + 8 < 2 ^ 32 ∧
             w.length.toNat ≠ w.body.length + 8 ∧
             ∃ d exp, e = .LengthFieldMismatch d exp ∧
               d.val = w.length.toNat ∧ exp.val = w.body.length + 8) ∨
           (w.length.toNat = w.body.length + 8 ∧ w.protocol ≠ 1 ∧
             ∃ p, e = .InvalidProtocolVersion p ∧ UInt8.ofNat p.val = w.protocol) ∨
           (w.length.toNat = w.body.length + 8 ∧ w.protocol = 1 ∧
             SomeIp.wireDomain .major w.major.toNat = false ∧
             ∃ m, e = .InvalidInterfaceVersion m ∧ UInt8.ofNat m.val = w.major) ∨
           (w.length.toNat = w.body.length + 8 ∧ w.protocol = 1 ∧
             SomeIp.wireDomain .major w.major.toNat = true ∧
             isStandardMessageTypeByte w.kind = false ∧
             ∃ k, e = .InvalidMessageType k ∧ UInt8.ofNat k.val = w.kind)) :=
  decode_message_refines sampleEmptySlice

theorem header_parsed_message_type_w :
    ∃ r, header.SomeIpHeader.impl.parsed_message_type sampleHdr = ok r ∧
      match r with
      | some mt =>
        (absWire sampleHdr []).kind = absMessageTypeByte mt ∧
        isStandardMessageTypeByte (absWire sampleHdr []).kind = true
      | none => isStandardMessageTypeByte (absWire sampleHdr []).kind = false :=
  header_parsed_message_type_refines sampleHdr

theorem header_request_w :
    ∃ r, header.SomeIpHeader.impl.request sampleMethodRoute { raw := 16#u16 } { raw := 1#u16 } 0#usize = ok r ∧
      (match r with
       | .Ok hdr =>
         sampleMethodRoute.resource.raw.val < 32768 ∧
         SomeIp.wireDomain .service (absWire hdr []).service.toNat = true ∧
         SomeIp.wireDomain .major (absWire hdr []).major.toNat = true ∧
         SomeIp.wireDomain .method (absWire hdr []).resource.toNat = true ∧
         (1#u16).val ≠ 0 ∧ (0#usize).val + 8 < 2 ^ 32 ∧
         (absWire hdr []).service.toNat = sampleMethodRoute.service.raw.val ∧
         (absWire hdr []).resource.toNat = sampleMethodRoute.resource.raw.val ∧
         (absWire hdr []).length.toNat = (0#usize).val + 8 ∧
         (absWire hdr []).client.toNat = (16#u16).val ∧
         (absWire hdr []).session.toNat = (1#u16).val ∧
         (absWire hdr []).protocol = 1 ∧
         (absWire hdr []).major.toNat = sampleMethodRoute.major.raw.val ∧
         (absWire hdr []).kind = 0x00 ∧
         (absWire hdr []).code = 0x00
       | .Err e =>
         (¬ (sampleMethodRoute.resource.raw.val < 32768) ∧ e = .RouteKindMismatch .Method .Event) ∨
         (sampleMethodRoute.resource.raw.val < 32768 ∧ (1#u16).val = 0 ∧ e = .ZeroRequestSession) ∨
         (sampleMethodRoute.resource.raw.val < 32768 ∧ (1#u16).val ≠ 0 ∧
           ¬ ((0#usize).val + 8 < 2 ^ 32) ∧ e = .PayloadLengthOverflow)) :=
  header_request_refines sampleMethodRoute { raw := 16#u16 } { raw := 1#u16 } 0#usize sampleMethodRoute_wf

theorem header_event_w :
    ∃ r, header.SomeIpHeader.impl.event sampleEventRoute { raw := 0#u16 } 0#usize = ok r ∧
      (match r with
       | .Ok hdr =>
         32768 ≤ sampleEventRoute.resource.raw.val ∧
         SomeIp.wireDomain .service (absWire hdr []).service.toNat = true ∧
         SomeIp.wireDomain .major (absWire hdr []).major.toNat = true ∧
         SomeIp.wireDomain .event (absWire hdr []).resource.toNat = true ∧
         (0#usize).val + 8 < 2 ^ 32 ∧
         (absWire hdr []).service.toNat = sampleEventRoute.service.raw.val ∧
         (absWire hdr []).resource.toNat = sampleEventRoute.resource.raw.val ∧
         (absWire hdr []).length.toNat = (0#usize).val + 8 ∧
         (absWire hdr []).client = 0 ∧
         (absWire hdr []).session.toNat = (0#u16).val ∧
         (absWire hdr []).protocol = 1 ∧
         (absWire hdr []).major.toNat = sampleEventRoute.major.raw.val ∧
         (absWire hdr []).kind = 0x02 ∧
         (absWire hdr []).code = 0x00
       | .Err e =>
         (sampleEventRoute.resource.raw.val < 32768 ∧ e = .RouteKindMismatch .Event .Method) ∨
         (32768 ≤ sampleEventRoute.resource.raw.val ∧ ¬ ((0#usize).val + 8 < 2 ^ 32) ∧
           e = .PayloadLengthOverflow)) :=
  header_event_refines sampleEventRoute { raw := 0#u16 } 0#usize sampleEventRoute_wf

theorem header_answer_to_w :
    ∃ r, header.SomeIpHeader.impl.answer_to sampleHdr .Response { raw := 0#u8 } 0#usize = ok r ∧
      (match r with
       | .Ok hdr =>
         (ids.MessageType.Response = .Response ∨ (ids.MessageType.Response = .Error ∧ (0#u8).val ≠ 0)) ∧
         (0#usize).val + 8 < 2 ^ 32 ∧
         (absWire hdr []).service = (SomeIp.generated (absWire sampleHdr []) (UInt8.ofNat (0#u8).val)).service ∧
         (absWire hdr []).resource = (SomeIp.generated (absWire sampleHdr []) (UInt8.ofNat (0#u8).val)).resource ∧
         (absWire hdr []).client = (SomeIp.generated (absWire sampleHdr []) (UInt8.ofNat (0#u8).val)).client ∧
         (absWire hdr []).session = (SomeIp.generated (absWire sampleHdr []) (UInt8.ofNat (0#u8).val)).session ∧
         (absWire hdr []).major = (SomeIp.generated (absWire sampleHdr []) (UInt8.ofNat (0#u8).val)).major ∧
         (absWire hdr []).protocol = 1 ∧
         (absWire hdr []).length.toNat = (0#usize).val + 8 ∧
         (absWire hdr []).kind = 0x80 ∧
         (absWire hdr []).code = UInt8.ofNat (0#u8).val ∧
         ¬ ((absWire hdr []).kind = 0x81 ∧ (absWire hdr []).code = 0)
       | .Err e =>
         ((ids.MessageType.Response ≠ .Response ∧ ids.MessageType.Response ≠ .Error) ∧
           ∃ raw, ids.MessageType.impl.as_u8 .Response = ok raw ∧
             e = .InvalidAnswerMessageType raw) ∨
         (ids.MessageType.Response = .Error ∧ (0#u8).val = 0 ∧ e = .ZeroErrorReturnCode) ∨
         ((ids.MessageType.Response = .Response ∨ (ids.MessageType.Response = .Error ∧ (0#u8).val ≠ 0)) ∧
           ¬ ((0#usize).val + 8 < 2 ^ 32) ∧ e = .PayloadLengthOverflow)) :=
  header_answer_to_refines sampleHdr .Response { raw := 0#u8 } 0#usize

theorem header_with_service_w :
    ∃ hdr', header.SomeIpHeader.impl.with_service sampleHdr 2#u16 = ok hdr' ∧
      absWire hdr' [] = { absWire sampleHdr [] with service := UInt16.ofNat (2#u16).val } :=
  header_with_service_refines sampleHdr 2#u16 []

theorem header_with_resource_w :
    ∃ hdr', header.SomeIpHeader.impl.with_resource sampleHdr 3#u16 = ok hdr' ∧
      absWire hdr' [] = { absWire sampleHdr [] with resource := UInt16.ofNat (3#u16).val } :=
  header_with_resource_refines sampleHdr 3#u16 []

theorem header_with_major_w :
    ∃ hdr', header.SomeIpHeader.impl.with_major sampleHdr 2#u8 = ok hdr' ∧
      absWire hdr' [] = { absWire sampleHdr [] with major := UInt8.ofNat (2#u8).val } :=
  header_with_major_refines sampleHdr 2#u8 []

theorem header_with_session_w :
    ∃ hdr', header.SomeIpHeader.impl.with_session sampleHdr { raw := 5#u16 } = ok hdr' ∧
      absWire hdr' [] = { absWire sampleHdr [] with session := UInt16.ofNat (5#u16).val } :=
  header_with_session_refines sampleHdr { raw := 5#u16 } []

theorem header_with_client_w :
    ∃ hdr', header.SomeIpHeader.impl.with_client sampleHdr { raw := 9#u16 } = ok hdr' ∧
      absWire hdr' [] = { absWire sampleHdr [] with client := UInt16.ofNat (9#u16).val } :=
  header_with_client_refines sampleHdr { raw := 9#u16 } []

theorem header_with_return_code_w :
    ∃ hdr', header.SomeIpHeader.impl.with_return_code sampleHdr { raw := 1#u8 } = ok hdr' ∧
      absWire hdr' [] = { absWire sampleHdr [] with code := UInt8.ofNat (1#u8).val } :=
  header_with_return_code_refines sampleHdr { raw := 1#u8 } []

theorem header_with_protocol_version_w :
    ∃ hdr', header.SomeIpHeader.impl.with_protocol_version sampleHdr 1#u8 = ok hdr' ∧
      absWire hdr' [] = { absWire sampleHdr [] with protocol := UInt8.ofNat (1#u8).val } :=
  header_with_protocol_version_refines sampleHdr 1#u8 []

theorem header_with_message_type_w :
    ∃ hdr', header.SomeIpHeader.impl.with_message_type sampleHdr 128#u8 = ok hdr' ∧
      absWire hdr' [] = { absWire sampleHdr [] with kind := UInt8.ofNat (128#u8).val } :=
  header_with_message_type_refines sampleHdr 128#u8 []

theorem header_with_length_w :
    ∃ hdr', header.SomeIpHeader.impl.with_length sampleHdr 12#u32 = ok hdr' ∧
      absWire hdr' [] = { absWire sampleHdr [] with length := UInt32.ofNat (12#u32).val } :=
  header_with_length_refines sampleHdr 12#u32 []

theorem message_new_accessors_w :
    ∃ msg h b,
      header.SomeIpMessage.impl.new sampleHdr sampleEmptySlice = ok msg ∧
      header.SomeIpMessage.impl.header msg = ok h ∧
      header.SomeIpMessage.impl.body msg = ok b ∧
      absMsg msg = absWire h (absBytes b) ∧
      h = sampleHdr ∧ b = sampleEmptySlice :=
  message_new_accessors_refines sampleHdr sampleEmptySlice

/-! ## IdentifierTable witnesses -/

theorem collect_table_faults_w :
    ∃ r, table.collect_table_faults .Method sampleRowSlice sampleFaultSlice = ok r ∧
      let (summary, out') := r
      let faults := SomeIp.tableFaults (absField .Method) (absRows sampleRowSlice)
      out'.length = sampleFaultSlice.length ∧
      summary.written.val = min faults.length out'.length ∧
      summary.total.val = faults.length ∧
      (out'.val.take summary.written.val).map absFault = faults.take out'.length :=
  collect_table_faults_refines .Method sampleRowSlice sampleFaultSlice

theorem try_from_parts_w :
    ∃ r, table.IdentifierTable.impl.try_from_parts 4#usize ids.IdentifierField.Method
        sampleEmptyU16Slice sampleEmptyPairSlice = ok r ∧
      let specTbl : SomeIp.Table :=
        { field := absField ids.IdentifierField.Method
          direct := sampleEmptyU16Slice.val.map (·.val)
          exceptions := sampleEmptyPairSlice.val.map (fun p => (p.1.val, p.2.val)) }
      core.result.Result.casesOn (motive := fun _ => Prop) r
        (fun tbl =>
          specTbl.rows.length ≤ (4#usize).val ∧
          SomeIp.conflict (absField ids.IdentifierField.Method) specTbl.rows = none ∧
          tbl.field = ids.IdentifierField.Method ∧
          TableWf tbl ∧
          (absTable tbl).rows = specTbl.rows)
        (fun e =>
          error.TableError.casesOn (motive := fun _ => Prop) e
            (fun f needed cap =>
              f = ids.IdentifierField.Method ∧ cap = 4#usize ∧ specTbl.rows.length > (4#usize).val ∧
              needed.val = if sampleEmptyPairSlice.length > (4#usize).val then sampleEmptyPairSlice.length
                           else min Usize.max ((4#usize).val + 1))
            (fun f first total_faults =>
              f = ids.IdentifierField.Method ∧ specTbl.rows.length ≤ (4#usize).val ∧
              SomeIp.conflict (absField ids.IdentifierField.Method) specTbl.rows = some (absFault first) ∧
              total_faults.val = (SomeIp.tableFaults (absField ids.IdentifierField.Method) specTbl.rows).length)) :=
  try_from_parts_refines 4#usize .Method sampleEmptyU16Slice sampleEmptyPairSlice

theorem table_with_direct_w :
    ∃ r, table.IdentifierTable.impl.with_direct sampleEmptyTable 1#u16 = ok r ∧
      let specTbl := deployedTable sampleEmptyTable (1#u16).val
      core.result.Result.casesOn (motive := fun _ => Prop) r
        (fun t' =>
          t'.field = sampleEmptyTable.field ∧
          TableWf t' ∧
          (absTable t').rows = specTbl.rows ∧
          SomeIp.conflict (absField sampleEmptyTable.field) specTbl.rows = none ∧
          (∀ inv y, SomeIp.translate (absTable t') inv y = SomeIp.translate specTbl inv y))
        (DirectRefusal sampleEmptyTable.field 4#usize specTbl.rows) :=
  table_with_direct_refines sampleEmptyTable 1#u16 sampleEmptyTable_wf

theorem table_to_wire_w :
    ∃ r, table.IdentifierTable.impl.to_wire sampleEmptyTable 1#u16 = ok r ∧
      r.map (·.val) = SomeIp.translate (absTable sampleEmptyTable) false (1#u16).val :=
  table_to_wire_refines sampleEmptyTable 1#u16 sampleEmptyTable_wf

theorem table_to_source_w :
    ∃ r, table.IdentifierTable.impl.to_source sampleEmptyTable 1#u16 = ok r ∧
      r.map (·.val) = SomeIp.translate (absTable sampleEmptyTable) true (1#u16).val :=
  table_to_source_refines sampleEmptyTable 1#u16 sampleEmptyTable_wf

theorem identifier_row_eq_w :
    ∃ r, table.IdentifierRow.Insts.CoreCmpPartialEqIdentifierRow.eq
        { source := 1#u16, wire := 2#u16 } { source := 1#u16, wire := 2#u16 } = ok r ∧
      core.cmp.PartialEq.eq table.IdentifierRow.Insts.CoreCmpPartialEqIdentifierRow
        { source := 1#u16, wire := 2#u16 } { source := 1#u16, wire := 2#u16 } = ok r ∧
      r = (absRow { source := 1#u16, wire := 2#u16 } == absRow { source := 1#u16, wire := 2#u16 }) :=
  identifier_row_eq_refines { source := 1#u16, wire := 2#u16 } { source := 1#u16, wire := 2#u16 }

theorem table_len_w :
    ∃ l, table.IdentifierTable.impl.len sampleEmptyTable = ok l ∧
      l.val = (absTable sampleEmptyTable).rows.length :=
  table_len_refines sampleEmptyTable sampleEmptyTable_wf

theorem table_is_empty_w :
    ∃ b, table.IdentifierTable.impl.is_empty sampleEmptyTable = ok b ∧
      b = (absTable sampleEmptyTable).rows.isEmpty :=
  table_is_empty_refines sampleEmptyTable sampleEmptyTable_wf

theorem table_field_w :
    ∃ f, table.IdentifierTable.impl.field sampleEmptyTable = ok f ∧
      absField f = (absTable sampleEmptyTable).field :=
  table_field_refines sampleEmptyTable

theorem table_eq_w :
    ∃ r, table.IdentifierTable.Insts.CoreCmpPartialEqIdentifierTable.eq
        sampleEmptyTable sampleEmptyTable = ok r ∧
      core.cmp.PartialEq.eq (table.IdentifierTable.Insts.CoreCmpPartialEqIdentifierTable 4#usize)
        sampleEmptyTable sampleEmptyTable = ok r ∧
      r = ((absTable sampleEmptyTable).field == (absTable sampleEmptyTable).field &&
           (absTable sampleEmptyTable).rows == (absTable sampleEmptyTable).rows) :=
  table_eq_refines sampleEmptyTable sampleEmptyTable sampleEmptyTable_wf sampleEmptyTable_wf

/-! ## Mapping witnesses -/

theorem service_image_try_new_w :
    ∃ r, mapping.ServiceImage.impl.try_new { raw := 4660#u16 } { raw := 1#u16 }
        { raw := 1#u8 } { raw := 1#u16 } = ok r ∧
      (match r with
       | .Ok img =>
         ServiceImageWf img ∧
         img.service = { raw := 4660#u16 } ∧ img.instance = { raw := 1#u16 } ∧
         img.major = { raw := 1#u8 } ∧ img.resource = { raw := 1#u16 } ∧
         SomeIp.wireDomain .service (4660#u16).val = true ∧
         SomeIp.wireDomain .instanceId (1#u16).val = true ∧
         SomeIp.wireDomain .major (1#u8).val = true ∧
         (if (1#u16).val < 32768 then SomeIp.wireDomain .method (1#u16).val = true
          else SomeIp.wireDomain .event (1#u16).val = true)
       | .Err e =>
         (SomeIp.wireDomain .service (4660#u16).val = false ∧
           e = .NoWireImage .Service 4660#u16) ∨
         (SomeIp.wireDomain .service (4660#u16).val = true ∧
          SomeIp.wireDomain .instanceId (1#u16).val = false ∧
           e = .NoWireImage .InstanceId 1#u16) ∨
         (SomeIp.wireDomain .service (4660#u16).val = true ∧
          SomeIp.wireDomain .instanceId (1#u16).val = true ∧
          SomeIp.wireDomain .major (1#u8).val = false ∧
           e = .NoWireImage .Major (UScalar.cast .U16 1#u8)) ∨
         (SomeIp.wireDomain .service (4660#u16).val = true ∧
          SomeIp.wireDomain .instanceId (1#u16).val = true ∧
          SomeIp.wireDomain .major (1#u8).val = true ∧
          (((1#u16).val < 32768 ∧ SomeIp.wireDomain .method (1#u16).val = false ∧
            e = .NoWireImage .Method 1#u16) ∨
           (¬ ((1#u16).val < 32768) ∧ SomeIp.wireDomain .event (1#u16).val = false ∧
            e = .NoWireImage .Event 1#u16)))) :=
  service_image_try_new_refines { raw := 4660#u16 } { raw := 1#u16 } { raw := 1#u8 } { raw := 1#u16 }

theorem service_image_accessors_w :
    ∃ s i m r,
      mapping.ServiceImage.impl.service sampleImage = ok s ∧
      mapping.ServiceImage.impl.instance sampleImage = ok i ∧
      mapping.ServiceImage.impl.major sampleImage = ok m ∧
      mapping.ServiceImage.impl.resource sampleImage = ok r ∧
      UInt16.ofNat s.raw.val = (absImage sampleImage).service ∧
      UInt16.ofNat i.raw.val = (absImage sampleImage).instanceId ∧
      UInt8.ofNat m.raw.val = (absImage sampleImage).major ∧
      UInt16.ofNat r.raw.val = (absImage sampleImage).resource :=
  service_image_accessors_refines sampleImage

theorem service_image_route_key_w :
    ∃ rk, mapping.ServiceImage.impl.route_key sampleImage = ok rk ∧
      RouteKeyWf rk ∧
      UInt16.ofNat rk.service.raw.val = (absImage sampleImage).service ∧
      UInt8.ofNat rk.major.raw.val = (absImage sampleImage).major ∧
      UInt16.ofNat rk.resource.raw.val = (absImage sampleImage).resource :=
  service_image_route_key_refines sampleImage sampleImage_wf

theorem route_key_try_from_parts_w :
    ∃ r, mapping.RouteKey.impl.try_from_parts { raw := 4660#u16 } { raw := 1#u8 }
        { raw := 1#u16 } = ok r ∧
      (match r with
       | .Ok rk =>
         RouteKeyWf rk ∧
         rk.service = { raw := 4660#u16 } ∧ rk.major = { raw := 1#u8 } ∧
         rk.resource = { raw := 1#u16 } ∧
         SomeIp.wireDomain .service (4660#u16).val = true ∧
         SomeIp.wireDomain .major (1#u8).val = true ∧
         (if (1#u16).val < 32768 then SomeIp.wireDomain .method (1#u16).val = true
          else SomeIp.wireDomain .event (1#u16).val = true)
       | .Err e =>
         (SomeIp.wireDomain .service (4660#u16).val = false ∧
           e = .NoWireImage .Service 4660#u16) ∨
         (SomeIp.wireDomain .service (4660#u16).val = true ∧
          SomeIp.wireDomain .major (1#u8).val = false ∧
           e = .NoWireImage .Major (UScalar.cast .U16 1#u8)) ∨
         (SomeIp.wireDomain .service (4660#u16).val = true ∧
          SomeIp.wireDomain .major (1#u8).val = true ∧
          (((1#u16).val < 32768 ∧ SomeIp.wireDomain .method (1#u16).val = false ∧
            e = .NoWireImage .Method 1#u16) ∨
           (¬ ((1#u16).val < 32768) ∧ SomeIp.wireDomain .event (1#u16).val = false ∧
            e = .NoWireImage .Event 1#u16)))) :=
  route_key_try_from_parts_refines { raw := 4660#u16 } { raw := 1#u8 } { raw := 1#u16 }

theorem route_key_method_w :
    ∃ r, mapping.RouteKey.impl.method 4660#u16 1#u8 1#u16 = ok r ∧
      (match r with
       | .Ok rk =>
         RouteKeyWf rk ∧
         rk.service.raw = 4660#u16 ∧ rk.major.raw = 1#u8 ∧ rk.resource.raw = 1#u16 ∧
         SomeIp.wireDomain .service (4660#u16).val = true ∧
         SomeIp.wireDomain .major (1#u8).val = true ∧
         SomeIp.wireDomain .method (1#u16).val = true
       | .Err e =>
         (SomeIp.wireDomain .service (4660#u16).val = false ∧
           e = .NoWireImage .Service 4660#u16) ∨
         (SomeIp.wireDomain .service (4660#u16).val = true ∧
          SomeIp.wireDomain .major (1#u8).val = false ∧
           e = .NoWireImage .Major (UScalar.cast .U16 1#u8)) ∨
         (SomeIp.wireDomain .service (4660#u16).val = true ∧
          SomeIp.wireDomain .major (1#u8).val = true ∧
          SomeIp.wireDomain .method (1#u16).val = false ∧
           e = .NoWireImage .Method 1#u16)) :=
  route_key_method_refines 4660#u16 1#u8 1#u16

theorem route_key_event_w :
    ∃ r, mapping.RouteKey.impl.event 4660#u16 1#u8 32769#u16 = ok r ∧
      (match r with
       | .Ok rk =>
         RouteKeyWf rk ∧
         rk.service.raw = 4660#u16 ∧ rk.major.raw = 1#u8 ∧ rk.resource.raw = 32769#u16 ∧
         SomeIp.wireDomain .service (4660#u16).val = true ∧
         SomeIp.wireDomain .major (1#u8).val = true ∧
         SomeIp.wireDomain .event (32769#u16).val = true
       | .Err e =>
         (SomeIp.wireDomain .service (4660#u16).val = false ∧
           e = .NoWireImage .Service 4660#u16) ∨
         (SomeIp.wireDomain .service (4660#u16).val = true ∧
          SomeIp.wireDomain .major (1#u8).val = false ∧
           e = .NoWireImage .Major (UScalar.cast .U16 1#u8)) ∨
         (SomeIp.wireDomain .service (4660#u16).val = true ∧
          SomeIp.wireDomain .major (1#u8).val = true ∧
          SomeIp.wireDomain .event (32769#u16).val = false ∧
           e = .NoWireImage .Event 32769#u16)) :=
  route_key_event_refines 4660#u16 1#u8 32769#u16

theorem uri_mapping_identity_w :
    ∃ m, mapping.UriMapping.impl.identity 4#usize = ok m ∧
      MappingWf m ∧
      (∀ field x, absMapField m field false x = Option.guard (SomeIp.wireDomain (absField field)) x) :=
  uri_mapping_identity_refines 4#usize

theorem uri_mapping_table_w :
    ∃ r, mapping.UriMapping.impl.table sampleIdMap .Method = ok r ∧
      r = mappingSlot sampleIdMap .Method ∧
      Option.map absTable r = Option.map absTable (mappingSlot sampleIdMap .Method) :=
  uri_mapping_table_refines sampleIdMap .Method

theorem uri_mapping_with_table_w :
    ∃ r, mapping.UriMapping.impl.with_table sampleIdMap sampleEmptyTable = ok r ∧
      core.result.Result.casesOn (motive := fun _ => Prop) r
        (fun m' =>
          mappingSlot sampleIdMap sampleEmptyTable.field = none ∧
          m' = installAt sampleIdMap sampleEmptyTable.field sampleEmptyTable ∧
          MappingWf m' ∧
          ∀ inv x, absMapField m' sampleEmptyTable.field inv x = SomeIp.translate (absTable sampleEmptyTable) inv x)
        (fun e => (mappingSlot sampleIdMap sampleEmptyTable.field).isSome = true ∧ e = .DuplicateField sampleEmptyTable.field) :=
  uri_mapping_with_table_refines sampleIdMap sampleEmptyTable sampleIdMap_wf sampleEmptyTable_wf

theorem deploy_for_uri_w :
    ∃ m', mapping.UriMapping.impl.deploy_for_uri sampleIdMap sampleUri = ok (.Ok m') ∧
      MappingWf m' ∧
      (∀ field, SlotDeployed (uriContract sampleUri) (mappingSlot sampleIdMap field) (mappingSlot m' field)) ∧
      (∀ field inv x,
        absMapField m' field inv x =
          Option.casesOn (motive := fun _ => Option Nat) (mappingSlot sampleIdMap field)
            (Option.guard (SomeIp.wireDomain (absField field)) x)
            (fun t => SomeIp.translate (SomeIp.deployed (uriContract sampleUri) (absTable t)) inv x)) := by
  obtain ⟨r, hr, hspec⟩ :=
    deploy_for_uri_refines sampleIdMap sampleUri sampleIdMap_wf true true sampleUri_valid sampleUri_concrete
  cases r with
  | Ok m' =>
    exact ⟨m', hr, hspec.2.2.2.1, hspec.2.2.2.2.1, hspec.2.2.2.2.2.2⟩
  | Err e =>
    rcases hspec with ⟨hbad, _⟩ | ⟨_, _, hnot1, _, _⟩ | ⟨_, _, _, href⟩
    · rcases hbad with h | h <;> cases h
    · exact absurd ⟨by decide, by decide⟩ hnot1
    · rcases href with hs | ⟨_, hi | ⟨_, hm | ⟨_, he⟩⟩⟩
      · obtain ⟨_, _, hnone, _⟩ := hs; cases hnone
      · obtain ⟨_, _, hnone, _⟩ := hi; cases hnone
      · obtain ⟨_, _, hnone, _⟩ := hm; cases hnone
      · obtain ⟨_, _, hnone, _⟩ := he; cases hnone

private def sampleMethodMap : mapping.UriMapping 4#usize :=
  { sampleIdMap with method := some sampleEmptyTable }

private theorem sampleMethodMap_wf : MappingWf sampleMethodMap := by
  refine ⟨sampleIdMap_wf.1, sampleIdMap_wf.2.1, sampleIdMap_wf.2.2.1, ?_, sampleIdMap_wf.2.2.2.2⟩
  intro t ht; cases ht; exact ⟨rfl, sampleEmptyTable_wf⟩

private def sampleServiceTable : table.IdentifierTable 4#usize :=
  { sampleEmptyTable with field := .Service }

theorem install_vacant_preserves_method :
    ∃ m, mapping.UriMapping.impl.with_table sampleMethodMap sampleServiceTable = ok (.Ok m) ∧
      m.service = some sampleServiceTable ∧ m.method = some sampleEmptyTable := by
  have hw : TableWf sampleServiceTable := by
    refine ⟨by decide, ?_⟩
    simp [sampleServiceTable, sampleEmptyTable, SomeIp.conflict, SomeIp.tableFaults]
  obtain ⟨r, hr, hp⟩ :=
    uri_mapping_with_table_refines sampleMethodMap sampleServiceTable sampleMethodMap_wf hw
  cases r with
  | Ok m => exact ⟨m, hr, by rw [hp.2.1]; rfl, by rw [hp.2.1]; rfl⟩
  | Err e => cases hp.1

theorem install_occupied_rejects_duplicate :
    mapping.UriMapping.impl.with_table sampleMethodMap sampleEmptyTable =
      ok (.Err (.DuplicateField .Method)) := by
  obtain ⟨r, hr, hp⟩ :=
    uri_mapping_with_table_refines sampleMethodMap sampleEmptyTable sampleMethodMap_wf sampleEmptyTable_wf
  cases r with
  | Ok m => cases hp.1
  | Err e => rw [hr, hp.2]; rfl

private def collidingEvent : table.IdentifierTable 2#usize :=
  { field := .Event
    rows := Array.repeat 2#usize { source := 32768#u16, wire := 33860#u16 }
    len := 1#usize }

/-- No output, including a valid empty event table, can satisfy this deployment. -/
theorem collision_excludes_success (out : Option (table.IdentifierTable 2#usize)) :
    ¬ SlotDeployed (uriDeployContract 1 1 0 33860 false) (some collidingEvent) out := by
  intro h
  have hconf := (h.1 collidingEvent rfl).1
  have hexact : SomeIp.conflict .event
      (SomeIp.deployed (uriDeployContract 1 1 0 33860 false) (absTable collidingEvent)).rows =
      some ((32768, 33860), some (33860, 33860)) := by decide
  rw [show absField collidingEvent.field = .event from rfl, hexact] at hconf
  cases hconf

/-- With only Event installed, the nested refusal must report Event's collision. -/
theorem deployment_excludes_swapped_cause :
    let c := uriDeployContract 1 1 0 33860 false
    let m : mapping.UriMapping 2#usize :=
      { service := none, «instance» := none, major := none, method := none, event := some collidingEvent }
    ¬ FirstDeploymentRefusal c m (.TableDeployment (.CapacityExceeded .Major 0#usize 2#usize)) := by
  intro c m h
  rcases h with hs | ⟨_, hi | ⟨_, hm | ⟨_, he⟩⟩⟩
  · obtain ⟨_, _, hnone, _⟩ := hs; cases hnone
  · obtain ⟨_, _, hnone, _⟩ := hi; cases hnone
  · obtain ⟨_, _, hnone, _⟩ := hm; cases hnone
  · obtain ⟨t, te, ht, herr, hbad⟩ := he
    change some collidingEvent = some t at ht
    cases ht
    cases herr
    cases hbad.1

/-- Even at full capacity the collision comes first, with the actual partner. -/
theorem collision_excludes_fabricated_errors :
    let rows := [(253, 17), (17, 17)]
    let bad : table.TableFault := { first := { source := 12#u16, wire := 12#u16 }, second := none }
    ¬ DirectRefusal .Major 1#usize rows (.Conflict .Major bad 1#u128) ∧
    ¬ DirectRefusal .Major 1#usize rows (.CapacityExceeded .Major 2#usize 1#usize) ∧
    ¬ DirectRefusal .Major 1#usize [(253, 17), (18, 18)] (.CapacityExceeded .Major 0#usize 1#usize) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have heq := h.2.1
    have hfirst : SomeIp.conflict (absField .Major) [(253, 17), (17, 17)] =
        some ((253, 17), some (17, 17)) := by decide
    rw [hfirst] at heq
    cases heq
  · exact (by decide : SomeIp.conflict (absField .Major) [(253, 17), (17, 17)] ≠ none) h.2.2.2.2
  · have hneeded := h.2.2.2.1
    have hmax := usize_size_ge
    have hbound := usize_max_eq
    simp only [List.length_cons, List.length_nil, show (0#usize).val = 0 from rfl] at hneeded
    omega

theorem map_to_wire_w :
    ∃ r, mapping.UriMapping.impl.map_to_wire sampleIdMap .Method 32767#u16 = ok r ∧
      (match r with
       | .Ok w =>
         Option.guard (SomeIp.wireDomain (absField .Method)) (32767#u16).val = some w.val
       | .Err _ =>
         Option.guard (SomeIp.wireDomain (absField .Method)) (32767#u16).val = none) :=
  map_to_wire_refines sampleIdMap .Method 32767#u16 sampleIdMap_wf

theorem map_to_source_w :
    ∃ r, mapping.UriMapping.impl.map_to_source sampleIdMap .Method 32767#u16 = ok r ∧
      (match r with
       | .Ok s =>
         Option.guard (SomeIp.wireDomain (absField .Method)) (32767#u16).val = some s.val
       | .Err _ =>
         Option.guard (SomeIp.wireDomain (absField .Method)) (32767#u16).val = none) :=
  map_to_source_refines sampleIdMap .Method 32767#u16 sampleIdMap_wf

theorem to_image_w :
    ∃ img, mapping.UriMapping.impl.to_image sampleIdMap sampleUri = ok (.Ok img) ∧
      ServiceImageWf img ∧
      absToImage sampleIdMap
        (sampleUri.entity_field.packed.val % 65536)
        (sampleUri.entity_field.packed.val / 65536)
        sampleUri.major_field.val
        sampleUri.resource_field.val = some (absImage img : SomeIp.Image) := by
  obtain ⟨r, hr, hspec⟩ :=
    to_image_refines sampleIdMap sampleUri sampleIdMap_wf true true sampleUri_valid sampleUri_concrete
  cases r with
  | Ok img => exact ⟨img, hr, hspec.2.2.1, hspec.2.2.2.1⟩
  | Err _ =>
    rcases hspec with h | h | hnone
    · cases h
    · cases h
    · have hsome : absToImage sampleIdMap
          (sampleUri.entity_field.packed.val % 65536)
          (sampleUri.entity_field.packed.val / 65536)
          sampleUri.major_field.val
          sampleUri.resource_field.val =
          some { service := 1, instanceId := 1, major := 1, resource := 1 } := by decide
      rw [hsome] at hnone
      cases hnone

theorem to_uri_w :
    ∃ uri, mapping.UriMapping.impl.to_uri sampleIdMap sampleImage sampleAuth = ok (.Ok uri) ∧
      uri.authority_field = sampleAuth ∧
      absToUri sampleIdMap sampleImage =
        some (uri.entity_field.packed.val % 65536,
              uri.entity_field.packed.val / 65536,
              uri.major_field.val,
              uri.resource_field.val) := by
  obtain ⟨r, hr, hspec⟩ :=
    to_uri_refines sampleIdMap sampleImage sampleAuth sampleIdMap_wf true false sampleAuth_valid sampleAuth_not_wild
  cases r with
  | Ok uri => exact ⟨uri, hr, hspec.2.2.1, hspec.2.2.2.1⟩
  | Err _ =>
    rcases hspec with h | h | hnone
    · cases h
    · cases h
    · have hsome : absToUri sampleIdMap sampleImage = some (1, 1, 1, 1) := by decide
      rw [hsome] at hnone
      cases hnone

end UpTransportSomeipCoreProofs.Witness
