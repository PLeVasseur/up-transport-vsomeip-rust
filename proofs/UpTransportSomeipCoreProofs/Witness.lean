-- SPDX-License-Identifier: Apache-2.0
import UpTransportSomeipCoreProofs.Common
import UpTransportSomeipCoreProofs.Ids
import UpTransportSomeipCoreProofs.Cookie
import UpTransportSomeipCoreProofs.Header
import UpTransportSomeipCoreProofs.Table
import UpTransportSomeipCoreProofs.Mapping

/-!
# Concrete closed witnesses for `up-transport-someip-core` C2 A01 obligations

Every registered witness is a closed theorem (0 binders) applying its obligation theorem to
concrete arguments. Companion lemmas also test the result predicates.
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
       | .Ok msg => SomeIp.parse (absBytes sampleEmptySlice) = some (absMsg msg)
       | .Err e => e = .InputTooShort (Slice.len sampleEmptySlice) 16#usize ∧
           SomeIp.parse (absBytes sampleEmptySlice) = none) :=
  decode_message_refines sampleEmptySlice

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
              needed.val = min Usize.max specTbl.rows.length)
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

theorem table_from_wire_w :
    ∃ r, table.IdentifierTable.impl.from_wire sampleEmptyTable 1#u16 = ok r ∧
      r.map (·.val) = SomeIp.translate (absTable sampleEmptyTable) true (1#u16).val :=
  table_from_wire_refines sampleEmptyTable 1#u16 sampleEmptyTable_wf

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

theorem uri_mapping_with_table_w :
    ∃ r, mapping.UriMapping.impl.with_table sampleIdMap sampleEmptyTable = ok r ∧
      core.result.Result.casesOn (motive := fun _ => Prop) r
        (fun m' =>
          mappingSlot sampleIdMap sampleEmptyTable.field = none ∧ m' = installAt sampleIdMap sampleEmptyTable.field sampleEmptyTable ∧ MappingWf m' ∧
          ∀ inv x, absMapField m' sampleEmptyTable.field inv x = SomeIp.translate (absTable sampleEmptyTable) inv x)
        (fun e => (mappingSlot sampleIdMap sampleEmptyTable.field).isSome = true ∧ e = .DuplicateField sampleEmptyTable.field) :=
  uri_mapping_with_table_refines sampleIdMap sampleEmptyTable sampleIdMap_wf sampleEmptyTable_wf

theorem deploy_for_uri_w :
    ∃ r, mapping.UriMapping.impl.deploy_for_uri sampleIdMap sampleUri = ok r ∧
      core.result.Result.casesOn (motive := fun _ => Prop) r
        (fun m' =>
          true = true ∧ true = true ∧
          ((1 ≤ sampleUri.resource_field.val ∧ sampleUri.resource_field.val ≤ 32767) ∨
           (32768 ≤ sampleUri.resource_field.val ∧ sampleUri.resource_field.val ≤ 65534)) ∧
          MappingWf m' ∧
          (∀ field, SlotDeployed (uriContract sampleUri) (mappingSlot sampleIdMap field) (mappingSlot m' field)) ∧
          (if (uriContract sampleUri).kind == .request then m'.event = sampleIdMap.event else m'.method = sampleIdMap.method) ∧
          (∀ field inv x,
            absMapField m' field inv x =
              Option.casesOn (motive := fun _ => Option Nat) (mappingSlot sampleIdMap field)
                (Option.guard (SomeIp.wireDomain (absField field)) x)
                (fun t => SomeIp.translate (SomeIp.deployed (uriContract sampleUri) (absTable t)) inv x)))
        (fun e =>
          ((true = false ∨ true = false) ∧ e = .NonConcreteUri) ∨
          (true = true ∧ true = true ∧
           ¬ (1 ≤ sampleUri.resource_field.val ∧ sampleUri.resource_field.val ≤ 32767) ∧
           ¬ (32768 ≤ sampleUri.resource_field.val ∧ sampleUri.resource_field.val ≤ 65534) ∧
           e = .InvalidResource sampleUri.resource_field) ∨
          (true = true ∧ true = true ∧
           ((1 ≤ sampleUri.resource_field.val ∧ sampleUri.resource_field.val ≤ 32767) ∨
            (32768 ≤ sampleUri.resource_field.val ∧ sampleUri.resource_field.val ≤ 65534)) ∧
           FirstDeploymentRefusal (uriContract sampleUri) sampleIdMap e)) :=
  deploy_for_uri_refines sampleIdMap sampleUri sampleIdMap_wf true true sampleUri_valid sampleUri_concrete

/- Regression checks use the public result predicates to eliminate the wrong branches.
   The old installation statement admitted a duplicate on a vacant slot and lost the
   unrelated method table on success. -/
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

/-- With only Event installed, the nested refusal must report Event's collision.
    A fabricated Major capacity refusal cannot be blamed on the same URI. -/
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
         (match (match ids.IdentifierField.Method with
                 | .Service => sampleIdMap.service | .InstanceId => sampleIdMap.instance
                 | .Major => sampleIdMap.major | .Method => sampleIdMap.method
                 | .Event => sampleIdMap.event) with
          | none => Option.guard (SomeIp.wireDomain (absField .Method)) (32767#u16).val
          | some t => SomeIp.translate (absTable t) false (32767#u16).val) = some w.val
       | .Err _ =>
         (match (match ids.IdentifierField.Method with
                 | .Service => sampleIdMap.service | .InstanceId => sampleIdMap.instance
                 | .Major => sampleIdMap.major | .Method => sampleIdMap.method
                 | .Event => sampleIdMap.event) with
          | none => Option.guard (SomeIp.wireDomain (absField .Method)) (32767#u16).val
          | some t => SomeIp.translate (absTable t) false (32767#u16).val) = none) :=
  map_to_wire_refines sampleIdMap .Method 32767#u16 sampleIdMap_wf

theorem map_from_wire_w :
    ∃ r, mapping.UriMapping.impl.map_from_wire sampleIdMap .Method 32767#u16 = ok r ∧
      (match r with
       | .Ok s =>
         (match (match ids.IdentifierField.Method with
                 | .Service => sampleIdMap.service | .InstanceId => sampleIdMap.instance
                 | .Major => sampleIdMap.major | .Method => sampleIdMap.method
                 | .Event => sampleIdMap.event) with
          | none => Option.guard (SomeIp.wireDomain (absField .Method)) (32767#u16).val
          | some t => SomeIp.translate (absTable t) true (32767#u16).val) = some s.val
       | .Err _ =>
         (match (match ids.IdentifierField.Method with
                 | .Service => sampleIdMap.service | .InstanceId => sampleIdMap.instance
                 | .Major => sampleIdMap.major | .Method => sampleIdMap.method
                 | .Event => sampleIdMap.event) with
          | none => Option.guard (SomeIp.wireDomain (absField .Method)) (32767#u16).val
          | some t => SomeIp.translate (absTable t) true (32767#u16).val) = none) :=
  map_from_wire_refines sampleIdMap .Method 32767#u16 sampleIdMap_wf

theorem to_image_w :
    ∃ r, mapping.UriMapping.impl.to_image sampleIdMap sampleUri = ok r ∧
      let svc := sampleUri.entity_field.packed.val % 65536
      let inst := sampleUri.entity_field.packed.val / 65536
      let maj := sampleUri.major_field.val
      let res := sampleUri.resource_field.val
      match r with
      | .Ok img =>
        true = true ∧ true = true ∧
        ServiceImageWf img ∧
        absToImage sampleIdMap svc inst maj res = some (absImage img : SomeIp.Image) ∧
        absMapField sampleIdMap .Service false svc = some (absImage img).service.toNat ∧
        absMapField sampleIdMap .InstanceId false inst = some (absImage img).instanceId.toNat ∧
        absMapField sampleIdMap .Major false maj = some (absImage img).major.toNat ∧
        ((1 ≤ res ∧ res ≤ 32767 ∧
            absMapField sampleIdMap .Method false res = some (absImage img).resource.toNat ∧
            SomeIp.wireDomain .method (absImage img).resource.toNat = true) ∨
         (32768 ≤ res ∧ res ≤ 65534 ∧
            absMapField sampleIdMap .Event false res = some (absImage img).resource.toNat ∧
            SomeIp.wireDomain .event (absImage img).resource.toNat = true))
      | .Err _ =>
        true = false ∨ true = false ∨ absToImage sampleIdMap svc inst maj res = none :=
  to_image_refines sampleIdMap sampleUri sampleIdMap_wf true true sampleUri_valid sampleUri_concrete

theorem to_uri_w :
    ∃ r, mapping.UriMapping.impl.to_uri sampleIdMap sampleImage sampleAuth = ok r ∧
      match r with
      | .Ok uri =>
        true = true ∧ false = false ∧
        uri.authority_field = sampleAuth ∧
        let svc := uri.entity_field.packed.val % 65536
        let inst := uri.entity_field.packed.val / 65536
        let maj := uri.major_field.val
        let res := uri.resource_field.val
        absToUri sampleIdMap sampleImage = some (svc, inst, maj, res) ∧
        SomeIp.sourceDomain .service svc = true ∧
        SomeIp.sourceDomain .instanceId inst = true ∧
        SomeIp.sourceDomain .major maj = true ∧
        absMapField sampleIdMap .Service true sampleImage.service.raw.val = some svc ∧
        absMapField sampleIdMap .InstanceId true sampleImage.instance.raw.val = some inst ∧
        absMapField sampleIdMap .Major true sampleImage.major.raw.val = some maj ∧
        ((0 < sampleImage.resource.raw.val ∧ sampleImage.resource.raw.val < 32768 ∧
            absMapField sampleIdMap .Method true sampleImage.resource.raw.val = some res ∧
            SomeIp.sourceDomain .method res = true) ∨
         (32768 ≤ sampleImage.resource.raw.val ∧ sampleImage.resource.raw.val < 65535 ∧
            absMapField sampleIdMap .Event true sampleImage.resource.raw.val = some res ∧
            SomeIp.sourceDomain .event res = true))
      | .Err _ =>
        true = false ∨ false = true ∨ absToUri sampleIdMap sampleImage = none :=
  to_uri_refines sampleIdMap sampleImage sampleAuth sampleIdMap_wf true false sampleAuth_valid sampleAuth_not_wild

end UpTransportSomeipCoreProofs.Witness
