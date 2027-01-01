-- SPDX-License-Identifier: Apache-2.0
import UpTransportSomeipCoreProofs.Common
import UpTransportSomeipCoreProofs.Error
import UpTransportSomeipCoreProofs.Ids
import UpTransportSomeipCoreProofs.Cookie
import UpTransportSomeipCoreProofs.Header
import UpTransportSomeipCoreProofs.Table
import UpTransportSomeipCoreProofs.Mapping
import UpTransportSomeipCoreProofs.Witness

/-!
# Release root for `up-transport-someip-core` proofs

Imports all extracted Aeneas modules (`UpTransportSomeipCore.{Types,Funs}`), the pinned
live `v0.12.1` specification (`UPProtocol.Spec.{Transport.SomeIp, Basics.Status}`), all
hand-written refinement proofs (`UpTransportSomeipCoreProofs.{Common,Error,Ids,Cookie,Header,Table,Mapping}`),
and the closed witness module (`UpTransportSomeipCoreProofs.Witness`).
-/

/-! ## `lake comparator` solution bindings (`proofs/comparator.json`)

Each theorem below discharges the identically named frozen statement in
`proofs/contract/UpTransportSomeipContract.lean` directly from `UpTransportSomeipCoreProofs`,
without importing `UpTransportSomeipContract` or introducing any `sorry` into
`UpTransportSomeipCoreAllProofs`. -/
namespace UpTransportSomeipContract

open Aeneas Aeneas.Std Result
open UPProtocol.Transport
open UpTransportSomeipCore
open UpTransportSomeipCoreProofs

section Errors

theorem table_error_refusal_code_refines (err : error.TableError) :
    ∃ r, error.TableError.impl.refusal_code err = ok r ∧
      absUCode r.refused_code = tableErrorCode err ∧
      absRefusal? r = UPProtocol.Basics.refusal? (tableErrorCode err) ∧
      (absRefusal? r).isSome = true :=
  UpTransportSomeipCoreProofs.table_error_refusal_code_refines err

theorem mapping_error_refusal_code_refines (err : error.MappingError) :
    ∃ r, error.MappingError.impl.refusal_code err = ok r ∧
      absUCode r.refused_code = mappingErrorCode err ∧
      absRefusal? r = UPProtocol.Basics.refusal? (mappingErrorCode err) ∧
      (absRefusal? r).isSome = true :=
  UpTransportSomeipCoreProofs.mapping_error_refusal_code_refines err

theorem codec_error_refusal_code_refines (err : error.CodecError) :
    ∃ r, error.CodecError.impl.refusal_code err = ok r ∧
      absUCode r.refused_code = codecErrorCode err ∧
      absRefusal? r = UPProtocol.Basics.refusal? (codecErrorCode err) ∧
      (absRefusal? r).isSome = true :=
  UpTransportSomeipCoreProofs.codec_error_refusal_code_refines err

theorem someip_error_refusal_code_refines (err : error.SomeIpError) :
    ∃ r, error.SomeIpError.impl.refusal_code err = ok r ∧
      absUCode r.refused_code = someIpErrorCode err ∧
      absRefusal? r = UPProtocol.Basics.refusal? (someIpErrorCode err) ∧
      (absRefusal? r).isSome = true :=
  UpTransportSomeipCoreProofs.someip_error_refusal_code_refines err

end Errors

section Ids

theorem is_source_valid_refines (field : ids.IdentifierField) (value : U16) :
    ∃ r, ids.is_source_valid field value = ok r ∧
      r = SomeIp.sourceDomain (absField field) value.val :=
  UpTransportSomeipCoreProofs.is_source_valid_refines field value

theorem is_wire_valid_refines (field : ids.IdentifierField) (value : U16) :
    ∃ r, ids.is_wire_valid field value = ok r ∧
      r = SomeIp.wireDomain (absField field) value.val :=
  UpTransportSomeipCoreProofs.is_wire_valid_refines field value

theorem service_id_try_new_source_refines (value : U16) :
    ∃ r, ids.ServiceId.impl.try_new_source value = ok r ∧
      r = if SomeIp.sourceDomain .service value.val then some { raw := value } else none :=
  UpTransportSomeipCoreProofs.service_id_try_new_source_refines value

theorem service_id_try_new_wire_refines (value : U16) :
    ∃ r, ids.ServiceId.impl.try_new_wire value = ok r ∧
      r = if SomeIp.wireDomain .service value.val then some { raw := value } else none :=
  UpTransportSomeipCoreProofs.service_id_try_new_wire_refines value

theorem service_id_is_wire_valid_refines (s : ids.ServiceId) :
    ∃ r, ids.ServiceId.impl.is_wire_valid s = ok r ∧
      r = SomeIp.wireDomain .service s.raw.val :=
  UpTransportSomeipCoreProofs.service_id_is_wire_valid_refines s

theorem instance_id_try_new_refines (value : U16) :
    ∃ r, ids.InstanceId.impl.try_new value = ok r ∧
      r = if SomeIp.wireDomain .instanceId value.val then some { raw := value } else none :=
  UpTransportSomeipCoreProofs.instance_id_try_new_refines value

theorem interface_version_try_new_refines (value : U8) :
    ∃ r, ids.InterfaceVersion.impl.try_new value = ok r ∧
      r = if SomeIp.wireDomain .major value.val then some { raw := value } else none :=
  UpTransportSomeipCoreProofs.interface_version_try_new_refines value

theorem resource_id_try_new_method_source_refines (value : U16) :
    ∃ r, ids.ResourceId.impl.try_new_method_source value = ok r ∧
      r = if SomeIp.sourceDomain .method value.val then some { raw := value } else none :=
  UpTransportSomeipCoreProofs.resource_id_try_new_method_source_refines value

theorem resource_id_try_new_method_wire_refines (value : U16) :
    ∃ r, ids.ResourceId.impl.try_new_method_wire value = ok r ∧
      r = if SomeIp.wireDomain .method value.val then some { raw := value } else none :=
  UpTransportSomeipCoreProofs.resource_id_try_new_method_wire_refines value

theorem resource_id_try_new_event_source_refines (value : U16) :
    ∃ r, ids.ResourceId.impl.try_new_event_source value = ok r ∧
      r = if SomeIp.sourceDomain .event value.val then some { raw := value } else none :=
  UpTransportSomeipCoreProofs.resource_id_try_new_event_source_refines value

theorem resource_id_try_new_event_wire_refines (value : U16) :
    ∃ r, ids.ResourceId.impl.try_new_event_wire value = ok r ∧
      r = if SomeIp.wireDomain .event value.val then some { raw := value } else none :=
  UpTransportSomeipCoreProofs.resource_id_try_new_event_wire_refines value

theorem resource_id_is_wire_valid_refines (res : ids.ResourceId) :
    ∃ r, ids.ResourceId.impl.is_wire_valid res = ok r ∧
      r = if res.raw.val < 32768
          then SomeIp.wireDomain .method res.raw.val
          else SomeIp.wireDomain .event res.raw.val :=
  UpTransportSomeipCoreProofs.resource_id_is_wire_valid_refines res

theorem message_type_as_u8_refines (mt : ids.MessageType) :
    ∃ raw, ids.MessageType.impl.as_u8 mt = ok raw ∧
      UInt8.ofNat raw.val = absMessageTypeByte mt ∧
      isStandardMessageTypeByte (UInt8.ofNat raw.val) = true :=
  UpTransportSomeipCoreProofs.message_type_as_u8_refines mt

theorem message_type_from_u8_refines (raw : U8) :
    ∃ r, ids.MessageType.impl.from_u8 raw = ok r ∧
      match r with
      | some mt =>
        UInt8.ofNat raw.val = absMessageTypeByte mt ∧
        isStandardMessageTypeByte (UInt8.ofNat raw.val) = true ∧
        ids.MessageType.impl.as_u8 mt = ok raw
      | none => isStandardMessageTypeByte (UInt8.ofNat raw.val) = false :=
  UpTransportSomeipCoreProofs.message_type_from_u8_refines raw

theorem session_id_try_nonzero_refines (value : U16) :
    ∃ r, ids.SessionId.impl.try_nonzero value = ok r ∧
      r = if UInt16.ofNat value.val != 0 then some { raw := value } else none :=
  UpTransportSomeipCoreProofs.session_id_try_nonzero_refines value

theorem return_code_constants_refines (c : SomeIp.Contract) (hc : c.codes = []) :
    SomeIp.decodeCode c (UInt8.ofNat ids.ReturnCode.impl.E_OK.raw.val) = .ok ∧
    SomeIp.decodeCode c (UInt8.ofNat ids.ReturnCode.impl.E_NOT_OK.raw.val) = .unknown ∧
    SomeIp.decodeCode c (UInt8.ofNat ids.ReturnCode.impl.E_UNKNOWN_SERVICE.raw.val) = .notFound ∧
    SomeIp.decodeCode c (UInt8.ofNat ids.ReturnCode.impl.E_UNKNOWN_METHOD.raw.val) = .invalidArgument ∧
    SomeIp.decodeCode c (UInt8.ofNat ids.ReturnCode.impl.E_NOT_READY.raw.val) = .unavailable ∧
    SomeIp.decodeCode c (UInt8.ofNat ids.ReturnCode.impl.E_NOT_REACHABLE.raw.val) = .internal ∧
    SomeIp.decodeCode c (UInt8.ofNat ids.ReturnCode.impl.E_TIMEOUT.raw.val) = .deadlineExceeded ∧
    SomeIp.decodeCode c (UInt8.ofNat ids.ReturnCode.impl.E_WRONG_PROTOCOL_VERSION.raw.val) = .failedPrecondition ∧
    SomeIp.decodeCode c (UInt8.ofNat ids.ReturnCode.impl.E_WRONG_INTERFACE_VERSION.raw.val) = .failedPrecondition ∧
    SomeIp.decodeCode c (UInt8.ofNat ids.ReturnCode.impl.E_MALFORMED_MESSAGE.raw.val) = .dataLoss ∧
    SomeIp.decodeCode c (UInt8.ofNat ids.ReturnCode.impl.E_WRONG_MESSAGE_TYPE.raw.val) = .invalidArgument ∧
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
  UpTransportSomeipCoreProofs.return_code_constants_refines c hc

theorem unit_context_new_refines (srv rem : SomeIp.Endpoint)
    (carrier : ids.Carrier) (dir : ids.Direction) :
    ∃ ctx, ids.UnitContext.impl.new carrier dir = ok ctx ∧
      absContext srv rem ctx =
        { server := srv
          remote := rem
          association := match carrier with | .Udp => none | .Tcp cid => some cid.raw.val
          fromServer := match dir with | .FromClient => false | .FromServer => true } :=
  UpTransportSomeipCoreProofs.unit_context_new_refines srv rem carrier dir

end Ids

section HeaderCodec

theorem checked_wire_length_refines (payload_len : Usize) :
    ∃ r, header.checked_wire_length payload_len = ok r ∧
      (match r with
       | .Ok len => payload_len.val + 8 < 2 ^ 32 ∧ len.val = payload_len.val + 8 ∧
           (absWire { service_id := 1#u16, method_or_event_id := 1#u16, length := len,
                      client_id := 0#u16, session_id := 1#u16, protocol_version := 1#u8,
                      interface_version := 1#u8, message_type := 0#u8, return_code := 0#u8 } []).length.toNat =
             payload_len.val + 8
       | .Err e => e = .PayloadLengthOverflow ∧ ¬ (payload_len.val + 8 < 2 ^ 32)) :=
  UpTransportSomeipCoreProofs.checked_wire_length_refines payload_len

theorem encode_header_into_refines (hdr : header.SomeIpHeader) (out : Array U8 16#usize) :
    ∃ res, header.encode_header_into hdr out = ok res ∧
      absArr res = (absWire hdr []).bytes :=
  UpTransportSomeipCoreProofs.encode_header_into_refines hdr out

theorem encode_message_into_refines (hdr : header.SomeIpHeader) (payload out : Slice U8) :
    ∃ r, header.encode_message_into hdr payload out = ok r ∧
      (match r with
       | (.Ok n, out') =>
         n.val = 16 + payload.length ∧
         n.val ≤ out.length ∧
         out'.length = out.length ∧
         hdr.length.val = payload.length + 8 ∧
         (absBytes out').take n.val = (absWire hdr (absBytes payload)).bytes ∧
         (absBytes out').drop n.val = (absBytes out).drop n.val
       | (.Err _, out') =>
         out' = out ∧
         (¬ (payload.length + 8 < 2 ^ 32) ∨
          hdr.length.val ≠ payload.length + 8 ∨
          out.length < 16 + payload.length)) :=
  UpTransportSomeipCoreProofs.encode_message_into_refines hdr payload out

theorem decode_message_refines (input : Slice U8) :
    ∃ r, header.decode_message input = ok r ∧
      (match r with
       | .Ok msg =>
         SomeIp.parse (absBytes input) = some (absMsg msg) ∧
         8 ≤ (absMsg msg).length.toNat ∧
         (absBytes input).length = (absMsg msg).length.toNat + 8 ∧
         (absMsg msg).protocol = 1 ∧
         SomeIp.wireDomain .major (absMsg msg).major.toNat = true ∧
         isStandardMessageTypeByte (absMsg msg).kind = true
       | .Err e =>
         match SomeIp.parse (absBytes input) with
         | none => e = .InputTooShort (Slice.len input) 16#usize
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
  UpTransportSomeipCoreProofs.decode_message_refines input

theorem header_parsed_message_type_refines (hdr : header.SomeIpHeader) :
    ∃ r, header.SomeIpHeader.impl.parsed_message_type hdr = ok r ∧
      match r with
      | some mt =>
        (absWire hdr []).kind = absMessageTypeByte mt ∧
        isStandardMessageTypeByte (absWire hdr []).kind = true
      | none => isStandardMessageTypeByte (absWire hdr []).kind = false :=
  UpTransportSomeipCoreProofs.header_parsed_message_type_refines hdr

theorem header_request_refines (route : mapping.RouteKey) (client : ids.ClientId)
    (session : ids.SessionId) (payload_len : Usize) (hroute : RouteKeyWf route) :
    ∃ r, header.SomeIpHeader.impl.request route client session payload_len = ok r ∧
      (match r with
       | .Ok hdr =>
         route.resource.raw.val < 32768 ∧
         SomeIp.wireDomain .service (absWire hdr []).service.toNat = true ∧
         SomeIp.wireDomain .major (absWire hdr []).major.toNat = true ∧
         SomeIp.wireDomain .method (absWire hdr []).resource.toNat = true ∧
         session.raw.val ≠ 0 ∧ payload_len.val + 8 < 2 ^ 32 ∧
         (absWire hdr []).service.toNat = route.service.raw.val ∧
         (absWire hdr []).resource.toNat = route.resource.raw.val ∧
         (absWire hdr []).length.toNat = payload_len.val + 8 ∧
         (absWire hdr []).client.toNat = client.raw.val ∧
         (absWire hdr []).session.toNat = session.raw.val ∧
         (absWire hdr []).protocol = 1 ∧
         (absWire hdr []).major.toNat = route.major.raw.val ∧
         (absWire hdr []).kind = 0x00 ∧
         (absWire hdr []).code = 0x00
       | .Err e =>
         (¬ (route.resource.raw.val < 32768) ∧ e = .RouteKindMismatch .Method .Event) ∨
         (route.resource.raw.val < 32768 ∧ session.raw.val = 0 ∧ e = .ZeroRequestSession) ∨
         (route.resource.raw.val < 32768 ∧ session.raw.val ≠ 0 ∧ ¬ (payload_len.val + 8 < 2 ^ 32) ∧
           e = .PayloadLengthOverflow)) :=
  UpTransportSomeipCoreProofs.header_request_refines route client session payload_len hroute

theorem header_event_refines (route : mapping.RouteKey) (session : ids.SessionId)
    (payload_len : Usize) (hroute : RouteKeyWf route) :
    ∃ r, header.SomeIpHeader.impl.event route session payload_len = ok r ∧
      (match r with
       | .Ok hdr =>
         32768 ≤ route.resource.raw.val ∧
         SomeIp.wireDomain .service (absWire hdr []).service.toNat = true ∧
         SomeIp.wireDomain .major (absWire hdr []).major.toNat = true ∧
         SomeIp.wireDomain .event (absWire hdr []).resource.toNat = true ∧
         payload_len.val + 8 < 2 ^ 32 ∧
         (absWire hdr []).service.toNat = route.service.raw.val ∧
         (absWire hdr []).resource.toNat = route.resource.raw.val ∧
         (absWire hdr []).length.toNat = payload_len.val + 8 ∧
         (absWire hdr []).client = 0 ∧
         (absWire hdr []).session.toNat = session.raw.val ∧
         (absWire hdr []).protocol = 1 ∧
         (absWire hdr []).major.toNat = route.major.raw.val ∧
         (absWire hdr []).kind = 0x02 ∧
         (absWire hdr []).code = 0x00
       | .Err e =>
         (route.resource.raw.val < 32768 ∧ e = .RouteKindMismatch .Event .Method) ∨
         (32768 ≤ route.resource.raw.val ∧ ¬ (payload_len.val + 8 < 2 ^ 32) ∧
           e = .PayloadLengthOverflow)) :=
  UpTransportSomeipCoreProofs.header_event_refines route session payload_len hroute

theorem header_answer_to_refines (req : header.SomeIpHeader) (kind : ids.MessageType)
    (code : ids.ReturnCode) (payload_len : Usize) :
    ∃ r, header.SomeIpHeader.impl.answer_to req kind code payload_len = ok r ∧
      (match r with
       | .Ok hdr =>
         (kind = .Response ∨ (kind = .Error ∧ code.raw.val ≠ 0)) ∧
         payload_len.val + 8 < 2 ^ 32 ∧
         (absWire hdr []).service = (SomeIp.generated (absWire req []) (UInt8.ofNat code.raw.val)).service ∧
         (absWire hdr []).resource = (SomeIp.generated (absWire req []) (UInt8.ofNat code.raw.val)).resource ∧
         (absWire hdr []).client = (SomeIp.generated (absWire req []) (UInt8.ofNat code.raw.val)).client ∧
         (absWire hdr []).session = (SomeIp.generated (absWire req []) (UInt8.ofNat code.raw.val)).session ∧
         (absWire hdr []).major = (SomeIp.generated (absWire req []) (UInt8.ofNat code.raw.val)).major ∧
         (absWire hdr []).protocol = 1 ∧
         (absWire hdr []).length.toNat = payload_len.val + 8 ∧
         (absWire hdr []).kind = (match kind with | .Response => 0x80 | _ => 0x81) ∧
         (absWire hdr []).code = UInt8.ofNat code.raw.val ∧
         ¬ ((absWire hdr []).kind = 0x81 ∧ (absWire hdr []).code = 0)
       | .Err e =>
         ((kind ≠ .Response ∧ kind ≠ .Error) ∧ ∃ raw, ids.MessageType.impl.as_u8 kind = ok raw ∧
           e = .InvalidAnswerMessageType raw) ∨
         (kind = .Error ∧ code.raw.val = 0 ∧ e = .ZeroErrorReturnCode) ∨
         ((kind = .Response ∨ (kind = .Error ∧ code.raw.val ≠ 0)) ∧
           ¬ (payload_len.val + 8 < 2 ^ 32) ∧ e = .PayloadLengthOverflow)) :=
  UpTransportSomeipCoreProofs.header_answer_to_refines req kind code payload_len

theorem message_new_accessors_refines (hdr : header.SomeIpHeader) (body : Slice U8) :
    ∃ msg h b, header.SomeIpMessage.impl.new hdr body = ok msg ∧
      header.SomeIpMessage.impl.header msg = ok h ∧
      header.SomeIpMessage.impl.body msg = ok b ∧
      absMsg msg = absWire h (absBytes b) ∧
      h = hdr ∧ b = body :=
  UpTransportSomeipCoreProofs.message_new_accessors_refines hdr body

end HeaderCodec

section ServiceTable

theorem collect_table_faults_refines (field : ids.IdentifierField)
    (rows : Slice table.IdentifierRow) (out : Slice table.TableFault) :
    ∃ r, table.collect_table_faults field rows out = ok r ∧
      let (summary, out') := r
      let faults := SomeIp.tableFaults (absField field) (absRows rows)
      out'.length = out.length ∧
      summary.written.val = min faults.length out'.length ∧
      summary.total.val = faults.length ∧
      (out'.val.take summary.written.val).map absFault = faults.take out'.length :=
  UpTransportSomeipCoreProofs.collect_table_faults_refines field rows out

theorem try_from_parts_refines (N : Usize) (field : ids.IdentifierField)
    (direct : Slice U16) (exceptions : Slice (U16 × U16)) :
    ∃ r, table.IdentifierTable.impl.try_from_parts N field direct exceptions = ok r ∧
      let specTbl : SomeIp.Table :=
        { field := absField field
          direct := direct.val.map (·.val)
          exceptions := exceptions.val.map (fun p => (p.1.val, p.2.val)) }
      core.result.Result.casesOn (motive := fun _ => Prop) r
        (fun tbl =>
          specTbl.rows.length ≤ N.val ∧
          SomeIp.conflict (absField field) specTbl.rows = none ∧
          tbl.field = field ∧
          TableWf tbl ∧
          (absTable tbl).rows = specTbl.rows)
        (fun e =>
          error.TableError.casesOn (motive := fun _ => Prop) e
            (fun f needed cap =>
              f = field ∧ cap = N ∧ specTbl.rows.length > N.val ∧
              needed.val = if exceptions.length > N.val then exceptions.length
                           else min Usize.max (N.val + 1))
            (fun f first total_faults =>
              f = field ∧ specTbl.rows.length ≤ N.val ∧
              SomeIp.conflict (absField field) specTbl.rows = some (absFault first) ∧
              total_faults.val = (SomeIp.tableFaults (absField field) specTbl.rows).length)) :=
  UpTransportSomeipCoreProofs.try_from_parts_refines N field direct exceptions

theorem table_with_direct_refines {N : Usize} (t : table.IdentifierTable N) (value : U16)
    (hwf : TableWf t) :
    ∃ r, table.IdentifierTable.impl.with_direct t value = ok r ∧
      let specTbl := deployedTable t value.val
      core.result.Result.casesOn (motive := fun _ => Prop) r
        (fun t' =>
          t'.field = t.field ∧
          TableWf t' ∧
          (absTable t').rows = specTbl.rows ∧
          SomeIp.conflict (absField t.field) specTbl.rows = none ∧
          (∀ inv y, SomeIp.translate (absTable t') inv y = SomeIp.translate specTbl inv y))
        (DirectRefusal t.field N specTbl.rows) :=
  UpTransportSomeipCoreProofs.table_with_direct_refines t value hwf

theorem table_to_wire_refines {N : Usize} (t : table.IdentifierTable N) (source : U16)
    (hwf : TableWf t) :
    ∃ r, table.IdentifierTable.impl.to_wire t source = ok r ∧
      r.map (·.val) = SomeIp.translate (absTable t) false source.val :=
  UpTransportSomeipCoreProofs.table_to_wire_refines t source hwf

theorem table_to_source_refines {N : Usize} (t : table.IdentifierTable N) (wire : U16)
    (hwf : TableWf t) :
    ∃ r, table.IdentifierTable.impl.to_source t wire = ok r ∧
      r.map (·.val) = SomeIp.translate (absTable t) true wire.val :=
  UpTransportSomeipCoreProofs.table_to_source_refines t wire hwf

theorem table_len_refines {N : Usize} (t : table.IdentifierTable N) (hwf : TableWf t) :
    ∃ l, table.IdentifierTable.impl.len t = ok l ∧
      l.val = (absTable t).rows.length :=
  UpTransportSomeipCoreProofs.table_len_refines t hwf

theorem table_is_empty_refines {N : Usize} (t : table.IdentifierTable N) (hwf : TableWf t) :
    ∃ b, table.IdentifierTable.impl.is_empty t = ok b ∧
      b = (absTable t).rows.isEmpty :=
  UpTransportSomeipCoreProofs.table_is_empty_refines t hwf

theorem table_eq_refines {N : Usize} (a b : table.IdentifierTable N)
    (ha : TableWf a) (hb : TableWf b) :
    ∃ r, table.IdentifierTable.Insts.CoreCmpPartialEqIdentifierTable.eq a b = ok r ∧
      core.cmp.PartialEq.eq (table.IdentifierTable.Insts.CoreCmpPartialEqIdentifierTable N) a b = ok r ∧
      r = ((absTable a).field == (absTable b).field && (absTable a).rows == (absTable b).rows) :=
  UpTransportSomeipCoreProofs.table_eq_refines a b ha hb

end ServiceTable

section UriMapping

theorem service_image_try_new_refines (service : ids.ServiceId) (inst : ids.InstanceId)
    (major : ids.InterfaceVersion) (resource : ids.ResourceId) :
    ∃ r, mapping.ServiceImage.impl.try_new service inst major resource = ok r ∧
      (match r with
       | .Ok img =>
         ServiceImageWf img ∧
         img.service = service ∧ img.instance = inst ∧
         img.major = major ∧ img.resource = resource ∧
         SomeIp.wireDomain .service service.raw.val = true ∧
         SomeIp.wireDomain .instanceId inst.raw.val = true ∧
         SomeIp.wireDomain .major major.raw.val = true ∧
         (if resource.raw.val < 32768 then SomeIp.wireDomain .method resource.raw.val = true
          else SomeIp.wireDomain .event resource.raw.val = true)
       | .Err e =>
         (SomeIp.wireDomain .service service.raw.val = false ∧
           e = .NoWireImage .Service service.raw) ∨
         (SomeIp.wireDomain .service service.raw.val = true ∧
          SomeIp.wireDomain .instanceId inst.raw.val = false ∧
           e = .NoWireImage .InstanceId inst.raw) ∨
         (SomeIp.wireDomain .service service.raw.val = true ∧
          SomeIp.wireDomain .instanceId inst.raw.val = true ∧
          SomeIp.wireDomain .major major.raw.val = false ∧
           e = .NoWireImage .Major (UScalar.cast .U16 major.raw)) ∨
         (SomeIp.wireDomain .service service.raw.val = true ∧
          SomeIp.wireDomain .instanceId inst.raw.val = true ∧
          SomeIp.wireDomain .major major.raw.val = true ∧
          ((resource.raw.val < 32768 ∧ SomeIp.wireDomain .method resource.raw.val = false ∧
            e = .NoWireImage .Method resource.raw) ∨
           (¬ (resource.raw.val < 32768) ∧ SomeIp.wireDomain .event resource.raw.val = false ∧
            e = .NoWireImage .Event resource.raw)))) :=
  UpTransportSomeipCoreProofs.service_image_try_new_refines service inst major resource

theorem service_image_route_key_refines (img : mapping.ServiceImage) (hwf : ServiceImageWf img) :
    ∃ rk, mapping.ServiceImage.impl.route_key img = ok rk ∧
      RouteKeyWf rk ∧
      UInt16.ofNat rk.service.raw.val = (absImage img).service ∧
      UInt8.ofNat rk.major.raw.val = (absImage img).major ∧
      UInt16.ofNat rk.resource.raw.val = (absImage img).resource :=
  UpTransportSomeipCoreProofs.service_image_route_key_refines img hwf

theorem route_key_try_from_parts_refines (service : ids.ServiceId)
    (major : ids.InterfaceVersion) (resource : ids.ResourceId) :
    ∃ r, mapping.RouteKey.impl.try_from_parts service major resource = ok r ∧
      (match r with
       | .Ok rk =>
         RouteKeyWf rk ∧
         rk.service = service ∧ rk.major = major ∧ rk.resource = resource ∧
         SomeIp.wireDomain .service service.raw.val = true ∧
         SomeIp.wireDomain .major major.raw.val = true ∧
         (if resource.raw.val < 32768 then SomeIp.wireDomain .method resource.raw.val = true
          else SomeIp.wireDomain .event resource.raw.val = true)
       | .Err e =>
         (SomeIp.wireDomain .service service.raw.val = false ∧
           e = .NoWireImage .Service service.raw) ∨
         (SomeIp.wireDomain .service service.raw.val = true ∧
          SomeIp.wireDomain .major major.raw.val = false ∧
           e = .NoWireImage .Major (UScalar.cast .U16 major.raw)) ∨
         (SomeIp.wireDomain .service service.raw.val = true ∧
          SomeIp.wireDomain .major major.raw.val = true ∧
          ((resource.raw.val < 32768 ∧ SomeIp.wireDomain .method resource.raw.val = false ∧
            e = .NoWireImage .Method resource.raw) ∨
           (¬ (resource.raw.val < 32768) ∧ SomeIp.wireDomain .event resource.raw.val = false ∧
            e = .NoWireImage .Event resource.raw)))) :=
  UpTransportSomeipCoreProofs.route_key_try_from_parts_refines service major resource

theorem route_key_method_refines (service : U16) (major : U8) (method_id : U16) :
    ∃ r, mapping.RouteKey.impl.method service major method_id = ok r ∧
      (match r with
       | .Ok rk =>
         RouteKeyWf rk ∧
         rk.service.raw = service ∧ rk.major.raw = major ∧ rk.resource.raw = method_id ∧
         SomeIp.wireDomain .service service.val = true ∧
         SomeIp.wireDomain .major major.val = true ∧
         SomeIp.wireDomain .method method_id.val = true
       | .Err e =>
         (SomeIp.wireDomain .service service.val = false ∧
           e = .NoWireImage .Service service) ∨
         (SomeIp.wireDomain .service service.val = true ∧
          SomeIp.wireDomain .major major.val = false ∧
           e = .NoWireImage .Major (UScalar.cast .U16 major)) ∨
         (SomeIp.wireDomain .service service.val = true ∧
          SomeIp.wireDomain .major major.val = true ∧
          SomeIp.wireDomain .method method_id.val = false ∧
           e = .NoWireImage .Method method_id)) :=
  UpTransportSomeipCoreProofs.route_key_method_refines service major method_id

theorem route_key_event_refines (service : U16) (major : U8) (event_id : U16) :
    ∃ r, mapping.RouteKey.impl.event service major event_id = ok r ∧
      (match r with
       | .Ok rk =>
         RouteKeyWf rk ∧
         rk.service.raw = service ∧ rk.major.raw = major ∧ rk.resource.raw = event_id ∧
         SomeIp.wireDomain .service service.val = true ∧
         SomeIp.wireDomain .major major.val = true ∧
         SomeIp.wireDomain .event event_id.val = true
       | .Err e =>
         (SomeIp.wireDomain .service service.val = false ∧
           e = .NoWireImage .Service service) ∨
         (SomeIp.wireDomain .service service.val = true ∧
          SomeIp.wireDomain .major major.val = false ∧
           e = .NoWireImage .Major (UScalar.cast .U16 major)) ∨
         (SomeIp.wireDomain .service service.val = true ∧
          SomeIp.wireDomain .major major.val = true ∧
          SomeIp.wireDomain .event event_id.val = false ∧
           e = .NoWireImage .Event event_id)) :=
  UpTransportSomeipCoreProofs.route_key_event_refines service major event_id

theorem uri_mapping_identity_refines (N : Usize) :
    ∃ m, mapping.UriMapping.impl.identity N = ok m ∧
      MappingWf m ∧
      (∀ field x, absMapField m field false x = Option.guard (SomeIp.wireDomain (absField field)) x) :=
  UpTransportSomeipCoreProofs.uri_mapping_identity_refines N

theorem uri_mapping_with_table_refines {N : Usize} (m : mapping.UriMapping N)
    (tbl : table.IdentifierTable N) (hm : MappingWf m) (ht : TableWf tbl) :
    ∃ r, mapping.UriMapping.impl.with_table m tbl = ok r ∧
      core.result.Result.casesOn (motive := fun _ => Prop) r
        (fun m' =>
          mappingSlot m tbl.field = none ∧ m' = installAt m tbl.field tbl ∧ MappingWf m' ∧
          ∀ inv x, absMapField m' tbl.field inv x = SomeIp.translate (absTable tbl) inv x)
        (fun e => (mappingSlot m tbl.field).isSome = true ∧ e = .DuplicateField tbl.field) :=
  UpTransportSomeipCoreProofs.uri_mapping_with_table_refines m tbl hm ht

theorem deploy_for_uri_refines {N : Usize} (m : mapping.UriMapping N) (uri : up_core.uri.UUri)
    (hm : MappingWf m)
    (b_valid b_conc : Bool)
    (hv : up_core.uri.UUri.impl.is_valid uri = ok b_valid)
    (hc : up_core.uri.UUri.impl.is_concrete uri = ok b_conc) :
    ∃ r, mapping.UriMapping.impl.deploy_for_uri m uri = ok r ∧
      core.result.Result.casesOn (motive := fun _ => Prop) r
        (fun m' =>
          b_valid = true ∧ b_conc = true ∧
          ((1 ≤ uri.resource_field.val ∧ uri.resource_field.val ≤ 32767) ∨
           (32768 ≤ uri.resource_field.val ∧ uri.resource_field.val ≤ 65534)) ∧
          MappingWf m' ∧
          (∀ field, SlotDeployed (uriContract uri) (mappingSlot m field) (mappingSlot m' field)) ∧
          (if (uriContract uri).kind == .request then m'.event = m.event else m'.method = m.method) ∧
          (∀ field inv x,
            absMapField m' field inv x =
              Option.casesOn (motive := fun _ => Option Nat) (mappingSlot m field)
                (Option.guard (SomeIp.wireDomain (absField field)) x)
                (fun t => SomeIp.translate (SomeIp.deployed (uriContract uri) (absTable t)) inv x)))
        (fun e =>
          ((b_valid = false ∨ b_conc = false) ∧ e = .NonConcreteUri) ∨
          (b_valid = true ∧ b_conc = true ∧
           ¬ (1 ≤ uri.resource_field.val ∧ uri.resource_field.val ≤ 32767) ∧
           ¬ (32768 ≤ uri.resource_field.val ∧ uri.resource_field.val ≤ 65534) ∧
           e = .InvalidResource uri.resource_field) ∨
          (b_valid = true ∧ b_conc = true ∧
           ((1 ≤ uri.resource_field.val ∧ uri.resource_field.val ≤ 32767) ∨
            (32768 ≤ uri.resource_field.val ∧ uri.resource_field.val ≤ 65534)) ∧
           FirstDeploymentRefusal (uriContract uri) m e)) :=
  UpTransportSomeipCoreProofs.deploy_for_uri_refines m uri hm b_valid b_conc hv hc

theorem map_to_wire_refines {N : Usize} (m : mapping.UriMapping N)
    (field : ids.IdentifierField) (value : U16) (hm : MappingWf m) :
    ∃ r, mapping.UriMapping.impl.map_to_wire m field value = ok r ∧
      (match r with
       | .Ok w =>
         (match (match field with
                 | .Service => m.service | .InstanceId => m.instance | .Major => m.major
                 | .Method => m.method | .Event => m.event) with
          | none => Option.guard (SomeIp.wireDomain (absField field)) value.val
          | some t => SomeIp.translate (absTable t) false value.val) = some w.val
       | .Err _ =>
         (match (match field with
                 | .Service => m.service | .InstanceId => m.instance | .Major => m.major
                 | .Method => m.method | .Event => m.event) with
          | none => Option.guard (SomeIp.wireDomain (absField field)) value.val
          | some t => SomeIp.translate (absTable t) false value.val) = none) :=
  UpTransportSomeipCoreProofs.map_to_wire_refines m field value hm

theorem map_to_source_refines {N : Usize} (m : mapping.UriMapping N)
    (field : ids.IdentifierField) (value : U16) (hm : MappingWf m) :
    ∃ r, mapping.UriMapping.impl.map_to_source m field value = ok r ∧
      (match r with
       | .Ok s =>
         (match (match field with
                 | .Service => m.service | .InstanceId => m.instance | .Major => m.major
                 | .Method => m.method | .Event => m.event) with
          | none => Option.guard (SomeIp.wireDomain (absField field)) value.val
          | some t => SomeIp.translate (absTable t) true value.val) = some s.val
       | .Err _ =>
         (match (match field with
                 | .Service => m.service | .InstanceId => m.instance | .Major => m.major
                 | .Method => m.method | .Event => m.event) with
          | none => Option.guard (SomeIp.wireDomain (absField field)) value.val
          | some t => SomeIp.translate (absTable t) true value.val) = none) :=
  UpTransportSomeipCoreProofs.map_to_source_refines m field value hm

theorem to_image_refines {N : Usize} (m : mapping.UriMapping N) (uri : up_core.uri.UUri)
    (hm : MappingWf m)
    (b_valid b_conc : Bool)
    (hv : up_core.uri.UUri.impl.is_valid uri = ok b_valid)
    (hc : up_core.uri.UUri.impl.is_concrete uri = ok b_conc) :
    ∃ r, mapping.UriMapping.impl.to_image m uri = ok r ∧
      let svc := uri.entity_field.packed.val % 65536
      let inst := uri.entity_field.packed.val / 65536
      let maj := uri.major_field.val
      let res := uri.resource_field.val
      match r with
      | .Ok img =>
        b_valid = true ∧ b_conc = true ∧
        ServiceImageWf img ∧
        absToImage m svc inst maj res = some (absImage img : SomeIp.Image) ∧
        absMapField m .Service false svc = some (absImage img).service.toNat ∧
        absMapField m .InstanceId false inst = some (absImage img).instanceId.toNat ∧
        absMapField m .Major false maj = some (absImage img).major.toNat ∧
        ((1 ≤ res ∧ res ≤ 32767 ∧
            absMapField m .Method false res = some (absImage img).resource.toNat ∧
            SomeIp.wireDomain .method (absImage img).resource.toNat = true) ∨
         (32768 ≤ res ∧ res ≤ 65534 ∧
            absMapField m .Event false res = some (absImage img).resource.toNat ∧
            SomeIp.wireDomain .event (absImage img).resource.toNat = true))
      | .Err _ =>
        b_valid = false ∨ b_conc = false ∨ absToImage m svc inst maj res = none :=
  UpTransportSomeipCoreProofs.to_image_refines m uri hm b_valid b_conc hv hc

theorem to_uri_refines {N : Usize} (m : mapping.UriMapping N) (img : mapping.ServiceImage)
    (authority : up_core.uri.AuthorityName)
    (hm : MappingWf m)
    (b_valid b_wild : Bool)
    (hv : up_core.uri.authority.AuthorityName.impl.is_valid authority = ok b_valid)
    (hw : up_core.uri.authority.AuthorityName.impl.is_wildcard authority = ok b_wild) :
    ∃ r, mapping.UriMapping.impl.to_uri m img authority = ok r ∧
      match r with
      | .Ok uri =>
        b_valid = true ∧ b_wild = false ∧
        uri.authority_field = authority ∧
        let svc := uri.entity_field.packed.val % 65536
        let inst := uri.entity_field.packed.val / 65536
        let maj := uri.major_field.val
        let res := uri.resource_field.val
        absToUri m img = some (svc, inst, maj, res) ∧
        SomeIp.sourceDomain .service svc = true ∧
        SomeIp.sourceDomain .instanceId inst = true ∧
        SomeIp.sourceDomain .major maj = true ∧
        absMapField m .Service true img.service.raw.val = some svc ∧
        absMapField m .InstanceId true img.instance.raw.val = some inst ∧
        absMapField m .Major true img.major.raw.val = some maj ∧
        ((0 < img.resource.raw.val ∧ img.resource.raw.val < 32768 ∧
            absMapField m .Method true img.resource.raw.val = some res ∧
            SomeIp.sourceDomain .method res = true) ∨
         (32768 ≤ img.resource.raw.val ∧ img.resource.raw.val < 65535 ∧
            absMapField m .Event true img.resource.raw.val = some res ∧
            SomeIp.sourceDomain .event res = true))
      | .Err _ =>
        b_valid = false ∨ b_wild = true ∨ absToUri m img = none :=
  UpTransportSomeipCoreProofs.to_uri_refines m img authority hm b_valid b_wild hv hw

end UriMapping

section MagicCookies

theorem is_magic_cookie_refines (srv rem : SomeIp.Endpoint)
    (ctx : ids.UnitContext) (msg : header.SomeIpMessage) :
    ∃ r, cookie.is_magic_cookie ctx msg = ok r ∧
      r = SomeIp.cookie (absContext srv rem ctx) (absMsg msg) :=
  UpTransportSomeipCoreProofs.is_magic_cookie_refines srv rem ctx msg

theorem client_magic_cookie_refines (srv rem : SomeIp.Endpoint) (conn : Nat) :
    ∃ w, SomeIp.parse (absArr cookie.CLIENT_MAGIC_COOKIE) = some w ∧
      w.bytes = absArr cookie.CLIENT_MAGIC_COOKIE ∧
      SomeIp.cookie { server := srv, remote := rem, association := some conn, fromServer := false } w = true ∧
      SomeIp.cookie { server := srv, remote := rem, association := none, fromServer := false } w = false :=
  UpTransportSomeipCoreProofs.client_magic_cookie_refines srv rem conn

theorem server_magic_cookie_refines (srv rem : SomeIp.Endpoint) (conn : Nat) :
    ∃ w, SomeIp.parse (absArr cookie.SERVER_MAGIC_COOKIE) = some w ∧
      w.bytes = absArr cookie.SERVER_MAGIC_COOKIE ∧
      SomeIp.cookie { server := srv, remote := rem, association := some conn, fromServer := true } w = true ∧
      SomeIp.cookie { server := srv, remote := rem, association := none, fromServer := true } w = false :=
  UpTransportSomeipCoreProofs.server_magic_cookie_refines srv rem conn

end MagicCookies

end UpTransportSomeipContract
