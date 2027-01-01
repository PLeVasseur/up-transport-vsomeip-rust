-- SPDX-License-Identifier: Apache-2.0
import UpTransportSomeipCoreProofs.Common

/-!
# Identifier domain, message-type, return-code, and context proofs

Refines every extracted `ids::*` definition against live `UPProtocol.Spec.Transport.SomeIp`.
-/

open Aeneas Aeneas.Std Result
open UPProtocol.Transport
open UpTransportSomeipCore

namespace UpTransportSomeipCoreProofs

/-- Every wire-valid identifier is also source-valid in `SomeIp`. -/
theorem wireDomain_implies_sourceDomain (f : SomeIp.Field) (x : Nat)
    (h : SomeIp.wireDomain f x = true) : SomeIp.sourceDomain f x = true := by
  unfold SomeIp.wireDomain at h
  simp only [Bool.and_eq_true] at h
  exact h.1

/-- Method and event source domains are disjoint in the pinned Lean spec. -/
theorem sourceDomain_method_event_disjoint (x : Nat) :
    ¬ (SomeIp.sourceDomain .method x = true ∧ SomeIp.sourceDomain .event x = true) := by
  simp only [SomeIp.sourceDomain, Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- `ids::IdentifierField::eq` (and its `PartialEq` dictionary) matches structural equality of `SomeIp.Field`. -/
theorem identifier_field_eq_refines (a b : ids.IdentifierField) :
    ∃ r, ids.IdentifierField.Insts.CoreCmpPartialEqIdentifierField.eq a b = ok r ∧
      core.cmp.PartialEq.eq ids.IdentifierField.Insts.CoreCmpPartialEqIdentifierField a b = ok r ∧
      r = (absField a == absField b) := by
  unfold ids.IdentifierField.Insts.CoreCmpPartialEqIdentifierField.eq
  cases a <;> cases b <;>
    refine ⟨_, rfl, rfl, ?_⟩ <;>
    simp [ids.IdentifierField.read_discriminant, absField]

private theorem range_check_refines (lo hi value : U16) (p : Bool)
    (hp : p = (decide (lo.val ≤ value.val) && decide (value.val ≤ hi.val))) :
    ∃ r, (if value >= lo then ok (decide (value ≤ hi)) else ok false) = ok r ∧ r = p := by
  by_cases hge : value ≥ lo
  · simp only [hge, ↓reduceIte]
    have hge' : lo.val ≤ value.val := by scalar_tac
    by_cases hle : value ≤ hi
    · have hle' : value.val ≤ hi.val := by scalar_tac
      exact ⟨true, by simp [hle], by simp [hp, hge', hle']⟩
    · have hle' : ¬ (value.val ≤ hi.val) := by scalar_tac
      exact ⟨false, by simp [hle], by simp [hp, hge', hle']⟩
  · simp only [hge, ↓reduceIte]
    have hge' : ¬ (lo.val ≤ value.val) := by scalar_tac
    exact ⟨false, rfl, by simp [hp, hge']⟩

/-- `ids::is_source_valid` agrees exactly with `UPProtocol.Transport.SomeIp.sourceDomain`. -/
theorem is_source_valid_refines (field : ids.IdentifierField) (value : U16) :
    ∃ r, ids.is_source_valid field value = ok r ∧
      r = SomeIp.sourceDomain (absField field) value.val := by
  unfold ids.is_source_valid
  cases field with
  | Service =>
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
    refine range_check_refines 0#u16 65534#u16 value _ ?_
    simp only [absField, SomeIp.sourceDomain, show (0#u16).val = 0 by rfl,
      show (65534#u16).val = 65534 by rfl]
    by_cases h : value.val < 65535 <;> simp [h] <;> omega
  | InstanceId =>
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
    refine range_check_refines 1#u16 65534#u16 value _ ?_
    simp only [absField, SomeIp.sourceDomain, show (1#u16).val = 1 by rfl,
      show (65534#u16).val = 65534 by rfl]
    by_cases h1 : 0 < value.val <;> by_cases h2 : value.val < 65535 <;> simp [h1, h2] <;> omega
  | Major =>
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
    refine range_check_refines 0#u16 254#u16 value _ ?_
    simp only [absField, SomeIp.sourceDomain, show (0#u16).val = 0 by rfl,
      show (254#u16).val = 254 by rfl]
    by_cases h : value.val < 255 <;> simp [h] <;> omega
  | Method =>
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
    refine range_check_refines 1#u16 32767#u16 value _ ?_
    simp only [absField, SomeIp.sourceDomain, show (1#u16).val = 1 by rfl,
      show (32767#u16).val = 32767 by rfl]
    by_cases h1 : 0 < value.val <;> by_cases h2 : value.val < 32768 <;> simp [h1, h2] <;> omega
  | Event =>
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
    refine range_check_refines 32768#u16 65534#u16 value _ ?_
    simp only [absField, SomeIp.sourceDomain, show (32768#u16).val = 32768 by rfl,
      show (65534#u16).val = 65534 by rfl]
    by_cases h1 : 32768 ≤ value.val <;> by_cases h2 : value.val < 65535 <;> simp [h1, h2] <;> omega

/-- `ids::is_wire_valid` agrees exactly with `UPProtocol.Transport.SomeIp.wireDomain`. -/
theorem is_wire_valid_refines (field : ids.IdentifierField) (value : U16) :
    ∃ r, ids.is_wire_valid field value = ok r ∧
      r = SomeIp.wireDomain (absField field) value.val := by
  unfold ids.is_wire_valid
  cases field with
  | Service =>
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
    refine range_check_refines 1#u16 65533#u16 value _ ?_
    simp only [absField, SomeIp.wireDomain, SomeIp.sourceDomain, show (1#u16).val = 1 by rfl,
      show (65533#u16).val = 65533 by rfl]
    by_cases h1 : 1 ≤ value.val
    · by_cases h2 : value.val ≤ 65533
      · simp [h1, h2, show 0 < value.val ↔ 1 ≤ value.val by omega,
          show value.val < 65535 ↔ value.val ≤ 65534 by omega]
        omega
      · simp [h1, h2]
    · simp [h1, show ¬ (0 < value.val) by omega]
  | InstanceId =>
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
    refine range_check_refines 1#u16 65534#u16 value _ ?_
    simp only [absField, SomeIp.wireDomain, SomeIp.sourceDomain, show (1#u16).val = 1 by rfl,
      show (65534#u16).val = 65534 by rfl]
    by_cases h1 : 0 < value.val <;> by_cases h2 : value.val < 65535 <;> simp [h1, h2] <;> omega
  | Major =>
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
    refine range_check_refines 0#u16 254#u16 value _ ?_
    simp only [absField, SomeIp.wireDomain, SomeIp.sourceDomain, show (0#u16).val = 0 by rfl,
      show (254#u16).val = 254 by rfl]
    by_cases h : value.val < 255 <;> simp [h] <;> omega
  | Method =>
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
    refine range_check_refines 1#u16 32766#u16 value _ ?_
    simp only [absField, SomeIp.wireDomain, SomeIp.sourceDomain, show (1#u16).val = 1 by rfl,
      show (32766#u16).val = 32766 by rfl]
    by_cases h1 : 1 ≤ value.val <;> by_cases h2 : value.val ≤ 32766 <;>
      by_cases h3 : value.val = 32767 <;> simp [h1, h2, h3] <;> omega
  | Event =>
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
    refine range_check_refines 32769#u16 65534#u16 value _ ?_
    simp only [absField, SomeIp.wireDomain, SomeIp.sourceDomain, show (32769#u16).val = 32769 by rfl,
      show (65534#u16).val = 65534 by rfl]
    by_cases h1 : 32769 ≤ value.val <;> by_cases h2 : value.val ≤ 65534 <;>
      by_cases h3 : value.val = 32768 <;> simp [h1, h2, h3] <;> omega

/-- `ids::ServiceId::try_new_source` refines `SomeIp.sourceDomain .service`. -/
theorem service_id_try_new_source_refines (value : U16) :
    ∃ r, ids.ServiceId.impl.try_new_source value = ok r ∧
      r = if SomeIp.sourceDomain .service value.val then some { raw := value } else none := by
  unfold ids.ServiceId.impl.try_new_source
  obtain ⟨b, hb, hbeq⟩ := is_source_valid_refines .Service value
  rw [hb]
  simp only [bind_ok, absField] at hbeq ⊢
  rw [hbeq]
  cases SomeIp.sourceDomain .service value.val <;> exact ⟨_, rfl, rfl⟩

/-- `ids::ServiceId::try_new_wire` refines `SomeIp.wireDomain .service`. -/
theorem service_id_try_new_wire_refines (value : U16) :
    ∃ r, ids.ServiceId.impl.try_new_wire value = ok r ∧
      r = if SomeIp.wireDomain .service value.val then some { raw := value } else none := by
  unfold ids.ServiceId.impl.try_new_wire
  obtain ⟨b, hb, hbeq⟩ := is_wire_valid_refines .Service value
  rw [hb]
  simp only [bind_ok, absField] at hbeq ⊢
  rw [hbeq]
  cases SomeIp.wireDomain .service value.val <;> exact ⟨_, rfl, rfl⟩

/-- `ids::ServiceId::is_wire_valid` agrees with `SomeIp.wireDomain .service`. -/
theorem service_id_is_wire_valid_refines (s : ids.ServiceId) :
    ∃ r, ids.ServiceId.impl.is_wire_valid s = ok r ∧
      r = SomeIp.wireDomain .service s.raw.val := by
  unfold ids.ServiceId.impl.is_wire_valid
  exact is_wire_valid_refines .Service s.raw

/-- `ids::InstanceId::try_new` refines `SomeIp.wireDomain .instanceId`. -/
theorem instance_id_try_new_refines (value : U16) :
    ∃ r, ids.InstanceId.impl.try_new value = ok r ∧
      r = if SomeIp.wireDomain .instanceId value.val then some { raw := value } else none := by
  unfold ids.InstanceId.impl.try_new
  obtain ⟨b, hb, hbeq⟩ := is_wire_valid_refines .InstanceId value
  rw [hb]
  simp only [bind_ok, absField] at hbeq ⊢
  rw [hbeq]
  cases SomeIp.wireDomain .instanceId value.val <;> exact ⟨_, rfl, rfl⟩

/-- `ids::InterfaceVersion::try_new` refines `SomeIp.wireDomain .major`. -/
theorem interface_version_try_new_refines (value : U8) :
    ∃ r, ids.InterfaceVersion.impl.try_new value = ok r ∧
      r = if SomeIp.wireDomain .major value.val then some { raw := value } else none := by
  unfold ids.InterfaceVersion.impl.try_new
  simp only [lift, bind_ok]
  obtain ⟨b, hb, hbeq⟩ := is_wire_valid_refines .Major
    (core.num.U16.from_be_bytes (Array.make 2#usize [0#u8, value]))
  rw [hb]
  have hbe : (core.num.U16.from_be_bytes (Array.make 2#usize [0#u8, value])).val = value.val := by
    rw [u16_from_be_bytes_val]; simp
  simp only [bind_ok, absField, hbe] at hbeq ⊢
  rw [hbeq]
  cases SomeIp.wireDomain .major value.val <;> exact ⟨_, rfl, rfl⟩

/-- `ids::ResourceId::try_new_method_source` refines `SomeIp.sourceDomain .method`. -/
theorem resource_id_try_new_method_source_refines (value : U16) :
    ∃ r, ids.ResourceId.impl.try_new_method_source value = ok r ∧
      r = if SomeIp.sourceDomain .method value.val then some { raw := value } else none := by
  unfold ids.ResourceId.impl.try_new_method_source
  obtain ⟨b, hb, hbeq⟩ := is_source_valid_refines .Method value
  rw [hb]
  simp only [bind_ok, absField] at hbeq ⊢
  rw [hbeq]
  cases SomeIp.sourceDomain .method value.val <;> exact ⟨_, rfl, rfl⟩

/-- `ids::ResourceId::try_new_method_wire` refines `SomeIp.wireDomain .method`. -/
theorem resource_id_try_new_method_wire_refines (value : U16) :
    ∃ r, ids.ResourceId.impl.try_new_method_wire value = ok r ∧
      r = if SomeIp.wireDomain .method value.val then some { raw := value } else none := by
  unfold ids.ResourceId.impl.try_new_method_wire
  obtain ⟨b, hb, hbeq⟩ := is_wire_valid_refines .Method value
  rw [hb]
  simp only [bind_ok, absField] at hbeq ⊢
  rw [hbeq]
  cases SomeIp.wireDomain .method value.val <;> exact ⟨_, rfl, rfl⟩

/-- `ids::ResourceId::try_new_event_source` refines `SomeIp.sourceDomain .event`. -/
theorem resource_id_try_new_event_source_refines (value : U16) :
    ∃ r, ids.ResourceId.impl.try_new_event_source value = ok r ∧
      r = if SomeIp.sourceDomain .event value.val then some { raw := value } else none := by
  unfold ids.ResourceId.impl.try_new_event_source
  obtain ⟨b, hb, hbeq⟩ := is_source_valid_refines .Event value
  rw [hb]
  simp only [bind_ok, absField] at hbeq ⊢
  rw [hbeq]
  cases SomeIp.sourceDomain .event value.val <;> exact ⟨_, rfl, rfl⟩

/-- `ids::ResourceId::try_new_event_wire` refines `SomeIp.wireDomain .event`. -/
theorem resource_id_try_new_event_wire_refines (value : U16) :
    ∃ r, ids.ResourceId.impl.try_new_event_wire value = ok r ∧
      r = if SomeIp.wireDomain .event value.val then some { raw := value } else none := by
  unfold ids.ResourceId.impl.try_new_event_wire
  obtain ⟨b, hb, hbeq⟩ := is_wire_valid_refines .Event value
  rw [hb]
  simp only [bind_ok, absField] at hbeq ⊢
  rw [hbeq]
  cases SomeIp.wireDomain .event value.val <;> exact ⟨_, rfl, rfl⟩

/-- `ids::ResourceId::is_wire_valid` agrees with `SomeIp.wireDomain` for its method/event kind. -/
theorem resource_id_is_wire_valid_refines (res : ids.ResourceId) :
    ∃ r, ids.ResourceId.impl.is_wire_valid res = ok r ∧
      r = if res.raw.val < 32768
          then SomeIp.wireDomain .method res.raw.val
          else SomeIp.wireDomain .event res.raw.val := by
  unfold ids.ResourceId.impl.is_wire_valid ids.ResourceId.impl.kind
  by_cases hlt : res.raw < 32768#u16
  · have hltv : res.raw.val < 32768 := by scalar_tac
    simp only [hlt, ↓reduceIte, bind_ok]
    obtain ⟨r, hr, hreq⟩ := is_wire_valid_refines .Method res.raw
    exact ⟨r, hr, by simpa [hltv, absField] using hreq⟩
  · have hgev : ¬ (res.raw.val < 32768) := by scalar_tac
    simp only [hlt, ↓reduceIte, bind_ok]
    obtain ⟨r, hr, hreq⟩ := is_wire_valid_refines .Event res.raw
    exact ⟨r, hr, by simpa [hgev, absField] using hreq⟩

/-- Standard SOME/IP message types recognized by `SomeIp.inbound` (unsegmented + TP segmented). -/
def isStandardMessageTypeByte (b : UInt8) : Bool :=
  ([0, 1, 2, 128, 129] : List UInt8).contains b ||
  ([32, 33, 34, 160, 161] : List UInt8).contains b

/-- Spec-level byte value for each `ids.MessageType`. -/
def absMessageTypeByte : ids.MessageType → UInt8
  | .Request => 0x00
  | .RequestNoReturn => 0x01
  | .Notification => 0x02
  | .Response => 0x80
  | .Error => 0x81
  | .TpRequest => 0x20
  | .TpRequestNoReturn => 0x21
  | .TpNotification => 0x22
  | .TpResponse => 0xA0
  | .TpError => 0xA1

/-- `ids::MessageType::as_u8` produces the exact wire octet in `isStandardMessageTypeByte`. -/
theorem message_type_as_u8_refines (mt : ids.MessageType) :
    ∃ raw, ids.MessageType.impl.as_u8 mt = ok raw ∧
      UInt8.ofNat raw.val = absMessageTypeByte mt ∧
      isStandardMessageTypeByte (UInt8.ofNat raw.val) = true := by
  cases mt <;>
    (simp only [ids.MessageType.impl.as_u8, bind_ok, Bool.false_eq_true, ↓reduceIte];
     refine ⟨_, rfl, by decide, by decide⟩)

private def evalFromU8 (raw : U8) : Option ids.MessageType :=
  let i := raw &&& 32#u8
  let base := raw &&& 223#u8
  let i1 := base &&& 128#u8
  if i1 = 0#u8 then
    if base = 0#u8 then if i != 0#u8 then some .TpRequest else some .Request
    else if base = 1#u8 then if i != 0#u8 then some .TpRequestNoReturn else some .RequestNoReturn
    else if base = 2#u8 then if i != 0#u8 then some .TpNotification else some .Notification
    else none
  else
    if base = 128#u8 then if i != 0#u8 then some .TpResponse else some .Response
    else if base = 129#u8 then if i != 0#u8 then some .TpError else some .Error
    else none

private theorem from_u8_eq_eval (raw : U8) :
    ids.MessageType.impl.from_u8 raw = ok (evalFromU8 raw) := by
  unfold ids.MessageType.impl.from_u8 evalFromU8
  simp only [lift, bind_ok]
  split
  · split
    · split <;> rfl
    · split
      · split <;> rfl
      · split
        · split <;> rfl
        · rfl
  · split
    · split <;> rfl
    · split
      · split <;> rfl
      · rfl

private theorem eval_from_u8_bv (bv : BitVec 8) :
    match evalFromU8 (UScalar.mk bv) with
    | some mt =>
      UInt8.ofNat (UScalar.mk bv : U8).val = absMessageTypeByte mt ∧
      isStandardMessageTypeByte (UInt8.ofNat (UScalar.mk bv : U8).val) = true
    | none => isStandardMessageTypeByte (UInt8.ofNat (UScalar.mk bv : U8).val) = false := by
  have hdec : (List.range 16).all (fun hi => (List.range 16).all (fun lo =>
      let raw : U8 := UScalar.mk (BitVec.ofNat 8 (hi * 16 + lo))
      match evalFromU8 raw with
      | some mt =>
        (UInt8.ofNat raw.val == absMessageTypeByte mt) &&
        isStandardMessageTypeByte (UInt8.ofNat raw.val)
      | none => !isStandardMessageTypeByte (UInt8.ofNat raw.val))) = true := by decide
  have h1 := List.all_eq_true.mp hdec (bv.toNat / 16) (List.mem_range.mpr (by have := bv.isLt; omega))
  have h := List.all_eq_true.mp h1 (bv.toNat % 16) (List.mem_range.mpr (by omega))
  have hbv : BitVec.ofNat 8 (bv.toNat / 16 * 16 + bv.toNat % 16) = bv := by
    rw [show bv.toNat / 16 * 16 + bv.toNat % 16 = bv.toNat by omega]; simp
  dsimp only at h
  rw [hbv] at h
  cases he : evalFromU8 (UScalar.mk bv) with
  | some mt =>
    rw [he] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact h
  | none =>
    rw [he] at h
    simp only [Bool.not_eq_true'] at h
    exact h

/-- `ids::MessageType::from_u8` accepts iff the octet lies in the exact 10 standard SOME/IP
    message types checked by `SomeIp.inbound` (`[0,1,2,128,129]` ∪ `[32,33,34,160,161]`), and
    round-trips with `MessageType::as_u8`. -/
theorem message_type_from_u8_refines (raw : U8) :
    ∃ r, ids.MessageType.impl.from_u8 raw = ok r ∧
      match r with
      | some mt =>
        UInt8.ofNat raw.val = absMessageTypeByte mt ∧
        isStandardMessageTypeByte (UInt8.ofNat raw.val) = true ∧
        ids.MessageType.impl.as_u8 mt = ok raw
      | none => isStandardMessageTypeByte (UInt8.ofNat raw.val) = false := by
  cases raw with
  | mk bv =>
    refine ⟨evalFromU8 (UScalar.mk bv), from_u8_eq_eval (UScalar.mk bv), ?_⟩
    have hspec := eval_from_u8_bv bv
    cases he : evalFromU8 (UScalar.mk bv) with
    | none => rw [he] at hspec; exact hspec
    | some mt =>
      rw [he] at hspec
      obtain ⟨hbyte, hstd⟩ := hspec
      refine ⟨hbyte, hstd, ?_⟩
      obtain ⟨b, hb, hbeq, _⟩ := message_type_as_u8_refines mt
      have hv : b.val = (UScalar.mk bv : U8).val := by
        have h1 : (UInt8.ofNat b.val).toNat = (UInt8.ofNat (UScalar.mk bv : U8).val).toNat :=
          congrArg UInt8.toNat (hbeq.trans hbyte.symm)
        rw [UInt8.toNat_ofNat', UInt8.toNat_ofNat',
          Nat.mod_eq_of_lt (by scalar_tac : b.val < 256),
          Nat.mod_eq_of_lt (by scalar_tac : (UScalar.mk bv : U8).val < 256)] at h1
        exact h1
      rw [hb, UScalar.eq_of_val_eq hv]

/-- `ids::ClientId::new` and `get` round-trip the exact 16-bit SOME/IP Client ID. -/
theorem client_id_new_get_refines (value : U16) :
    ∃ c v, ids.ClientId.impl.new value = ok c ∧
      ids.ClientId.impl.get c = ok v ∧
      UInt16.ofNat v.val = UInt16.ofNat value.val ∧
      v = value := by
  exact ⟨{ raw := value }, value, rfl, rfl, rfl, rfl⟩

/-- `ids::SessionId::new`, `get`, and `is_zero` agree with `SomeIp.Wire.session` zero checks. -/
theorem session_id_new_get_refines (value : U16) :
    ∃ s v z, ids.SessionId.impl.new value = ok s ∧
      ids.SessionId.impl.get s = ok v ∧
      ids.SessionId.impl.is_zero s = ok z ∧
      v = value ∧ z = (UInt16.ofNat value.val == 0) := by
  refine ⟨{ raw := value }, value, decide (value = 0#u16), rfl, rfl, rfl, rfl, ?_⟩
  have hv : value.val < 65536 := by scalar_tac
  have htn : (UInt16.ofNat value.val).toNat = value.val := by
    rw [UInt16.toNat_ofNat']; exact Nat.mod_eq_of_lt hv
  by_cases h0 : value.val = 0
  · have heq : value = 0#u16 := UScalar.eq_of_val_eq h0
    simp [heq]
  · have hne : value ≠ 0#u16 := fun h => h0 (congrArg (·.val) h)
    have hne16 : UInt16.ofNat value.val ≠ 0 := by
      intro hu; apply h0; rw [← htn, hu]; rfl
    simp [hne, hne16]

/-- `ids::SessionId::try_nonzero` accepts iff `value ≠ 0` (required for SOME/IP requests). -/
theorem session_id_try_nonzero_refines (value : U16) :
    ∃ r, ids.SessionId.impl.try_nonzero value = ok r ∧
      r = if UInt16.ofNat value.val != 0 then some { raw := value } else none := by
  unfold ids.SessionId.impl.try_nonzero
  have hv : value.val < 65536 := by scalar_tac
  have htn : (UInt16.ofNat value.val).toNat = value.val := by
    rw [UInt16.toNat_ofNat']; exact Nat.mod_eq_of_lt hv
  by_cases h0 : value.val = 0
  · have heq : value = 0#u16 := UScalar.eq_of_val_eq h0
    simp [heq]
  · have hne : value ≠ 0#u16 := fun h => h0 (congrArg (·.val) h)
    have hne16 : UInt16.ofNat value.val ≠ 0 := by
      intro hu; apply h0; rw [← htn, hu]; rfl
    simp [hne, hne16]

/-- `ids::ConnectionId::new` and `get` round-trip the exact TCP association identifier. -/
theorem connection_id_new_get_refines (srv rem : SomeIp.Endpoint) (value : U64) :
    ∃ c v, ids.ConnectionId.impl.new value = ok c ∧
      ids.ConnectionId.impl.get c = ok v ∧
      v = value ∧
      (absContext srv rem { carrier := .Tcp c, direction := .FromClient }).association =
        some value.val := by
  exact ⟨{ raw := value }, value, rfl, rfl, rfl, rfl⟩

/-- `ids::ReturnCode::new` and `as_u8` round-trip the exact 8-bit SOME/IP return code. -/
theorem return_code_new_as_u8_refines (value : U8) :
    ∃ rc raw, ids.ReturnCode.impl.new value = ok rc ∧
      ids.ReturnCode.impl.as_u8 rc = ok raw ∧
      raw = value ∧
      SomeIp.unlisted (UInt8.ofNat raw.val) = SomeIp.unlisted (UInt8.ofNat value.val) := by
  exact ⟨{ raw := value }, value, rfl, rfl, rfl, rfl⟩

/-- All 11 standard AUTOSAR SOME/IP `ReturnCode` constants map exactly to `SomeIp.decodeCode`
    and none are `SomeIp.unlisted`. -/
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
    SomeIp.unlisted (UInt8.ofNat ids.ReturnCode.impl.E_WRONG_MESSAGE_TYPE.raw.val) = false := by
  simp [SomeIp.decodeCode, SomeIp.unlisted, hc,
    ids.ReturnCode.impl.E_OK, ids.ReturnCode.impl.E_NOT_OK,
    ids.ReturnCode.impl.E_UNKNOWN_SERVICE, ids.ReturnCode.impl.E_UNKNOWN_METHOD,
    ids.ReturnCode.impl.E_NOT_READY, ids.ReturnCode.impl.E_NOT_REACHABLE,
    ids.ReturnCode.impl.E_TIMEOUT, ids.ReturnCode.impl.E_WRONG_PROTOCOL_VERSION,
    ids.ReturnCode.impl.E_WRONG_INTERFACE_VERSION, ids.ReturnCode.impl.E_MALFORMED_MESSAGE,
    ids.ReturnCode.impl.E_WRONG_MESSAGE_TYPE]

/-- `ids::UnitContext::new` constructs the exact carrier and direction of `SomeIp.Context`. -/
theorem unit_context_new_refines (srv rem : SomeIp.Endpoint)
    (carrier : ids.Carrier) (dir : ids.Direction) :
    ∃ ctx, ids.UnitContext.impl.new carrier dir = ok ctx ∧
      absContext srv rem ctx =
        { server := srv
          remote := rem
          association := match carrier with | .Udp => none | .Tcp cid => some cid.raw.val
          fromServer := match dir with | .FromClient => false | .FromServer => true } := by
  exact ⟨{ carrier, direction := dir }, rfl, rfl⟩

end UpTransportSomeipCoreProofs
