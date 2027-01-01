-- SPDX-License-Identifier: Apache-2.0
import UpTransportSomeipCoreProofs.Common
import UpTransportSomeipCoreProofs.Ids
import UpTransportSomeipCoreProofs.Table

/-!
# Bidirectional `UUri` ↔ `ServiceImage` mapping, deployment, and `RouteKey` proofs

Refines:
- `mapping::ServiceImage::try_new` and `mapping::RouteKey::{method, event, try_from_parts}`
  against `UPProtocol.Transport.SomeIp.wireDomain`
- `mapping::UriMapping::{identity, with_table, deploy_for_uri, table, map_to_wire, map_to_source,
  to_image, to_uri}` against `UPProtocol.Transport.SomeIp.{wireDomain, sourceDomain,
  translate, deployed, Image}`
- `mapping::ServiceImage::{service, instance, major, resource, route_key}` against `absImage`
-/

open Aeneas Aeneas.Std Result
open UPProtocol.Transport
open UpTransportSomeipCore

namespace UpTransportSomeipCoreProofs

/-- Well-formedness invariant of a `UriMapping`: every installed table satisfies `TableWf` and
    matches its slot's `IdentifierField`. -/
def MappingWf {N : Usize} (m : mapping.UriMapping N) : Prop :=
  (∀ t, m.service = some t → t.field = .Service ∧ TableWf t) ∧
  (∀ t, m.instance = some t → t.field = .InstanceId ∧ TableWf t) ∧
  (∀ t, m.major = some t → t.field = .Major ∧ TableWf t) ∧
  (∀ t, m.method = some t → t.field = .Method ∧ TableWf t) ∧
  (∀ t, m.event = some t → t.field = .Event ∧ TableWf t)

/-- Spec-level mapping of one identifier field under a `UriMapping`:
    uses `SomeIp.translate t inverse` if a table is installed for `field`, else
    `Option.guard (SomeIp.wireDomain f)`. -/
def absMapField {N : Usize} (m : mapping.UriMapping N) (field : ids.IdentifierField)
    (inverse : Bool) (x : Nat) : Option Nat :=
  let slot := match field with
    | .Service => m.service
    | .InstanceId => m.instance
    | .Major => m.major
    | .Method => m.method
    | .Event => m.event
  match slot with
  | none => Option.guard (SomeIp.wireDomain (absField field)) x
  | some t => SomeIp.translate (absTable t) inverse x

/-- Spec `SomeIp.Image` corresponding to a Rust `ServiceImage`. -/
def absImage (img : mapping.ServiceImage) : SomeIp.Image :=
  { service := UInt16.ofNat img.service.raw.val
    instanceId := UInt16.ofNat img.instance.raw.val
    major := UInt8.ofNat img.major.raw.val
    resource := UInt16.ofNat img.resource.raw.val }

/-- Spec-level forward `UUri` → `SomeIp.Image` mapping under a `UriMapping`. -/
def absToImage {N : Usize} (m : mapping.UriMapping N)
    (svc inst maj res : Nat) : Option SomeIp.Image := do
  let resField ←
    if 1 ≤ res ∧ res ≤ 32767 then some ids.IdentifierField.Method
    else if 32768 ≤ res ∧ res ≤ 65534 then some ids.IdentifierField.Event
    else none
  let wSvc ← absMapField m .Service false svc
  let wInst ← absMapField m .InstanceId false inst
  let wMaj ← absMapField m .Major false maj
  let wRes ← absMapField m resField false res
  return { service := UInt16.ofNat wSvc
           instanceId := UInt16.ofNat wInst
           major := UInt8.ofNat wMaj
           resource := UInt16.ofNat wRes }

/-- Spec-level inverse `ServiceImage` → `(service, instance, major, resource)` mapping under a `UriMapping`. -/
def absToUri {N : Usize} (m : mapping.UriMapping N)
    (img : mapping.ServiceImage) : Option (Nat × Nat × Nat × Nat) := do
  let raw_res := img.resource.raw.val
  let resField ←
    if 0 < raw_res ∧ raw_res < 32768 then some ids.IdentifierField.Method
    else if 32768 ≤ raw_res ∧ raw_res < 65535 then some ids.IdentifierField.Event
    else none
  let sSvc ← absMapField m .Service true img.service.raw.val
  let sInst ← absMapField m .InstanceId true img.instance.raw.val
  let sMaj ← absMapField m .Major true img.major.raw.val
  let sRes ← absMapField m resField true raw_res
  return (sSvc, sInst, sMaj, sRes)

/-- Minimal `SomeIp.Contract` carrying a `UUri`'s address and kind for `SomeIp.deployed`. -/
def uriDeployContract (svc inst maj res : Nat) (isMethod : Bool) : SomeIp.Contract :=
  { server := { host := "", port := 0 }
    address := { authority := "", service := svc, instanceId := inst, major := maj, resource := res }
    kind := if isMethod then .request else .publish }

/-- Minimal `SomeIp.Contract` derived directly from a Rust `UUri`. -/
def uriContract (uri : up_core.uri.UUri) : SomeIp.Contract :=
  uriDeployContract
    (uri.entity_field.packed.val % 65536)
    (uri.entity_field.packed.val / 65536)
    uri.major_field.val
    uri.resource_field.val
    (decide (1 ≤ uri.resource_field.val ∧ uri.resource_field.val ≤ 32767))

private theorem option_guard_some {α : Type} (p : α → Bool) (x y : α)
    (h : Option.guard p x = some y) : p x = true ∧ y = x := by
  unfold Option.guard at h
  cases hp : p x with
  | true =>
    rw [hp] at h
    simp only [↓reduceIte, Option.some.injEq] at h
    exact ⟨rfl, h.symm⟩
  | false =>
    rw [hp] at h
    simp at h

private theorem absMapField_false_domain {N : Usize} (m : mapping.UriMapping N)
    (field : ids.IdentifierField) (x w : Nat) (hm : MappingWf m)
    (h : absMapField m field false x = some w) :
    SomeIp.wireDomain (absField field) w = true := by
  unfold absMapField at h
  cases field with
  | Service =>
    cases hs : m.service with
    | none =>
      rw [hs] at h; obtain ⟨hwd, rfl⟩ := option_guard_some _ _ _ h; exact hwd
    | some t =>
      rw [hs] at h; have ⟨hf, hwf⟩ := hm.1 t hs
      simpa [hf] using (table_translate_false_domain t hwf x w h).2
  | InstanceId =>
    cases hs : m.instance with
    | none =>
      rw [hs] at h; obtain ⟨hwd, rfl⟩ := option_guard_some _ _ _ h; exact hwd
    | some t =>
      rw [hs] at h; have ⟨hf, hwf⟩ := hm.2.1 t hs
      simpa [hf] using (table_translate_false_domain t hwf x w h).2
  | Major =>
    cases hs : m.major with
    | none =>
      rw [hs] at h; obtain ⟨hwd, rfl⟩ := option_guard_some _ _ _ h; exact hwd
    | some t =>
      rw [hs] at h; have ⟨hf, hwf⟩ := hm.2.2.1 t hs
      simpa [hf] using (table_translate_false_domain t hwf x w h).2
  | Method =>
    cases hs : m.method with
    | none =>
      rw [hs] at h; obtain ⟨hwd, rfl⟩ := option_guard_some _ _ _ h; exact hwd
    | some t =>
      rw [hs] at h; have ⟨hf, hwf⟩ := hm.2.2.2.1 t hs
      simpa [hf] using (table_translate_false_domain t hwf x w h).2
  | Event =>
    cases hs : m.event with
    | none =>
      rw [hs] at h; obtain ⟨hwd, rfl⟩ := option_guard_some _ _ _ h; exact hwd
    | some t =>
      rw [hs] at h; have ⟨hf, hwf⟩ := hm.2.2.2.2 t hs
      simpa [hf] using (table_translate_false_domain t hwf x w h).2

private theorem absMapField_true_domain {N : Usize} (m : mapping.UriMapping N)
    (field : ids.IdentifierField) (w s : Nat) (hm : MappingWf m)
    (h : absMapField m field true w = some s) :
    SomeIp.sourceDomain (absField field) s = true := by
  unfold absMapField at h
  cases field with
  | Service =>
    cases hs : m.service with
    | none =>
      rw [hs] at h; obtain ⟨hwd, rfl⟩ := option_guard_some _ _ _ h
      exact wireDomain_implies_sourceDomain _ _ hwd
    | some t =>
      rw [hs] at h; have ⟨hf, hwf⟩ := hm.1 t hs
      simpa [hf] using (table_translate_true_domain t hwf w s h).1
  | InstanceId =>
    cases hs : m.instance with
    | none =>
      rw [hs] at h; obtain ⟨hwd, rfl⟩ := option_guard_some _ _ _ h
      exact wireDomain_implies_sourceDomain _ _ hwd
    | some t =>
      rw [hs] at h; have ⟨hf, hwf⟩ := hm.2.1 t hs
      simpa [hf] using (table_translate_true_domain t hwf w s h).1
  | Major =>
    cases hs : m.major with
    | none =>
      rw [hs] at h; obtain ⟨hwd, rfl⟩ := option_guard_some _ _ _ h
      exact wireDomain_implies_sourceDomain _ _ hwd
    | some t =>
      rw [hs] at h; have ⟨hf, hwf⟩ := hm.2.2.1 t hs
      simpa [hf] using (table_translate_true_domain t hwf w s h).1
  | Method =>
    cases hs : m.method with
    | none =>
      rw [hs] at h; obtain ⟨hwd, rfl⟩ := option_guard_some _ _ _ h
      exact wireDomain_implies_sourceDomain _ _ hwd
    | some t =>
      rw [hs] at h; have ⟨hf, hwf⟩ := hm.2.2.2.1 t hs
      simpa [hf] using (table_translate_true_domain t hwf w s h).1
  | Event =>
    cases hs : m.event with
    | none =>
      rw [hs] at h; obtain ⟨hwd, rfl⟩ := option_guard_some _ _ _ h
      exact wireDomain_implies_sourceDomain _ _ hwd
    | some t =>
      rw [hs] at h; have ⟨hf, hwf⟩ := hm.2.2.2.2 t hs
      simpa [hf] using (table_translate_true_domain t hwf w s h).1

private theorem u32_and_val (a b : U32) : (a &&& b).val = a.val &&& b.val := by
  change (a.bv &&& b.bv).toNat = _
  exact BitVec.toNat_and a.bv b.bv

private theorem u32_or_val (a b : U32) : (a ||| b).val = a.val ||| b.val := by
  change (a.bv ||| b.bv).toNat = _
  exact BitVec.toNat_or a.bv b.bv

private theorem entity_type_id_val (e : up_core.uri.EntityId) :
    ∃ v, up_core.uri.EntityId.impl.type_id e = ok v ∧ v.val = e.packed.val % 65536 := by
  unfold up_core.uri.EntityId.impl.type_id
  simp only [lift, bind_ok]
  refine ⟨_, rfl, ?_⟩
  have hand : (e.packed &&& 65535#u32).val = e.packed.val % 65536 := by
    rw [u32_and_val]
    have h16 : (65535#u32).val = 2 ^ 16 - 1 := rfl
    rw [h16, Nat.and_two_pow_sub_one_eq_mod]
  rw [UScalar.cast_val_eq, hand]
  exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)

private theorem entity_instance_id_val (e : up_core.uri.EntityId) :
    ∃ v, up_core.uri.EntityId.impl.instance_id e = ok v ∧ v.val = e.packed.val / 65536 := by
  unfold up_core.uri.EntityId.impl.instance_id
  simp only [lift, bind_ok]
  refine ⟨_, rfl, ?_⟩
  have hshr : (core.num.U32.wrapping_shr e.packed 16#u32).val = e.packed.val / 65536 := by
    have hbv := core.num.U32.wrapping_shr_bv_eq e.packed 16#u32
    have hmod : (16#u32).val % 32 = 16 := by decide
    have hv : (core.num.U32.wrapping_shr e.packed 16#u32).val =
        (core.num.U32.wrapping_shr e.packed 16#u32).bv.toNat := rfl
    rw [hv, hbv, hmod]
    change (e.packed.bv >>> 16).toNat = _
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rfl
  rw [UScalar.cast_val_eq, hshr]
  have hbound : e.packed.val < 2 ^ 32 := by scalar_tac
  exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)

private theorem entity_from_parts_spec (tid iid : U16) :
    ∃ e, up_core.uri.EntityId.impl.from_parts tid iid = ok e ∧
      e.packed.val = iid.val * 65536 + tid.val ∧
      e.packed.val % 65536 = tid.val ∧
      e.packed.val / 65536 = iid.val := by
  unfold up_core.uri.EntityId.impl.from_parts
  simp only [lift, bind_ok]
  have htid : tid.val < 65536 := by scalar_tac
  have hiid : iid.val < 65536 := by scalar_tac
  have hc_iid : (UScalar.cast .U32 iid).val = iid.val := by scalar_tac
  have hc_tid : (UScalar.cast .U32 tid).val = tid.val := by scalar_tac
  have hshl : (core.num.U32.wrapping_shl (UScalar.cast .U32 iid) 16#u32).val = iid.val * 65536 := by
    have hbv := core.num.U32.wrapping_shl_bv_eq (UScalar.cast .U32 iid) 16#u32
    have hv : (core.num.U32.wrapping_shl (UScalar.cast .U32 iid) 16#u32).val =
        (core.num.U32.wrapping_shl (UScalar.cast .U32 iid) 16#u32).bv.toNat := rfl
    rw [hv, hbv]
    change ((UScalar.cast .U32 iid).bv <<< 16).toNat = _
    rw [BitVec.toNat_shiftLeft, show (UScalar.cast .U32 iid).bv.toNat = iid.val from hc_iid,
      Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
  have hor : (core.num.U32.wrapping_shl (UScalar.cast .U32 iid) 16#u32 |||
      UScalar.cast .U32 tid).val = iid.val * 65536 + tid.val := by
    rw [u32_or_val, hshl, hc_tid]
    have hshift := Nat.shiftLeft_add_eq_or_of_lt (show tid.val < 2 ^ 16 by omega) iid.val
    rw [Nat.shiftLeft_eq] at hshift
    exact hshift.symm
  refine ⟨_, rfl, hor, ?_, ?_⟩
  · show (core.num.U32.wrapping_shl (UScalar.cast .U32 iid) 16#u32 ||| UScalar.cast .U32 tid).val % 65536 = tid.val
    rw [hor]; omega
  · show (core.num.U32.wrapping_shl (UScalar.cast .U32 iid) 16#u32 ||| UScalar.cast .U32 tid).val / 65536 = iid.val
    rw [hor]; omega

private theorem authority_clone_spec (a : up_core.uri.AuthorityName) :
    up_core.uri.AuthorityName.Insts.CoreCloneClone.clone a = ok a := by
  unfold up_core.uri.AuthorityName.Insts.CoreCloneClone.clone
  obtain ⟨arr, harr, harr_eq⟩ := ok_of_spec
    (core.array.CloneArray.clone_spec core.clone.CloneU8 a.octets (fun _ _ => rfl))
  rw [harr]
  simp only [bind_ok, lift, core.clone.impls.CloneU8.clone]
  rw [← harr_eq]

private theorem authority_is_valid_len (a : up_core.uri.AuthorityName)
    (hv : up_core.uri.authority.AuthorityName.impl.is_valid a = ok true) :
    ¬ (UScalar.cast .Usize a.byte_len > up_core.uri.MAX_AUTHORITY_LEN) := by
  intro hgt
  unfold up_core.uri.authority.AuthorityName.impl.is_valid at hv
  simp only [lift, bind_ok, hgt, ↓reduceIte] at hv
  simp at hv

private theorem uuri_new_ok (authority : up_core.uri.AuthorityName) (tid iid : U16) (maj : U8)
    (res : U16) (hv : up_core.uri.authority.AuthorityName.impl.is_valid authority = ok true)
    (hiid : 0 < iid.val) :
    ∃ ei, up_core.uri.EntityId.impl.from_parts tid iid = ok ei ∧
      ei.packed.val % 65536 = tid.val ∧
      ei.packed.val / 65536 = iid.val ∧
      up_core.uri.UUri.impl.new authority ei maj res =
        ok (.Ok { authority_field := authority, entity_field := ei,
                  major_field := maj, resource_field := res }) := by
  obtain ⟨ei, hei_ok, _, hmod, hdiv⟩ := entity_from_parts_spec tid iid
  refine ⟨ei, hei_ok, hmod, hdiv, ?_⟩
  unfold up_core.uri.UUri.impl.new up_core.uri.UUri.impl.from_packed_fields
    up_core.uri.UUri.impl.validate up_core.uri.EntityId.impl.is_valid
  have hlen := authority_is_valid_len authority hv
  obtain ⟨iv, hiv_ok, hiv_val⟩ := entity_instance_id_val ei
  have hne : (iv != 0#u16) = true := by
    simp only [bne_iff_ne, ne_eq]
    intro h0
    have : iv.val = 0 := by rw [h0]; rfl
    omega
  simp only [bind_ok, lift, hlen, ↓reduceIte, hv, hiv_ok, hne]

private theorem u16_from_be_u8_eq_cast (x : U8) :
    core.num.U16.from_be_bytes (Array.make 2#usize [0#u8, x]) = UScalar.cast .U16 x := by
  apply UScalar.eq_of_val_eq
  rw [u16_from_be_bytes_val]
  have hx : (UScalar.cast .U16 x).val = x.val := by scalar_tac
  have h0 : (0#u8).val = 0 := rfl
  omega

private theorem from_u16_u8_eq_cast (x : U8) :
    core.convert.num.FromU16U8.from x = UScalar.cast .U16 x := by
  apply UScalar.eq_of_val_eq
  rw [core.convert.num.FromU16U8.from_val_eq]
  scalar_tac

private theorem u16_to_be_bytes_lt_255 (v : U16) (hv : v.val < 255) :
    ∃ maj_hi maj_lo : U8,
      Array.index_usize (core.num.U16.to_be_bytes v) 0#usize = ok maj_hi ∧
      Array.index_usize (core.num.U16.to_be_bytes v) 1#usize = ok maj_lo ∧
      (maj_hi != 0#u8) = false ∧
      ¬ (maj_lo > 254#u8) ∧
      maj_lo.val = v.val := by
  obtain ⟨maj_hi, maj_lo, hhi_ok, hlo_ok, hhi_val, hlo_val⟩ := u16_to_be_bytes_eq v
  have hhi0 : maj_hi = 0#u8 := UScalar.eq_of_val_eq (by change maj_hi.val = 0; omega)
  have hlo : maj_lo.val = v.val := by omega
  have hnot_gt : ¬ (maj_lo > 254#u8) := by
    intro hgt
    have : maj_lo.val > 254 := hgt
    omega
  exact ⟨maj_hi, maj_lo, hhi_ok, hlo_ok, by rw [hhi0]; rfl, hnot_gt, hlo⟩

/-- `mapping::ServiceImage::try_new` enforces `SomeIp.wireDomain` on every field and
    preserves exact component values on `Ok`. -/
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
            e = .NoWireImage .Event resource.raw)))) := by
  unfold mapping.ServiceImage.impl.try_new
  simp only [ids.ServiceId.impl.get, ids.InstanceId.impl.get, ids.InterfaceVersion.impl.get,
    ids.ResourceId.impl.get, ids.ResourceId.impl.kind, lift, bind_ok, u16_from_be_u8_eq_cast]
  obtain ⟨bs, hbs, hseq⟩ := is_wire_valid_refines .Service service.raw
  dsimp only [absField] at hseq
  rw [hbs]; simp only [bind_ok]
  cases bs with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, rfl, Or.inl ⟨hseq.symm, rfl⟩⟩
  | true =>
    simp only [↓reduceIte]
    obtain ⟨bi, hbi, hieq⟩ := is_wire_valid_refines .InstanceId inst.raw
    dsimp only [absField] at hieq
    rw [hbi]; simp only [bind_ok]
    cases bi with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, rfl, Or.inr (Or.inl ⟨hseq.symm, hieq.symm, rfl⟩)⟩
    | true =>
      simp only [↓reduceIte]
      have hcast : (UScalar.cast .U16 major.raw).val = major.raw.val := by scalar_tac
      obtain ⟨bm, hbm, hmeq⟩ := is_wire_valid_refines .Major (UScalar.cast .U16 major.raw)
      dsimp only [absField] at hmeq
      rw [hbm]; simp only [bind_ok]
      rw [hcast] at hmeq
      cases bm with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨_, rfl, Or.inr (Or.inr (Or.inl ⟨hseq.symm, hieq.symm, hmeq.symm, rfl⟩))⟩
      | true =>
        simp only [↓reduceIte]
        by_cases hlt : resource.raw < 32768#u16
        · have hltv : resource.raw.val < 32768 := by scalar_tac
          simp only [hlt, ↓reduceIte, bind_ok]
          obtain ⟨br, hbr, hreq⟩ := is_wire_valid_refines .Method resource.raw
          dsimp only [absField] at hreq
          rw [hbr]; simp only [bind_ok]
          cases br with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact ⟨_, rfl, Or.inr (Or.inr (Or.inr ⟨hseq.symm, hieq.symm, hmeq.symm,
              Or.inl ⟨hltv, hreq.symm, rfl⟩⟩))⟩
          | true =>
            simp only [↓reduceIte]
            exact ⟨_, rfl, ⟨hseq.symm, hieq.symm, hmeq.symm, Or.inl hreq.symm⟩,
              rfl, rfl, rfl, rfl, hseq.symm, hieq.symm, hmeq.symm, by simp [hltv, hreq.symm]⟩
        · have hgev : ¬ (resource.raw.val < 32768) := by scalar_tac
          simp only [hlt, ↓reduceIte, bind_ok]
          obtain ⟨br, hbr, hreq⟩ := is_wire_valid_refines .Event resource.raw
          dsimp only [absField] at hreq
          rw [hbr]; simp only [bind_ok]
          cases br with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact ⟨_, rfl, Or.inr (Or.inr (Or.inr ⟨hseq.symm, hieq.symm, hmeq.symm,
              Or.inr ⟨hgev, hreq.symm, rfl⟩⟩))⟩
          | true =>
            simp only [↓reduceIte]
            exact ⟨_, rfl, ⟨hseq.symm, hieq.symm, hmeq.symm, Or.inr hreq.symm⟩,
              rfl, rfl, rfl, rfl, hseq.symm, hieq.symm, hmeq.symm, by simp [hgev, hreq.symm]⟩

/-- `mapping::ServiceImage::{service, instance, major, resource}` project exact `SomeIp.Image` fields. -/
theorem service_image_accessors_refines (img : mapping.ServiceImage) :
    ∃ s i m r,
      mapping.ServiceImage.impl.service img = ok s ∧
      mapping.ServiceImage.impl.instance img = ok i ∧
      mapping.ServiceImage.impl.major img = ok m ∧
      mapping.ServiceImage.impl.resource img = ok r ∧
      UInt16.ofNat s.raw.val = (absImage img).service ∧
      UInt16.ofNat i.raw.val = (absImage img).instanceId ∧
      UInt8.ofNat m.raw.val = (absImage img).major ∧
      UInt16.ofNat r.raw.val = (absImage img).resource := by
  exact ⟨img.service, img.instance, img.major, img.resource,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `mapping::ServiceImage::route_key` projects a well-formed `RouteKey` preserving
    `service`, `major`, and `resource` from `SomeIp.Image`. -/
theorem service_image_route_key_refines (img : mapping.ServiceImage) (hwf : ServiceImageWf img) :
    ∃ rk, mapping.ServiceImage.impl.route_key img = ok rk ∧
      RouteKeyWf rk ∧
      UInt16.ofNat rk.service.raw.val = (absImage img).service ∧
      UInt8.ofNat rk.major.raw.val = (absImage img).major ∧
      UInt16.ofNat rk.resource.raw.val = (absImage img).resource := by
  exact ⟨{ service := img.service, major := img.major, resource := img.resource },
    rfl, ⟨hwf.1, hwf.2.2.1, hwf.2.2.2⟩, rfl, rfl, rfl⟩

/-- `mapping::RouteKey::try_from_parts` enforces `SomeIp.wireDomain` on service, major, and
    resource (according to method/event kind) and preserves exact fields on `Ok`. -/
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
            e = .NoWireImage .Event resource.raw)))) := by
  unfold mapping.RouteKey.impl.try_from_parts
  simp only [ids.ServiceId.impl.get, ids.InterfaceVersion.impl.get,
    ids.ResourceId.impl.get, ids.ResourceId.impl.kind, lift, bind_ok, u16_from_be_u8_eq_cast]
  obtain ⟨bs, hbs, hseq⟩ := is_wire_valid_refines .Service service.raw
  dsimp only [absField] at hseq
  rw [hbs]; simp only [bind_ok]
  cases bs with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, rfl, Or.inl ⟨hseq.symm, rfl⟩⟩
  | true =>
    simp only [↓reduceIte]
    have hcast : (UScalar.cast .U16 major.raw).val = major.raw.val := by scalar_tac
    obtain ⟨bm, hbm, hmeq⟩ := is_wire_valid_refines .Major (UScalar.cast .U16 major.raw)
    dsimp only [absField] at hmeq
    rw [hbm]; simp only [bind_ok]
    rw [hcast] at hmeq
    cases bm with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, rfl, Or.inr (Or.inl ⟨hseq.symm, hmeq.symm, rfl⟩)⟩
    | true =>
      simp only [↓reduceIte]
      by_cases hlt : resource.raw < 32768#u16
      · have hltv : resource.raw.val < 32768 := by scalar_tac
        simp only [hlt, ↓reduceIte, bind_ok]
        obtain ⟨br, hbr, hreq⟩ := is_wire_valid_refines .Method resource.raw
        dsimp only [absField] at hreq
        rw [hbr]; simp only [bind_ok]
        cases br with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨_, rfl, Or.inr (Or.inr ⟨hseq.symm, hmeq.symm, Or.inl ⟨hltv, hreq.symm, rfl⟩⟩)⟩
        | true =>
          simp only [↓reduceIte]
          exact ⟨_, rfl, ⟨hseq.symm, hmeq.symm, Or.inl hreq.symm⟩,
            rfl, rfl, rfl, hseq.symm, hmeq.symm, by simp [hltv, hreq.symm]⟩
      · have hgev : ¬ (resource.raw.val < 32768) := by scalar_tac
        simp only [hlt, ↓reduceIte, bind_ok]
        obtain ⟨br, hbr, hreq⟩ := is_wire_valid_refines .Event resource.raw
        dsimp only [absField] at hreq
        rw [hbr]; simp only [bind_ok]
        cases br with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨_, rfl, Or.inr (Or.inr ⟨hseq.symm, hmeq.symm, Or.inr ⟨hgev, hreq.symm, rfl⟩⟩)⟩
        | true =>
          simp only [↓reduceIte]
          exact ⟨_, rfl, ⟨hseq.symm, hmeq.symm, Or.inr hreq.symm⟩,
            rfl, rfl, rfl, hseq.symm, hmeq.symm, by simp [hgev, hreq.symm]⟩

/-- `mapping::RouteKey::method` accepts iff service, major, and method are all in
    `SomeIp.wireDomain`, preserving exact raw fields and `RouteKeyWf` on `Ok`. -/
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
           e = .NoWireImage .Method method_id)) := by
  unfold mapping.RouteKey.impl.method
  obtain ⟨r1, h1, he1⟩ := service_id_try_new_wire_refines service
  obtain ⟨r2, h2, he2⟩ := interface_version_try_new_refines major
  obtain ⟨r3, h3, he3⟩ := resource_id_try_new_method_wire_refines method_id
  rw [h1]; simp only [bind_ok]
  rw [he1]
  cases hs : SomeIp.wireDomain .service service.val with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, rfl, Or.inl ⟨trivial, rfl⟩⟩
  | true =>
    simp only [↓reduceIte]
    rw [h2]; simp only [bind_ok]
    rw [he2]
    cases hm : SomeIp.wireDomain .major major.val with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok, u16_from_be_u8_eq_cast]
      exact ⟨_, rfl, Or.inr (Or.inl ⟨trivial, trivial, rfl⟩)⟩
    | true =>
      simp only [↓reduceIte]
      rw [h3]; simp only [bind_ok]
      rw [he3]
      cases hr : SomeIp.wireDomain .method method_id.val with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨_, rfl, Or.inr (Or.inr ⟨trivial, trivial, trivial, rfl⟩)⟩
      | true =>
        simp only [↓reduceIte]
        exact ⟨_, rfl, ⟨hs, hm, Or.inl hr⟩, rfl, rfl, rfl, trivial, trivial, trivial⟩

/-- `mapping::RouteKey::event` accepts iff service, major, and event are all in
    `SomeIp.wireDomain`, preserving exact raw fields and `RouteKeyWf` on `Ok`. -/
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
           e = .NoWireImage .Event event_id)) := by
  unfold mapping.RouteKey.impl.event
  obtain ⟨r1, h1, he1⟩ := service_id_try_new_wire_refines service
  obtain ⟨r2, h2, he2⟩ := interface_version_try_new_refines major
  obtain ⟨r3, h3, he3⟩ := resource_id_try_new_event_wire_refines event_id
  rw [h1]; simp only [bind_ok]
  rw [he1]
  cases hs : SomeIp.wireDomain .service service.val with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, rfl, Or.inl ⟨trivial, rfl⟩⟩
  | true =>
    simp only [↓reduceIte]
    rw [h2]; simp only [bind_ok]
    rw [he2]
    cases hm : SomeIp.wireDomain .major major.val with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok, u16_from_be_u8_eq_cast]
      exact ⟨_, rfl, Or.inr (Or.inl ⟨trivial, trivial, rfl⟩)⟩
    | true =>
      simp only [↓reduceIte]
      rw [h3]; simp only [bind_ok]
      rw [he3]
      cases hr : SomeIp.wireDomain .event event_id.val with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨_, rfl, Or.inr (Or.inr ⟨trivial, trivial, trivial, rfl⟩)⟩
      | true =>
        simp only [↓reduceIte]
        exact ⟨_, rfl, ⟨hs, hm, Or.inr hr⟩, rfl, rfl, rfl, trivial, trivial, trivial⟩

/-- `mapping::UriMapping::identity` satisfies `MappingWf` and uses `SomeIp.wireDomain` for every field. -/
theorem uri_mapping_identity_refines (N : Usize) :
    ∃ m, mapping.UriMapping.impl.identity N = ok m ∧
      MappingWf m ∧
      (∀ field x, absMapField m field false x = Option.guard (SomeIp.wireDomain (absField field)) x) := by
  refine ⟨_, rfl, ?_, ?_⟩
  · refine ⟨(by intro t h; cases h), (by intro t h; cases h), (by intro t h; cases h),
      (by intro t h; cases h), (by intro t h; cases h)⟩
  · intro field x
    cases field <;> rfl

/-- An installed slot, including the distinction between absence and an empty table. -/
def mappingSlot {N : Usize} (m : mapping.UriMapping N) :
    ids.IdentifierField → Option (table.IdentifierTable N)
  | .Service => m.service
  | .InstanceId => m.instance
  | .Major => m.major
  | .Method => m.method
  | .Event => m.event

/-- Exact record update, including preservation of all four unrelated tables. -/
def installAt {N : Usize} (m : mapping.UriMapping N) (f : ids.IdentifierField)
    (t : table.IdentifierTable N) : mapping.UriMapping N :=
  match f with
  | .Service => { m with service := some t }
  | .InstanceId => { m with «instance» := some t }
  | .Major => { m with major := some t }
  | .Method => { m with method := some t }
  | .Event => { m with event := some t }

/-- `mapping::UriMapping::with_table` updates only a vacant slot and refuses exactly duplicates. -/
theorem uri_mapping_with_table_refines {N : Usize} (m : mapping.UriMapping N)
    (tbl : table.IdentifierTable N) (hm : MappingWf m) (ht : TableWf tbl) :
    ∃ r, mapping.UriMapping.impl.with_table m tbl = ok r ∧
      core.result.Result.casesOn (motive := fun _ => Prop) r
        (fun m' =>
          mappingSlot m tbl.field = none ∧ m' = installAt m tbl.field tbl ∧ MappingWf m' ∧
          ∀ inv x, absMapField m' tbl.field inv x = SomeIp.translate (absTable tbl) inv x)
        (fun e => (mappingSlot m tbl.field).isSome = true ∧ e = .DuplicateField tbl.field) := by
  unfold mapping.UriMapping.impl.with_table
  simp only [table.IdentifierTable.impl.field, bind_ok]
  obtain ⟨hsvc, hinst, hmaj, hmeth, hevt⟩ := hm
  cases hf : tbl.field with
  | Service =>
    cases hs : m.service with
    | none =>
      simp only [core.option.Option.is_some]
      refine ⟨_, rfl, hs, rfl, ⟨?_, hinst, hmaj, hmeth, hevt⟩, ?_⟩
      · intro t' ht'; cases ht'; exact ⟨hf, ht⟩
      · intro inv x; rfl
    | some _ =>
      simp only [core.option.Option.is_some]
      exact ⟨_, rfl, by simp [mappingSlot, hs], rfl⟩
  | InstanceId =>
    cases hi : m.instance with
    | none =>
      simp only [core.option.Option.is_some]
      refine ⟨_, rfl, hi, rfl, ⟨hsvc, ?_, hmaj, hmeth, hevt⟩, ?_⟩
      · intro t' ht'; cases ht'; exact ⟨hf, ht⟩
      · intro inv x; rfl
    | some _ =>
      simp only [core.option.Option.is_some]
      exact ⟨_, rfl, by simp [mappingSlot, hi], rfl⟩
  | Major =>
    cases hmj : m.major with
    | none =>
      simp only [core.option.Option.is_some]
      refine ⟨_, rfl, hmj, rfl, ⟨hsvc, hinst, ?_, hmeth, hevt⟩, ?_⟩
      · intro t' ht'; cases ht'; exact ⟨hf, ht⟩
      · intro inv x; rfl
    | some _ =>
      simp only [core.option.Option.is_some]
      exact ⟨_, rfl, by simp [mappingSlot, hmj], rfl⟩
  | Method =>
    cases hmt : m.method with
    | none =>
      simp only [core.option.Option.is_some]
      refine ⟨_, rfl, hmt, rfl, ⟨hsvc, hinst, hmaj, ?_, hevt⟩, ?_⟩
      · intro t' ht'; cases ht'; exact ⟨hf, ht⟩
      · intro inv x; rfl
    | some _ =>
      simp only [core.option.Option.is_some]
      exact ⟨_, rfl, by simp [mappingSlot, hmt], rfl⟩
  | Event =>
    cases hev : m.event with
    | none =>
      simp only [core.option.Option.is_some]
      refine ⟨_, rfl, hev, rfl, ⟨hsvc, hinst, hmaj, hmeth, ?_⟩, ?_⟩
      · intro t' ht'; cases ht'; exact ⟨hf, ht⟩
      · intro inv x; rfl
    | some _ =>
      simp only [core.option.Option.is_some]
      exact ⟨_, rfl, by simp [mappingSlot, hev], rfl⟩

private theorem deployed_eq_deployedTable {N : Usize} (t : table.IdentifierTable N)
    (svc inst maj res : Nat) (isMethod : Bool) :
    SomeIp.deployed (uriDeployContract svc inst maj res isMethod) (absTable t) =
      match t.field with
      | .Service => deployedTable t svc
      | .InstanceId => deployedTable t inst
      | .Major => deployedTable t maj
      | .Method => if isMethod then deployedTable t res else absTable t
      | .Event => if isMethod then absTable t else deployedTable t res := by
  unfold SomeIp.deployed uriDeployContract deployedTable absTable
  cases t.field <;> cases isMethod <;> dsimp only [absField]
  · cases ((t.rows.val.take t.len.val).map absRow).lookup svc <;> rfl
  · cases ((t.rows.val.take t.len.val).map absRow).lookup svc <;> rfl
  · cases ((t.rows.val.take t.len.val).map absRow).lookup inst <;> rfl
  · cases ((t.rows.val.take t.len.val).map absRow).lookup inst <;> rfl
  · cases ((t.rows.val.take t.len.val).map absRow).lookup maj <;> rfl
  · cases ((t.rows.val.take t.len.val).map absRow).lookup maj <;> rfl
  · rfl
  · simp only [show (UPProtocol.UMessageType.request == UPProtocol.UMessageType.request) = true by decide,
      ↓reduceIte]
    cases ((t.rows.val.take t.len.val).map absRow).lookup res <;> rfl
  · simp only [show (UPProtocol.UMessageType.publish == UPProtocol.UMessageType.request) = false by decide,
      Bool.false_eq_true, ↓reduceIte]
    cases ((t.rows.val.take t.len.val).map absRow).lookup res <;> rfl
  · rfl

/-- Every installed table can accept its mandatory use, including any capacity check. -/
def SlotReady {N : Usize} (c : SomeIp.Contract) (slot : Option (table.IdentifierTable N)) : Prop :=
  ∀ t, slot = some t →
    let rows := (SomeIp.deployed c (absTable t)).rows
    SomeIp.conflict (absField t.field) rows = none ∧ rows.length ≤ N.val

/-- Exact slot presence and active rows. Failed lookups alone cannot distinguish an
    invalid deployment from a valid installed table with no rows. -/
def SlotDeployed {N : Usize} (c : SomeIp.Contract)
    (slot slot' : Option (table.IdentifierTable N)) : Prop :=
  SlotReady c slot ∧
  match slot with
  | none => slot' = none
  | some t => ∃ t', slot' = some t' ∧ t'.field = t.field ∧
      (absTable t').rows = (SomeIp.deployed c (absTable t)).rows

/-- The nested Rust error identifies this installed field and its canonical evidence. -/
def SlotRefusal {N : Usize} (c : SomeIp.Contract) (slot : Option (table.IdentifierTable N))
    (e : error.MappingError) : Prop :=
  ∃ t te, slot = some t ∧ e = .TableDeployment te ∧
    DirectRefusal t.field N (SomeIp.deployed c (absTable t)).rows te

/-- Short-circuit order after URI and resource validation. A later field may refuse
    only when every preceding slot has a conflict-free deployment within capacity. -/
def FirstDeploymentRefusal {N : Usize} (c : SomeIp.Contract) (m : mapping.UriMapping N)
    (e : error.MappingError) : Prop :=
  SlotRefusal c m.service e ∨ (SlotReady c m.service ∧
    (SlotRefusal c m.instance e ∨ (SlotReady c m.instance ∧
      (SlotRefusal c m.major e ∨ (SlotReady c m.major ∧
        SlotRefusal c (if c.kind == .request then m.method else m.event) e)))))

private theorem absTable_bound {N : Usize} (t : table.IdentifierTable N) :
    (absTable t).rows.length ≤ N.val := by
  rw [absTable_rows, List.length_map, List.length_take, t.rows.property]
  exact Nat.min_le_right _ _

private theorem deploy_slot_spec {N : Usize} (slot : Option (table.IdentifierTable N))
    (expected : ids.IdentifierField) (value : U16)
    (hslot : ∀ t, slot = some t → t.field = expected ∧ TableWf t)
    (c : SomeIp.Contract)
    (hdep : ∀ t, slot = some t → SomeIp.deployed c (absTable t) = deployedTable t value.val) :
    ∃ r, mapping.deploy_slot slot value = ok r ∧
      match r with
      | .Ok slot' =>
        (∀ t', slot' = some t' → t'.field = expected ∧ TableWf t') ∧ SlotDeployed c slot slot'
      | .Err e => SlotRefusal c slot e := by
  unfold mapping.deploy_slot
  cases slot with
  | none => exact ⟨_, rfl, (by intro t h; cases h), (by intro t h; cases h), rfl⟩
  | some tbl =>
    dsimp only
    obtain ⟨hf, hwf⟩ := hslot tbl rfl
    have heq := hdep tbl rfl
    obtain ⟨r, hr, hspec⟩ := table_with_direct_refines tbl value hwf
    rw [hr]; simp only [bind_ok]
    cases r with
    | Ok tbl' =>
      obtain ⟨hf', hwf', hrows, hconf, _⟩ := hspec
      refine ⟨_, rfl, ?_, ?_, tbl', rfl, hf', by rw [heq, hrows]⟩
      · intro t' ht'; cases ht'; exact ⟨hf'.trans hf, hwf'⟩
      · intro t ht; cases ht
        dsimp only
        rw [heq]
        exact ⟨hconf, by rw [← hrows]; exact absTable_bound tbl'⟩
    | Err te =>
      exact ⟨_, rfl, tbl, te, rfl, rfl, by rw [heq]; exact hspec⟩

private theorem inactive_slot {N : Usize} (c : SomeIp.Contract)
    (slot : Option (table.IdentifierTable N))
    (hwf : ∀ t, slot = some t → TableWf t)
    (hdep : ∀ t, slot = some t → SomeIp.deployed c (absTable t) = absTable t) :
    SlotDeployed c slot slot := by
  refine ⟨?_, ?_⟩
  · intro t ht
    dsimp only
    rw [hdep t ht]
    exact ⟨by rw [absTable_rows]; exact (hwf t ht).2, absTable_bound t⟩
  · cases slot with
    | none => rfl
    | some t => exact ⟨t, rfl, rfl, by rw [hdep t rfl]⟩

private theorem deployed_translation {N : Usize} (c : SomeIp.Contract)
    (m m' : mapping.UriMapping N)
    (slots : ∀ field, SlotDeployed c (mappingSlot m field) (mappingSlot m' field))
    (field : ids.IdentifierField) (inv : Bool) (x : Nat) :
    absMapField m' field inv x =
      Option.casesOn (motive := fun _ => Option Nat) (mappingSlot m field)
        (Option.guard (SomeIp.wireDomain (absField field)) x)
        (fun t => SomeIp.translate (SomeIp.deployed c (absTable t)) inv x) := by
  have hr := (slots field).2
  have hlookup : absMapField m' field inv x =
      Option.casesOn (motive := fun _ => Option Nat) (mappingSlot m' field)
        (Option.guard (SomeIp.wireDomain (absField field)) x)
        (fun t => SomeIp.translate (absTable t) inv x) := by
    cases field <;> simp only [mappingSlot, absMapField]
    · cases m'.service <;> rfl
    · cases m'.instance <;> rfl
    · cases m'.major <;> rfl
    · cases m'.method <;> rfl
    · cases m'.event <;> rfl
  rw [hlookup]
  cases hs : mappingSlot m field with
  | none =>
    rw [hs] at hr
    rw [show mappingSlot m' field = none from hr]
  | some t =>
    rw [hs] at hr
    obtain ⟨t', ht', hf, hrows⟩ := hr
    rw [ht']
    dsimp only
    unfold SomeIp.translate
    rw [hrows]
    have heq : (absTable t').field = (SomeIp.deployed c (absTable t)).field := by
      have field_eq (tbl : SomeIp.Table) : (SomeIp.deployed c tbl).field = tbl.field := by
        unfold SomeIp.deployed
        dsimp only
        split
        · rfl
        · rename_i x _
          cases tbl.exceptions.lookup x <;> rfl
      rw [field_eq]
      exact congrArg absField hf
    rw [heq]

/-- `deploy_for_uri` validates the URI before resource dispatch. On success each
    installed slot has exactly the conflict-free `SomeIp.deployed` rows and the inactive
    resource table is untouched. On failure the first failing slot fixes the nested error. -/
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
           FirstDeploymentRefusal (uriContract uri) m e)) := by
  unfold mapping.UriMapping.impl.deploy_for_uri uriContract
  rw [hv]; simp only [bind_ok]
  cases b_valid with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, rfl, Or.inl ⟨Or.inl trivial, rfl⟩⟩
  | true =>
    simp only [↓reduceIte]
    rw [hc]; simp only [bind_ok]
    cases b_conc with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, rfl, Or.inl ⟨Or.inr trivial, rfl⟩⟩
    | true =>
      simp only [↓reduceIte, up_core.uri.UUri.impl.resource_id, up_core.uri.UUri.impl.uentity_type_id,
        up_core.uri.UUri.impl.uentity_instance_id, up_core.uri.UUri.impl.uentity_major_version,
        lift, bind_ok, from_u16_u8_eq_cast]
      obtain ⟨hsvc_wf, hinst_wf, hmaj_wf, hmeth_wf, hevt_wf⟩ := hm
      unfold up_core.uri.UUri.impl.is_rpc_method
      by_cases hrm : 1#u16 ≤ uri.resource_field ∧ uri.resource_field ≤ 32767#u16
      · have hrm_nat : 1 ≤ uri.resource_field.val ∧ uri.resource_field.val ≤ 32767 := by
          obtain ⟨h1, h2⟩ := hrm; constructor <;> scalar_tac
        have hisM : decide (1 ≤ uri.resource_field.val ∧ uri.resource_field.val ≤ 32767) = true :=
          decide_eq_true hrm_nat
        simp only [hrm.1, hrm.2, ↓reduceIte, bind_ok]
        rw [hisM]
        let c := uriDeployContract (uri.entity_field.packed.val % 65536)
          (uri.entity_field.packed.val / 65536) uri.major_field.val uri.resource_field.val true
        have hdep := fun (t : table.IdentifierTable N) =>
          deployed_eq_deployedTable t (uri.entity_field.packed.val % 65536)
            (uri.entity_field.packed.val / 65536) uri.major_field.val uri.resource_field.val true
        obtain ⟨tsvc, htsvc_ok, htsvc_val⟩ := entity_type_id_val uri.entity_field
        rw [htsvc_ok]; simp only [bind_ok]
        obtain ⟨rs, hrs_ok, hrs_spec⟩ := deploy_slot_spec m.service .Service tsvc hsvc_wf c (by
          intro t ht; unfold c; rw [hdep, (hsvc_wf t ht).1, htsvc_val])
        rw [hrs_ok]; simp only [bind_ok]
        cases rs with
        | Err e =>
          exact ⟨_, rfl, Or.inr (Or.inr ⟨trivial, trivial, Or.inl hrm_nat, Or.inl hrs_spec⟩)⟩
        | Ok slot_s =>
          obtain ⟨tinst, htinst_ok, htinst_val⟩ := entity_instance_id_val uri.entity_field
          rw [htinst_ok]; simp only [bind_ok]
          obtain ⟨ri, hri_ok, hri_spec⟩ := deploy_slot_spec m.instance .InstanceId tinst hinst_wf c (by
            intro t ht; unfold c; rw [hdep, (hinst_wf t ht).1, htinst_val])
          rw [hri_ok]; simp only [bind_ok]
          cases ri with
          | Err e =>
            exact ⟨_, rfl, Or.inr (Or.inr ⟨trivial, trivial, Or.inl hrm_nat,
              Or.inr ⟨hrs_spec.2.1, Or.inl hri_spec⟩⟩)⟩
          | Ok slot_i =>
            have hmaj_cast : (UScalar.cast .U16 uri.major_field).val = uri.major_field.val := by scalar_tac
            obtain ⟨rm, hrm_ok, hrm_spec⟩ :=
              deploy_slot_spec m.major .Major (UScalar.cast .U16 uri.major_field) hmaj_wf c (by
                intro t ht; unfold c; rw [hdep, (hmaj_wf t ht).1, hmaj_cast])
            rw [hrm_ok]; simp only [bind_ok]
            cases rm with
            | Err e =>
              exact ⟨_, rfl, Or.inr (Or.inr ⟨trivial, trivial, Or.inl hrm_nat,
                Or.inr ⟨hrs_spec.2.1, Or.inr ⟨hri_spec.2.1, Or.inl hrm_spec⟩⟩⟩)⟩
            | Ok slot_m =>
              obtain ⟨rr, hrr_ok, hrr_spec⟩ :=
                deploy_slot_spec m.method .Method uri.resource_field hmeth_wf c (by
                  intro t ht; unfold c; rw [hdep, (hmeth_wf t ht).1]; rfl)
              rw [hrr_ok]; simp only [bind_ok]
              cases rr with
              | Err e =>
                exact ⟨_, rfl, Or.inr (Or.inr ⟨trivial, trivial, Or.inl hrm_nat,
                  Or.inr ⟨hrs_spec.2.1, Or.inr ⟨hri_spec.2.1, Or.inr ⟨hrm_spec.2.1, hrr_spec⟩⟩⟩⟩)⟩
              | Ok slot_r =>
                have hinactive := inactive_slot c m.event (fun t ht => (hevt_wf t ht).2) (by
                  intro t ht; unfold c; rw [hdep, (hevt_wf t ht).1]; rfl)
                let result := { m with service := slot_s, «instance» := slot_i, major := slot_m, method := slot_r }
                have slots : ∀ field, SlotDeployed c (mappingSlot m field) (mappingSlot result field) := by
                  intro field
                  cases field
                  · exact hrs_spec.2
                  · exact hri_spec.2
                  · exact hrm_spec.2
                  · exact hrr_spec.2
                  · exact hinactive
                exact ⟨_, rfl, trivial, trivial, Or.inl hrm_nat,
                  ⟨hrs_spec.1, hri_spec.1, hrm_spec.1, hrr_spec.1, hevt_wf⟩,
                  slots, rfl, deployed_translation c m result slots⟩
      · have hnot_rm : ¬ (1 ≤ uri.resource_field.val ∧ uri.resource_field.val ≤ 32767) := by
          intro ⟨h1, h2⟩; apply hrm; constructor <;> scalar_tac
        have hisM : decide (1 ≤ uri.resource_field.val ∧ uri.resource_field.val ≤ 32767) = false :=
          decide_eq_false hnot_rm
        have hrm_false : (if 1#u16 ≤ uri.resource_field then
            if uri.resource_field ≤ 32767#u16 then ok true else ok false else ok false) = ok false := by
          by_cases h1 : 1#u16 ≤ uri.resource_field
          · have h2 : ¬ (uri.resource_field ≤ 32767#u16) := fun h2 => hrm ⟨h1, h2⟩
            simp [h1, h2]
          · simp [h1]
        rw [hrm_false]; simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
        unfold up_core.uri.UUri.impl.is_event
        by_cases hev : 32768#u16 ≤ uri.resource_field ∧ uri.resource_field ≤ 65534#u16
        · have hev_nat : 32768 ≤ uri.resource_field.val ∧ uri.resource_field.val ≤ 65534 := by
            obtain ⟨h1, h2⟩ := hev; constructor <;> scalar_tac
          simp only [hev.1, hev.2, ↓reduceIte, bind_ok]
          rw [hisM]
          let c := uriDeployContract (uri.entity_field.packed.val % 65536)
            (uri.entity_field.packed.val / 65536) uri.major_field.val uri.resource_field.val false
          have hdep := fun (t : table.IdentifierTable N) =>
            deployed_eq_deployedTable t (uri.entity_field.packed.val % 65536)
              (uri.entity_field.packed.val / 65536) uri.major_field.val uri.resource_field.val false
          obtain ⟨tsvc, htsvc_ok, htsvc_val⟩ := entity_type_id_val uri.entity_field
          rw [htsvc_ok]; simp only [bind_ok]
          obtain ⟨rs, hrs_ok, hrs_spec⟩ := deploy_slot_spec m.service .Service tsvc hsvc_wf c (by
            intro t ht; unfold c; rw [hdep, (hsvc_wf t ht).1, htsvc_val])
          rw [hrs_ok]; simp only [bind_ok]
          cases rs with
          | Err e =>
            exact ⟨_, rfl, Or.inr (Or.inr ⟨trivial, trivial, Or.inr hev_nat, Or.inl hrs_spec⟩)⟩
          | Ok slot_s =>
            obtain ⟨tinst, htinst_ok, htinst_val⟩ := entity_instance_id_val uri.entity_field
            rw [htinst_ok]; simp only [bind_ok]
            obtain ⟨ri, hri_ok, hri_spec⟩ := deploy_slot_spec m.instance .InstanceId tinst hinst_wf c (by
              intro t ht; unfold c; rw [hdep, (hinst_wf t ht).1, htinst_val])
            rw [hri_ok]; simp only [bind_ok]
            cases ri with
            | Err e =>
              exact ⟨_, rfl, Or.inr (Or.inr ⟨trivial, trivial, Or.inr hev_nat,
                Or.inr ⟨hrs_spec.2.1, Or.inl hri_spec⟩⟩)⟩
            | Ok slot_i =>
              have hmaj_cast : (UScalar.cast .U16 uri.major_field).val = uri.major_field.val := by scalar_tac
              obtain ⟨rm, hrm_ok, hrm_spec⟩ :=
                deploy_slot_spec m.major .Major (UScalar.cast .U16 uri.major_field) hmaj_wf c (by
                  intro t ht; unfold c; rw [hdep, (hmaj_wf t ht).1, hmaj_cast])
              rw [hrm_ok]; simp only [bind_ok]
              cases rm with
              | Err e =>
                exact ⟨_, rfl, Or.inr (Or.inr ⟨trivial, trivial, Or.inr hev_nat,
                  Or.inr ⟨hrs_spec.2.1, Or.inr ⟨hri_spec.2.1, Or.inl hrm_spec⟩⟩⟩)⟩
              | Ok slot_m =>
                obtain ⟨rr, hrr_ok, hrr_spec⟩ :=
                  deploy_slot_spec m.event .Event uri.resource_field hevt_wf c (by
                    intro t ht; unfold c; rw [hdep, (hevt_wf t ht).1]; rfl)
                rw [hrr_ok]; simp only [bind_ok]
                cases rr with
                | Err e =>
                  exact ⟨_, rfl, Or.inr (Or.inr ⟨trivial, trivial, Or.inr hev_nat,
                    Or.inr ⟨hrs_spec.2.1, Or.inr ⟨hri_spec.2.1, Or.inr ⟨hrm_spec.2.1, hrr_spec⟩⟩⟩⟩)⟩
                | Ok slot_r =>
                  have hinactive := inactive_slot c m.method (fun t ht => (hmeth_wf t ht).2) (by
                    intro t ht; unfold c; rw [hdep, (hmeth_wf t ht).1]; rfl)
                  let result := { m with service := slot_s, «instance» := slot_i, major := slot_m, event := slot_r }
                  have slots : ∀ field, SlotDeployed c (mappingSlot m field) (mappingSlot result field) := by
                    intro field
                    cases field
                    · exact hrs_spec.2
                    · exact hri_spec.2
                    · exact hrm_spec.2
                    · exact hinactive
                    · exact hrr_spec.2
                  exact ⟨_, rfl, trivial, trivial, Or.inr hev_nat,
                    ⟨hrs_spec.1, hri_spec.1, hrm_spec.1, hmeth_wf, hrr_spec.1⟩,
                    slots, rfl, deployed_translation c m result slots⟩
        · have hnot_ev : ¬ (32768 ≤ uri.resource_field.val ∧ uri.resource_field.val ≤ 65534) := by
            intro ⟨h1, h2⟩; apply hev; constructor <;> scalar_tac
          have hev_false : (if 32768#u16 ≤ uri.resource_field then
              if uri.resource_field ≤ 65534#u16 then ok true else ok false else ok false) = ok false := by
            by_cases h1 : 32768#u16 ≤ uri.resource_field
            · have h2 : ¬ (uri.resource_field ≤ 65534#u16) := fun h2 => hev ⟨h1, h2⟩
              simp [h1, h2]
            · simp [h1]
          rw [hev_false]; simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
          exact ⟨_, rfl, Or.inr (Or.inl ⟨trivial, trivial, hnot_rm, hnot_ev, rfl⟩)⟩

/-- `mapping::UriMapping::table` selects the exact installed slot for `field`. -/
theorem uri_mapping_table_refines {N : Usize} (m : mapping.UriMapping N)
    (field : ids.IdentifierField) :
    ∃ r, mapping.UriMapping.impl.table m field = ok r ∧
      r = mappingSlot m field ∧
      Option.map absTable r = Option.map absTable (mappingSlot m field) := by
  unfold mapping.UriMapping.impl.table mappingSlot
  cases field with
  | Service => cases m.service <;> simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] <;> exact ⟨_, rfl, rfl, rfl⟩
  | InstanceId => cases m.instance <;> simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] <;> exact ⟨_, rfl, rfl, rfl⟩
  | Major => cases m.major <;> simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] <;> exact ⟨_, rfl, rfl, rfl⟩
  | Method => cases m.method <;> simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] <;> exact ⟨_, rfl, rfl, rfl⟩
  | Event => cases m.event <;> simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] <;> exact ⟨_, rfl, rfl, rfl⟩

/-- `mapping::UriMapping::map_to_wire` refines `SomeIp.wireDomain` (without table) and
    `SomeIp.translate t false` (with table). -/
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
          | some t => SomeIp.translate (absTable t) false value.val) = none) := by
  unfold mapping.UriMapping.impl.map_to_wire
  obtain ⟨slot, hslot, hslot_eq, _⟩ := uri_mapping_table_refines m field
  rw [hslot]; simp only [bind_ok]
  unfold mappingSlot at hslot_eq
  rw [← hslot_eq]
  cases slot with
  | none =>
    dsimp only
    obtain ⟨b, hb, hbeq⟩ := is_wire_valid_refines field value
    rw [hb]; simp only [bind_ok, Option.guard]
    rw [hbeq]
    cases SomeIp.wireDomain (absField field) value.val <;> exact ⟨_, rfl, by simp⟩
  | some tbl =>
    dsimp only
    have hwf : TableWf tbl := by
      cases field <;> simp only at hslot_eq
      · exact (hm.1 tbl hslot_eq.symm).2
      · exact (hm.2.1 tbl hslot_eq.symm).2
      · exact (hm.2.2.1 tbl hslot_eq.symm).2
      · exact (hm.2.2.2.1 tbl hslot_eq.symm).2
      · exact (hm.2.2.2.2 tbl hslot_eq.symm).2
    obtain ⟨o, ho, hoeq⟩ := table_to_wire_refines tbl value hwf
    rw [ho]; simp only [bind_ok]
    cases o with
    | none => exact ⟨_, rfl, by simpa using hoeq.symm⟩
    | some w => exact ⟨_, rfl, by simpa using hoeq.symm⟩

/-- `mapping::UriMapping::map_to_source` refines `SomeIp.wireDomain` (without table) and
    `SomeIp.translate t true` (with table). -/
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
          | some t => SomeIp.translate (absTable t) true value.val) = none) := by
  unfold mapping.UriMapping.impl.map_to_source
  obtain ⟨slot, hslot, hslot_eq, _⟩ := uri_mapping_table_refines m field
  rw [hslot]; simp only [bind_ok]
  unfold mappingSlot at hslot_eq
  rw [← hslot_eq]
  cases slot with
  | none =>
    dsimp only
    obtain ⟨b, hb, hbeq⟩ := is_wire_valid_refines field value
    rw [hb]; simp only [bind_ok, Option.guard]
    rw [hbeq]
    cases SomeIp.wireDomain (absField field) value.val <;> exact ⟨_, rfl, by simp⟩
  | some tbl =>
    dsimp only
    have hwf : TableWf tbl := by
      cases field <;> simp only at hslot_eq
      · exact (hm.1 tbl hslot_eq.symm).2
      · exact (hm.2.1 tbl hslot_eq.symm).2
      · exact (hm.2.2.1 tbl hslot_eq.symm).2
      · exact (hm.2.2.2.1 tbl hslot_eq.symm).2
      · exact (hm.2.2.2.2 tbl hslot_eq.symm).2
    obtain ⟨o, ho, hoeq⟩ := table_to_source_refines tbl value hwf
    rw [ho]; simp only [bind_ok]
    cases o with
    | none => exact ⟨_, rfl, by simpa using hoeq.symm⟩
    | some s => exact ⟨_, rfl, by simpa using hoeq.symm⟩

/-- `mapping::UriMapping::to_image` refines `absToImage` / `absMapField` / `SomeIp.wireDomain`
    in full: `Ok img` binds every translated field to `absMapField` with `ServiceImageWf img`,
    and `Err _` occurs iff validity/concreteness fails or `absToImage` is `none`. -/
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
        b_valid = false ∨ b_conc = false ∨ absToImage m svc inst maj res = none := by
  unfold mapping.UriMapping.impl.to_image
  rw [hv]; simp only [bind_ok]
  cases b_valid with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, rfl, Or.inl trivial⟩
  | true =>
    simp only [↓reduceIte]
    rw [hc]; simp only [bind_ok]
    cases b_conc with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, rfl, Or.inr (Or.inl trivial)⟩
    | true =>
      simp only [↓reduceIte, up_core.uri.UUri.impl.resource_id, up_core.uri.UUri.impl.uentity_type_id,
        up_core.uri.UUri.impl.uentity_instance_id, up_core.uri.UUri.impl.uentity_major_version,
        lift, bind_ok, from_u16_u8_eq_cast]
      unfold up_core.uri.UUri.impl.is_rpc_method
      by_cases hrm : 1#u16 ≤ uri.resource_field ∧ uri.resource_field ≤ 32767#u16
      · have hrm_nat : 1 ≤ uri.resource_field.val ∧ uri.resource_field.val ≤ 32767 := by
          obtain ⟨h1, h2⟩ := hrm; constructor <;> scalar_tac
        simp only [hrm.1, hrm.2, ↓reduceIte, bind_ok]
        obtain ⟨tsvc, htsvc_ok, htsvc_val⟩ := entity_type_id_val uri.entity_field
        rw [htsvc_ok]; simp only [bind_ok]
        obtain ⟨rs, hrs, hrs_eq⟩ := map_to_wire_refines m .Service tsvc hm
        rw [hrs]; simp only [bind_ok]
        cases rs with
        | Err _ =>
          have hnone : absMapField m .Service false (uri.entity_field.packed.val % 65536) = none := by
            rw [← htsvc_val]; exact hrs_eq
          exact ⟨_, rfl, Or.inr (Or.inr (by simp [absToImage, hrm_nat, hnone]))⟩
        | Ok v =>
          have hms : absMapField m .Service false (uri.entity_field.packed.val % 65536) = some v.val := by
            rw [← htsvc_val]; exact hrs_eq
          obtain ⟨tinst, htinst_ok, htinst_val⟩ := entity_instance_id_val uri.entity_field
          rw [htinst_ok]; simp only [bind_ok]
          obtain ⟨ri, hri, hri_eq⟩ := map_to_wire_refines m .InstanceId tinst hm
          rw [hri]; simp only [bind_ok]
          cases ri with
          | Err _ =>
            have hnone : absMapField m .InstanceId false (uri.entity_field.packed.val / 65536) = none := by
              rw [← htinst_val]; exact hri_eq
            exact ⟨_, rfl, Or.inr (Or.inr (by simp [absToImage, hrm_nat, hms, hnone]))⟩
          | Ok v1 =>
            have hmi : absMapField m .InstanceId false (uri.entity_field.packed.val / 65536) = some v1.val := by
              rw [← htinst_val]; exact hri_eq
            have hmaj_cast : (UScalar.cast .U16 uri.major_field).val = uri.major_field.val := by scalar_tac
            obtain ⟨rm, hrm_, hrm_eq⟩ :=
              map_to_wire_refines m .Major (UScalar.cast .U16 uri.major_field) hm
            rw [hrm_]; simp only [bind_ok]
            cases rm with
            | Err _ =>
              have hnone : absMapField m .Major false uri.major_field.val = none := by
                rw [← hmaj_cast]; exact hrm_eq
              exact ⟨_, rfl, Or.inr (Or.inr (by simp [absToImage, hrm_nat, hms, hmi, hnone]))⟩
            | Ok v2 =>
              have hmm : absMapField m .Major false uri.major_field.val = some v2.val := by
                rw [← hmaj_cast]; exact hrm_eq
              obtain ⟨rr, hrr, hrr_eq⟩ := map_to_wire_refines m .Method uri.resource_field hm
              rw [hrr]; simp only [bind_ok]
              cases rr with
              | Err _ =>
                have hnone : absMapField m .Method false uri.resource_field.val = none := hrr_eq
                exact ⟨_, rfl, Or.inr (Or.inr (by simp [absToImage, hrm_nat, hms, hmi, hmm, hnone]))⟩
              | Ok v3 =>
                have hmr : absMapField m .Method false uri.resource_field.val = some v3.val := hrr_eq
                have hws := absMapField_false_domain m .Service _ v.val hm hms
                have hwi := absMapField_false_domain m .InstanceId _ v1.val hm hmi
                have hwm := absMapField_false_domain m .Major _ v2.val hm hmm
                have hwr := absMapField_false_domain m .Method _ v3.val hm hmr
                dsimp only [absField] at hws hwi hwm hwr
                have hv2_lt : v2.val < 255 := by
                  unfold SomeIp.wireDomain SomeIp.sourceDomain at hwm
                  simp only [Bool.and_true, decide_eq_true_eq] at hwm
                  exact hwm
                obtain ⟨maj_hi, maj_lo, hhi_ok, hlo_ok, hhi_not, hnot_gt, hlo_eq⟩ :=
                  u16_to_be_bytes_lt_255 v2 hv2_lt
                obtain ⟨os, hos, hes⟩ := service_id_try_new_wire_refines v
                obtain ⟨oi, hoi, hei⟩ := instance_id_try_new_refines v1
                obtain ⟨om, hom, hem⟩ := interface_version_try_new_refines maj_lo
                obtain ⟨or_, hor, her⟩ := resource_id_try_new_method_wire_refines v3
                rw [hos, hes, hws]; simp only [↓reduceIte, bind_ok]
                rw [hoi, hei, hwi]; simp only [↓reduceIte, bind_ok]
                simp only [hhi_ok, hlo_ok, hhi_not, Bool.false_eq_true, hnot_gt, ↓reduceIte, bind_ok]
                clear hhi_ok hlo_ok
                rw [hom, hem, hlo_eq, hwm]; simp only [↓reduceIte, bind_ok]
                rw [hor, her, hwr]; simp only [↓reduceIte, bind_ok]
                have hsvc_nat : (UInt16.ofNat v.val).toNat = v.val := by
                  rw [UInt16.toNat_ofNat']; exact Nat.mod_eq_of_lt (by scalar_tac)
                have hinst_nat : (UInt16.ofNat v1.val).toNat = v1.val := by
                  rw [UInt16.toNat_ofNat']; exact Nat.mod_eq_of_lt (by scalar_tac)
                have hmaj_nat : (UInt8.ofNat maj_lo.val).toNat = v2.val := by
                  rw [hlo_eq, UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
                have hres_nat : (UInt16.ofNat v3.val).toNat = v3.val := by
                  rw [UInt16.toNat_ofNat']; exact Nat.mod_eq_of_lt (by scalar_tac)
                refine ⟨_, rfl, trivial, trivial, ⟨hws, hwi, by rw [hlo_eq]; exact hwm, Or.inl hwr⟩,
                  ?_, ?_, ?_, ?_, Or.inl ⟨hrm_nat.1, hrm_nat.2, ?_, ?_⟩⟩
                · simp [absToImage, absImage, hrm_nat, hms, hmi, hmm, hmr, hlo_eq]
                · simpa [absImage, hsvc_nat] using hms
                · simpa [absImage, hinst_nat] using hmi
                · rw [absImage]; dsimp only; rw [hmaj_nat]; exact hmm
                · simpa [absImage, hres_nat] using hmr
                · simpa [absImage, hres_nat] using hwr
      · have hnot_rm : ¬ (1 ≤ uri.resource_field.val ∧ uri.resource_field.val ≤ 32767) := by
          intro ⟨h1, h2⟩; apply hrm; constructor <;> scalar_tac
        have hrm_false : (if 1#u16 ≤ uri.resource_field then
            if uri.resource_field ≤ 32767#u16 then ok true else ok false else ok false) = ok false := by
          by_cases h1 : 1#u16 ≤ uri.resource_field
          · have h2 : ¬ (uri.resource_field ≤ 32767#u16) := fun h2 => hrm ⟨h1, h2⟩
            simp [h1, h2]
          · simp [h1]
        rw [hrm_false]; simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
        unfold up_core.uri.UUri.impl.is_event
        by_cases hev : 32768#u16 ≤ uri.resource_field ∧ uri.resource_field ≤ 65534#u16
        · have hev_nat : 32768 ≤ uri.resource_field.val ∧ uri.resource_field.val ≤ 65534 := by
            obtain ⟨h1, h2⟩ := hev; constructor <;> scalar_tac
          simp only [hev.1, hev.2, ↓reduceIte, bind_ok]
          obtain ⟨tsvc, htsvc_ok, htsvc_val⟩ := entity_type_id_val uri.entity_field
          rw [htsvc_ok]; simp only [bind_ok]
          obtain ⟨rs, hrs, hrs_eq⟩ := map_to_wire_refines m .Service tsvc hm
          rw [hrs]; simp only [bind_ok]
          cases rs with
          | Err _ =>
            have hnone : absMapField m .Service false (uri.entity_field.packed.val % 65536) = none := by
              rw [← htsvc_val]; exact hrs_eq
            exact ⟨_, rfl, Or.inr (Or.inr (by simp [absToImage, hnot_rm, hev_nat, hnone]))⟩
          | Ok v =>
            have hms : absMapField m .Service false (uri.entity_field.packed.val % 65536) = some v.val := by
              rw [← htsvc_val]; exact hrs_eq
            obtain ⟨tinst, htinst_ok, htinst_val⟩ := entity_instance_id_val uri.entity_field
            rw [htinst_ok]; simp only [bind_ok]
            obtain ⟨ri, hri, hri_eq⟩ := map_to_wire_refines m .InstanceId tinst hm
            rw [hri]; simp only [bind_ok]
            cases ri with
            | Err _ =>
              have hnone : absMapField m .InstanceId false (uri.entity_field.packed.val / 65536) = none := by
                rw [← htinst_val]; exact hri_eq
              exact ⟨_, rfl, Or.inr (Or.inr (by simp [absToImage, hnot_rm, hev_nat, hms, hnone]))⟩
            | Ok v1 =>
              have hmi : absMapField m .InstanceId false (uri.entity_field.packed.val / 65536) = some v1.val := by
                rw [← htinst_val]; exact hri_eq
              have hmaj_cast : (UScalar.cast .U16 uri.major_field).val = uri.major_field.val := by scalar_tac
              obtain ⟨rm, hrm_, hrm_eq⟩ :=
                map_to_wire_refines m .Major (UScalar.cast .U16 uri.major_field) hm
              rw [hrm_]; simp only [bind_ok]
              cases rm with
              | Err _ =>
                have hnone : absMapField m .Major false uri.major_field.val = none := by
                  rw [← hmaj_cast]; exact hrm_eq
                exact ⟨_, rfl, Or.inr (Or.inr (by simp [absToImage, hnot_rm, hev_nat, hms, hmi, hnone]))⟩
              | Ok v2 =>
                have hmm : absMapField m .Major false uri.major_field.val = some v2.val := by
                  rw [← hmaj_cast]; exact hrm_eq
                obtain ⟨rr, hrr, hrr_eq⟩ := map_to_wire_refines m .Event uri.resource_field hm
                rw [hrr]; simp only [bind_ok]
                cases rr with
                | Err _ =>
                  have hnone : absMapField m .Event false uri.resource_field.val = none := hrr_eq
                  exact ⟨_, rfl, Or.inr (Or.inr (by simp [absToImage, hnot_rm, hev_nat, hms, hmi, hmm, hnone]))⟩
                | Ok v3 =>
                  have hmr : absMapField m .Event false uri.resource_field.val = some v3.val := hrr_eq
                  have hws := absMapField_false_domain m .Service _ v.val hm hms
                  have hwi := absMapField_false_domain m .InstanceId _ v1.val hm hmi
                  have hwm := absMapField_false_domain m .Major _ v2.val hm hmm
                  have hwr := absMapField_false_domain m .Event _ v3.val hm hmr
                  dsimp only [absField] at hws hwi hwm hwr
                  have hv2_lt : v2.val < 255 := by
                    unfold SomeIp.wireDomain SomeIp.sourceDomain at hwm
                    simp only [Bool.and_true, decide_eq_true_eq] at hwm
                    exact hwm
                  obtain ⟨maj_hi, maj_lo, hhi_ok, hlo_ok, hhi_not, hnot_gt, hlo_eq⟩ :=
                    u16_to_be_bytes_lt_255 v2 hv2_lt
                  obtain ⟨os, hos, hes⟩ := service_id_try_new_wire_refines v
                  obtain ⟨oi, hoi, hei⟩ := instance_id_try_new_refines v1
                  obtain ⟨om, hom, hem⟩ := interface_version_try_new_refines maj_lo
                  obtain ⟨or_, hor, her⟩ := resource_id_try_new_event_wire_refines v3
                  rw [hos, hes, hws]; simp only [↓reduceIte, bind_ok]
                  rw [hoi, hei, hwi]; simp only [↓reduceIte, bind_ok]
                  simp only [hhi_ok, hlo_ok, hhi_not, Bool.false_eq_true, hnot_gt, ↓reduceIte, bind_ok]
                  clear hhi_ok hlo_ok
                  rw [hom, hem, hlo_eq, hwm]; simp only [↓reduceIte, bind_ok]
                  rw [hor, her, hwr]; simp only [↓reduceIte, bind_ok]
                  have hsvc_nat : (UInt16.ofNat v.val).toNat = v.val := by
                    rw [UInt16.toNat_ofNat']; exact Nat.mod_eq_of_lt (by scalar_tac)
                  have hinst_nat : (UInt16.ofNat v1.val).toNat = v1.val := by
                    rw [UInt16.toNat_ofNat']; exact Nat.mod_eq_of_lt (by scalar_tac)
                  have hmaj_nat : (UInt8.ofNat maj_lo.val).toNat = v2.val := by
                    rw [hlo_eq, UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
                  have hres_nat : (UInt16.ofNat v3.val).toNat = v3.val := by
                    rw [UInt16.toNat_ofNat']; exact Nat.mod_eq_of_lt (by scalar_tac)
                  refine ⟨_, rfl, trivial, trivial, ⟨hws, hwi, by rw [hlo_eq]; exact hwm, Or.inr hwr⟩,
                    ?_, ?_, ?_, ?_, Or.inr ⟨hev_nat.1, hev_nat.2, ?_, ?_⟩⟩
                  · simp [absToImage, absImage, hnot_rm, hev_nat, hms, hmi, hmm, hmr, hlo_eq]
                  · simpa [absImage, hsvc_nat] using hms
                  · simpa [absImage, hinst_nat] using hmi
                  · rw [absImage]; dsimp only; rw [hmaj_nat]; exact hmm
                  · simpa [absImage, hres_nat] using hmr
                  · simpa [absImage, hres_nat] using hwr
        · have hnot_ev : ¬ (32768 ≤ uri.resource_field.val ∧ uri.resource_field.val ≤ 65534) := by
            intro ⟨h1, h2⟩; apply hev; constructor <;> scalar_tac
          have hev_false : (if 32768#u16 ≤ uri.resource_field then
              if uri.resource_field ≤ 65534#u16 then ok true else ok false else ok false) = ok false := by
            by_cases h1 : 32768#u16 ≤ uri.resource_field
            · have h2 : ¬ (uri.resource_field ≤ 65534#u16) := fun h2 => hev ⟨h1, h2⟩
              simp [h1, h2]
            · simp [h1]
          rw [hev_false]; simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
          exact ⟨_, rfl, Or.inr (Or.inr (by simp [absToImage, hnot_rm, hnot_ev]))⟩

/-- `mapping::UriMapping::to_uri` refines inverse `absToUri` / `absMapField` / `SomeIp.sourceDomain`
    in full: `Ok uri` recovers the exact authority and inverse-translated `UUri` fields in
    `SomeIp.sourceDomain`, and `Err _` occurs iff authority is invalid/wildcard or `absToUri` is `none`. -/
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
        b_valid = false ∨ b_wild = true ∨ absToUri m img = none := by
  unfold mapping.UriMapping.impl.to_uri
  rw [hv]; simp only [bind_ok]
  cases b_valid with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, rfl, Or.inl trivial⟩
  | true =>
    simp only [↓reduceIte]
    rw [hw]; simp only [bind_ok]
    cases b_wild with
    | true =>
      simp only [↓reduceIte]
      exact ⟨_, rfl, Or.inr (Or.inl trivial)⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, mapping.ServiceImage.impl.resource,
        mapping.ServiceImage.impl.service, mapping.ServiceImage.impl.instance,
        mapping.ServiceImage.impl.major, ids.ResourceId.impl.get, ids.ServiceId.impl.get,
        ids.InstanceId.impl.get, ids.InterfaceVersion.impl.get, lift, bind_ok, from_u16_u8_eq_cast]
      by_cases hgt0 : img.resource.raw > 0#u16
      · have hpos : 0 < img.resource.raw.val := by scalar_tac
        simp only [hgt0, ↓reduceIte]
        by_cases hlt32 : img.resource.raw < 32768#u16
        · have hmeth_r : 0 < img.resource.raw.val ∧ img.resource.raw.val < 32768 :=
            ⟨hpos, by scalar_tac⟩
          simp only [hlt32, ↓reduceIte]
          obtain ⟨rs, hrs, hrs_eq⟩ := map_to_source_refines m .Service img.service.raw hm
          rw [hrs]; simp only [bind_ok]
          cases rs with
          | Err _ =>
            have hnone : absMapField m .Service true img.service.raw.val = none := hrs_eq
            exact ⟨_, rfl, Or.inr (Or.inr (by simp [absToUri, hmeth_r, hnone]))⟩
          | Ok v =>
            have hms : absMapField m .Service true img.service.raw.val = some v.val := hrs_eq
            obtain ⟨ri, hri, hri_eq⟩ := map_to_source_refines m .InstanceId img.instance.raw hm
            rw [hri]; simp only [bind_ok]
            cases ri with
            | Err _ =>
              have hnone : absMapField m .InstanceId true img.instance.raw.val = none := hri_eq
              exact ⟨_, rfl, Or.inr (Or.inr (by simp [absToUri, hmeth_r, hms, hnone]))⟩
            | Ok v1 =>
              have hmi : absMapField m .InstanceId true img.instance.raw.val = some v1.val := hri_eq
              have hmaj_cast : (UScalar.cast .U16 img.major.raw).val = img.major.raw.val := by scalar_tac
              obtain ⟨rm, hrm_, hrm_eq⟩ :=
                map_to_source_refines m .Major (UScalar.cast .U16 img.major.raw) hm
              rw [hrm_]; simp only [bind_ok]
              cases rm with
              | Err _ =>
                have hnone : absMapField m .Major true img.major.raw.val = none := by
                  rw [← hmaj_cast]; exact hrm_eq
                exact ⟨_, rfl, Or.inr (Or.inr (by simp [absToUri, hmeth_r, hms, hmi, hnone]))⟩
              | Ok v2 =>
                have hmm : absMapField m .Major true img.major.raw.val = some v2.val := by
                  rw [← hmaj_cast]; exact hrm_eq
                obtain ⟨rr, hrr, hrr_eq⟩ := map_to_source_refines m .Method img.resource.raw hm
                rw [hrr]; simp only [bind_ok]
                cases rr with
                | Err _ =>
                  have hnone : absMapField m .Method true img.resource.raw.val = none := hrr_eq
                  exact ⟨_, rfl, Or.inr (Or.inr (by simp [absToUri, hmeth_r, hms, hmi, hmm, hnone]))⟩
                | Ok v3 =>
                  have hmr : absMapField m .Method true img.resource.raw.val = some v3.val := hrr_eq
                  have hss := absMapField_true_domain m .Service _ v.val hm hms
                  have hsi := absMapField_true_domain m .InstanceId _ v1.val hm hmi
                  have hsm := absMapField_true_domain m .Major _ v2.val hm hmm
                  have hsr := absMapField_true_domain m .Method _ v3.val hm hmr
                  dsimp only [absField] at hss hsi hsm hsr
                  have hv1_pos : 0 < v1.val := by
                    unfold SomeIp.sourceDomain at hsi
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at hsi
                    exact hsi.1
                  have hv2_lt : v2.val < 255 := by
                    unfold SomeIp.sourceDomain at hsm
                    simp only [decide_eq_true_eq] at hsm
                    exact hsm
                  obtain ⟨maj_hi, maj_lo, hhi_ok, hlo_ok, hhi_not, hnot_gt, hlo_eq⟩ :=
                    u16_to_be_bytes_lt_255 v2 hv2_lt
                  simp only [hhi_ok, hlo_ok, hhi_not, Bool.false_eq_true, hnot_gt, ↓reduceIte, bind_ok]
                  clear hhi_ok hlo_ok
                  rw [authority_clone_spec authority]; simp only [bind_ok]
                  obtain ⟨ei, hei_ok, hmod, hdiv, hnew⟩ :=
                    uuri_new_ok authority v v1 maj_lo v3 hv hv1_pos
                  rw [hei_ok]; simp only [bind_ok]
                  rw [hnew]; simp only [bind_ok]
                  refine ⟨_, rfl, trivial, trivial, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
                    Or.inl ⟨hmeth_r.1, hmeth_r.2, hmr, hsr⟩⟩
                  · simp [absToUri, hmeth_r, hms, hmi, hmm, hmr, hmod, hdiv, hlo_eq]
                  · simpa [hmod] using hss
                  · simpa [hdiv] using hsi
                  · simpa [hlo_eq] using hsm
                  · simpa [hmod] using hms
                  · simpa [hdiv] using hmi
                  · simpa [hlo_eq] using hmm
        · have hge32 : img.resource.raw ≥ 32768#u16 := by scalar_tac
          have hnot_meth : ¬ (0 < img.resource.raw.val ∧ img.resource.raw.val < 32768) := by
            intro ⟨_, hlt⟩; exact hlt32 (by scalar_tac)
          simp only [hlt32, hge32, ↓reduceIte]
          by_cases hlt65 : img.resource.raw < 65535#u16
          · have hevt_r : 32768 ≤ img.resource.raw.val ∧ img.resource.raw.val < 65535 :=
              ⟨by scalar_tac, by scalar_tac⟩
            simp only [hlt65, ↓reduceIte]
            obtain ⟨rs, hrs, hrs_eq⟩ := map_to_source_refines m .Service img.service.raw hm
            rw [hrs]; simp only [bind_ok]
            cases rs with
            | Err _ =>
              have hnone : absMapField m .Service true img.service.raw.val = none := hrs_eq
              exact ⟨_, rfl, Or.inr (Or.inr (by simp [absToUri, hnot_meth, hevt_r, hnone]))⟩
            | Ok v =>
              have hms : absMapField m .Service true img.service.raw.val = some v.val := hrs_eq
              obtain ⟨ri, hri, hri_eq⟩ := map_to_source_refines m .InstanceId img.instance.raw hm
              rw [hri]; simp only [bind_ok]
              cases ri with
              | Err _ =>
                have hnone : absMapField m .InstanceId true img.instance.raw.val = none := hri_eq
                exact ⟨_, rfl, Or.inr (Or.inr (by simp [absToUri, hnot_meth, hevt_r, hms, hnone]))⟩
              | Ok v1 =>
                have hmi : absMapField m .InstanceId true img.instance.raw.val = some v1.val := hri_eq
                have hmaj_cast : (UScalar.cast .U16 img.major.raw).val = img.major.raw.val := by scalar_tac
                obtain ⟨rm, hrm_, hrm_eq⟩ :=
                  map_to_source_refines m .Major (UScalar.cast .U16 img.major.raw) hm
                rw [hrm_]; simp only [bind_ok]
                cases rm with
                | Err _ =>
                  have hnone : absMapField m .Major true img.major.raw.val = none := by
                    rw [← hmaj_cast]; exact hrm_eq
                  exact ⟨_, rfl, Or.inr (Or.inr (by simp [absToUri, hnot_meth, hevt_r, hms, hmi, hnone]))⟩
                | Ok v2 =>
                  have hmm : absMapField m .Major true img.major.raw.val = some v2.val := by
                    rw [← hmaj_cast]; exact hrm_eq
                  obtain ⟨rr, hrr, hrr_eq⟩ := map_to_source_refines m .Event img.resource.raw hm
                  rw [hrr]; simp only [bind_ok]
                  cases rr with
                  | Err _ =>
                    have hnone : absMapField m .Event true img.resource.raw.val = none := hrr_eq
                    exact ⟨_, rfl, Or.inr (Or.inr (by simp [absToUri, hnot_meth, hevt_r, hms, hmi, hmm, hnone]))⟩
                  | Ok v3 =>
                    have hmr : absMapField m .Event true img.resource.raw.val = some v3.val := hrr_eq
                    have hss := absMapField_true_domain m .Service _ v.val hm hms
                    have hsi := absMapField_true_domain m .InstanceId _ v1.val hm hmi
                    have hsm := absMapField_true_domain m .Major _ v2.val hm hmm
                    have hsr := absMapField_true_domain m .Event _ v3.val hm hmr
                    dsimp only [absField] at hss hsi hsm hsr
                    have hv1_pos : 0 < v1.val := by
                      unfold SomeIp.sourceDomain at hsi
                      simp only [Bool.and_eq_true, decide_eq_true_eq] at hsi
                      exact hsi.1
                    have hv2_lt : v2.val < 255 := by
                      unfold SomeIp.sourceDomain at hsm
                      simp only [decide_eq_true_eq] at hsm
                      exact hsm
                    obtain ⟨maj_hi, maj_lo, hhi_ok, hlo_ok, hhi_not, hnot_gt, hlo_eq⟩ :=
                      u16_to_be_bytes_lt_255 v2 hv2_lt
                    simp only [hhi_ok, hlo_ok, hhi_not, Bool.false_eq_true, hnot_gt, ↓reduceIte, bind_ok]
                    clear hhi_ok hlo_ok
                    rw [authority_clone_spec authority]; simp only [bind_ok]
                    obtain ⟨ei, hei_ok, hmod, hdiv, hnew⟩ :=
                      uuri_new_ok authority v v1 maj_lo v3 hv hv1_pos
                    rw [hei_ok]; simp only [bind_ok]
                    rw [hnew]; simp only [bind_ok]
                    refine ⟨_, rfl, trivial, trivial, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
                      Or.inr ⟨hevt_r.1, hevt_r.2, hmr, hsr⟩⟩
                    · simp [absToUri, hnot_meth, hevt_r, hms, hmi, hmm, hmr, hmod, hdiv, hlo_eq]
                    · simpa [hmod] using hss
                    · simpa [hdiv] using hsi
                    · simpa [hlo_eq] using hsm
                    · simpa [hmod] using hms
                    · simpa [hdiv] using hmi
                    · simpa [hlo_eq] using hmm
          · have hnot_evt : ¬ (32768 ≤ img.resource.raw.val ∧ img.resource.raw.val < 65535) := by
              intro ⟨_, hlt⟩; exact hlt65 (by scalar_tac)
            simp only [hlt65, ↓reduceIte]
            exact ⟨_, rfl, Or.inr (Or.inr (by simp [absToUri, hnot_meth, hnot_evt]))⟩
      · have hzero : img.resource.raw.val = 0 := by scalar_tac
        have hnot_ge : ¬ (img.resource.raw ≥ 32768#u16) := by scalar_tac
        have hnot_meth : ¬ (0 < img.resource.raw.val ∧ img.resource.raw.val < 32768) := by omega
        have hnot_evt : ¬ (32768 ≤ img.resource.raw.val ∧ img.resource.raw.val < 65535) := by omega
        simp only [hgt0, hnot_ge, ↓reduceIte]
        exact ⟨_, rfl, Or.inr (Or.inr (by simp [absToUri, hnot_meth, hnot_evt]))⟩

end UpTransportSomeipCoreProofs
