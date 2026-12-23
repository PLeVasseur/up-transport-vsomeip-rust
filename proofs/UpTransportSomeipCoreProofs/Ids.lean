-- SPDX-License-Identifier: Apache-2.0
import UpTransportSomeipCoreProofs.Common

/-!
# Identifier domain proofs

Refines `ids::is_source_valid`, `ids::is_wire_valid`, and all validated identifier constructors
against `UPProtocol.Transport.SomeIp.sourceDomain` and `UPProtocol.Transport.SomeIp.wireDomain`.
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
  obtain ⟨b, hb, hbeq⟩ := is_wire_valid_refines .Major (UScalar.cast .U16 value)
  rw [hb]
  have hcast : (UScalar.cast .U16 value).val = value.val := by scalar_tac
  simp only [bind_ok, absField, hcast] at hbeq ⊢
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

end UpTransportSomeipCoreProofs
