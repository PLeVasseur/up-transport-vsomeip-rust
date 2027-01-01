-- SPDX-License-Identifier: Apache-2.0
import UpTransportSomeipCore.Funs
import UPProtocol.Spec.Transport.SomeIp
import UPProtocol.Spec.Basics.Status

/-!
# Shared refinement vocabulary for `up-transport-someip-core`

Maps extracted Aeneas types (`UpTransportSomeipCore`) to the pinned live `v0.12.1`
`UPProtocol.Spec.Transport.SomeIp` and `UPProtocol.Spec.Basics.Status` specifications.
-/

open Aeneas Aeneas.Std Result
open UPProtocol.Transport

namespace UpTransportSomeipCoreProofs

theorem ok_of_spec {α : Type} {m : Result α} {p : α → Prop} (h : WP.spec m p) :
    ∃ r, m = ok r ∧ p r := by
  revert h
  refine Result.cases (motive := fun m => WP.spec m p → ∃ r, m = ok r ∧ p r) m ?_ ?_ ?_
  · intro r h; exact ⟨r, rfl, by simpa using h⟩
  · intro i k h; simp at h
  · intro h; simp at h

/-- Rust `&[u8]` as spec `Bytes` (`List UInt8`). -/
def absBytes (s : Slice U8) : List UInt8 :=
  s.val.map fun x => UInt8.ofNat x.val

/-- Rust `[u8; N]` as spec `Bytes`. -/
def absArr {n : Usize} (a : Array U8 n) : List UInt8 :=
  a.val.map fun x => UInt8.ofNat x.val

@[simp] theorem absBytes_length (s : Slice U8) : (absBytes s).length = s.length := by
  simp [absBytes, Slice.length]

@[simp] theorem absArr_length {n : Usize} (a : Array U8 n) : (absArr a).length = n.val := by
  simp [absArr, a.property]

theorem absBytes_getElem_toNat (s : Slice U8) (i : Nat) (h : i < s.length) :
    ((absBytes s)[i]'(by simpa using h)).toNat = (s.val[i]'h).val := by
  simp only [absBytes, List.getElem_map, UInt8.toNat_ofNat']
  have := (s.val[i]'h).hBounds
  simp at this
  omega

theorem u8_size : U8.size = 2 ^ 8 := by rw [U8.size_def, U8.numBits_def]; rfl
theorem u16_size : U16.size = 2 ^ 16 := by rw [U16.size_def, U16.numBits_def]; rfl
theorem u32_size : U32.size = 2 ^ 32 := by rw [U32.size_def, U32.numBits_def]; rfl
theorem u64_size : U64.size = 2 ^ 64 := by rw [U64.size_def, U64.numBits_def]; rfl
theorem u128_size : U128.size = 2 ^ 128 := by rw [U128.size_def, U128.numBits_def]; rfl

theorem usize_size_ge : 2 ^ 32 ≤ UScalar.size .Usize := by
  rw [UScalar.size_def]
  cases System.Platform.numBits_eq <;> simp [*]

theorem usize_size_le : UScalar.size .Usize ≤ 2 ^ 64 := by
  rw [UScalar.size_def]
  cases System.Platform.numBits_eq <;> simp [*]

theorem usize_max_eq : Usize.max + 1 = UScalar.size .Usize := by
  rw [Usize.max_def, Usize.numBits_def, UScalar.size_def]
  have : 0 < 2 ^ UScalarTy.Usize.numBits := by simp
  omega

theorem usize_max_lt_u64 : Usize.max < 2 ^ 64 := by
  have h1 := usize_max_eq
  have h2 := usize_size_le
  omega

theorem u128_wadd (a b : U128) (h : a.val + b.val < 2 ^ 128) :
    (core.num.U128.wrapping_add a b).val = a.val + b.val := by
  rw [core.num.U128.wrapping_add_val_eq]
  apply Nat.mod_eq_of_lt
  have : UScalar.size .U128 = 2 ^ 128 := by rw [UScalar.size_def]; rfl
  omega

theorem usize_wadd (a b : Usize) (h : a.val + b.val ≤ Usize.max) :
    (core.num.Usize.wrapping_add a b).val = a.val + b.val := by
  rw [core.num.Usize.wrapping_add_val_eq]
  apply Nat.mod_eq_of_lt
  have := usize_max_eq
  omega

theorem usize_wadd_small (a b : Usize) (h : a.val + b.val < 2 ^ 32) :
    (core.num.Usize.wrapping_add a b).val = a.val + b.val := by
  rw [core.num.Usize.wrapping_add_val_eq]
  apply Nat.mod_eq_of_lt
  have := usize_size_ge
  omega

theorem usize_sadd_val (a b : Usize) :
    (core.num.Usize.saturating_add a b).val = min Usize.max (a.val + b.val) := by
  unfold core.num.Usize.saturating_add UScalar.saturating_add
  change (BitVec.ofNat UScalarTy.Usize.numBits (min (UScalar.max .Usize) (a.val + b.val))).toNat = _
  rw [BitVec.toNat_ofNat]
  have hmax : UScalar.max .Usize = Usize.max := by simp [Usize.max_def, UScalar.max, Usize.numBits_def]
  have hm := usize_max_eq
  rw [hmax]
  exact Nat.mod_eq_of_lt (by rw [UScalar.size_def] at hm; omega)

theorem slice_len_le_max {α : Type} (s : Slice α) : s.length ≤ Usize.max := by
  have := s.property
  simp [Slice.length] at *

private theorem byte_or_shl8 (a b w : Nat) (hw : 8 ≤ w) (ha : a < 2 ^ 8) (hb : b * 2 ^ 8 < 2 ^ w) :
    (a % 2 ^ w) ||| ((b % 2 ^ w) <<< 8 % 2 ^ w) = b * 2 ^ 8 + a := by
  have hpow : 2 ^ 8 ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hw
  have hbw : b < 2 ^ w := by omega
  rw [Nat.mod_eq_of_lt (by omega : a < 2 ^ w),
    Nat.mod_eq_of_lt hbw, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hb,
    Nat.mul_comm b (2 ^ 8), Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt ha]

/-- Exact natural value of `u16::from_be_bytes([hi, lo])`. -/
theorem u16_from_be_bytes_val (hi lo : U8) :
    (core.num.U16.from_be_bytes (Array.make 2#usize [hi, lo])).val = hi.val * 256 + lo.val := by
  have hhi : hi.val < 2 ^ 8 := by scalar_tac
  have hlo : lo.val < 2 ^ 8 := by scalar_tac
  have h0 : (core.num.U16.from_be_bytes (Array.make 2#usize [hi, lo])).val =
      (core.num.U16.from_be_bytes (Array.make 2#usize [hi, lo])).bv.toNat := rfl
  rw [h0, core.num.U16.from_be_bytes, BitVec.toNat_cast]
  change (BitVec.fromLEBytes [lo.bv, hi.bv]).toNat = hi.val * 256 + lo.val
  simp only [BitVec.fromLEBytes, BitVec.toNat_or, BitVec.toNat_setWidth,
    BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  change (lo.val % 2 ^ 16) ||| (((hi.val % 2 ^ 8 ||| 0 <<< 8 % 2 ^ 8) % 2 ^ 16) <<< 8 % 2 ^ 16) =
    hi.val * 256 + lo.val
  have hz : 0 <<< 8 % 2 ^ 8 = 0 := by decide
  rw [hz, Nat.or_zero, Nat.mod_eq_of_lt hhi,
    byte_or_shl8 lo.val hi.val 16 (by omega) hlo (by omega)]
  omega

/-- Exact natural value of `u32::from_be_bytes([b0, b1, b2, b3])`. -/
theorem u32_from_be_bytes_val (b0 b1 b2 b3 : U8) :
    (core.num.U32.from_be_bytes (Array.make 4#usize [b0, b1, b2, b3])).val =
      ((b0.val * 256 + b1.val) * 256 + b2.val) * 256 + b3.val := by
  have h0b : b0.val < 2 ^ 8 := by scalar_tac
  have h1b : b1.val < 2 ^ 8 := by scalar_tac
  have h2b : b2.val < 2 ^ 8 := by scalar_tac
  have h3b : b3.val < 2 ^ 8 := by scalar_tac
  have hv : (core.num.U32.from_be_bytes (Array.make 4#usize [b0, b1, b2, b3])).val =
      (core.num.U32.from_be_bytes (Array.make 4#usize [b0, b1, b2, b3])).bv.toNat := rfl
  rw [hv, core.num.U32.from_be_bytes, BitVec.toNat_cast]
  change (BitVec.fromLEBytes [b3.bv, b2.bv, b1.bv, b0.bv]).toNat = _
  simp only [BitVec.fromLEBytes, BitVec.toNat_or,
    BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  change (b3.val % 2 ^ 32) |||
    (((b2.val % 2 ^ 24 |||
      (((b1.val % 2 ^ 16 |||
        (((b0.val % 2 ^ 8 ||| 0 <<< 8 % 2 ^ 8) % 2 ^ 16) <<< 8 % 2 ^ 16)) % 2 ^ 24)
        <<< 8 % 2 ^ 24)) % 2 ^ 32) <<< 8 % 2 ^ 32) = _
  have hz : 0 <<< 8 % 2 ^ 8 = 0 := by decide
  rw [hz, Nat.or_zero, Nat.mod_eq_of_lt h0b,
    byte_or_shl8 b1.val b0.val 16 (by omega) h1b (by omega),
    byte_or_shl8 b2.val (b0.val * 2 ^ 8 + b1.val) 24 (by omega) h2b (by omega),
    byte_or_shl8 b3.val ((b0.val * 2 ^ 8 + b1.val) * 2 ^ 8 + b2.val) 32 (by omega) h3b (by omega)]
  omega

/-- Exact big-endian byte decomposition of `u16::to_be_bytes`. -/
theorem u16_to_be_bytes_eq (x : U16) :
    ∃ b0 b1 : U8,
      Array.index_usize (core.num.U16.to_be_bytes x) 0#usize = ok b0 ∧
      Array.index_usize (core.num.U16.to_be_bytes x) 1#usize = ok b1 ∧
      b0.val = x.val / 256 ∧ b1.val = x.val % 256 := by
  let b0 : U8 := @UScalar.mk .U8 ((x.bv >>> 8).setWidth 8)
  let b1 : U8 := @UScalar.mk .U8 (x.bv.setWidth 8)
  have hbytes : (core.num.U16.to_be_bytes x).val = [b0, b1] := by
    simp [b0, b1, core.num.U16.to_be_bytes, BitVec.toBEBytes, BitVec.toLEBytes]
  refine ⟨b0, b1, ?_, ?_, ?_, ?_⟩
  · simp [Array.index_usize, hbytes]
  · simp [Array.index_usize, hbytes]
  · change ((x.bv >>> 8).setWidth 8).toNat = x.val / 256
    have hx : x.val < 65536 := by scalar_tac
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt (by change x.val / 2 ^ 8 < 2 ^ 8; omega)
  · change (x.bv.setWidth 8).toNat = x.val % 256
    simp [BitVec.toNat_setWidth]

/-- Exact big-endian byte decomposition of `u32::to_be_bytes`. -/
theorem u32_to_be_bytes_eq (x : U32) :
    ∃ b0 b1 b2 b3 : U8,
      Array.index_usize (core.num.U32.to_be_bytes x) 0#usize = ok b0 ∧
      Array.index_usize (core.num.U32.to_be_bytes x) 1#usize = ok b1 ∧
      Array.index_usize (core.num.U32.to_be_bytes x) 2#usize = ok b2 ∧
      Array.index_usize (core.num.U32.to_be_bytes x) 3#usize = ok b3 ∧
      b0.val = x.val / 16777216 ∧
      b1.val = (x.val / 65536) % 256 ∧
      b2.val = (x.val / 256) % 256 ∧
      b3.val = x.val % 256 := by
  let b0 : U8 := @UScalar.mk .U8 (((((x.bv >>> 8).setWidth 24 >>> 8).setWidth 16) >>> 8).setWidth 8)
  let b1 : U8 := @UScalar.mk .U8 (((x.bv >>> 8).setWidth 24 >>> 8).setWidth 8)
  let b2 : U8 := @UScalar.mk .U8 ((x.bv >>> 8).setWidth 8)
  let b3 : U8 := @UScalar.mk .U8 (x.bv.setWidth 8)
  have hbytes : (core.num.U32.to_be_bytes x).val = [b0, b1, b2, b3] := by
    simp [b0, b1, b2, b3, core.num.U32.to_be_bytes, BitVec.toBEBytes, BitVec.toLEBytes]
  have hx : x.val < 2 ^ 32 := by scalar_tac
  refine ⟨b0, b1, b2, b3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Array.index_usize, hbytes]
  · simp [Array.index_usize, hbytes]
  · simp [Array.index_usize, hbytes]
  · simp [Array.index_usize, hbytes]
  · change (((((x.bv >>> 8).setWidth 24 >>> 8).setWidth 16) >>> 8).setWidth 8).toNat = x.val / 16777216
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    change (((((x.val / 256) % 16777216) / 256) % 65536) / 256) % 256 = x.val / 16777216
    omega
  · change (((x.bv >>> 8).setWidth 24 >>> 8).setWidth 8).toNat = (x.val / 65536) % 256
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    change (((x.val / 256) % 16777216) / 256) % 256 = (x.val / 65536) % 256
    omega
  · change ((x.bv >>> 8).setWidth 8).toNat = (x.val / 256) % 256
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rfl
  · change (x.bv.setWidth 8).toNat = x.val % 256
    simp [BitVec.toNat_setWidth]

/-- Map extracted `up_core::status::UCode` to live spec `UPProtocol.UCode`. -/
def absUCode : UpTransportSomeipCore.up_core.status.UCode → UPProtocol.UCode
  | .Ok => .ok
  | .Cancelled => .cancelled
  | .Unknown => .unknown
  | .InvalidArgument => .invalidArgument
  | .DeadlineExceeded => .deadlineExceeded
  | .NotFound => .notFound
  | .AlreadyExists => .alreadyExists
  | .PermissionDenied => .permissionDenied
  | .ResourceExhausted => .resourceExhausted
  | .FailedPrecondition => .failedPrecondition
  | .Aborted => .aborted
  | .OutOfRange => .outOfRange
  | .Unimplemented => .unimplemented
  | .Internal => .internal
  | .Unavailable => .unavailable
  | .DataLoss => .dataLoss
  | .Unauthenticated => .unauthenticated

/-- Map extracted `up_core::status::RefusalCode` to spec `UPProtocol.Basics.refusal?`. -/
def absRefusal? (r : UpTransportSomeipCore.up_core.status.RefusalCode) :
    Option UPProtocol.Basics.RefusalCode :=
  UPProtocol.Basics.refusal? (absUCode r.refused_code)

/-- Well-formedness invariant of a wire `RouteKey`: every field lies in `SomeIp.wireDomain`. -/
def RouteKeyWf (rk : UpTransportSomeipCore.mapping.RouteKey) : Prop :=
  SomeIp.wireDomain .service rk.service.raw.val = true ∧
  SomeIp.wireDomain .major rk.major.raw.val = true ∧
  (SomeIp.wireDomain .method rk.resource.raw.val = true ∨
   SomeIp.wireDomain .event rk.resource.raw.val = true)

/-- Well-formedness invariant of a wire `ServiceImage`: every field lies in `SomeIp.wireDomain`. -/
def ServiceImageWf (img : UpTransportSomeipCore.mapping.ServiceImage) : Prop :=
  SomeIp.wireDomain .service img.service.raw.val = true ∧
  SomeIp.wireDomain .instanceId img.instance.raw.val = true ∧
  SomeIp.wireDomain .major img.major.raw.val = true ∧
  (SomeIp.wireDomain .method img.resource.raw.val = true ∨
   SomeIp.wireDomain .event img.resource.raw.val = true)

/-- Map Rust `IdentifierField` to spec `SomeIp.Field`. -/
def absField : UpTransportSomeipCore.ids.IdentifierField → SomeIp.Field
  | .Service => .service
  | .InstanceId => .instanceId
  | .Major => .major
  | .Method => .method
  | .Event => .event

/-- Map Rust `IdentifierRow` to a `(Nat × Nat)` row pair. -/
def absRow (r : UpTransportSomeipCore.table.IdentifierRow) : Nat × Nat :=
  (r.source.val, r.wire.val)

/-- Map Rust `TableFault` to spec `SomeIp.TableFault`. -/
def absFault (f : UpTransportSomeipCore.table.TableFault) : SomeIp.TableFault :=
  (absRow f.first, f.second.map absRow)

/-- Map a Rust slice of `IdentifierRow` to a spec row list. -/
def absRows (s : Slice UpTransportSomeipCore.table.IdentifierRow) : List (Nat × Nat) :=
  s.val.map absRow

/-- Map a Rust `SomeIpHeader` + payload `Bytes` to spec `SomeIp.Wire`. -/
def absWire (h : UpTransportSomeipCore.header.SomeIpHeader) (body : Bytes) : SomeIp.Wire :=
  { service := UInt16.ofNat h.service_id.val
    resource := UInt16.ofNat h.method_or_event_id.val
    length := UInt32.ofNat h.length.val
    client := UInt16.ofNat h.client_id.val
    session := UInt16.ofNat h.session_id.val
    protocol := UInt8.ofNat h.protocol_version.val
    major := UInt8.ofNat h.interface_version.val
    kind := UInt8.ofNat h.message_type.val
    code := UInt8.ofNat h.return_code.val
    body := body }

/-- Map a Rust `SomeIpMessage` to spec `SomeIp.Wire`. -/
def absMsg (m : UpTransportSomeipCore.header.SomeIpMessage) : SomeIp.Wire :=
  absWire m.header (absBytes m.body)

/-- Map a Rust `UnitContext` + server/remote endpoint placeholders to spec `SomeIp.Context`. -/
def absContext (srv rem : SomeIp.Endpoint) (ctx : UpTransportSomeipCore.ids.UnitContext) :
    SomeIp.Context :=
  { server := srv
    remote := rem
    association := match ctx.carrier with
      | .Udp => none
      | .Tcp cid => some cid.raw.val
    fromServer := match ctx.direction with
      | .FromClient => false
      | .FromServer => true }

theorem set_opt_some {α : Type} (l : List α) (i : Nat) (v : α) :
    l.set_opt i (some v) = l.set i v := by
  induction l generalizing i with
  | nil => rfl
  | cons hd tl ih =>
    cases i <;> simp [List.set_opt, ih]

theorem set_opt_none {α : Type} (l : List α) (i : Nat) :
    l.set_opt i none = l := by
  induction l generalizing i with
  | nil => rfl
  | cons hd tl ih =>
    cases i <;> simp [List.set_opt, ih]

/-- Helper: `read_byte_or_zero` returns the byte at `idx` when in bounds, or `0#u8`. -/
theorem read_byte_or_zero_spec (s : Slice U8) (idx : Usize) :
    UpTransportSomeipCore.header.read_byte_or_zero s idx ⦃ b =>
      b = if h : idx.val < s.length then s.val[idx.val]'h else 0#u8 ⦄ := by
  unfold UpTransportSomeipCore.header.read_byte_or_zero
  simp only [core.slice.Slice.get]
  split
  · next h =>
    have hlt : idx.val < s.val.length := h
    simp [hlt, WP.spec_ok]
  · next h =>
    have hge : ¬ idx.val < s.val.length := h
    simp [hge, WP.spec_ok]

/-- Helper: `write_slice_byte` sets index `idx` when `< out.length`, preserving length and other bytes. -/
theorem write_slice_byte_spec (out : Slice U8) (idx : Usize) (val : U8) :
    UpTransportSomeipCore.header.write_slice_byte out idx val ⦃ out' =>
      out'.val = if idx.val < out.length then out.val.set idx.val val else out.val ⦄ := by
  unfold UpTransportSomeipCore.header.write_slice_byte
  simp only [core.slice.Slice.get_mut]
  split
  · next h =>
    simp [h, WP.spec_ok, set_opt_some]
  · next h =>
    simp [h, WP.spec_ok, set_opt_none]

end UpTransportSomeipCoreProofs
