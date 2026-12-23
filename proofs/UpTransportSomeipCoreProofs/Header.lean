-- SPDX-License-Identifier: Apache-2.0
import UpTransportSomeipCoreProofs.Common

/-!
# Header encoding, decoding, and round-trip proofs

Proves:
- Spec-level `parse_wire_bytes_roundtrip : ∀ w, SomeIp.parse w.bytes = some w`
- `header::checked_wire_length`
- `header::SomeIpHeader::{request, event, answer_to}`
- `header::encode_header_into` vs `SomeIp.Wire.bytes`
- `header::encode_message_into` (all-or-nothing buffer preservation + exact wire bytes)
- `header::decode_message` vs `SomeIp.parse`
-/

open Aeneas Aeneas.Std Result
open UPProtocol.Transport
open UpTransportSomeipCore

namespace UpTransportSomeipCoreProofs

/-- Big-endian 2-byte encoding of a `UInt16`. -/
theorem little_2_reverse (n : Nat) :
    (little 2 n).reverse = [UInt8.ofNat (n / 256), UInt8.ofNat n] := by
  simp [little, List.range, List.range.loop]

/-- Big-endian 4-byte encoding of a `UInt32`. -/
theorem little_4_reverse (n : Nat) :
    (little 4 n).reverse =
      [UInt8.ofNat (n / 16777216), UInt8.ofNat (n / 65536),
       UInt8.ofNat (n / 256), UInt8.ofNat n] := by
  simp [little, List.range, List.range.loop]

private theorem uint8_ofNat_mod (n : Nat) : UInt8.ofNat (n % 256) = UInt8.ofNat n := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  simp [UInt8.ofNat, BitVec.ofNat]

theorem be_u16_roundtrip (x : UInt16) :
    UInt16.ofNat ((UInt8.ofNat (x.toNat / 256)).toNat * 256 + (UInt8.ofNat x.toNat).toNat) = x := by
  have hx : x.toNat < 65536 := x.toBitVec.isLt
  have h1 : (UInt8.ofNat (x.toNat / 256)).toNat = x.toNat / 256 := by
    rw [UInt8.toNat_ofNat']; omega
  have h2 : (UInt8.ofNat x.toNat).toNat = x.toNat % 256 := by
    rw [UInt8.toNat_ofNat']
  rw [h1, h2]
  have heq : x.toNat / 256 * 256 + x.toNat % 256 = x.toNat := by omega
  rw [heq]
  exact UInt16.ofNat_toNat

theorem be_u32_roundtrip (x : UInt32) :
    UInt32.ofNat ((((UInt8.ofNat (x.toNat / 16777216)).toNat * 256 +
      (UInt8.ofNat (x.toNat / 65536)).toNat) * 256 +
      (UInt8.ofNat (x.toNat / 256)).toNat) * 256 +
      (UInt8.ofNat x.toNat).toNat) = x := by
  have hx : x.toNat < 2 ^ 32 := x.toBitVec.isLt
  have h0 : (UInt8.ofNat (x.toNat / 16777216)).toNat = x.toNat / 16777216 := by
    rw [UInt8.toNat_ofNat']; omega
  have h1 : (UInt8.ofNat (x.toNat / 65536)).toNat = (x.toNat / 65536) % 256 := by
    rw [UInt8.toNat_ofNat']
  have h2 : (UInt8.ofNat (x.toNat / 256)).toNat = (x.toNat / 256) % 256 := by
    rw [UInt8.toNat_ofNat']
  have h3 : (UInt8.ofNat x.toNat).toNat = x.toNat % 256 := by
    rw [UInt8.toNat_ofNat']
  rw [h0, h1, h2, h3]
  have heq :
      (((x.toNat / 16777216 * 256 + x.toNat / 65536 % 256) * 256 +
        x.toNat / 256 % 256) * 256 + x.toNat % 256) = x.toNat := by omega
  rw [heq]
  exact UInt32.ofNat_toNat

/-- New spec-level round-trip lemma: `SomeIp.parse w.bytes = some w` for all `w : SomeIp.Wire`. -/
theorem parse_wire_bytes_roundtrip (w : SomeIp.Wire) :
    SomeIp.parse w.bytes = some w := by
  unfold SomeIp.parse SomeIp.Wire.bytes
  rw [little_2_reverse, little_2_reverse, little_4_reverse, little_2_reverse, little_2_reverse]
  simp only [List.cons_append, List.nil_append, List.length_cons, List.drop_succ_cons, List.drop_zero,
    List.getElem?_cons_succ, List.getElem?_cons_zero, SomeIp.number, List.take_succ_cons,
    List.take_zero, List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.zero_add,
    guard, Bind.bind, Pure.pure, Option.bind]
  have hlen : 16 ≤ w.body.length + 16 := by omega
  simp only [hlen, ↓reduceIte]
  rw [be_u16_roundtrip, be_u16_roundtrip, be_u32_roundtrip, be_u16_roundtrip, be_u16_roundtrip]

private theorem usize_cast_u64_val (x : Usize) : (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_eq]
  have hx : x.val < 2 ^ 64 := by
    have hlt := x.hBounds
    cases System.Platform.numBits_eq with
    | inl h32 => simp [UScalarTy.numBits, h32] at hlt; omega
    | inr h64 => simp [UScalarTy.numBits, h64] at hlt; omega
  exact Nat.mod_eq_of_lt (by simpa [UScalarTy.numBits] using hx)

/-- `header::checked_wire_length` computes `8 + payload_len` iff `8 + payload_len < 2^32`. -/
theorem checked_wire_length_refines (payload_len : Usize) :
    ∃ r, header.checked_wire_length payload_len = ok r ∧
      (match r with
       | .Ok len => payload_len.val + 8 < 2 ^ 32 ∧ len.val = payload_len.val + 8 ∧
           (absWire { service_id := 1#u16, method_or_event_id := 1#u16, length := len,
                      client_id := 0#u16, session_id := 1#u16, protocol_version := 1#u8,
                      interface_version := 1#u8, message_type := 0#u8, return_code := 0#u8 } []).length.toNat =
             payload_len.val + 8
       | .Err e => e = .PayloadLengthOverflow ∧ ¬ (payload_len.val + 8 < 2 ^ 32)) := by
  unfold header.checked_wire_length
  simp only [lift, bind_ok, header.MAX_PAYLOAD_LEN_U64, header.SOMEIP_MIN_LENGTH_FIELD]
  have hcast64 : (UScalar.cast .U64 payload_len).val = payload_len.val := usize_cast_u64_val payload_len
  by_cases hgt : UScalar.cast .U64 payload_len > 4294967287#u64
  · simp only [hgt, ↓reduceIte]
    have hp : payload_len.val > 4294967287 := by
      have : (UScalar.cast .U64 payload_len).val > 4294967287 := by scalar_tac
      omega
    exact ⟨_, rfl, rfl, by omega⟩
  · simp only [hgt, ↓reduceIte]
    have hle : payload_len.val ≤ 4294967287 := by
      have : (UScalar.cast .U64 payload_len).val ≤ 4294967287 := by scalar_tac
      omega
    have hcast32 : (UScalar.cast .U32 payload_len).val = payload_len.val := by
      rw [UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
    have hadd : (core.num.U32.wrapping_add (UScalar.cast .U32 payload_len) 8#u32).val =
        payload_len.val + 8 := by
      rw [core.num.U32.wrapping_add_val_eq, hcast32]
      have hsz : UScalar.size .U32 = 2 ^ 32 := by rw [UScalar.size_def]; rfl
      have h8 : (8#u32).val = 8 := rfl
      rw [hsz, h8]
      exact Nat.mod_eq_of_lt (by omega)
    refine ⟨_, rfl, by omega, hadd, ?_⟩
    simp only [absWire, UInt32.toNat_ofNat', hadd]
    exact Nat.mod_eq_of_lt (by omega)

/-- Exact 16-byte big-endian list produced by `SomeIp.Wire.bytes` for empty body. -/
theorem header_wire_bytes_eq (hdr : header.SomeIpHeader) :
    (absWire hdr []).bytes =
      [ UInt8.ofNat (hdr.service_id.val / 256),
        UInt8.ofNat hdr.service_id.val,
        UInt8.ofNat (hdr.method_or_event_id.val / 256),
        UInt8.ofNat hdr.method_or_event_id.val,
        UInt8.ofNat (hdr.length.val / 16777216),
        UInt8.ofNat (hdr.length.val / 65536),
        UInt8.ofNat (hdr.length.val / 256),
        UInt8.ofNat hdr.length.val,
        UInt8.ofNat (hdr.client_id.val / 256),
        UInt8.ofNat hdr.client_id.val,
        UInt8.ofNat (hdr.session_id.val / 256),
        UInt8.ofNat hdr.session_id.val,
        UInt8.ofNat hdr.protocol_version.val,
        UInt8.ofNat hdr.interface_version.val,
        UInt8.ofNat hdr.message_type.val,
        UInt8.ofNat hdr.return_code.val ] := by
  unfold SomeIp.Wire.bytes absWire
  rw [little_2_reverse, little_2_reverse, little_4_reverse, little_2_reverse, little_2_reverse]
  have hs : (UInt16.ofNat hdr.service_id.val).toNat = hdr.service_id.val := by
    rw [UInt16.toNat_ofNat']; exact Nat.mod_eq_of_lt (by scalar_tac)
  have hr : (UInt16.ofNat hdr.method_or_event_id.val).toNat = hdr.method_or_event_id.val := by
    rw [UInt16.toNat_ofNat']; exact Nat.mod_eq_of_lt (by scalar_tac)
  have hl : (UInt32.ofNat hdr.length.val).toNat = hdr.length.val := by
    rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by scalar_tac)
  have hc : (UInt16.ofNat hdr.client_id.val).toNat = hdr.client_id.val := by
    rw [UInt16.toNat_ofNat']; exact Nat.mod_eq_of_lt (by scalar_tac)
  have hse : (UInt16.ofNat hdr.session_id.val).toNat = hdr.session_id.val := by
    rw [UInt16.toNat_ofNat']; exact Nat.mod_eq_of_lt (by scalar_tac)
  simp [hs, hr, hl, hc, hse]

private theorem u8_cast_u16_shr (x : U16) (k : U32) (hk : k.val < 16) :
    UInt8.ofNat (UScalar.cast .U8 (core.num.U16.wrapping_shr x k)).val =
      UInt8.ofNat (x.val / 2 ^ k.val) := by
  have hshr : (core.num.U16.wrapping_shr x k).val = x.val / 2 ^ k.val := by
    have hbv := core.num.U16.wrapping_shr_bv_eq x k
    have hmod : k.val % 16 = k.val := Nat.mod_eq_of_lt hk
    have hv : (core.num.U16.wrapping_shr x k).val = (core.num.U16.wrapping_shr x k).bv.toNat := rfl
    rw [hv, hbv, hmod]
    change (x.bv >>> k.val).toNat = _
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rfl
  rw [UScalar.cast_val_eq, hshr]
  simpa [UScalarTy.numBits] using uint8_ofNat_mod (x.val / 2 ^ k.val)

private theorem u8_cast_u32_shr (x : U32) (k : U32) (hk : k.val < 32) :
    UInt8.ofNat (UScalar.cast .U8 (core.num.U32.wrapping_shr x k)).val =
      UInt8.ofNat (x.val / 2 ^ k.val) := by
  have hshr : (core.num.U32.wrapping_shr x k).val = x.val / 2 ^ k.val := by
    have hbv := core.num.U32.wrapping_shr_bv_eq x k
    have hmod : k.val % 32 = k.val := Nat.mod_eq_of_lt hk
    have hv : (core.num.U32.wrapping_shr x k).val = (core.num.U32.wrapping_shr x k).bv.toNat := rfl
    rw [hv, hbv, hmod]
    change (x.bv >>> k.val).toNat = _
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rfl
  rw [UScalar.cast_val_eq, hshr]
  simpa [UScalarTy.numBits] using uint8_ofNat_mod (x.val / 2 ^ k.val)

private theorem u8_cast_u16 (x : U16) :
    UInt8.ofNat (UScalar.cast .U8 x).val = UInt8.ofNat x.val := by
  rw [UScalar.cast_val_eq]
  simpa [UScalarTy.numBits] using uint8_ofNat_mod x.val

private theorem u8_cast_u32 (x : U32) :
    UInt8.ofNat (UScalar.cast .U8 x).val = UInt8.ofNat x.val := by
  rw [UScalar.cast_val_eq]
  simpa [UScalarTy.numBits] using uint8_ofNat_mod x.val

/-- `header::encode_header_into` produces the exact 16 big-endian bytes of `SomeIp.Wire.bytes`. -/
theorem encode_header_into_refines (hdr : header.SomeIpHeader) (out : Array U8 16#usize) :
    ∃ res, header.encode_header_into hdr out = ok res ∧
      absArr res = (absWire hdr []).bytes := by
  have hspec : header.encode_header_into hdr out ⦃ res => absArr res = (absWire hdr []).bytes ⦄ := by
    unfold header.encode_header_into
    simp only [lift, bind_ok]
    step with write_array_byte_spec as ⟨o1, ho1⟩
    step with write_array_byte_spec as ⟨o2, ho2⟩
    step with write_array_byte_spec as ⟨o3, ho3⟩
    step with write_array_byte_spec as ⟨o4, ho4⟩
    step with write_array_byte_spec as ⟨o5, ho5⟩
    step with write_array_byte_spec as ⟨o6, ho6⟩
    step with write_array_byte_spec as ⟨o7, ho7⟩
    step with write_array_byte_spec as ⟨o8, ho8⟩
    step with write_array_byte_spec as ⟨o9, ho9⟩
    step with write_array_byte_spec as ⟨o10, ho10⟩
    step with write_array_byte_spec as ⟨o11, ho11⟩
    step with write_array_byte_spec as ⟨o12, ho12⟩
    step with write_array_byte_spec as ⟨o13, ho13⟩
    step with write_array_byte_spec as ⟨o14, ho14⟩
    step with write_array_byte_spec as ⟨o15, ho15⟩
    step with write_array_byte_spec as ⟨o16, ho16⟩
    rw [header_wire_bytes_eq]
    rw [absArr, ho16, ho15, ho14, ho13, ho12, ho11, ho10, ho9, ho8, ho7, ho6, ho5,
      ho4, ho3, ho2, ho1]
    have hlen : out.val.length = 16 := out.property
    generalize out.val = l at hlen ⊢
    rcases l with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ |
      ⟨b8, _ | ⟨b9, _ | ⟨b10, _ | ⟨b11, _ | ⟨b12, _ | ⟨b13, _ | ⟨b14, _ | ⟨b15, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals simp at hlen
    simp only [
      show (0 : Nat) < 16 by decide, show (1 : Nat) < 16 by decide,
      show (2 : Nat) < 16 by decide, show (3 : Nat) < 16 by decide,
      show (4 : Nat) < 16 by decide, show (5 : Nat) < 16 by decide,
      show (6 : Nat) < 16 by decide, show (7 : Nat) < 16 by decide,
      show (8 : Nat) < 16 by decide, show (9 : Nat) < 16 by decide,
      show (10 : Nat) < 16 by decide, show (11 : Nat) < 16 by decide,
      show (12 : Nat) < 16 by decide, show (13 : Nat) < 16 by decide,
      show (14 : Nat) < 16 by decide, show (15 : Nat) < 16 by decide,
      ↓reduceIte, List.set, List.map]
    rw [u8_cast_u16_shr _ 8#u32 (by decide), u8_cast_u16, u8_cast_u16_shr _ 8#u32 (by decide),
      u8_cast_u16, u8_cast_u32_shr _ 24#u32 (by decide), u8_cast_u32_shr _ 16#u32 (by decide),
      u8_cast_u32_shr _ 8#u32 (by decide), u8_cast_u32, u8_cast_u16_shr _ 8#u32 (by decide),
      u8_cast_u16, u8_cast_u16_shr _ 8#u32 (by decide), u8_cast_u16]
    rfl
  exact ok_of_spec hspec

private theorem nat_shiftLeft_or_add (a b k : Nat) (hb : b < 2 ^ k) :
    (a <<< k) ||| b = a * 2 ^ k + b := by
  rw [← Nat.shiftLeft_add_eq_or_of_lt hb a, Nat.shiftLeft_eq]

private theorem u16_or_val (a b : U16) : (a ||| b).val = a.val ||| b.val := by
  change (a.bv ||| b.bv).toNat = _
  exact BitVec.toNat_or a.bv b.bv

private theorem u32_or_val (a b : U32) : (a ||| b).val = a.val ||| b.val := by
  change (a.bv ||| b.bv).toNat = _
  exact BitVec.toNat_or a.bv b.bv

private theorem read_be_u16_spec (input : Slice U8) (offset : Usize)
    (hbound : offset.val + 2 ≤ input.length) :
    header.read_be_u16 input offset ⦃ v =>
      v.val = SomeIp.number (absBytes input) offset.val 2 ⦄ := by
  unfold header.read_be_u16
  have h0 : offset.val < input.length := by omega
  have h1 : offset.val + 1 < input.length := by omega
  have hwadd : (core.num.Usize.wrapping_add offset 1#usize).val = offset.val + 1 := by
    apply usize_wadd; have := slice_len_le_max input; scalar_tac
  have h1_val : (core.num.Usize.wrapping_add offset 1#usize).val < input.val.length := by
    rw [hwadd]; exact h1
  step with read_byte_or_zero_spec as ⟨b0, hb0⟩
  simp only [lift, bind_ok]
  step with read_byte_or_zero_spec as ⟨b1, hb1⟩
  rw [hb0, hb1, dite_eq_left h0, dite_eq_left h1_val]
  have hb0_eq : (input.val[offset.val]'h0).val = ((absBytes input)[offset.val]'(by simpa)).toNat :=
    (absBytes_getElem_toNat input offset.val h0).symm
  have hb1_eq : (input.val[(core.num.Usize.wrapping_add offset 1#usize).val]'h1_val).val =
      ((absBytes input)[offset.val + 1]'(by simpa)).toNat := by
    simp only [hwadd]
    exact (absBytes_getElem_toNat input (offset.val + 1) h1).symm
  have htake : ((absBytes input).drop offset.val).take 2 =
      [(absBytes input)[offset.val]'(by simpa), (absBytes input)[offset.val + 1]'(by simpa)] := by
    apply List.ext_getElem
    · simp; omega
    · intro k hk1 hk2
      have hk : k = 0 ∨ k = 1 := by simp at hk2; omega
      rcases hk with rfl | rfl <;> simp
  rw [SomeIp.number, htake]
  simp only [List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.zero_add]
  set x0 := input.val[offset.val]'h0
  set x1 := input.val[(core.num.Usize.wrapping_add offset 1#usize).val]'h1_val
  have hx0 : x0.val < 256 := by scalar_tac
  have hx1 : x1.val < 256 := by scalar_tac
  have hhi_val : (UScalar.cast .U16 x0).val = x0.val := by scalar_tac
  have hlo_val : (UScalar.cast .U16 x1).val = x1.val := by scalar_tac
  have hshl_val : (core.num.U16.wrapping_shl (UScalar.cast .U16 x0) 8#u32).val = x0.val * 256 := by
    have hbv := core.num.U16.wrapping_shl_bv_eq (UScalar.cast .U16 x0) 8#u32
    have hv : (core.num.U16.wrapping_shl (UScalar.cast .U16 x0) 8#u32).val =
        (core.num.U16.wrapping_shl (UScalar.cast .U16 x0) 8#u32).bv.toNat := rfl
    rw [hv, hbv]
    change ((UScalar.cast .U16 x0).bv <<< 8).toNat = _
    rw [BitVec.toNat_shiftLeft]
    have hc : (UScalar.cast .U16 x0).bv.toNat = x0.val := hhi_val
    rw [hc, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
  have hor_val : ((core.num.U16.wrapping_shl (UScalar.cast .U16 x0) 8#u32) |||
      (UScalar.cast .U16 x1)).val = x0.val * 256 + x1.val := by
    rw [u16_or_val, hshl_val, hlo_val]
    have := nat_shiftLeft_or_add x0.val x1.val 8 (by omega)
    simpa [Nat.shiftLeft_eq] using this
  rw [hor_val, hb0_eq, hb1_eq]

private theorem read_be_u32_spec (input : Slice U8) (offset : Usize)
    (hbound : offset.val + 4 ≤ input.length) :
    header.read_be_u32 input offset ⦃ v =>
      v.val = SomeIp.number (absBytes input) offset.val 4 ⦄ := by
  unfold header.read_be_u32
  have h0 : offset.val < input.length := by omega
  have h1 : offset.val + 1 < input.length := by omega
  have h2 : offset.val + 2 < input.length := by omega
  have h3 : offset.val + 3 < input.length := by omega
  have hw1 : (core.num.Usize.wrapping_add offset 1#usize).val = offset.val + 1 := by
    apply usize_wadd; have := slice_len_le_max input; scalar_tac
  have hw2 : (core.num.Usize.wrapping_add offset 2#usize).val = offset.val + 2 := by
    apply usize_wadd; have := slice_len_le_max input; scalar_tac
  have hw3 : (core.num.Usize.wrapping_add offset 3#usize).val = offset.val + 3 := by
    apply usize_wadd; have := slice_len_le_max input; scalar_tac
  have h1_val : (core.num.Usize.wrapping_add offset 1#usize).val < input.val.length := by
    rw [hw1]; exact h1
  have h2_val : (core.num.Usize.wrapping_add offset 2#usize).val < input.val.length := by
    rw [hw2]; exact h2
  have h3_val : (core.num.Usize.wrapping_add offset 3#usize).val < input.val.length := by
    rw [hw3]; exact h3
  step with read_byte_or_zero_spec as ⟨b0, hb0⟩
  simp only [lift, bind_ok]
  step with read_byte_or_zero_spec as ⟨b1, hb1⟩
  step with read_byte_or_zero_spec as ⟨b2, hb2⟩
  step with read_byte_or_zero_spec as ⟨b3, hb3⟩
  rw [hb0, hb1, hb2, hb3, dite_eq_left h0, dite_eq_left h1_val, dite_eq_left h2_val, dite_eq_left h3_val]
  have he0 : (input.val[offset.val]'h0).val = ((absBytes input)[offset.val]'(by simpa)).toNat :=
    (absBytes_getElem_toNat input offset.val h0).symm
  have he1 : (input.val[(core.num.Usize.wrapping_add offset 1#usize).val]'h1_val).val =
      ((absBytes input)[offset.val + 1]'(by simpa)).toNat := by
    simp only [hw1]; exact (absBytes_getElem_toNat input (offset.val + 1) h1).symm
  have he2 : (input.val[(core.num.Usize.wrapping_add offset 2#usize).val]'h2_val).val =
      ((absBytes input)[offset.val + 2]'(by simpa)).toNat := by
    simp only [hw2]; exact (absBytes_getElem_toNat input (offset.val + 2) h2).symm
  have he3 : (input.val[(core.num.Usize.wrapping_add offset 3#usize).val]'h3_val).val =
      ((absBytes input)[offset.val + 3]'(by simpa)).toNat := by
    simp only [hw3]; exact (absBytes_getElem_toNat input (offset.val + 3) h3).symm
  have htake : ((absBytes input).drop offset.val).take 4 =
      [(absBytes input)[offset.val]'(by simpa),
       (absBytes input)[offset.val + 1]'(by simpa),
       (absBytes input)[offset.val + 2]'(by simpa),
       (absBytes input)[offset.val + 3]'(by simpa)] := by
    apply List.ext_getElem
    · simp; omega
    · intro k hk1 hk2
      have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by simp at hk2; omega
      rcases hk with rfl | rfl | rfl | rfl <;> simp
  rw [SomeIp.number, htake]
  simp only [List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.zero_add]
  set x0 := input.val[offset.val]'h0
  set x1 := input.val[(core.num.Usize.wrapping_add offset 1#usize).val]'h1_val
  set x2 := input.val[(core.num.Usize.wrapping_add offset 2#usize).val]'h2_val
  set x3 := input.val[(core.num.Usize.wrapping_add offset 3#usize).val]'h3_val
  have hx0 : x0.val < 256 := by scalar_tac
  have hx1 : x1.val < 256 := by scalar_tac
  have hx2 : x2.val < 256 := by scalar_tac
  have hx3 : x3.val < 256 := by scalar_tac
  have hc0 : (UScalar.cast .U32 x0).val = x0.val := by scalar_tac
  have hc1 : (UScalar.cast .U32 x1).val = x1.val := by scalar_tac
  have hc2 : (UScalar.cast .U32 x2).val = x2.val := by scalar_tac
  have hc3 : (UScalar.cast .U32 x3).val = x3.val := by scalar_tac
  have hs0 : (core.num.U32.wrapping_shl (UScalar.cast .U32 x0) 24#u32).val = x0.val * 16777216 := by
    have hbv := core.num.U32.wrapping_shl_bv_eq (UScalar.cast .U32 x0) 24#u32
    have hv : (core.num.U32.wrapping_shl (UScalar.cast .U32 x0) 24#u32).val =
        (core.num.U32.wrapping_shl (UScalar.cast .U32 x0) 24#u32).bv.toNat := rfl
    rw [hv, hbv]
    change ((UScalar.cast .U32 x0).bv <<< 24).toNat = _
    rw [BitVec.toNat_shiftLeft, show (UScalar.cast .U32 x0).bv.toNat = x0.val from hc0, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
  have hs1 : (core.num.U32.wrapping_shl (UScalar.cast .U32 x1) 16#u32).val = x1.val * 65536 := by
    have hbv := core.num.U32.wrapping_shl_bv_eq (UScalar.cast .U32 x1) 16#u32
    have hv : (core.num.U32.wrapping_shl (UScalar.cast .U32 x1) 16#u32).val =
        (core.num.U32.wrapping_shl (UScalar.cast .U32 x1) 16#u32).bv.toNat := rfl
    rw [hv, hbv]
    change ((UScalar.cast .U32 x1).bv <<< 16).toNat = _
    rw [BitVec.toNat_shiftLeft, show (UScalar.cast .U32 x1).bv.toNat = x1.val from hc1, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
  have hs2 : (core.num.U32.wrapping_shl (UScalar.cast .U32 x2) 8#u32).val = x2.val * 256 := by
    have hbv := core.num.U32.wrapping_shl_bv_eq (UScalar.cast .U32 x2) 8#u32
    have hv : (core.num.U32.wrapping_shl (UScalar.cast .U32 x2) 8#u32).val =
        (core.num.U32.wrapping_shl (UScalar.cast .U32 x2) 8#u32).bv.toNat := rfl
    rw [hv, hbv]
    change ((UScalar.cast .U32 x2).bv <<< 8).toNat = _
    rw [BitVec.toNat_shiftLeft, show (UScalar.cast .U32 x2).bv.toNat = x2.val from hc2, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
  have hor1 : (x0.val * 16777216) ||| (x1.val * 65536) = x0.val * 16777216 + x1.val * 65536 := by
    have := nat_shiftLeft_or_add x0.val (x1.val * 65536) 24 (by omega)
    simpa [Nat.shiftLeft_eq] using this
  have hor2 : (x0.val * 16777216 + x1.val * 65536) ||| (x2.val * 256) =
      x0.val * 16777216 + x1.val * 65536 + x2.val * 256 := by
    have := nat_shiftLeft_or_add (x0.val * 256 + x1.val) (x2.val * 256) 16 (by omega)
    have hmul : (x0.val * 256 + x1.val) * 2 ^ 16 = x0.val * 16777216 + x1.val * 65536 := by omega
    rw [Nat.shiftLeft_eq, hmul] at this
    exact this
  have hor3 : (x0.val * 16777216 + x1.val * 65536 + x2.val * 256) ||| x3.val =
      x0.val * 16777216 + x1.val * 65536 + x2.val * 256 + x3.val := by
    have := nat_shiftLeft_or_add (x0.val * 65536 + x1.val * 256 + x2.val) x3.val 8 (by omega)
    have hmul : (x0.val * 65536 + x1.val * 256 + x2.val) * 2 ^ 8 =
        x0.val * 16777216 + x1.val * 65536 + x2.val * 256 := by omega
    rw [Nat.shiftLeft_eq, hmul] at this
    exact this
  have hbv_all : (((core.num.U32.wrapping_shl (UScalar.cast .U32 x0) 24#u32 |||
        core.num.U32.wrapping_shl (UScalar.cast .U32 x1) 16#u32) |||
        core.num.U32.wrapping_shl (UScalar.cast .U32 x2) 8#u32) |||
        UScalar.cast .U32 x3).val =
      x0.val * 16777216 + x1.val * 65536 + x2.val * 256 + x3.val := by
    rw [u32_or_val, u32_or_val, u32_or_val, hs0, hs1, hs2, hc3, hor1, hor2, hor3]
  rw [hbv_all, he0, he1, he2, he3]
  omega

/-- `header::decode_message` agrees identically with `UPProtocol.Transport.SomeIp.parse`. -/
theorem decode_message_refines (input : Slice U8) :
    ∃ r, header.decode_message input = ok r ∧
      (match r with
       | .Ok msg => SomeIp.parse (absBytes input) = some (absMsg msg)
       | .Err e => e = .InputTooShort (Slice.len input) 16#usize ∧
           SomeIp.parse (absBytes input) = none) := by
  have hspec : header.decode_message input ⦃ r =>
      match r with
      | .Ok msg => SomeIp.parse (absBytes input) = some (absMsg msg)
      | .Err e => e = .InputTooShort (Slice.len input) 16#usize ∧
          SomeIp.parse (absBytes input) = none ⦄ := by
    unfold header.decode_message
    simp only [header.SOMEIP_HEADER_LEN]
    by_cases hlt : Slice.len input < 16#usize
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      refine ⟨trivial, ?_⟩
      unfold SomeIp.parse
      have hlen : ¬ 16 ≤ input.val.length := by scalar_tac
      simp [guard, absBytes_length, hlen, Bind.bind, Option.bind]
    · simp only [hlt, ↓reduceIte]
      have hge : 16 ≤ input.length := by scalar_tac
      have hge_val : 16 ≤ input.val.length := hge
      step with read_be_u16_spec input 0#usize (by scalar_tac) as ⟨v0, hv0⟩
      step with read_be_u16_spec input 2#usize (by scalar_tac) as ⟨v1, hv1⟩
      step with read_be_u32_spec input 4#usize (by scalar_tac) as ⟨v2, hv2⟩
      step with read_be_u16_spec input 8#usize (by scalar_tac) as ⟨v3, hv3⟩
      step with read_be_u16_spec input 10#usize (by scalar_tac) as ⟨v4, hv4⟩
      step with read_byte_or_zero_spec input 12#usize as ⟨v5, hv5⟩
      step with read_byte_or_zero_spec input 13#usize as ⟨v6, hv6⟩
      step with read_byte_or_zero_spec input 14#usize as ⟨v7, hv7⟩
      step with read_byte_or_zero_spec input 15#usize as ⟨v8, hv8⟩
      simp only [core.slice.Slice.get,
        core.slice.index.SliceIndexRangeFromUsizeSlice.get]
      have hge16 : (16#usize).val ≤ input.length := hge
      simp only [hge16, ↓reduceIte, bind_ok, header.SomeIpMessage.impl.new, WP.spec_ok]
      unfold SomeIp.parse absMsg absWire
      have hlen : 16 ≤ (absBytes input).length := by rw [absBytes_length]; exact hge
      simp only [guard, hlen, ↓reduceIte, Bind.bind, Pure.pure, Option.bind]
      have hv5' : v5 = input.val[12]'(by omega) := by
        rw [hv5, dite_eq_left (by scalar_tac)]
      have hv6' : v6 = input.val[13]'(by omega) := by
        rw [hv6, dite_eq_left (by scalar_tac)]
      have hv7' : v7 = input.val[14]'(by omega) := by
        rw [hv7, dite_eq_left (by scalar_tac)]
      have hv8' : v8 = input.val[15]'(by omega) := by
        rw [hv8, dite_eq_left (by scalar_tac)]
      have hg12 : (absBytes input)[12]? = some (UInt8.ofNat v5.val) := by
        rw [hv5']
        simp [absBytes, List.getElem?_eq_getElem (by omega : 12 < input.val.length)]
      have hg13 : (absBytes input)[13]? = some (UInt8.ofNat v6.val) := by
        rw [hv6']
        simp [absBytes, List.getElem?_eq_getElem (by omega : 13 < input.val.length)]
      have hg14 : (absBytes input)[14]? = some (UInt8.ofNat v7.val) := by
        rw [hv7']
        simp [absBytes, List.getElem?_eq_getElem (by omega : 14 < input.val.length)]
      have hg15 : (absBytes input)[15]? = some (UInt8.ofNat v8.val) := by
        rw [hv8']
        simp [absBytes, List.getElem?_eq_getElem (by omega : 15 < input.val.length)]
      have hdrop : absBytes (input.drop 16#usize) = (absBytes input).drop 16 := by
        simp [absBytes, Slice.drop, List.map_drop]
      rw [hv0, hv1, hv2, hv3, hv4, hg12, hg13, hg14, hg15, hdrop]
  exact ok_of_spec hspec

/-- Loop 0 invariant: copies `hdr_bytes[0..16]` into `out[0..16]`, preserving `out[16..]`. -/
private theorem encode_message_loop0_spec (hdr_bytes : Array U8 16#usize) (out : Slice U8)
    (hfit : 16 ≤ out.length) :
    header.encode_message_into_loop0 out hdr_bytes 0#usize ⦃ out' =>
      out'.length = out.length ∧
      (absBytes out').take 16 = absArr hdr_bytes ∧
      (absBytes out').drop 16 = (absBytes out).drop 16 ⦄ := by
  unfold header.encode_message_into_loop0
  let inv : (Slice U8 × Usize) → Prop := fun (cur, idx) =>
    cur.length = out.length ∧ idx.val ≤ 16 ∧
    (absBytes cur).take idx.val = (absArr hdr_bytes).take idx.val ∧
    (absBytes cur).drop idx.val = (absBytes out).drop idx.val
  have hloop := loop.spec_decr_nat
    (measure := fun (_, idx) => 16 - idx.val)
    (inv := inv)
    (post := fun out' =>
      out'.length = out.length ∧
      (absBytes out').take 16 = absArr hdr_bytes ∧
      (absBytes out').drop 16 = (absBytes out).drop 16)
    (body := fun (out1, h_idx1) => header.encode_message_into_loop0.body hdr_bytes out1 h_idx1)
    (x := (out, 0#usize))
  apply hloop
  · rintro ⟨cur, idx⟩ ⟨hclen, hidx, htake, hdrop⟩
    unfold header.encode_message_into_loop0.body
    simp only [header.SOMEIP_HEADER_LEN]
    by_cases hlt : idx < 16#usize
    · have hltv : idx.val < 16 := by scalar_tac
      simp only [hlt, ↓reduceIte, lift, bind_ok]
      step with read_byte_or_zero_spec as ⟨b, hb⟩
      step with write_slice_byte_spec as ⟨cur1, hcur1⟩
      have hidx_cur : idx.val < cur.length := by omega
      have hidx_arr : idx.val < (Array.to_slice hdr_bytes).length := by
        simp [Array.to_slice, Slice.length, hdr_bytes.property]; omega
      rw [hb, dite_eq_left hidx_arr] at hcur1
      rw [ite_eq_left hidx_cur] at hcur1
      have hnext : (core.num.Usize.wrapping_add idx 1#usize).val = idx.val + 1 :=
        usize_wadd_small idx 1#usize (by scalar_tac)
      have hcur1_len : cur1.length = out.length := by
        simp [Slice.length, hcur1]; exact hclen
      have hout_val : 16 ≤ out.val.length := hfit
      have hcur_val : cur.val.length = out.val.length := hclen
      have hcur1_val : cur1.val.length = out.val.length := hcur1_len
      refine ⟨⟨hcur1_len, by omega, ?_, ?_⟩, by omega⟩
      · rw [hnext]
        apply List.ext_getElem
        · simp [absBytes, absArr, hcur1_val, hdr_bytes.property]; omega
        · intro k hk1 hk2
          simp only [List.getElem_take]
          by_cases hk : k = idx.val
          · subst hk
            simp [absBytes, absArr, hcur1, Array.to_slice]
          · have hkl : k < idx.val := by simp [absArr, hdr_bytes.property] at hk2; omega
            have hhdr16 : hdr_bytes.val.length = 16 := hdr_bytes.property
            have heq := congrArg (fun l => l[k]?) htake
            simp only [List.getElem?_take_of_lt hkl, absBytes, absArr, List.getElem?_map,
              List.getElem?_eq_getElem (by omega : k < cur.val.length),
              List.getElem?_eq_getElem (by omega : k < hdr_bytes.val.length),
              Option.map_some, Option.some.injEq] at heq
            simp only [absBytes, absArr, hcur1, List.getElem_map, List.getElem_set_ne (Ne.symm hk)]
            exact heq
      · rw [hnext]
        apply List.ext_getElem
        · simp [absBytes, hcur1_val]
        · intro k hk1 hk2
          simp only [List.getElem_drop]
          have hidx_eq : idx.val + 1 + k = idx.val + (k + 1) := by omega
          have hne : idx.val ≠ idx.val + (k + 1) := by omega
          have hk_lt : idx.val + (k + 1) < out.val.length := by simp [absBytes] at hk2; omega
          have heq := congrArg (fun l => l[k + 1]?) hdrop
          simp only [List.getElem?_drop, absBytes, List.getElem?_map,
            List.getElem?_eq_getElem (by omega : idx.val + (k + 1) < cur.val.length),
            List.getElem?_eq_getElem hk_lt,
            Option.map_some, Option.some.injEq] at heq
          simp only [absBytes, hcur1, List.getElem_map, hidx_eq, List.getElem_set_ne hne]
          exact heq
    · have heq16 : idx.val = 16 := by scalar_tac
      simp only [hlt, ↓reduceIte, WP.spec_ok]
      rw [heq16] at htake hdrop
      have hfull : (absArr hdr_bytes).take 16 = absArr hdr_bytes :=
        List.take_of_length_le (by rw [absArr_length]; exact Nat.le_refl _)
      rw [hfull] at htake
      exact ⟨hclen, htake, hdrop⟩
  · refine ⟨rfl, Nat.zero_le _, by simp, by simp⟩

/-- Loop 1 invariant: copies `payload` into `out[16..16+payload.length]`, preserving prefix & suffix. -/
private theorem encode_message_loop1_spec (payload out : Slice U8)
    (hfit : 16 + payload.length ≤ out.length) :
    header.encode_message_into_loop1 payload out 0#usize ⦃ out' =>
      out'.length = out.length ∧
      (absBytes out').take 16 = (absBytes out).take 16 ∧
      ((absBytes out').drop 16).take payload.length = absBytes payload ∧
      (absBytes out').drop (16 + payload.length) = (absBytes out).drop (16 + payload.length) ⦄ := by
  unfold header.encode_message_into_loop1
  let inv : (Slice U8 × Usize) → Prop := fun (cur, idx) =>
    cur.length = out.length ∧ idx.val ≤ payload.length ∧
    (absBytes cur).take 16 = (absBytes out).take 16 ∧
    ((absBytes cur).drop 16).take idx.val = (absBytes payload).take idx.val ∧
    (absBytes cur).drop (16 + idx.val) = (absBytes out).drop (16 + idx.val)
  have hloop := loop.spec_decr_nat
    (measure := fun (_, idx) => payload.length - idx.val)
    (inv := inv)
    (post := fun out' =>
      out'.length = out.length ∧
      (absBytes out').take 16 = (absBytes out).take 16 ∧
      ((absBytes out').drop 16).take payload.length = absBytes payload ∧
      (absBytes out').drop (16 + payload.length) = (absBytes out).drop (16 + payload.length))
    (body := fun (out1, p_idx1) => header.encode_message_into_loop1.body payload out1 p_idx1)
    (x := (out, 0#usize))
  apply hloop
  · rintro ⟨cur, idx⟩ ⟨hclen, hidx, hhdr, hmid, htail⟩
    unfold header.encode_message_into_loop1.body
    simp only [header.SOMEIP_HEADER_LEN]
    by_cases hlt : idx < Slice.len payload
    · have hltv : idx.val < payload.length := by scalar_tac
      simp only [hlt, ↓reduceIte, lift, bind_ok]
      step with read_byte_or_zero_spec as ⟨b, hb⟩
      step with write_slice_byte_spec as ⟨cur1, hcur1⟩
      have hmax := slice_len_le_max out
      have hpos : (core.num.Usize.wrapping_add 16#usize idx).val = 16 + idx.val := by
        apply usize_wadd; scalar_tac
      have hnext : (core.num.Usize.wrapping_add idx 1#usize).val = idx.val + 1 := by
        apply usize_wadd; scalar_tac
      have hpos_lt : (core.num.Usize.wrapping_add 16#usize idx).val < cur.length := by omega
      rw [hb, dite_eq_left hltv] at hcur1
      rw [ite_eq_left hpos_lt, hpos] at hcur1
      have hcur1_len : cur1.length = out.length := by
        simp [Slice.length, hcur1]; exact hclen
      have hfit_val : 16 + payload.val.length ≤ out.val.length := hfit
      have hcur_val : cur.val.length = out.val.length := hclen
      have hcur1_val : cur1.val.length = out.val.length := hcur1_len
      have hltv_val : idx.val < payload.val.length := hltv
      refine ⟨⟨hcur1_len, by omega, ?_, ?_, ?_⟩, by omega⟩
      · apply List.ext_getElem
        · simp [absBytes, hcur1_val]
        · intro k hk1 hk2
          have hne : 16 + idx.val ≠ k := by simp [absBytes] at hk2; omega
          have heq := congrArg (fun l => l[k]?) hhdr
          simp only [List.getElem?_take_of_lt (by simp [absBytes] at hk2; omega : k < 16),
            absBytes, List.getElem?_map,
            List.getElem?_eq_getElem (by simp [absBytes] at hk2; omega : k < cur.val.length),
            List.getElem?_eq_getElem (by simp [absBytes] at hk2; omega : k < out.val.length),
            Option.map_some, Option.some.injEq] at heq
          simp only [absBytes, hcur1, List.getElem_take, List.getElem_map, List.getElem_set_ne hne]
          exact heq
      · rw [hnext]
        apply List.ext_getElem
        · simp [absBytes, hcur1_val]; omega
        · intro k hk1 hk2
          simp only [List.getElem_take, List.getElem_drop]
          by_cases hk : k = idx.val
          · subst hk
            simp [absBytes, hcur1]
          · have hkl : k < idx.val := by simp [absBytes] at hk2; omega
            have hne : 16 + idx.val ≠ 16 + k := by omega
            have heq := congrArg (fun l => l[k]?) hmid
            simp only [List.getElem?_take_of_lt hkl, List.getElem?_drop, absBytes, List.getElem?_map,
              List.getElem?_eq_getElem (by omega : 16 + k < cur.val.length),
              List.getElem?_eq_getElem (by omega : k < payload.val.length),
              Option.map_some, Option.some.injEq] at heq
            simp only [absBytes, hcur1, List.getElem_map, List.getElem_set_ne hne]
            exact heq
      · rw [hnext]
        apply List.ext_getElem
        · simp [absBytes, hcur1_val]
        · intro k hk1 hk2
          simp only [List.getElem_drop]
          have hidx_eq : 16 + (idx.val + 1) + k = 16 + idx.val + (k + 1) := by omega
          have hne : 16 + idx.val ≠ 16 + idx.val + (k + 1) := by omega
          have hk_lt : 16 + idx.val + (k + 1) < out.val.length := by simp [absBytes] at hk2; omega
          have heq := congrArg (fun l => l[k + 1]?) htail
          simp only [List.getElem?_drop, absBytes, List.getElem?_map,
            List.getElem?_eq_getElem (by omega : 16 + idx.val + (k + 1) < cur.val.length),
            List.getElem?_eq_getElem hk_lt,
            Option.map_some, Option.some.injEq] at heq
          simp only [absBytes, hcur1, List.getElem_map, hidx_eq, List.getElem_set_ne hne]
          exact heq
    · have heq : idx.val = payload.length := by scalar_tac
      simp only [hlt, ↓reduceIte, WP.spec_ok]
      rw [heq] at hmid htail
      have hfull : (absBytes payload).take payload.length = absBytes payload :=
        List.take_of_length_le (by rw [absBytes_length])
      rw [hfull] at hmid
      exact ⟨hclen, hhdr, hmid, htail⟩
  · refine ⟨rfl, Nat.zero_le _, rfl, by simp, rfl⟩

/-- `header::encode_message_into` writes exact `SomeIp.Wire.bytes` on success and leaves `out`
    completely unchanged on every refusal. -/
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
          out.length < 16 + payload.length)) := by
  have hspec : header.encode_message_into hdr payload out ⦃ r =>
      match r with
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
         out.length < 16 + payload.length) ⦄ := by
    unfold header.encode_message_into
    dsimp only
    obtain ⟨rc, hrc, hrc_spec⟩ := checked_wire_length_refines (Slice.len payload)
    rw [hrc]
    simp only [bind_ok]
    cases rc with
    | Err e =>
      simp only [WP.spec_ok]
      exact ⟨trivial, Or.inl hrc_spec.2⟩
    | Ok expected =>
      obtain ⟨hfit32, hexp, _⟩ := hrc_spec
      have hplen : (Slice.len payload).val = payload.length := rfl
      rw [hplen] at hfit32 hexp
      by_cases hmis : (hdr.length != expected) = true
      · simp only [hmis, ↓reduceIte, WP.spec_ok]
        have hne : hdr.length.val ≠ payload.length + 8 := by
          have : hdr.length.val ≠ expected.val := by simpa using hmis
          omega
        exact ⟨trivial, Or.inr (Or.inl hne)⟩
      · have hlen_eq : hdr.length.val = payload.length + 8 := by
          have : hdr.length.val = expected.val := by simpa using hmis
          omega
        simp only [hmis, Bool.false_eq_true, ↓reduceIte, lift, bind_ok, header.SOMEIP_HEADER_LEN]
        have hchk := Usize.checked_add_bv_spec 16#usize (Slice.len payload)
        cases hadd : Usize.checked_add 16#usize (Slice.len payload) with
        | none =>
          rw [hadd] at hchk
          simp only [WP.spec_ok]
          have hmax := slice_len_le_max out
          have hov : 16 + payload.length > Usize.max := by
            have h16 : (16#usize).val = 16 := rfl
            rw [h16, hplen] at hchk; omega
          exact ⟨trivial, Or.inr (Or.inr (by omega))⟩
        | some n =>
          rw [hadd] at hchk
          have hn : n.val = 16 + payload.length := by
            have h16 : (16#usize).val = 16 := rfl
            rw [h16, hplen] at hchk; omega
          by_cases hsmall : Slice.len out < n
          · simp only [hsmall, ↓reduceIte, WP.spec_ok]
            have : out.length < 16 + payload.length := by scalar_tac
            exact ⟨trivial, Or.inr (Or.inr this)⟩
          · have hfit : 16 + payload.length ≤ out.length := by scalar_tac
            simp only [hsmall, ↓reduceIte]
            obtain ⟨hb, hhb, hhb_eq⟩ := encode_header_into_refines hdr (Array.repeat 16#usize 0#u8)
            rw [hhb]
            simp only [bind_ok]
            obtain ⟨out1, hout1, hl1, ht1, hd1⟩ := ok_of_spec (encode_message_loop0_spec hb out (by omega))
            rw [hout1]
            simp only [bind_ok]
            obtain ⟨out2, hout2, hl2, ht2, hm2, hd2⟩ := ok_of_spec (encode_message_loop1_spec payload out1 (by omega))
            rw [hout2]
            simp only [bind_ok, WP.spec_ok]
            refine ⟨hn, by omega, by omega, hlen_eq, ?_, ?_⟩
            · rw [hn]
              have hsplit : (absBytes out2).take (16 + payload.length) =
                  (absBytes out2).take 16 ++ ((absBytes out2).drop 16).take payload.length := by
                rw [List.take_add]
              rw [hsplit, ht2, ht1, hhb_eq, hm2]
              unfold SomeIp.Wire.bytes absWire
              simp [List.append_assoc]
            · rw [hn, hd2]
              have hd_split : (absBytes out1).drop (16 + payload.length) =
                  ((absBytes out1).drop 16).drop payload.length := by
                rw [List.drop_drop]
              have hd_out : (absBytes out).drop (16 + payload.length) =
                  ((absBytes out).drop 16).drop payload.length := by
                rw [List.drop_drop]
              rw [hd_split, hd1, ← hd_out]
  exact ok_of_spec hspec

/-- `header::SomeIpHeader::request` enforces `ResourceKind::Method`, refuses session 0, and
    builds a protocol-1 REQUEST header whose service, major, and method satisfy `SomeIp.wireDomain`. -/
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
           e = .PayloadLengthOverflow)) := by
  unfold header.SomeIpHeader.impl.request
  simp only [mapping.RouteKey.impl.resource, ids.ResourceId.impl.kind, bind_ok]
  by_cases hmeth : route.resource.raw < 32768#u16
  · have hmeth_val : route.resource.raw.val < 32768 := by scalar_tac
    simp only [hmeth, ↓reduceIte, bind_ok, ids.SessionId.impl.is_zero]
    by_cases hz : session.raw = 0#u16
    · simp only [hz]
      exact ⟨_, rfl, Or.inr (Or.inl ⟨hmeth_val, by scalar_tac, rfl⟩)⟩
    · have hnz : session.raw.val ≠ 0 := by scalar_tac
      simp only [hz]
      obtain ⟨rc, hrc, hrc_spec⟩ := checked_wire_length_refines payload_len
      rw [hrc]
      simp only [bind_ok]
      cases rc with
      | Err e =>
        exact ⟨_, rfl, Or.inr (Or.inr ⟨hmeth_val, hnz, hrc_spec.2, hrc_spec.1⟩)⟩
      | Ok v =>
        obtain ⟨hfit, hv, _⟩ := hrc_spec
        obtain ⟨hsvc_w, hmaj_w, hres_w⟩ := hroute
        have hres_meth : SomeIp.wireDomain .method route.resource.raw.val = true := by
          rcases hres_w with hm | he
          · exact hm
          · unfold SomeIp.wireDomain SomeIp.sourceDomain at he
            simp only [Bool.and_eq_true, decide_eq_true_eq] at he
            omega
        let hdr : header.SomeIpHeader :=
          { service_id := route.service.raw
            method_or_event_id := route.resource.raw
            length := v
            client_id := client.raw
            session_id := session.raw
            protocol_version := 1#u8
            interface_version := route.major.raw
            message_type := 0#u8
            return_code := 0#u8 }
        have hsvc_eq : (absWire hdr []).service.toNat = route.service.raw.val := by
          rw [absWire, UInt16.toNat_ofNat']; exact Nat.mod_eq_of_lt (by scalar_tac)
        have hres_eq : (absWire hdr []).resource.toNat = route.resource.raw.val := by
          rw [absWire, UInt16.toNat_ofNat']; exact Nat.mod_eq_of_lt (by scalar_tac)
        have hmaj_eq : (absWire hdr []).major.toNat = route.major.raw.val := by
          rw [absWire, UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt (by scalar_tac)
        simp only [mapping.RouteKey.impl.service, ids.ServiceId.impl.get,
          ids.ResourceId.impl.get, ids.ClientId.impl.get, ids.SessionId.impl.get,
          mapping.RouteKey.impl.major, ids.InterfaceVersion.impl.get,
          ids.MessageType.impl.as_u8, ids.ReturnCode.impl.as_u8, ids.ReturnCode.impl.E_OK,
          header.SOMEIP_PROTOCOL_VERSION, bind_ok, Bool.false_eq_true, ↓reduceIte]
        refine ⟨.Ok hdr, rfl, hmeth_val, ?_, ?_, ?_, hnz, hfit, hsvc_eq, hres_eq, ?_, ?_, ?_, rfl, hmaj_eq, rfl, rfl⟩
        · rw [hsvc_eq]; exact hsvc_w
        · rw [hmaj_eq]; exact hmaj_w
        · rw [hres_eq]; exact hres_meth
        · rw [absWire, UInt32.toNat_ofNat', hv]; exact Nat.mod_eq_of_lt (by omega)
        · rw [absWire, UInt16.toNat_ofNat']; exact Nat.mod_eq_of_lt (by scalar_tac)
        · rw [absWire, UInt16.toNat_ofNat']; exact Nat.mod_eq_of_lt (by scalar_tac)
  · have hevt_val : ¬ (route.resource.raw.val < 32768) := by scalar_tac
    simp only [hmeth, ↓reduceIte, bind_ok, Bool.false_eq_true]
    exact ⟨_, rfl, Or.inl ⟨hevt_val, rfl⟩⟩

/-- `header::SomeIpHeader::event` enforces `ResourceKind::Event` and builds a protocol-1
    NOTIFICATION header with client ID 0 whose service, major, and event satisfy `SomeIp.wireDomain`. -/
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
           e = .PayloadLengthOverflow)) := by
  unfold header.SomeIpHeader.impl.event
  simp only [mapping.RouteKey.impl.resource, ids.ResourceId.impl.kind, bind_ok]
  by_cases hmeth : route.resource.raw < 32768#u16
  · have hmeth_val : route.resource.raw.val < 32768 := by scalar_tac
    simp only [hmeth, ↓reduceIte, bind_ok, Bool.false_eq_true]
    exact ⟨_, rfl, Or.inl ⟨hmeth_val, rfl⟩⟩
  · have hevt_val : 32768 ≤ route.resource.raw.val := by scalar_tac
    simp only [hmeth, ↓reduceIte, bind_ok]
    obtain ⟨rc, hrc, hrc_spec⟩ := checked_wire_length_refines payload_len
    rw [hrc]
    simp only [bind_ok]
    cases rc with
    | Err e =>
      exact ⟨_, rfl, Or.inr ⟨hevt_val, hrc_spec.2, hrc_spec.1⟩⟩
    | Ok v =>
      obtain ⟨hfit, hv, _⟩ := hrc_spec
      obtain ⟨hsvc_w, hmaj_w, hres_w⟩ := hroute
      have hres_evt : SomeIp.wireDomain .event route.resource.raw.val = true := by
        rcases hres_w with hm | he
        · unfold SomeIp.wireDomain SomeIp.sourceDomain at hm
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
          omega
        · exact he
      let hdr : header.SomeIpHeader :=
        { service_id := route.service.raw
          method_or_event_id := route.resource.raw
          length := v
          client_id := 0#u16
          session_id := session.raw
          protocol_version := 1#u8
          interface_version := route.major.raw
          message_type := 2#u8
          return_code := 0#u8 }
      have hsvc_eq : (absWire hdr []).service.toNat = route.service.raw.val := by
        rw [absWire, UInt16.toNat_ofNat']; exact Nat.mod_eq_of_lt (by scalar_tac)
      have hres_eq : (absWire hdr []).resource.toNat = route.resource.raw.val := by
        rw [absWire, UInt16.toNat_ofNat']; exact Nat.mod_eq_of_lt (by scalar_tac)
      have hmaj_eq : (absWire hdr []).major.toNat = route.major.raw.val := by
        rw [absWire, UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt (by scalar_tac)
      simp only [mapping.RouteKey.impl.service, ids.ServiceId.impl.get,
        ids.ResourceId.impl.get, ids.SessionId.impl.get,
        mapping.RouteKey.impl.major, ids.InterfaceVersion.impl.get,
        ids.MessageType.impl.as_u8, ids.ReturnCode.impl.as_u8, ids.ReturnCode.impl.E_OK,
        header.SOMEIP_PROTOCOL_VERSION, bind_ok, Bool.false_eq_true, ↓reduceIte]
      refine ⟨.Ok hdr, rfl, hevt_val, ?_, ?_, ?_, hfit, hsvc_eq, hres_eq, ?_, rfl, ?_, rfl, hmaj_eq, rfl, rfl⟩
      · rw [hsvc_eq]; exact hsvc_w
      · rw [hmaj_eq]; exact hmaj_w
      · rw [hres_eq]; exact hres_evt
      · rw [absWire, UInt32.toNat_ofNat', hv]; exact Nat.mod_eq_of_lt (by omega)
      · rw [absWire, UInt16.toNat_ofNat']; exact Nat.mod_eq_of_lt (by scalar_tac)

/-- `header::SomeIpHeader::answer_to` copies request identity fields (as in `SomeIp.generated`),
    accepts only `Response` (`0x80`) or `Error` (`0x81`), and refuses `Error` + `E_OK` (`0x00`)
    per `SomeIp.answerSlot` (`error_zero_refused`). -/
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
           ¬ (payload_len.val + 8 < 2 ^ 32) ∧ e = .PayloadLengthOverflow)) := by
  unfold header.SomeIpHeader.impl.answer_to
  cases kind with
  | Response =>
    obtain ⟨rc, hrc, hrc_spec⟩ := checked_wire_length_refines payload_len
    rw [hrc]
    simp only [bind_ok]
    cases rc with
    | Err e => exact ⟨_, rfl, Or.inr (Or.inr ⟨Or.inl trivial, hrc_spec.2, hrc_spec.1⟩)⟩
    | Ok v =>
      obtain ⟨hfit, hv, _⟩ := hrc_spec
      simp only [ids.MessageType.impl.as_u8, ids.ReturnCode.impl.as_u8,
        header.SOMEIP_PROTOCOL_VERSION, bind_ok, Bool.false_eq_true, ↓reduceIte]
      refine ⟨_, rfl, Or.inl trivial, hfit, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, ?_⟩
      · rw [absWire, UInt32.toNat_ofNat', hv]; exact Nat.mod_eq_of_lt (by omega)
      · intro ⟨h, _⟩; cases h
  | Error =>
    simp only [ids.ReturnCode.impl.as_u8, ids.ReturnCode.impl.E_OK, bind_ok]
    by_cases hz : code.raw = 0#u8
    · simp only [hz, ↓reduceIte]
      exact ⟨_, rfl, Or.inr (Or.inl ⟨trivial, by scalar_tac, rfl⟩)⟩
    · have hnz : code.raw.val ≠ 0 := by scalar_tac
      simp only [hz, ↓reduceIte]
      obtain ⟨rc, hrc, hrc_spec⟩ := checked_wire_length_refines payload_len
      rw [hrc]
      simp only [bind_ok]
      cases rc with
      | Err e => exact ⟨_, rfl, Or.inr (Or.inr ⟨Or.inr ⟨trivial, hnz⟩, hrc_spec.2, hrc_spec.1⟩)⟩
      | Ok v =>
        obtain ⟨hfit, hv, _⟩ := hrc_spec
        simp only [ids.MessageType.impl.as_u8, header.SOMEIP_PROTOCOL_VERSION,
          bind_ok, Bool.false_eq_true, ↓reduceIte]
        have hcode_ne : UInt8.ofNat code.raw.val ≠ 0 := by
          intro h0
          have htn := congrArg UInt8.toNat h0
          rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by scalar_tac : code.raw.val < 256)] at htn
          exact hnz htn
        refine ⟨_, rfl, Or.inr ⟨trivial, hnz⟩, hfit, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, ?_⟩
        · rw [absWire, UInt32.toNat_ofNat', hv]; exact Nat.mod_eq_of_lt (by omega)
        · intro ⟨_, h0⟩; exact hcode_ne h0
  | Request | RequestNoReturn | Notification | TpRequest | TpRequestNoReturn
  | TpNotification | TpResponse | TpError =>
    simp only [ids.MessageType.impl.as_u8, bind_ok, Bool.false_eq_true, ↓reduceIte]
    refine ⟨_, rfl, Or.inl ⟨⟨?_, ?_⟩, _, ?_, rfl⟩⟩
    · intro h; cases h
    · intro h; cases h
    · simp

end UpTransportSomeipCoreProofs
