-- SPDX-License-Identifier: Apache-2.0
import UpTransportSomeipCoreProofs.Common

/-!
# Magic cookie proofs

Refines `cookie::is_magic_cookie`, `cookie::CLIENT_MAGIC_COOKIE`, and
`cookie::SERVER_MAGIC_COOKIE` against `UPProtocol.Transport.SomeIp.cookie` and
`UPProtocol.Transport.SomeIp.Wire.bytes`.
-/

open Aeneas Aeneas.Std Result
open UPProtocol.Transport
open UpTransportSomeipCore

namespace UpTransportSomeipCoreProofs

private theorem u16_beq_ofNat (a : U16) (k : UInt16) :
    (UInt16.ofNat a.val == k) = decide (a.val = k.toNat) := by
  have ha : a.val < 65536 := by scalar_tac
  have htn : (UInt16.ofNat a.val).toNat = a.val := by
    rw [UInt16.toNat_ofNat']; exact Nat.mod_eq_of_lt ha
  by_cases h : a.val = k.toNat
  · simp [h]
  · have hne : UInt16.ofNat a.val ≠ k := by
      intro heq; apply h; rw [← htn, heq]
    simp [hne, h]

private theorem u32_beq_ofNat (a : U32) (k : UInt32) :
    (UInt32.ofNat a.val == k) = decide (a.val = k.toNat) := by
  have ha : a.val < 2 ^ 32 := by scalar_tac
  have htn : (UInt32.ofNat a.val).toNat = a.val := by
    rw [UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt ha
  by_cases h : a.val = k.toNat
  · simp [h]
  · have hne : UInt32.ofNat a.val ≠ k := by
      intro heq; apply h; rw [← htn, heq]
    simp [hne, h]

private theorem u8_beq_ofNat (a : U8) (k : UInt8) :
    (UInt8.ofNat a.val == k) = decide (a.val = k.toNat) := by
  have ha : a.val < 256 := by scalar_tac
  have htn : (UInt8.ofNat a.val).toNat = a.val := by
    rw [UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt ha
  by_cases h : a.val = k.toNat
  · simp [h]
  · have hne : UInt8.ofNat a.val ≠ k := by
      intro heq; apply h; rw [← htn, heq]
    simp [hne, h]

/-- `cookie::is_magic_cookie` agrees identically with `UPProtocol.Transport.SomeIp.cookie`. -/
theorem is_magic_cookie_refines (srv rem : SomeIp.Endpoint)
    (ctx : ids.UnitContext) (msg : header.SomeIpMessage) :
    ∃ r, cookie.is_magic_cookie ctx msg = ok r ∧
      r = SomeIp.cookie (absContext srv rem ctx) (absMsg msg) := by
  unfold cookie.is_magic_cookie
  cases hc : ctx.carrier with
  | Udp =>
    refine ⟨false, rfl, ?_⟩
    simp [absContext, hc, SomeIp.cookie]
  | Tcp cid =>
    simp only [header.SomeIpMessage.impl.body, header.SomeIpMessage.impl.header,
      core.slice.Slice.is_empty, bind_ok]
    have hempty : (msg.body.length == 0) = (absBytes msg.body).isEmpty := by
      cases hv : msg.body.val <;> simp [absBytes, Slice.length, hv]
    simp only [SomeIp.cookie, absContext, hc, Option.isSome_some, Bool.true_and, absMsg, absWire,
      u16_beq_ofNat, u32_beq_ofNat, u8_beq_ofNat]
    by_cases hlen : msg.body.length = 0
    · have hb_empty : (absBytes msg.body).isEmpty = true := by
        rw [← hempty]; simp [hlen]
      simp only [hlen, decide_true, ↓reduceIte, hb_empty, Bool.and_true]
      by_cases h1 : (msg.header.service_id != 65535#u16) = true
      · have h1v : msg.header.service_id.val ≠ 65535 := by simpa using h1
        simp only [h1, ↓reduceIte]
        exact ⟨false, rfl, by simp [h1v]⟩
      · have h1v : msg.header.service_id.val = 65535 := by simpa using h1
        simp only [h1, h1v]
        by_cases h2 : (msg.header.length != 8#u32) = true
        · have h2v : msg.header.length.val ≠ 8 := by simpa using h2
          simp only [h2, ↓reduceIte]
          exact ⟨false, rfl, by simp [h2v]⟩
        · have h2v : msg.header.length.val = 8 := by simpa using h2
          simp only [h2, h2v]
          by_cases h3 : (msg.header.client_id != 57005#u16) = true
          · have h3v : msg.header.client_id.val ≠ 57005 := by simpa using h3
            simp only [h3, ↓reduceIte]
            exact ⟨false, rfl, by simp [h3v]⟩
          · have h3v : msg.header.client_id.val = 57005 := by simpa using h3
            simp only [h3, h3v]
            by_cases h4 : (msg.header.session_id != 48879#u16) = true
            · have h4v : msg.header.session_id.val ≠ 48879 := by simpa using h4
              simp only [h4, ↓reduceIte]
              exact ⟨false, rfl, by simp [h4v]⟩
            · have h4v : msg.header.session_id.val = 48879 := by simpa using h4
              simp only [h4, h4v]
              by_cases h5 : (msg.header.protocol_version != 1#u8) = true
              · have h5v : msg.header.protocol_version.val ≠ 1 := by simpa using h5
                simp only [h5, ↓reduceIte]
                exact ⟨false, rfl, by simp [h5v]⟩
              · have h5v : msg.header.protocol_version.val = 1 := by simpa using h5
                simp only [h5, h5v]
                by_cases h6 : (msg.header.interface_version != 1#u8) = true
                · have h6v : msg.header.interface_version.val ≠ 1 := by simpa using h6
                  simp only [h6, ↓reduceIte]
                  exact ⟨false, rfl, by simp [h6v]⟩
                · have h6v : msg.header.interface_version.val = 1 := by simpa using h6
                  simp only [h6, h6v]
                  by_cases h7 : (msg.header.return_code != 0#u8) = true
                  · have h7v : msg.header.return_code.val ≠ 0 := by simpa using h7
                    simp only [h7, ↓reduceIte]
                    exact ⟨false, rfl, by simp [h7v]⟩
                  · have h7v : msg.header.return_code.val = 0 := by simpa using h7
                    simp only [h7, h7v]
                    cases hd : ctx.direction with
                    | FromClient =>
                      by_cases h8 : msg.header.method_or_event_id = 0#u16
                      · simp only [h8, ↓reduceIte]
                        refine ⟨_, rfl, ?_⟩
                        simp only [Bool.false_eq_true, ↓reduceIte]
                        by_cases hmt : msg.header.message_type.val = 1
                        · have hv : msg.header.message_type = 1#u8 := UScalar.eq_of_val_eq hmt
                          simp [hv]
                        · simp [hmt]
                      · have h8v : msg.header.method_or_event_id.val ≠ 0 := fun e => h8 (UScalar.eq_of_val_eq e)
                        simp only [h8, ↓reduceIte]
                        exact ⟨false, rfl, by simp [h8v]⟩
                    | FromServer =>
                      by_cases h8 : msg.header.method_or_event_id = 32768#u16
                      · simp only [h8, ↓reduceIte]
                        refine ⟨_, rfl, ?_⟩
                        simp only [show (0x8000 : UInt16).toNat = 32768 by decide]
                        by_cases hmt : msg.header.message_type.val = 2
                        · have hv : msg.header.message_type = 2#u8 := UScalar.eq_of_val_eq hmt
                          simp [hv]
                        · simp [hmt]
                      · have h8v : msg.header.method_or_event_id.val ≠ 32768 := fun e => h8 (UScalar.eq_of_val_eq e)
                        simp only [h8, ↓reduceIte]
                        exact ⟨false, rfl, by simp [h8v]⟩
    · have hb_nonempty : (absBytes msg.body).isEmpty = false := by
        rw [← hempty]; simp [hlen]
      simp only [hlen, decide_false, hb_nonempty, Bool.and_false, Bool.false_and]
      exact ⟨false, rfl, rfl⟩

/-- `cookie::CLIENT_MAGIC_COOKIE` parses to a wire unit recognized by `SomeIp.cookie` on TCP from client. -/
theorem client_magic_cookie_refines (srv rem : SomeIp.Endpoint) (conn : Nat) :
    ∃ w, SomeIp.parse (absArr cookie.CLIENT_MAGIC_COOKIE) = some w ∧
      w.bytes = absArr cookie.CLIENT_MAGIC_COOKIE ∧
      SomeIp.cookie { server := srv, remote := rem, association := some conn, fromServer := false } w = true ∧
      SomeIp.cookie { server := srv, remote := rem, association := none, fromServer := false } w = false := by
  refine ⟨{ service := 0xFFFF, resource := 0x0000, length := 8, client := 0xDEAD,
            session := 0xBEEF, protocol := 1, major := 1, kind := 1, code := 0, body := [] },
    ?_, ?_, ?_, ?_⟩
  · simp [absArr, cookie.CLIENT_MAGIC_COOKIE, SomeIp.parse, SomeIp.number]
  · simp only [absArr, cookie.CLIENT_MAGIC_COOKIE, SomeIp.Wire.bytes, UPProtocol.Transport.little]
    decide
  · simp [SomeIp.cookie]
  · simp [SomeIp.cookie]

/-- `cookie::SERVER_MAGIC_COOKIE` parses to a wire unit recognized by `SomeIp.cookie` on TCP from server. -/
theorem server_magic_cookie_refines (srv rem : SomeIp.Endpoint) (conn : Nat) :
    ∃ w, SomeIp.parse (absArr cookie.SERVER_MAGIC_COOKIE) = some w ∧
      w.bytes = absArr cookie.SERVER_MAGIC_COOKIE ∧
      SomeIp.cookie { server := srv, remote := rem, association := some conn, fromServer := true } w = true ∧
      SomeIp.cookie { server := srv, remote := rem, association := none, fromServer := true } w = false := by
  refine ⟨{ service := 0xFFFF, resource := 0x8000, length := 8, client := 0xDEAD,
            session := 0xBEEF, protocol := 1, major := 1, kind := 2, code := 0, body := [] },
    ?_, ?_, ?_, ?_⟩
  · simp [absArr, cookie.SERVER_MAGIC_COOKIE, SomeIp.parse, SomeIp.number]
  · simp only [absArr, cookie.SERVER_MAGIC_COOKIE, SomeIp.Wire.bytes, UPProtocol.Transport.little]
    decide
  · simp [SomeIp.cookie]
  · simp [SomeIp.cookie]

end UpTransportSomeipCoreProofs
