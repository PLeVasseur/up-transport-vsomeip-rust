-- SPDX-License-Identifier: Apache-2.0
import UpTransportSomeipCoreProofs.Common
import UpTransportSomeipCoreProofs.Ids

/-!
# Const-generic `IdentifierTable<N>` and `collect_table_faults` proofs

Refines:
- `table::collect_table_faults` against `UPProtocol.Transport.SomeIp.tableFaults`
- `table::IdentifierTable::try_from_parts` against `UPProtocol.Transport.SomeIp.Table.rows`
  and `UPProtocol.Transport.SomeIp.conflict`
- `table::IdentifierTable::to_wire` and `from_wire` against `UPProtocol.Transport.SomeIp.translate`
-/

open Aeneas Aeneas.Std Result
open UPProtocol.Transport
open UpTransportSomeipCore

namespace UpTransportSomeipCoreProofs

/-- Helper: `read_row_or_zero` returns `rows[idx]` when in bounds. -/
theorem read_row_or_zero_spec (rows : Slice table.IdentifierRow) (idx : Usize) :
    table.read_row_or_zero rows idx ⦃ r =>
      r = if h : idx.val < rows.length then rows.val[idx.val]'h else table.IdentifierRow.impl.ZERO ⦄ := by
  unfold table.read_row_or_zero
  simp only [core.slice.Slice.get]
  split
  · next h => simp [h, WP.spec_ok]
  · next h => simp [h, WP.spec_ok]

theorem read_u16_or_zero_spec (values : Slice U16) (idx : Usize) :
    table.read_u16_or_zero values idx ⦃ v =>
      v = if h : idx.val < values.length then values.val[idx.val]'h else 0#u16 ⦄ := by
  unfold table.read_u16_or_zero
  simp only [core.slice.Slice.get]
  split
  · next h => simp [h, WP.spec_ok]
  · next h => simp [h, WP.spec_ok]

theorem read_pair_or_zero_spec (pairs : Slice (U16 × U16)) (idx : Usize) :
    table.read_pair_or_zero pairs idx ⦃ p =>
      p = if h : idx.val < pairs.length then pairs.val[idx.val]'h else (0#u16, 0#u16) ⦄ := by
  unfold table.read_pair_or_zero
  simp only [core.slice.Slice.get]
  split
  · next h => simp [h, WP.spec_ok]
  · next h => simp [h, WP.spec_ok]

theorem read_fault_or_zero_spec (faults : Slice table.TableFault) (idx : Usize) :
    table.read_fault_or_zero faults idx ⦃ f =>
      f = if h : idx.val < faults.length then faults.val[idx.val]'h
          else { first := table.IdentifierRow.impl.ZERO, second := none } ⦄ := by
  unfold table.read_fault_or_zero
  simp only [core.slice.Slice.get]
  split
  · next h => simp [h, WP.spec_ok]
  · next h => simp [h, WP.spec_ok]

theorem write_row_array_spec {N : Usize} (rows : Array table.IdentifierRow N)
    (idx : Usize) (row : table.IdentifierRow) :
    table.write_row_array rows idx row ⦃ res =>
      res.1 = decide (idx.val < N.val) ∧
      res.2.val = if idx.val < N.val then rows.val.set idx.val row else rows.val ⦄ := by
  unfold table.write_row_array
  simp only [lift, bind_ok, Array.to_slice_mut, core.slice.Slice.get_mut]
  have hp := rows.property
  split
  · next h =>
    have hlt : idx.val < N.val := by simp at h hp; omega
    simp [hlt, WP.spec_ok, set_opt_some]
  · next h =>
    have hge : ¬ idx.val < N.val := by simp at h hp; omega
    simp [hge, WP.spec_ok, set_opt_none]

/-- Active rows slice of an `IdentifierTable`. -/
theorem table_rows_spec {N : Usize} (t : table.IdentifierTable N) :
    table.IdentifierTable.impl.rows t ⦃ s =>
      s.val = if t.len.val ≤ N.val then t.rows.val.take t.len.val else [] ⦄ := by
  unfold table.IdentifierTable.impl.rows
  simp only [lift, bind_ok, core.slice.Slice.get,
    core.slice.index.SliceIndexRangeToUsizeSlice.get]
  have hlen : (Array.to_slice t.rows).length = N.val := by
    simp [Array.to_slice, Slice.length, t.rows.property]
  split
  · next h =>
    have hle : t.len.val ≤ N.val := by omega
    simp only [hle, ↓reduceIte, bind_ok, WP.spec_ok, Array.to_slice, List.slice, List.drop_zero,
      Nat.sub_zero]
    simp
  · next h =>
    have hgt : ¬ t.len.val ≤ N.val := by omega
    simp only [hgt, ↓reduceIte, bind_ok, WP.spec_ok]
    rfl

/-- Well-formedness invariant of a constructed `IdentifierTable`: `len ≤ N` and conflict-free rows. -/
def TableWf {N : Usize} (t : table.IdentifierTable N) : Prop :=
  t.len.val ≤ N.val ∧
  SomeIp.conflict (absField t.field) ((t.rows.val.take t.len.val).map absRow) = none

/-- Spec `SomeIp.Table` corresponding to a validated `IdentifierTable`. -/
def absTable {N : Usize} (t : table.IdentifierTable N) : SomeIp.Table :=
  { field := absField t.field
    direct := []
    exceptions := (t.rows.val.take t.len.val).map absRow }

theorem absTable_rows {N : Usize} (t : table.IdentifierTable N) :
    (absTable t).rows = (t.rows.val.take t.len.val).map absRow := by
  simp [absTable, SomeIp.Table.rows]

/-- Forward scan `to_wire_loop` matches `List.lookup` on the suffix from `idx`. -/
private theorem to_wire_loop_spec (source : U16) (active : Slice table.IdentifierRow) (idx : Usize)
    (hidx : idx.val ≤ active.length) :
    table.IdentifierTable.impl.to_wire_loop source active idx ⦃ res =>
      res.map (·.val) = ((active.val.drop idx.val).map absRow).lookup source.val ⦄ := by
  unfold table.IdentifierTable.impl.to_wire_loop
  let inv : Usize → Prop := fun k =>
    k.val ≤ active.length ∧
    ((active.val.drop k.val).map absRow).lookup source.val =
      ((active.val.drop idx.val).map absRow).lookup source.val
  apply loop.spec_decr_nat
    (measure := fun k => active.length - k.val)
    (inv := inv)
    (post := fun res =>
      res.map (·.val) = ((active.val.drop idx.val).map absRow).lookup source.val)
    (body := fun k => table.IdentifierTable.impl.to_wire_loop.body source active k)
    (x := idx)
  · intro k ⟨hk_le, hk_eq⟩
    unfold table.IdentifierTable.impl.to_wire_loop.body
    by_cases hlt : k < Slice.len active
    · have hltv : k.val < active.length := by scalar_tac
      simp only [hlt, ↓reduceIte]
      obtain ⟨row, hrow_ok, hrow⟩ := ok_of_spec (read_row_or_zero_spec active k)
      rw [hrow_ok]; simp only [bind_ok]
      rw [dite_eq_left hltv] at hrow
      have hcons : active.val.drop k.val = row :: active.val.drop (k.val + 1) := by
        rw [hrow]; exact List.drop_eq_getElem_cons hltv
      by_cases hmatch : row.source = source
      · simp only [hmatch, ↓reduceIte, WP.spec_ok]
        rw [← hk_eq, hcons]
        have hveq : row.source.val = source.val := congrArg (·.val) hmatch
        simp [absRow, hveq]
      · simp only [hmatch, ↓reduceIte, lift, bind_ok, WP.spec_ok]
        have hvne : source.val ≠ row.source.val := fun h => hmatch (UScalar.eq_of_val_eq h.symm)
        have hnext : (core.num.Usize.wrapping_add k 1#usize).val = k.val + 1 := by
          apply usize_wadd; have := slice_len_le_max active; scalar_tac
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        rw [hnext, ← hk_eq, hcons]
        simp [absRow, List.lookup, beq_eq_false_iff_ne.mpr hvne]
    · have heq : k.val = active.length := by scalar_tac
      simp only [hlt, ↓reduceIte, WP.spec_ok]
      rw [← hk_eq, heq]
      have hnil : active.val.drop active.length = [] := by
        have : active.val.length ≤ active.length := Nat.le_refl _
        exact List.drop_eq_nil_of_le this
      rw [hnil]; rfl
  · exact ⟨hidx, rfl⟩

/-- Inverse scan `from_wire_loop` matches `(rows.map Prod.swap).lookup`. -/
private theorem from_wire_loop_spec (wire : U16) (active : Slice table.IdentifierRow) (idx : Usize)
    (hidx : idx.val ≤ active.length) :
    table.IdentifierTable.impl.from_wire_loop wire active idx ⦃ res =>
      res.map (·.val) = (((active.val.drop idx.val).map absRow).map Prod.swap).lookup wire.val ⦄ := by
  unfold table.IdentifierTable.impl.from_wire_loop
  let inv : Usize → Prop := fun k =>
    k.val ≤ active.length ∧
    (((active.val.drop k.val).map absRow).map Prod.swap).lookup wire.val =
      (((active.val.drop idx.val).map absRow).map Prod.swap).lookup wire.val
  apply loop.spec_decr_nat
    (measure := fun k => active.length - k.val)
    (inv := inv)
    (post := fun res =>
      res.map (·.val) = (((active.val.drop idx.val).map absRow).map Prod.swap).lookup wire.val)
    (body := fun k => table.IdentifierTable.impl.from_wire_loop.body wire active k)
    (x := idx)
  · intro k ⟨hk_le, hk_eq⟩
    unfold table.IdentifierTable.impl.from_wire_loop.body
    by_cases hlt : k < Slice.len active
    · have hltv : k.val < active.length := by scalar_tac
      simp only [hlt, ↓reduceIte]
      obtain ⟨row, hrow_ok, hrow⟩ := ok_of_spec (read_row_or_zero_spec active k)
      rw [hrow_ok]; simp only [bind_ok]
      rw [dite_eq_left hltv] at hrow
      have hcons : active.val.drop k.val = row :: active.val.drop (k.val + 1) := by
        rw [hrow]; exact List.drop_eq_getElem_cons hltv
      by_cases hmatch : row.wire = wire
      · simp only [hmatch, ↓reduceIte, WP.spec_ok]
        rw [← hk_eq, hcons]
        have hveq : row.wire.val = wire.val := congrArg (·.val) hmatch
        simp [absRow, Prod.swap, hveq]
      · simp only [hmatch, ↓reduceIte, lift, bind_ok, WP.spec_ok]
        have hvne : wire.val ≠ row.wire.val := fun h => hmatch (UScalar.eq_of_val_eq h.symm)
        have hnext : (core.num.Usize.wrapping_add k 1#usize).val = k.val + 1 := by
          apply usize_wadd; have := slice_len_le_max active; scalar_tac
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        rw [hnext, ← hk_eq, hcons]
        simp [absRow, Prod.swap, List.lookup, beq_eq_false_iff_ne.mpr hvne]
    · have heq : k.val = active.length := by scalar_tac
      simp only [hlt, ↓reduceIte, WP.spec_ok]
      rw [← hk_eq, heq]
      have hnil : active.val.drop active.length = [] := by
        have : active.val.length ≤ active.length := Nat.le_refl _
        exact List.drop_eq_nil_of_le this
      rw [hnil]; rfl
  · exact ⟨hidx, rfl⟩

/-- `table::IdentifierTable::to_wire` refines `UPProtocol.Transport.SomeIp.translate t false`. -/
theorem table_to_wire_refines {N : Usize} (t : table.IdentifierTable N) (source : U16)
    (hwf : TableWf t) :
    ∃ r, table.IdentifierTable.impl.to_wire t source = ok r ∧
      r.map (·.val) = SomeIp.translate (absTable t) false source.val := by
  unfold table.IdentifierTable.impl.to_wire
  obtain ⟨active, hact_ok, hact⟩ := ok_of_spec (table_rows_spec t)
  rw [hact_ok]; simp only [bind_ok]
  rw [ite_eq_left hwf.1] at hact
  obtain ⟨res, hres_ok, hres⟩ := ok_of_spec (to_wire_loop_spec source active 0#usize (Nat.zero_le _))
  rw [hres_ok]
  refine ⟨res, rfl, ?_⟩
  rw [hres, hact, show (0#usize).val = 0 by rfl, List.drop_zero]
  unfold SomeIp.translate
  rw [absTable_rows]
  simp only [absTable, hwf.2, Option.isNone_none, guard, Bind.bind, Pure.pure,
    Option.bind, ↓reduceIte, Bool.false_eq_true]

/-- `table::IdentifierTable::from_wire` refines `UPProtocol.Transport.SomeIp.translate t true`. -/
theorem table_from_wire_refines {N : Usize} (t : table.IdentifierTable N) (wire : U16)
    (hwf : TableWf t) :
    ∃ r, table.IdentifierTable.impl.from_wire t wire = ok r ∧
      r.map (·.val) = SomeIp.translate (absTable t) true wire.val := by
  unfold table.IdentifierTable.impl.from_wire
  obtain ⟨active, hact_ok, hact⟩ := ok_of_spec (table_rows_spec t)
  rw [hact_ok]; simp only [bind_ok]
  rw [ite_eq_left hwf.1] at hact
  obtain ⟨res, hres_ok, hres⟩ := ok_of_spec (from_wire_loop_spec wire active 0#usize (Nat.zero_le _))
  rw [hres_ok]
  refine ⟨res, rfl, ?_⟩
  rw [hres, hact, show (0#usize).val = 0 by rfl, List.drop_zero]
  unfold SomeIp.translate
  rw [absTable_rows]
  simp only [absTable, hwf.2, Option.isNone_none, guard, Bind.bind, Pure.pure,
    Option.bind, ↓reduceIte]

private theorem tableFaults_length_bound (f : SomeIp.Field) (rows : List (Nat × Nat)) :
    2 * (SomeIp.tableFaults f rows).length ≤ rows.length * (rows.length + 1) := by
  induction rows with
  | nil => simp [SomeIp.tableFaults]
  | cons x xs ih =>
    simp only [SomeIp.tableFaults, List.length_append, List.length_map, List.length_cons]
    have hinv : (if SomeIp.sourceDomain f x.1 && SomeIp.wireDomain f x.2 then
        ([] : List SomeIp.TableFault) else [(x, none)]).length ≤ 1 := by
      split <;> simp
    have hpart : (xs.filter fun y => x.1 == y.1 || x.2 == y.2).length ≤ xs.length :=
      List.length_filter_le _ _
    have hmul : (xs.length + 1) * (xs.length + 1 + 1) =
        xs.length * (xs.length + 1) + 2 * xs.length + 2 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      omega
    omega

private theorem tableFaults_length_lt_u128 (f : SomeIp.Field) (rows : List (Nat × Nat))
    (hlen : rows.length ≤ Usize.max) :
    (SomeIp.tableFaults f rows).length < 2 ^ 128 := by
  have hbound := tableFaults_length_bound f rows
  have hmax := usize_max_lt_u64
  have hprod : rows.length * (rows.length + 1) ≤ (2 ^ 64 - 1) * (2 ^ 64) :=
    Nat.mul_le_mul (by omega) (by omega)
  omega

/-- Helper: `record_fault` appends one fault into the bounded output buffer and increments exact `u128` `total`. -/
private theorem record_fault_spec (out : Slice table.TableFault) (written : Usize) (total : U128)
    (fault : table.TableFault) (acc : List SomeIp.TableFault)
    (hw_le : written.val ≤ out.length)
    (hw_eq : written.val = min acc.length out.length)
    (ht_eq : total.val = acc.length)
    (hfit_u128 : acc.length + 1 < 2 ^ 128)
    (hbuf : (out.val.take written.val).map absFault = acc.take out.length) :
    table.record_fault out written total fault ⦃ res =>
      let (out', written', total') := res
      let acc' := acc ++ [absFault fault]
      out'.length = out.length ∧
      written'.val ≤ out'.length ∧
      written'.val = min acc'.length out'.length ∧
      total'.val = acc'.length ∧
      (out'.val.take written'.val).map absFault = acc'.take out'.length ⦄ := by
  unfold table.record_fault
  have hmax := slice_len_le_max out
  have htot : (core.num.U128.wrapping_add total 1#u128).val = acc.length + 1 := by
    rw [u128_wadd total 1#u128 (by have h1 : (1#u128).val = 1 := rfl; omega), ht_eq]
    rfl
  by_cases hlt : written < Slice.len out
  · have hltv : written.val < out.length := by scalar_tac
    have hacc_lt : acc.length < out.length := by omega
    have hwr_eq_acc : written.val = acc.length := by omega
    have hlt_val : written.val < out.val.length := hltv
    simp only [hlt, ↓reduceIte, core.slice.Slice.get_mut, core.slice.index.Usize.get_mut, bind_ok, uncurry]
    have hget : out[written]? = some (out.val[written.val]'hlt_val) := by
      rw [Slice.getElem?_Usize_eq]
      exact List.getElem?_eq_getElem hlt_val
    rw [hget]
    simp only [lift, bind_ok, uncurry, WP.spec_ok, Slice.set_opt, Slice.length]
    have hset_val : (Slice.from (out.val.set_opt written.val (some fault))
        (by rw [List.length_set_opt]; exact out.property)).val = out.val.set written.val fault := by
      simp [set_opt_some]
    simp only [hset_val]
    have hwnext : (core.num.Usize.wrapping_add written 1#usize).val = written.val + 1 := by
      apply usize_wadd
      have h1 : (1#usize).val = 1 := rfl
      omega
    have hlen' : (out.val.set written.val fault).length = out.val.length := List.length_set
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact hlen'
    · simp only [hlen', hwnext]; omega
    · simp only [hlen', hwnext, List.length_append, List.length_singleton]; omega
    · simp only [List.length_append, List.length_singleton]; exact htot
    · simp only [hlen', hwnext]
      have htake_acc : (acc ++ [absFault fault]).take out.val.length = acc ++ [absFault fault] :=
        List.take_of_length_le (by simp; omega)
      have htake_old : acc.take out.val.length = acc := List.take_of_length_le (by omega)
      rw [htake_old] at hbuf
      rw [htake_acc]
      apply List.ext_getElem
      · simp; omega
      · intro k hk1 hk2
        simp only [List.getElem_map, List.getElem_take]
        by_cases hk : k = written.val
        · subst hk
          simp [List.getElem_set_self, hwr_eq_acc]
        · have hkl : k < written.val := by simp at hk1; omega
          have hka : k < acc.length := by omega
          have heq := congrArg (fun l => l[k]?) hbuf
          simp only [List.getElem?_map, List.getElem?_take_of_lt hkl,
            List.getElem?_eq_getElem (by omega : k < out.val.length),
            List.getElem?_eq_getElem hka, Option.map_some, Option.some.injEq] at heq
          rw [List.getElem_set_ne (Ne.symm hk), List.getElem_append_left hka]
          exact heq
  · have hge : out.length ≤ written.val := by scalar_tac
    have hwr_eq : written.val = out.length := by omega
    have hacc_ge : out.length ≤ acc.length := by omega
    simp only [hlt, ↓reduceIte, lift, bind_ok, uncurry, WP.spec_ok]
    refine ⟨trivial, hw_le, ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_singleton]; omega
    · simp only [List.length_append, List.length_singleton]; exact htot
    · rw [List.take_append_of_le_length hacc_ge]
      exact hbuf

/-- Inner loop of `collect_table_faults_prefix`: records every collision partner `j ∈ [j0, limit)`. -/
private theorem collect_faults_inner_spec (rows : Slice table.IdentifierRow)
    (out : Slice table.TableFault) (limit written : Usize) (total : U128)
    (row_i : table.IdentifierRow) (j0 : Usize) (acc : List SomeIp.TableFault)
    (hlim : limit.val ≤ rows.length)
    (hj0 : j0.val ≤ limit.val)
    (hw_le : written.val ≤ out.length)
    (hw_eq : written.val = min acc.length out.length)
    (ht_eq : total.val = acc.length)
    (hfit_target : (acc ++ ((((rows.val.take limit.val).drop j0.val).map absRow).filter
        fun y => row_i.source.val == y.1 || row_i.wire.val == y.2).map
        (fun y => (absRow row_i, some y))).length < 2 ^ 128)
    (hbuf : (out.val.take written.val).map absFault = acc.take out.length) :
    table.collect_table_faults_prefix_loop0_loop0 rows out limit written total
      row_i.source row_i.wire j0 ⦃ res =>
      let (out', written', total') := res
      let tail := ((rows.val.take limit.val).drop j0.val).map absRow
      let partners := tail.filter fun y => row_i.source.val == y.1 || row_i.wire.val == y.2
      let acc' := acc ++ partners.map (fun y => (absRow row_i, some y))
      out'.length = out.length ∧
      written'.val ≤ out'.length ∧
      written'.val = min acc'.length out'.length ∧
      total'.val = acc'.length ∧
      (out'.val.take written'.val).map absFault = acc'.take out'.length ⦄ := by
  unfold table.collect_table_faults_prefix_loop0_loop0
  let tailOf (k : Nat) : List (Nat × Nat) :=
    ((rows.val.take limit.val).drop k).map absRow
  let partnersOf (k : Nat) : List SomeIp.TableFault :=
    ((tailOf k).filter fun y => row_i.source.val == y.1 || row_i.wire.val == y.2).map
      (fun y => (absRow row_i, some y))
  let target := acc ++ partnersOf j0.val
  have htarget_lt : target.length < 2 ^ 128 := hfit_target
  let inv : (Slice table.TableFault × Usize × U128 × Usize) → Prop :=
    fun (o, w, t, j) =>
      ∃ cur : List SomeIp.TableFault,
        j.val ≤ limit.val ∧
        cur ++ partnersOf j.val = target ∧
        o.length = out.length ∧
        w.val ≤ o.length ∧
        w.val = min cur.length o.length ∧
        t.val = cur.length ∧
        (o.val.take w.val).map absFault = cur.take o.length
  apply loop.spec_decr_nat
    (measure := fun (_, _, _, j) => limit.val - j.val)
    (inv := inv)
    (post := fun res =>
      let (out', written', total') := res
      out'.length = out.length ∧
      written'.val ≤ out'.length ∧
      written'.val = min target.length out'.length ∧
      total'.val = target.length ∧
      (out'.val.take written'.val).map absFault = target.take out'.length)
    (body := fun (o, w, t, j) =>
      table.collect_table_faults_prefix_loop0_loop0.body rows limit row_i.source row_i.wire o w t j)
    (x := (out, written, total, j0))
  · rintro ⟨o, w, t, j⟩ ⟨cur, hj_le, hcur_eq, ho_len, hw, hwe, hte, hbf⟩
    unfold table.collect_table_faults_prefix_loop0_loop0.body
    by_cases hlt : j < limit
    · have hltv : j.val < limit.val := by scalar_tac
      have hj_rows : j.val < rows.length := by omega
      have hmax := slice_len_le_max rows
      have hj_next : (core.num.Usize.wrapping_add j 1#usize).val = j.val + 1 := by
        apply usize_wadd; scalar_tac
      simp only [hlt, ↓reduceIte]
      obtain ⟨row_j, hrow_j_ok, hrow_j⟩ := ok_of_spec (read_row_or_zero_spec rows j)
      rw [hrow_j_ok]; simp only [bind_ok]
      rw [dite_eq_left hj_rows] at hrow_j
      have htail_cons : tailOf j.val = absRow row_j :: tailOf (j.val + 1) := by
        simp only [tailOf]
        have hdrop : (rows.val.take limit.val).drop j.val =
            row_j :: (rows.val.take limit.val).drop (j.val + 1) := by
          have hj_take : j.val < (rows.val.take limit.val).length := by simp [Slice.length] at *; omega
          rw [List.drop_eq_getElem_cons hj_take, List.getElem_take, ← hrow_j]
        rw [hdrop, List.map_cons]
      let flt : table.TableFault :=
        { first := { source := row_i.source, wire := row_i.wire }, second := some row_j }
      have hfault_eq : absFault flt = (absRow row_i, some (absRow row_j)) := by
        cases row_i; rfl
      by_cases hs : row_i.source = row_j.source
      · have hs_val : row_i.source.val = row_j.source.val := congrArg (·.val) hs
        rw [ite_eq_left hs]
        have hcur_step : cur.length + 1 ≤ target.length := by
          have h1 := congrArg List.length hcur_eq
          simp only [List.length_append, partnersOf, htail_cons, absRow, hs_val,
            beq_self_eq_true, Bool.true_or, List.filter_cons, ↓reduceIte, List.map_cons,
            List.length_cons] at h1
          omega
        obtain ⟨⟨o1, w1, t1⟩, hr_ok, ho1, hw1, hwe1, hte1, hbf1⟩ :=
          ok_of_spec (record_fault_spec o w t flt cur hw hwe hte (by omega) hbf)
        rw [hr_ok]; simp only [bind_ok, lift, uncurry, WP.spec_ok]
        refine ⟨⟨cur ++ [absFault flt], by omega, ?_, by omega, hw1, hwe1, hte1, hbf1⟩, by omega⟩
        rw [hj_next, hfault_eq, ← hcur_eq]
        simp [partnersOf, htail_cons, absRow, hs_val, List.append_assoc]
      · have hs_val : row_i.source.val ≠ row_j.source.val := fun h => hs (UScalar.eq_of_val_eq h)
        rw [ite_eq_right hs]
        by_cases hwi : row_i.wire = row_j.wire
        · have hwi_val : row_i.wire.val = row_j.wire.val := congrArg (·.val) hwi
          rw [ite_eq_left hwi]
          have hcur_step : cur.length + 1 ≤ target.length := by
            have h1 := congrArg List.length hcur_eq
            simp only [List.length_append, partnersOf, htail_cons, absRow, hwi_val,
              beq_self_eq_true, Bool.or_true, List.filter_cons, ↓reduceIte, List.map_cons,
              List.length_cons] at h1
            omega
          obtain ⟨⟨o1, w1, t1⟩, hr_ok, ho1, hw1, hwe1, hte1, hbf1⟩ :=
            ok_of_spec (record_fault_spec o w t flt cur hw hwe hte (by omega) hbf)
          rw [hr_ok]; simp only [bind_ok, lift, uncurry, WP.spec_ok]
          refine ⟨⟨cur ++ [absFault flt], by omega, ?_, by omega, hw1, hwe1, hte1, hbf1⟩, by omega⟩
          rw [hj_next, hfault_eq, ← hcur_eq]
          simp [partnersOf, htail_cons, absRow, hwi_val, List.append_assoc]
        · have hwi_val : row_i.wire.val ≠ row_j.wire.val := fun h => hwi (UScalar.eq_of_val_eq h)
          rw [ite_eq_right hwi]
          simp only [lift, bind_ok, uncurry, WP.spec_ok]
          refine ⟨⟨cur, by omega, ?_, ho_len, hw, hwe, hte, hbf⟩, by omega⟩
          rw [hj_next, ← hcur_eq]
          simp [partnersOf, htail_cons, absRow, hs_val, hwi_val]
    · have heq : j.val = limit.val := by scalar_tac
      simp only [hlt, ↓reduceIte, WP.spec_ok]
      have hnil : partnersOf j.val = [] := by
        simp [partnersOf, tailOf, heq]
      rw [hnil, List.append_nil] at hcur_eq
      subst hcur_eq
      exact ⟨ho_len, hw, hwe, hte, hbf⟩
  · exact ⟨acc, hj0, rfl, rfl, hw_le, hw_eq, ht_eq, hbuf⟩

/-- Outer loop of `collect_table_faults_prefix`: matches `SomeIp.tableFaults` on `rows.take limit`. -/
private theorem collect_faults_outer_spec (field : ids.IdentifierField)
    (rows : Slice table.IdentifierRow) (out : Slice table.TableFault) (limit : Usize)
    (hlim : limit.val ≤ rows.length) :
    table.collect_table_faults_prefix_loop0 field rows out limit 0#usize 0#u128 0#usize ⦃ res =>
      let (out', written', total') := res
      let faults := SomeIp.tableFaults (absField field) ((rows.val.take limit.val).map absRow)
      out'.length = out.length ∧
      written'.val ≤ out'.length ∧
      written'.val = min faults.length out'.length ∧
      total'.val = faults.length ∧
      (out'.val.take written'.val).map absFault = faults.take out'.length ⦄ := by
  unfold table.collect_table_faults_prefix_loop0
  let faultsFrom (k : Nat) : List SomeIp.TableFault :=
    SomeIp.tableFaults (absField field) (((rows.val.take limit.val).drop k).map absRow)
  let allFaults := faultsFrom 0
  have hall_lt : allFaults.length < 2 ^ 128 := by
    apply tableFaults_length_lt_u128
    have hmax := slice_len_le_max rows
    have hle : (((rows.val.take limit.val).drop 0).map absRow).length ≤ rows.length := by
      simp [Slice.length]
    omega
  let inv : (Slice table.TableFault × Usize × U128 × Usize) → Prop :=
    fun (o, w, t, i) =>
      ∃ cur : List SomeIp.TableFault,
        i.val ≤ limit.val ∧
        cur ++ faultsFrom i.val = allFaults ∧
        o.length = out.length ∧
        w.val ≤ o.length ∧
        w.val = min cur.length o.length ∧
        t.val = cur.length ∧
        (o.val.take w.val).map absFault = cur.take o.length
  apply loop.spec_decr_nat
    (measure := fun (_, _, _, i) => limit.val - i.val)
    (inv := inv)
    (post := fun res =>
      let (out', written', total') := res
      out'.length = out.length ∧
      written'.val ≤ out'.length ∧
      written'.val = min allFaults.length out'.length ∧
      total'.val = allFaults.length ∧
      (out'.val.take written'.val).map absFault = allFaults.take out'.length)
    (body := fun (o, w, t, i) =>
      table.collect_table_faults_prefix_loop0.body field rows limit o w t i)
    (x := (out, 0#usize, 0#u128, 0#usize))
  · rintro ⟨o, w, t, i⟩ ⟨cur, hi_le, hcur_eq, ho_len, hw, hwe, hte, hbf⟩
    unfold table.collect_table_faults_prefix_loop0.body
    by_cases hlt : i < limit
    · have hltv : i.val < limit.val := by scalar_tac
      have hi_rows : i.val < rows.length := by omega
      have hmax := slice_len_le_max rows
      have hi_next : (core.num.Usize.wrapping_add i 1#usize).val = i.val + 1 := by
        apply usize_wadd; scalar_tac
      simp only [hlt, ↓reduceIte]
      obtain ⟨row_i, hrow_i_ok, hrow_i⟩ := ok_of_spec (read_row_or_zero_spec rows i)
      rw [hrow_i_ok]; simp only [bind_ok]
      rw [dite_eq_left hi_rows] at hrow_i
      obtain ⟨bs, hbs, hbs_eq⟩ := is_source_valid_refines field row_i.source
      rw [hbs]; simp only [bind_ok]
      have hstep_faults : faultsFrom i.val =
          (if SomeIp.sourceDomain (absField field) row_i.source.val &&
              SomeIp.wireDomain (absField field) row_i.wire.val
           then [] else [(absRow row_i, none)]) ++
          ((((rows.val.take limit.val).drop (i.val + 1)).map absRow).filter
              fun y => row_i.source.val == y.1 || row_i.wire.val == y.2).map
            (fun y => (absRow row_i, some y)) ++
          faultsFrom (i.val + 1) := by
        simp only [faultsFrom]
        have hdrop : (rows.val.take limit.val).drop i.val =
            row_i :: (rows.val.take limit.val).drop (i.val + 1) := by
          have hi_take : i.val < (rows.val.take limit.val).length := by simp [Slice.length] at *; omega
          rw [List.drop_eq_getElem_cons hi_take, List.getElem_take, ← hrow_i]
        rw [hdrop, List.map_cons, SomeIp.tableFaults]
        rfl
      cases bs with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hstep_len : cur.length + 1 +
            ((((rows.val.take limit.val).drop (i.val + 1)).map absRow).filter
              (fun y => row_i.source.val == y.1 || row_i.wire.val == y.2)).length ≤ allFaults.length := by
          have h1 := congrArg List.length hcur_eq
          rw [hstep_faults, ← hbs_eq] at h1
          simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.length_append,
            List.length_singleton, List.length_map] at h1
          omega
        obtain ⟨⟨o1, w1, t1⟩, hr1_ok, ho1, hw1, hwe1, hte1, hbf1⟩ :=
          ok_of_spec (record_fault_spec o w t { first := row_i, second := none } cur hw hwe hte (by omega) hbf)
        rw [hr1_ok]; simp only [bind_ok, lift, uncurry]
        obtain ⟨⟨o2, w2, t2⟩, hr2_ok, ho2, hw2, hwe2, hte2, hbf2⟩ :=
          ok_of_spec (collect_faults_inner_spec rows o1 limit w1 t1 row_i
            (core.num.Usize.wrapping_add i 1#usize)
            (cur ++ [absFault { first := row_i, second := none }])
            hlim (by omega) hw1 hwe1 hte1
            (by rw [hi_next]; simp only [List.length_append, List.length_singleton, List.length_map]; omega) hbf1)
        rw [hr2_ok]; simp only [bind_ok, uncurry, WP.spec_ok]
        refine ⟨⟨_, by omega, ?_, by omega, hw2, hwe2, hte2, hbf2⟩, by omega⟩
        rw [hi_next, ← hcur_eq, hstep_faults, ← hbs_eq]
        simp [absFault, List.append_assoc]
      | true =>
        simp only [↓reduceIte]
        obtain ⟨bw, hbw, hbw_eq⟩ := is_wire_valid_refines field row_i.wire
        rw [hbw]; simp only [bind_ok]
        cases bw with
        | true =>
          simp only [↓reduceIte, lift, bind_ok, uncurry]
          have hstep_len : cur.length +
              ((((rows.val.take limit.val).drop (i.val + 1)).map absRow).filter
                (fun y => row_i.source.val == y.1 || row_i.wire.val == y.2)).length ≤ allFaults.length := by
            have h1 := congrArg List.length hcur_eq
            rw [hstep_faults, ← hbs_eq, ← hbw_eq] at h1
            simp only [Bool.and_self, ↓reduceIte, List.length_append, List.length_nil,
              List.length_map] at h1
            omega
          obtain ⟨⟨o2, w2, t2⟩, hr2_ok, ho2, hw2, hwe2, hte2, hbf2⟩ :=
            ok_of_spec (collect_faults_inner_spec rows o limit w t row_i
              (core.num.Usize.wrapping_add i 1#usize) cur
              hlim (by omega) hw hwe hte
              (by rw [hi_next]; simp only [List.length_append, List.length_map]; omega) hbf)
          rw [hr2_ok]; simp only [bind_ok, uncurry, WP.spec_ok]
          refine ⟨⟨_, by omega, ?_, by omega, hw2, hwe2, hte2, hbf2⟩, by omega⟩
          rw [hi_next, ← hcur_eq, hstep_faults, ← hbs_eq, ← hbw_eq]
          simp [List.append_assoc]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hstep_len : cur.length + 1 +
              ((((rows.val.take limit.val).drop (i.val + 1)).map absRow).filter
                (fun y => row_i.source.val == y.1 || row_i.wire.val == y.2)).length ≤ allFaults.length := by
            have h1 := congrArg List.length hcur_eq
            rw [hstep_faults, ← hbs_eq, ← hbw_eq] at h1
            simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, List.length_append,
              List.length_singleton, List.length_map] at h1
            omega
          obtain ⟨⟨o1, w1, t1⟩, hr1_ok, ho1, hw1, hwe1, hte1, hbf1⟩ :=
            ok_of_spec (record_fault_spec o w t { first := row_i, second := none } cur hw hwe hte (by omega) hbf)
          rw [hr1_ok]; simp only [bind_ok, lift, uncurry]
          obtain ⟨⟨o2, w2, t2⟩, hr2_ok, ho2, hw2, hwe2, hte2, hbf2⟩ :=
            ok_of_spec (collect_faults_inner_spec rows o1 limit w1 t1 row_i
              (core.num.Usize.wrapping_add i 1#usize)
              (cur ++ [absFault { first := row_i, second := none }])
              hlim (by omega) hw1 hwe1 hte1
              (by rw [hi_next]; simp only [List.length_append, List.length_singleton, List.length_map]; omega) hbf1)
          rw [hr2_ok]; simp only [bind_ok, uncurry, WP.spec_ok]
          refine ⟨⟨_, by omega, ?_, by omega, hw2, hwe2, hte2, hbf2⟩, by omega⟩
          rw [hi_next, ← hcur_eq, hstep_faults, ← hbs_eq, ← hbw_eq]
          simp [absFault, List.append_assoc]
    · have heq : i.val = limit.val := by scalar_tac
      simp only [hlt, ↓reduceIte, WP.spec_ok]
      have hnil : faultsFrom i.val = [] := by
        simp [faultsFrom, heq, SomeIp.tableFaults]
      rw [hnil, List.append_nil] at hcur_eq
      subst hcur_eq
      exact ⟨ho_len, hw, hwe, hte, hbf⟩
  · exact ⟨[], Nat.zero_le _, rfl, rfl, Nat.zero_le _, by simp, by simp, by simp⟩

theorem collect_table_faults_prefix_spec (field : ids.IdentifierField)
    (rows : Slice table.IdentifierRow) (len : Usize) (out : Slice table.TableFault) :
    table.collect_table_faults_prefix field rows len out ⦃ res =>
      let (summary, out') := res
      let limit := min len.val rows.length
      let faults := SomeIp.tableFaults (absField field) ((rows.val.take limit).map absRow)
      out'.length = out.length ∧
      summary.written.val ≤ out'.length ∧
      summary.written.val = min faults.length out'.length ∧
      summary.total.val = faults.length ∧
      (out'.val.take summary.written.val).map absFault = faults.take out'.length ⦄ := by
  unfold table.collect_table_faults_prefix
  by_cases hle : len ≤ Slice.len rows
  · have hlev : len.val ≤ rows.length := by scalar_tac
    simp only [hle, ↓reduceIte, bind_ok]
    obtain ⟨⟨o1, w1, t1⟩, hr_ok, ho1, hw1, hwe1, hte1, hbf1⟩ :=
      ok_of_spec (collect_faults_outer_spec field rows out len hlev)
    rw [hr_ok]; simp only [bind_ok, uncurry, WP.spec_ok, Nat.min_eq_left hlev]
    exact ⟨ho1, hw1, hwe1, hte1, hbf1⟩
  · have hgtv : rows.length ≤ len.val := by scalar_tac
    simp only [hle, ↓reduceIte, bind_ok]
    obtain ⟨⟨o1, w1, t1⟩, hr_ok, ho1, hw1, hwe1, hte1, hbf1⟩ :=
      ok_of_spec (collect_faults_outer_spec field rows out (Slice.len rows) (Nat.le_refl _))
    rw [hr_ok]; simp only [bind_ok, uncurry, WP.spec_ok, Nat.min_eq_right hgtv]
    exact ⟨ho1, hw1, hwe1, hte1, hbf1⟩

/-- `table::collect_table_faults` produces the exact fault stream and exact unclipped `u128`
    fault total of `SomeIp.tableFaults` on both 32-bit and 64-bit targets. -/
theorem collect_table_faults_refines (field : ids.IdentifierField)
    (rows : Slice table.IdentifierRow) (out : Slice table.TableFault) :
    ∃ r, table.collect_table_faults field rows out = ok r ∧
      let (summary, out') := r
      let faults := SomeIp.tableFaults (absField field) (absRows rows)
      out'.length = out.length ∧
      summary.written.val = min faults.length out'.length ∧
      summary.total.val = faults.length ∧
      (out'.val.take summary.written.val).map absFault = faults.take out'.length := by
  unfold table.collect_table_faults
  obtain ⟨⟨summary, out'⟩, hr_ok, ho, _, hwe, hte, hbf⟩ :=
    ok_of_spec (collect_table_faults_prefix_spec field rows (Slice.len rows) out)
  rw [hr_ok]
  refine ⟨(summary, out'), rfl, ?_⟩
  have htake : rows.val.take (min (Slice.len rows).val rows.length) = rows.val := by
    have : (Slice.len rows).val = rows.val.length := rfl
    have hl : rows.length = rows.val.length := rfl
    rw [this, hl, Nat.min_self, List.take_length]
  rw [htake] at hwe hte hbf
  exact ⟨ho, hwe, hte, hbf⟩

private theorem eraseDupsBy_loop_append_singleton (xs acc : List Nat) (x : Nat) :
    List.eraseDupsBy.loop (· == ·) (xs ++ [x]) acc =
      if x ∈ xs ∨ x ∈ acc then List.eraseDupsBy.loop (· == ·) xs acc
      else List.eraseDupsBy.loop (· == ·) xs acc ++ [x] := by
  induction xs generalizing acc with
  | nil =>
    simp only [List.nil_append, List.eraseDupsBy.loop, List.not_mem_nil, false_or]
    have hmem : acc.any (fun b => x == b) = decide (x ∈ acc) := by
      by_cases hx : x ∈ acc
      · rw [decide_eq_true hx, List.any_eq_true]
        exact ⟨x, hx, by simp⟩
      · rw [decide_eq_false hx]
        rw [Bool.eq_false_iff]; intro h
        rw [List.any_eq_true] at h
        rcases h with ⟨b, hb, heq⟩
        simp only [beq_iff_eq] at heq
        subst heq; exact hx hb
    rw [hmem]
    by_cases hx : x ∈ acc
    · simp [hx]
    · simp [hx, List.reverse_cons]
  | cons y ys ih =>
    simp only [List.cons_append, List.eraseDupsBy.loop]
    have hmem : acc.any (fun b => y == b) = decide (y ∈ acc) := by
      by_cases hy : y ∈ acc
      · rw [decide_eq_true hy, List.any_eq_true]
        exact ⟨y, hy, by simp⟩
      · rw [decide_eq_false hy]
        rw [Bool.eq_false_iff]; intro h
        rw [List.any_eq_true] at h
        rcases h with ⟨b, hb, heq⟩
        simp only [beq_iff_eq] at heq
        subst heq; exact hy hb
    rw [hmem]
    by_cases hy : y ∈ acc
    · simp only [hy, decide_true]
      rw [ih acc]
      have hiff : (x ∈ y :: ys ∨ x ∈ acc) ↔ (x ∈ ys ∨ x ∈ acc) := by
        simp only [List.mem_cons]
        constructor
        · rintro ((rfl | h) | h)
          · exact Or.inr hy
          · exact Or.inl h
          · exact Or.inr h
        · rintro (h | h)
          · exact Or.inl (Or.inr h)
          · exact Or.inr h
      by_cases hcond : x ∈ ys ∨ x ∈ acc
      · have hc2 : x ∈ y :: ys ∨ x ∈ acc := hiff.mpr hcond
        rw [ite_eq_left hcond, ite_eq_left hc2]
      · have hc2 : ¬ (x ∈ y :: ys ∨ x ∈ acc) := fun h => hcond (hiff.mp h)
        rw [ite_eq_right hcond, ite_eq_right hc2]
    · simp only [hy, decide_false]
      rw [ih (y :: acc)]
      have hiff : (x ∈ y :: ys ∨ x ∈ acc) ↔ (x ∈ ys ∨ x ∈ y :: acc) := by
        simp only [List.mem_cons]; tauto
      by_cases hcond : x ∈ ys ∨ x ∈ y :: acc
      · have hc2 : x ∈ y :: ys ∨ x ∈ acc := hiff.mpr hcond
        rw [ite_eq_left hcond, ite_eq_left hc2]
      · have hc2 : ¬ (x ∈ y :: ys ∨ x ∈ acc) := fun h => hcond (hiff.mp h)
        rw [ite_eq_right hcond, ite_eq_right hc2]

private theorem eraseDups_append_singleton (xs : List Nat) (x : Nat) :
    (xs ++ [x]).eraseDups = if x ∈ xs then xs.eraseDups else xs.eraseDups ++ [x] := by
  simpa [List.eraseDups, List.eraseDupsBy] using eraseDupsBy_loop_append_singleton xs [] x

private theorem eraseDups_length_le (xs : List Nat) : xs.eraseDups.length ≤ xs.length := by
  induction xs using List.reverseRecOn with
  | nil => simp [List.eraseDups, List.eraseDupsBy, List.eraseDupsBy.loop]
  | append_singleton xs x ih =>
    rw [eraseDups_append_singleton]
    split <;> simp <;> omega

private theorem direct_seen_before_spec (direct : Slice U16) (end_idx : Usize) (target : U16)
    (hend : end_idx.val ≤ direct.length) :
    table.direct_seen_before direct end_idx target ⦃ b =>
      b = decide (target.val ∈ (direct.val.take end_idx.val).map (·.val)) ⦄ := by
  unfold table.direct_seen_before table.direct_seen_before_loop
  let inv : Usize → Prop := fun prev =>
    prev.val ≤ end_idx.val ∧
    target.val ∉ (direct.val.take prev.val).map (·.val)
  apply loop.spec_decr_nat
    (measure := fun prev => end_idx.val - prev.val)
    (inv := inv)
    (post := fun b => b = decide (target.val ∈ (direct.val.take end_idx.val).map (·.val)))
    (body := fun prev => table.direct_seen_before_loop.body direct end_idx target prev)
    (x := 0#usize)
  · intro prev ⟨hprev_le, hnot⟩
    unfold table.direct_seen_before_loop.body
    by_cases hlt : prev < end_idx
    · have hltv : prev.val < end_idx.val := by scalar_tac
      have hlt_dir : prev.val < direct.length := by omega
      have hmax := slice_len_le_max direct
      have hnext : (core.num.Usize.wrapping_add prev 1#usize).val = prev.val + 1 := by
        apply usize_wadd; scalar_tac
      simp only [hlt, ↓reduceIte]
      obtain ⟨v, hv_ok, hv⟩ := ok_of_spec (read_u16_or_zero_spec direct prev)
      rw [hv_ok]; simp only [bind_ok]
      rw [dite_eq_left hlt_dir] at hv
      by_cases heq : v = target
      · simp only [heq, ↓reduceIte, WP.spec_ok]
        have hmem : target.val ∈ (direct.val.take end_idx.val).map (·.val) := by
          rw [List.mem_map]
          refine ⟨direct.val[prev.val]'hlt_dir, ?_, by rw [← hv, heq]⟩
          have : (direct.val.take end_idx.val)[prev.val]'(by simp [Slice.length] at *; omega) =
              direct.val[prev.val]'hlt_dir := List.getElem_take
          rw [← this]
          exact List.getElem_mem _
        rw [decide_eq_true hmem]
      · simp only [heq, ↓reduceIte, lift, bind_ok, WP.spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        rw [hnext, List.take_succ_eq_append_getElem hlt_dir, List.map_append, List.map_singleton]
        intro hmem
        simp only [List.mem_append, List.mem_singleton] at hmem
        rcases hmem with h1 | h2
        · exact hnot h1
        · apply heq; rw [hv]; exact UScalar.eq_of_val_eq h2.symm
    · have heq : prev.val = end_idx.val := by scalar_tac
      simp only [hlt, ↓reduceIte, WP.spec_ok]
      rw [← heq, decide_eq_false hnot]
  · exact ⟨Nat.zero_le _, by simp⟩

private theorem count_unique_direct_spec (direct : Slice U16) :
    table.count_unique_direct direct ⦃ u =>
      u.val = (direct.val.map (·.val)).eraseDups.length ⦄ := by
  unfold table.count_unique_direct table.count_unique_direct_loop
  let inv : (Usize × Usize) → Prop := fun (unique, idx) =>
    idx.val ≤ direct.length ∧
    unique.val = ((direct.val.take idx.val).map (·.val)).eraseDups.length
  apply loop.spec_decr_nat
    (measure := fun (_, idx) => direct.length - idx.val)
    (inv := inv)
    (post := fun u => u.val = (direct.val.map (·.val)).eraseDups.length)
    (body := fun (u, i) => table.count_unique_direct_loop.body direct u i)
    (x := (0#usize, 0#usize))
  · rintro ⟨unique, idx⟩ ⟨hidx_le, hu_eq⟩
    unfold table.count_unique_direct_loop.body
    by_cases hlt : idx < Slice.len direct
    · have hltv : idx.val < direct.length := by scalar_tac
      have hmax := slice_len_le_max direct
      have hnext : (core.num.Usize.wrapping_add idx 1#usize).val = idx.val + 1 := by
        apply usize_wadd; scalar_tac
      simp only [hlt, ↓reduceIte]
      obtain ⟨cur, hcur_ok, hcur⟩ := ok_of_spec (read_u16_or_zero_spec direct idx)
      rw [hcur_ok]; simp only [bind_ok]
      rw [dite_eq_left hltv] at hcur
      obtain ⟨seen, hseen_ok, hseen⟩ := ok_of_spec (direct_seen_before_spec direct idx cur (by omega))
      rw [hseen_ok]; simp only [bind_ok]
      have htake_next : (direct.val.take (idx.val + 1)).map (·.val) =
          (direct.val.take idx.val).map (·.val) ++ [cur.val] := by
        rw [List.take_succ_eq_append_getElem hltv, List.map_append, List.map_singleton, hcur]
      have hle_idx : unique.val ≤ idx.val := by
        rw [hu_eq]
        have := eraseDups_length_le ((direct.val.take idx.val).map (·.val))
        simp [Slice.length] at *; omega
      cases seen with
      | true =>
        simp only [↓reduceIte, lift, bind_ok, WP.spec_ok]
        have hmem : cur.val ∈ (direct.val.take idx.val).map (·.val) := by
          simpa using hseen.symm
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        rw [hnext, htake_next, eraseDups_append_singleton, ite_eq_left hmem, hu_eq]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, lift, bind_ok, WP.spec_ok]
        have hnot : cur.val ∉ (direct.val.take idx.val).map (·.val) := by
          simpa using hseen.symm
        have hunext : (core.num.Usize.wrapping_add unique 1#usize).val = unique.val + 1 := by
          apply usize_wadd; scalar_tac
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        rw [hnext, hunext, htake_next, eraseDups_append_singleton, ite_eq_right hnot,
          List.length_append, List.length_singleton, hu_eq]
    · have heq : idx.val = direct.length := by scalar_tac
      simp only [hlt, ↓reduceIte, WP.spec_ok]
      rw [hu_eq, heq, List.take_length]
  · exact ⟨Nat.zero_le _, by simp [List.eraseDups, List.eraseDupsBy, List.eraseDupsBy.loop]⟩

private theorem try_from_parts_loop0_spec {N : Usize} (exceptions : Slice (U16 × U16))
    (rows0 : Array table.IdentifierRow N) (hfit : exceptions.length ≤ N.val) :
    table.IdentifierTable.impl.try_from_parts_loop0 exceptions rows0 0#usize 0#usize ⦃ res =>
      res.2.val = exceptions.length ∧
      (res.1.val.take exceptions.length).map absRow =
        exceptions.val.map (fun p => (p.1.val, p.2.val)) ⦄ := by
  unfold table.IdentifierTable.impl.try_from_parts_loop0
  let inv : (Array table.IdentifierRow N × Usize × Usize) → Prop := fun (rs, out_idx, ex_idx) =>
    ex_idx.val ≤ exceptions.length ∧
    out_idx.val = ex_idx.val ∧
    (rs.val.take ex_idx.val).map absRow =
      (exceptions.val.take ex_idx.val).map (fun p => (p.1.val, p.2.val))
  apply loop.spec_decr_nat
    (measure := fun (_, _, ex_idx) => exceptions.length - ex_idx.val)
    (inv := inv)
    (post := fun res =>
      res.2.val = exceptions.length ∧
      (res.1.val.take exceptions.length).map absRow =
        exceptions.val.map (fun p => (p.1.val, p.2.val)))
    (body := fun (rs, o, e) => table.IdentifierTable.impl.try_from_parts_loop0.body exceptions rs o e)
    (x := (rows0, 0#usize, 0#usize))
  · rintro ⟨rs, out_idx, ex_idx⟩ ⟨hex_le, hout_eq, hpref⟩
    unfold table.IdentifierTable.impl.try_from_parts_loop0.body
    by_cases hlt : ex_idx < Slice.len exceptions
    · have hltv : ex_idx.val < exceptions.length := by scalar_tac
      have hmax := slice_len_le_max exceptions
      have hnext_ex : (core.num.Usize.wrapping_add ex_idx 1#usize).val = ex_idx.val + 1 := by
        apply usize_wadd; scalar_tac
      have hnext_out : (core.num.Usize.wrapping_add out_idx 1#usize).val = out_idx.val + 1 := by
        apply usize_wadd; scalar_tac
      simp only [hlt, ↓reduceIte]
      obtain ⟨⟨p1, p2⟩, hp_ok, hp⟩ := ok_of_spec (read_pair_or_zero_spec exceptions ex_idx)
      rw [hp_ok]; simp only [bind_ok, uncurry]
      rw [dite_eq_left hltv] at hp
      obtain ⟨⟨_, rs1⟩, hrs1_ok, _, hrs1⟩ :=
        ok_of_spec (write_row_array_spec rs out_idx { source := p1, wire := p2 })
      rw [hrs1_ok]; simp only [bind_ok, lift, uncurry, WP.spec_ok]
      rw [ite_eq_left (by omega : out_idx.val < N.val)] at hrs1
      refine ⟨⟨by omega, by omega, ?_⟩, by omega⟩
      rw [hnext_ex]
      have hlen_rs1 : rs1.val.length = N.val := rs1.property
      apply List.ext_getElem
      · simp [hlen_rs1, Slice.length] at *; omega
      · intro k hk1 hk2
        simp only [List.getElem_map, List.getElem_take]
        by_cases hk : k = ex_idx.val
        · subst hk
          have hp1 : p1 = (exceptions.val[ex_idx.val]'hltv).1 := congrArg Prod.fst hp
          have hp2 : p2 = (exceptions.val[ex_idx.val]'hltv).2 := congrArg Prod.snd hp
          simp [hrs1, hout_eq, hp1, hp2, absRow]
        · have hkl : k < ex_idx.val := by simp at hk1; omega
          have hne : out_idx.val ≠ k := by omega
          have heq := congrArg (fun l => l[k]?) hpref
          simp only [List.getElem?_map, List.getElem?_take_of_lt hkl,
            List.getElem?_eq_getElem (by rw [rs.property]; omega : k < rs.val.length),
            List.getElem?_eq_getElem (by simp [Slice.length] at *; omega : k < exceptions.val.length),
            Option.map_some, Option.some.injEq] at heq
          simp only [hrs1, List.getElem_set_ne hne]
          exact heq
    · have heq : ex_idx.val = exceptions.length := by scalar_tac
      simp only [hlt, ↓reduceIte, WP.spec_ok]
      rw [heq] at hout_eq hpref
      rw [List.take_length] at hpref
      exact ⟨hout_eq, hpref⟩
  · exact ⟨Nat.zero_le _, rfl, by simp⟩

private theorem try_from_parts_loop1_spec {N : Usize} (direct : Slice U16)
    (rows1 : Array table.IdentifierRow N) (out0 : Usize) (base : List (Nat × Nat))
    (hbase_len : base.length = out0.val)
    (hbase : (rows1.val.take out0.val).map absRow = base)
    (hfit : out0.val + (direct.val.map (·.val)).eraseDups.length ≤ N.val) :
    table.IdentifierTable.impl.try_from_parts_loop1 direct rows1 out0 0#usize ⦃ res =>
      res.2.val = out0.val + (direct.val.map (·.val)).eraseDups.length ∧
      (res.1.val.take res.2.val).map absRow =
        base ++ (direct.val.map (·.val)).eraseDups.map (fun x => (x, x)) ⦄ := by
  unfold table.IdentifierTable.impl.try_from_parts_loop1
  let inv : (Array table.IdentifierRow N × Usize × Usize) → Prop := fun (rs, out_idx, dir_idx) =>
    dir_idx.val ≤ direct.length ∧
    out_idx.val = out0.val + ((direct.val.take dir_idx.val).map (·.val)).eraseDups.length ∧
    (rs.val.take out_idx.val).map absRow =
      base ++ ((direct.val.take dir_idx.val).map (·.val)).eraseDups.map (fun x => (x, x))
  apply loop.spec_decr_nat
    (measure := fun (_, _, dir_idx) => direct.length - dir_idx.val)
    (inv := inv)
    (post := fun res =>
      res.2.val = out0.val + (direct.val.map (·.val)).eraseDups.length ∧
      (res.1.val.take res.2.val).map absRow =
        base ++ (direct.val.map (·.val)).eraseDups.map (fun x => (x, x)))
    (body := fun (rs, o, d) => table.IdentifierTable.impl.try_from_parts_loop1.body direct rs o d)
    (x := (rows1, out0, 0#usize))
  · rintro ⟨rs, out_idx, dir_idx⟩ ⟨hdir_le, hout_eq, hpref⟩
    unfold table.IdentifierTable.impl.try_from_parts_loop1.body
    by_cases hlt : dir_idx < Slice.len direct
    · have hltv : dir_idx.val < direct.length := by scalar_tac
      have hmax_dir := slice_len_le_max direct
      have hnext_dir : (core.num.Usize.wrapping_add dir_idx 1#usize).val = dir_idx.val + 1 := by
        apply usize_wadd; scalar_tac
      simp only [hlt, ↓reduceIte]
      obtain ⟨val, hval_ok, hval⟩ := ok_of_spec (read_u16_or_zero_spec direct dir_idx)
      rw [hval_ok]; simp only [bind_ok]
      rw [dite_eq_left hltv] at hval
      obtain ⟨seen, hseen_ok, hseen⟩ :=
        ok_of_spec (direct_seen_before_spec direct dir_idx val (by omega))
      rw [hseen_ok]; simp only [bind_ok]
      have htake_next : (direct.val.take (dir_idx.val + 1)).map (·.val) =
          (direct.val.take dir_idx.val).map (·.val) ++ [val.val] := by
        rw [List.take_succ_eq_append_getElem hltv, List.map_append, List.map_singleton, hval]
      cases seen with
      | true =>
        simp only [↓reduceIte, lift, bind_ok, uncurry, WP.spec_ok]
        have hmem : val.val ∈ (direct.val.take dir_idx.val).map (·.val) := by
          simpa using hseen.symm
        refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
        · rw [hnext_dir, htake_next, eraseDups_append_singleton, ite_eq_left hmem, hout_eq]
        · rw [hnext_dir, htake_next, eraseDups_append_singleton, ite_eq_left hmem, hpref]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hnot : val.val ∉ (direct.val.take dir_idx.val).map (·.val) := by
          simpa using hseen.symm
        have hmono : ((direct.val.take (dir_idx.val + 1)).map (·.val)).eraseDups.length ≤
            (direct.val.map (·.val)).eraseDups.length := by
          have hstep : ∀ k, k < direct.length →
              ((direct.val.take k).map (·.val)).eraseDups.length ≤
              ((direct.val.take (k + 1)).map (·.val)).eraseDups.length := by
            intro k hk
            rw [List.take_succ_eq_append_getElem hk, List.map_append, List.map_singleton,
              eraseDups_append_singleton]
            split <;> simp
          have hchain : ∀ d, (dir_idx.val + 1) + d ≤ direct.length →
              ((direct.val.take (dir_idx.val + 1)).map (·.val)).eraseDups.length ≤
              ((direct.val.take ((dir_idx.val + 1) + d)).map (·.val)).eraseDups.length := by
            intro d
            induction d with
            | zero => intro _; simp
            | succ d ih =>
              intro hd
              have h1 := ih (by omega)
              have h2 := hstep ((dir_idx.val + 1) + d) (by omega)
              have hassoc : (dir_idx.val + 1) + (d + 1) = ((dir_idx.val + 1) + d) + 1 := by omega
              rw [hassoc]
              omega
          have hc := hchain (direct.length - (dir_idx.val + 1)) (by omega)
          have hadd : (dir_idx.val + 1) + (direct.length - (dir_idx.val + 1)) = direct.length := by omega
          rw [hadd, List.take_length] at hc
          exact hc
        have hlen_step : ((direct.val.take (dir_idx.val + 1)).map (·.val)).eraseDups.length =
            ((direct.val.take dir_idx.val).map (·.val)).eraseDups.length + 1 := by
          rw [htake_next, eraseDups_append_singleton, ite_eq_right hnot, List.length_append, List.length_singleton]
        have hout_lt_N : out_idx.val < N.val := by omega
        have hN_le_max : N.val ≤ Usize.max := by scalar_tac
        have hnext_out : (core.num.Usize.wrapping_add out_idx 1#usize).val = out_idx.val + 1 := by
          apply usize_wadd; scalar_tac
        obtain ⟨⟨_, rs2⟩, hrs2_ok, _, hrs2⟩ :=
          ok_of_spec (write_row_array_spec rs out_idx { source := val, wire := val })
        rw [hrs2_ok]; simp only [bind_ok, lift, uncurry, WP.spec_ok]
        rw [ite_eq_left hout_lt_N] at hrs2
        refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
        · rw [hnext_dir, hnext_out, hlen_step, hout_eq]; omega
        · rw [hnext_dir, hnext_out, htake_next, eraseDups_append_singleton, ite_eq_right hnot,
            List.map_append, List.map_singleton, ← List.append_assoc]
          have hlen_rs2 : rs2.val.length = N.val := rs2.property
          apply List.ext_getElem
          · simp only [List.length_map, List.length_take, List.length_append, List.length_singleton,
              hlen_rs2, hbase_len]
            omega
          · intro k hk1 hk2
            simp only [List.getElem_map, List.getElem_take]
            by_cases hk : k = out_idx.val
            · subst hk
              have hleft_len : (base ++ ((direct.val.take dir_idx.val).map (·.val)).eraseDups.map
                  (fun x => (x, x))).length = out_idx.val := by
                simp [hbase_len, hout_eq]
              simp only [hrs2, List.getElem_set_self, List.getElem_append_right (by omega :
                (base ++ ((direct.val.take dir_idx.val).map (·.val)).eraseDups.map (fun x => (x, x))).length ≤ out_idx.val),
                hleft_len, Nat.sub_self, List.getElem_singleton, absRow]
            · have hkl : k < out_idx.val := by simp [hlen_rs2] at hk1; omega
              have hleft_len : (base ++ ((direct.val.take dir_idx.val).map (·.val)).eraseDups.map
                  (fun x => (x, x))).length = out_idx.val := by
                simp [hbase_len, hout_eq]
              have heq := congrArg (fun l => l[k]?) hpref
              simp only [List.getElem?_map, List.getElem?_take_of_lt hkl,
                List.getElem?_eq_getElem (by rw [rs.property]; omega : k < rs.val.length),
                List.getElem?_eq_getElem (by omega : k < (base ++ ((direct.val.take dir_idx.val).map (·.val)).eraseDups.map (fun x => (x, x))).length),
                Option.map_some, Option.some.injEq] at heq
              simp only [hrs2, List.getElem_set_ne (Ne.symm hk),
                List.getElem_append_left (by omega : k < (base ++ ((direct.val.take dir_idx.val).map (·.val)).eraseDups.map (fun x => (x, x))).length)]
              exact heq
    · have heq : dir_idx.val = direct.length := by scalar_tac
      simp only [hlt, ↓reduceIte, WP.spec_ok]
      rw [heq, List.take_length] at hout_eq hpref
      exact ⟨hout_eq, hpref⟩
  · exact ⟨Nat.zero_le _, by simp [List.eraseDups, List.eraseDupsBy, List.eraseDupsBy.loop],
      by simpa [List.eraseDups, List.eraseDupsBy, List.eraseDupsBy.loop] using hbase⟩

/-- `table::IdentifierTable::try_from_parts` refines `SomeIp.Table.rows` and `SomeIp.conflict`:
    builds the exact merged row list, checks capacity `≤ N`, reports the exact first conflict and
    exact unclipped `u128` fault total if any fault exists, and guarantees `TableWf` on `Ok`. -/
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
              needed.val = min Usize.max specTbl.rows.length)
            (fun f first total_faults =>
              f = field ∧ specTbl.rows.length ≤ N.val ∧
              SomeIp.conflict (absField field) specTbl.rows = some (absFault first) ∧
              total_faults.val = (SomeIp.tableFaults (absField field) specTbl.rows).length)) := by
  let specTbl : SomeIp.Table :=
    { field := absField field
      direct := direct.val.map (·.val)
      exceptions := exceptions.val.map (fun p => (p.1.val, p.2.val)) }
  have hspec_len : ({ field := absField field
                      direct := direct.val.map (·.val)
                      exceptions := exceptions.val.map (fun p => (p.1.val, p.2.val)) } : SomeIp.Table).rows.length =
      exceptions.length + (direct.val.map (·.val)).eraseDups.length := by
    simp [SomeIp.Table.rows, Slice.length]
  unfold table.IdentifierTable.impl.try_from_parts
  obtain ⟨ud, hud_ok, hud⟩ := ok_of_spec (count_unique_direct_spec direct)
  rw [hud_ok]; simp only [bind_ok, lift]
  have hchk := Usize.checked_add_bv_spec (Slice.len exceptions) ud
  have hexlen : (Slice.len exceptions).val = exceptions.length := rfl
  cases hadd : Usize.checked_add (Slice.len exceptions) ud with
  | none =>
    rw [hadd] at hchk
    have hov : exceptions.length + ud.val > Usize.max := by rw [hexlen] at hchk; omega
    have hN : N.val ≤ Usize.max := by scalar_tac
    refine ⟨_, rfl, rfl, rfl, by omega, ?_⟩
    rw [usize_sadd_val, hexlen, hud, hspec_len]
  | some total =>
    rw [hadd] at hchk
    have htot : total.val = exceptions.length + ud.val := by rw [hexlen] at hchk; omega
    by_cases hgt : total > N
    · simp only [hgt, ↓reduceIte]
      have : total.val > N.val := by scalar_tac
      have hmax : total.val ≤ Usize.max := by scalar_tac
      exact ⟨_, rfl, rfl, rfl, by omega, by omega⟩
    · have hfit : exceptions.length + (direct.val.map (·.val)).eraseDups.length ≤ N.val := by
        have : total.val ≤ N.val := by scalar_tac
        omega
      simp only [hgt, ↓reduceIte]
      obtain ⟨⟨rows1, out_idx⟩, hl0_ok, hout0, hbase⟩ :=
        ok_of_spec (try_from_parts_loop0_spec exceptions (Array.repeat N table.IdentifierRow.impl.ZERO) (by omega))
      dsimp only at hout0 hbase
      rw [hl0_ok]; simp only [bind_ok, uncurry]
      obtain ⟨⟨rows2, out_idx1⟩, hl1_ok, hout1, hrows2⟩ :=
        ok_of_spec (try_from_parts_loop1_spec direct rows1 out_idx
          (exceptions.val.map (fun p => (p.1.val, p.2.val))) (by simp [Slice.length, hout0])
          (by rw [hout0]; exact hbase) (by omega))
      dsimp only at hout1 hrows2
      rw [hl1_ok]; simp only [bind_ok, uncurry]
      obtain ⟨⟨summary, s2⟩, hcf_ok, hs2_len, hw_le, hw_eq, ht_eq, hbf⟩ :=
        ok_of_spec (collect_table_faults_prefix_spec field (Array.to_slice rows2) out_idx1
          (Array.to_slice_mut (Array.repeat 1#usize { first := table.IdentifierRow.impl.ZERO, second := none })).1)
      rw [hcf_ok]; simp only [bind_ok, uncurry]
      have hout1_le : out_idx1.val ≤ (Array.to_slice rows2).length := by
        simp [Array.to_slice, Slice.length, rows2.property]; omega
      have hmin_eq : min out_idx1.val (Array.to_slice rows2).length = out_idx1.val :=
        Nat.min_eq_left hout1_le
      have hrows_eq : ((Array.to_slice rows2).val.take (min out_idx1.val (Array.to_slice rows2).length)).map absRow =
          specTbl.rows := by
        rw [hmin_eq]
        simpa [Array.to_slice, specTbl, SomeIp.Table.rows] using hrows2
      rw [hrows_eq] at hw_eq ht_eq hbf
      have hs2_len1 : s2.length = 1 := by
        simpa [Array.to_slice_mut, Array.to_slice, Slice.length, Array.repeat] using hs2_len
      by_cases hfaults : summary.total > 0#u128
      · simp only [hfaults, ↓reduceIte]
        obtain ⟨first_fault, hff_ok, hff⟩ :=
          ok_of_spec (read_fault_or_zero_spec
            (Array.to_slice ((Array.to_slice_mut
              (Array.repeat 1#usize { first := table.IdentifierRow.impl.ZERO, second := none })).2 s2)) 0#usize)
        rw [hff_ok]; simp only [bind_ok]
        have htot_pos : 0 < (SomeIp.tableFaults (absField field) specTbl.rows).length := by
          have : summary.total.val > 0 := by scalar_tac
          omega
        have hwr1 : summary.written.val = 1 := by omega
        have h0_lt : (0#usize).val < (Array.to_slice ((Array.to_slice_mut
            (Array.repeat 1#usize { first := table.IdentifierRow.impl.ZERO, second := none })).2 s2)).length := by
          simp [Array.to_slice, Slice.length, Array.to_slice_mut, hs2_len1]
        rw [dite_eq_left h0_lt] at hff
        have hs2_val : s2.val.length = 1 := hs2_len1
        have hff_eq : first_fault = s2.val[0]'(by omega) := by
          simpa [Array.to_slice, Array.to_slice_mut, Array.from_slice, hs2_val] using hff
        cases hfl : SomeIp.tableFaults (absField field) specTbl.rows with
        | nil => rw [hfl] at htot_pos; simp at htot_pos
        | cons f0 fs =>
          rw [hfl, hwr1, hs2_len1] at hbf
          have heq0 := congrArg (fun l => l[0]?) hbf
          simp only [List.getElem?_map, List.getElem?_take_of_lt (by decide : 0 < 1),
            List.getElem?_eq_getElem (by omega : 0 < s2.val.length),
            List.take_succ_cons, List.take_zero, List.getElem?_cons_zero,
            Option.map_some, Option.some.injEq] at heq0
          refine ⟨_, rfl, rfl, by omega, ?_, ?_⟩
          · unfold SomeIp.conflict
            rw [hfl, List.head?_cons, hff_eq, heq0]
          · simpa [hfl] using ht_eq
      · simp only [hfaults, ↓reduceIte]
        have htot0 : (SomeIp.tableFaults (absField field) specTbl.rows).length = 0 := by
          have : summary.total.val = 0 := by scalar_tac
          omega
        have hnil : SomeIp.tableFaults (absField field) specTbl.rows = [] :=
          List.eq_nil_of_length_eq_zero htot0
        have hconf : SomeIp.conflict (absField field) specTbl.rows = none := by
          simp [SomeIp.conflict, hnil]
        have htake_eq : (rows2.val.take out_idx1.val).map absRow = specTbl.rows := by
          simpa [specTbl, SomeIp.Table.rows] using hrows2
        have hout1_le_N : out_idx1.val ≤ N.val := by omega
        refine ⟨_, rfl, by omega, hconf, rfl, ⟨hout1_le_N, by simpa [htake_eq] using hconf⟩, ?_⟩
        simpa [absTable_rows] using htake_eq

/-- Every row in a conflict-free row list satisfies both `sourceDomain` and `wireDomain`. -/
theorem tableFaults_nil_mem (f : SomeIp.Field) (rows : List (Nat × Nat))
    (hclean : SomeIp.tableFaults f rows = []) :
    ∀ p ∈ rows, SomeIp.sourceDomain f p.1 = true ∧ SomeIp.wireDomain f p.2 = true := by
  induction rows with
  | nil => intro _ hp; cases hp
  | cons x xs ih =>
    simp only [SomeIp.tableFaults, List.append_eq_nil_iff] at hclean
    obtain ⟨⟨hinv, _⟩, hrest⟩ := hclean
    have hx : SomeIp.sourceDomain f x.1 = true ∧ SomeIp.wireDomain f x.2 = true := by
      by_cases h : SomeIp.sourceDomain f x.1 && SomeIp.wireDomain f x.2
      · simpa [Bool.and_eq_true] using h
      · simp [h] at hinv
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact hx
    · exact ih hrest p hmem

private theorem lookup_some_mem {α β : Type} [BEq α] [LawfulBEq α]
    (xs : List (α × β)) (k : α) (v : β) (h : xs.lookup k = some v) : (k, v) ∈ xs := by
  induction xs with
  | nil => simp [List.lookup] at h
  | cons hd tl ih =>
    simp only [List.lookup] at h
    cases hk : (k == hd.1) with
    | true =>
      rw [hk] at h
      simp only [Option.some.injEq] at h
      have hkeq : k = hd.1 := beq_iff_eq.mp hk
      cases hd
      simp only at hkeq h
      subst hkeq h
      exact List.mem_cons_self
    | false =>
      rw [hk] at h
      exact List.mem_cons_of_mem _ (ih h)

private theorem lookup_none_forall {α β : Type} [BEq α] [LawfulBEq α]
    (xs : List (α × β)) (k : α) (h : xs.lookup k = none) :
    ∀ p ∈ xs, p.1 ≠ k := by
  induction xs with
  | nil => intro _ hp; cases hp
  | cons hd tl ih =>
    simp only [List.lookup] at h
    cases hk : (k == hd.1) with
    | true => rw [hk] at h; cases h
    | false =>
      rw [hk] at h
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hmem
      · intro heq
        have ht : (k == p.1) = true := beq_iff_eq.mpr heq.symm
        rw [ht] at hk; cases hk
      · exact ih h p hmem

/-- Forward translation under a well-formed table produces a `wireDomain` output and implies `sourceDomain` input. -/
theorem table_translate_false_domain {N : Usize} (t : table.IdentifierTable N)
    (hwf : TableWf t) (x w : Nat)
    (h : SomeIp.translate (absTable t) false x = some w) :
    SomeIp.sourceDomain (absField t.field) x = true ∧
    SomeIp.wireDomain (absField t.field) w = true := by
  unfold SomeIp.translate at h
  rw [absTable_rows] at h
  simp only [absTable, hwf.2, Option.isNone_none, guard, Bind.bind, Pure.pure,
    Option.bind, ↓reduceIte, Bool.false_eq_true] at h
  have hmem := lookup_some_mem ((t.rows.val.take t.len.val).map absRow) x w h
  have hnil : SomeIp.tableFaults (absField t.field) ((t.rows.val.take t.len.val).map absRow) = [] := by
    have h2 := hwf.2
    unfold SomeIp.conflict at h2
    cases htf : SomeIp.tableFaults (absField t.field) ((t.rows.val.take t.len.val).map absRow) with
    | nil => rfl
    | cons _ _ => rw [htf] at h2; simp at h2
  exact tableFaults_nil_mem (absField t.field) _ hnil (x, w) hmem

/-- Inverse translation under a well-formed table produces a `sourceDomain` output and implies `sourceDomain` input. -/
theorem table_translate_true_domain {N : Usize} (t : table.IdentifierTable N)
    (hwf : TableWf t) (w s : Nat)
    (h : SomeIp.translate (absTable t) true w = some s) :
    SomeIp.sourceDomain (absField t.field) s = true ∧
    SomeIp.wireDomain (absField t.field) w = true := by
  unfold SomeIp.translate at h
  rw [absTable_rows] at h
  simp only [absTable, hwf.2, Option.isNone_none, guard, Bind.bind, Pure.pure,
    Option.bind, ↓reduceIte] at h
  have hmem_swap := lookup_some_mem (((t.rows.val.take t.len.val).map absRow).map Prod.swap) w s h
  obtain ⟨p, hp_mem, hp_eq⟩ := List.mem_map.mp hmem_swap
  have hp_is : p = (s, w) := by
    cases p; simp [Prod.swap] at hp_eq; obtain ⟨rfl, rfl⟩ := hp_eq; rfl
  subst hp_is
  have hnil : SomeIp.tableFaults (absField t.field) ((t.rows.val.take t.len.val).map absRow) = [] := by
    have h2 := hwf.2
    unfold SomeIp.conflict at h2
    cases htf : SomeIp.tableFaults (absField t.field) ((t.rows.val.take t.len.val).map absRow) with
    | nil => rfl
    | cons _ _ => rw [htf] at h2; simp at h2
  exact tableFaults_nil_mem (absField t.field) _ hnil (s, w) hp_mem

/-- Adding a disjoint row to a clean prefix leaves only the new row's range check. -/
private theorem faults_append_disjoint (f : SomeIp.Field)
    (rows : List (Nat × Nat)) (x : Nat × Nat)
    (hclean : SomeIp.tableFaults f rows = [])
    (hdisj : ∀ y ∈ rows, y.1 ≠ x.1 ∧ y.2 ≠ x.2) :
    SomeIp.tableFaults f (rows ++ [x]) = SomeIp.tableFaults f [x] := by
  induction rows with
  | nil => rfl
  | cons hd tl ih =>
    simp only [SomeIp.tableFaults, List.append_eq_nil_iff, List.map_eq_nil_iff] at hclean
    obtain ⟨⟨hinv, hpart⟩, hrest⟩ := hclean
    obtain ⟨hs, hw⟩ := hdisj hd List.mem_cons_self
    have htail := ih hrest (fun y hy => hdisj y (List.mem_cons_of_mem _ hy))
    rw [List.cons_append, SomeIp.tableFaults, List.filter_append, hpart, hinv, htail]
    simp [hs, hw]

/-- Invalid direct rows cannot share their image with any old wire-valid row. -/
private theorem faults_append_bad (f : SomeIp.Field) (rows : List (Nat × Nat)) (v : Nat)
    (hclean : SomeIp.tableFaults f rows = []) (habsent : rows.lookup v = none)
    (hbad : ¬ (SomeIp.sourceDomain f v = true ∧ SomeIp.wireDomain f v = true)) :
    SomeIp.tableFaults f (rows ++ [(v, v)]) = [((v, v), none)] := by
  have hdisj : ∀ y ∈ rows, y.1 ≠ v ∧ y.2 ≠ v := by
    intro y hy
    refine ⟨lookup_none_forall _ v habsent y hy, ?_⟩
    intro heq
    have hw := (tableFaults_nil_mem f rows hclean y hy).2
    rw [heq] at hw
    exact hbad ⟨(Bool.and_eq_true _ _).mp hw |>.1, hw⟩
  rw [faults_append_disjoint f rows _ hclean hdisj]
  simp [SomeIp.tableFaults, hbad]

/-- A fresh source can collide with exactly one old image. Its old row precedes
    the new row in the canonical traversal, even when earlier rows are skipped. -/
private theorem faults_append_collision (f : SomeIp.Field) (rows : List (Nat × Nat)) (s v : Nat)
    (hclean : SomeIp.tableFaults f rows = []) (hmem : (s, v) ∈ rows)
    (hfresh : ∀ y ∈ rows, y.1 ≠ v)
    (hvalid : SomeIp.sourceDomain f v = true ∧ SomeIp.wireDomain f v = true) :
    SomeIp.tableFaults f (rows ++ [(v, v)]) = [((s, v), some (v, v))] := by
  induction rows with
  | nil => cases hmem
  | cons hd tl ih =>
    simp only [SomeIp.tableFaults, List.append_eq_nil_iff, List.map_eq_nil_iff] at hclean
    obtain ⟨⟨hinv, hpart⟩, hrest⟩ := hclean
    have hwire : ∀ y ∈ tl, hd.2 ≠ y.2 := by
      intro y hy heq
      have hm : y ∈ tl.filter (fun z => hd.1 == z.1 || hd.2 == z.2) :=
        List.mem_filter.mpr ⟨hy, by simp [heq]⟩
      rw [hpart] at hm
      cases hm
    have htail : ∀ y ∈ tl, y.1 ≠ v := fun y hy => hfresh y (List.mem_cons_of_mem _ hy)
    rw [List.cons_append, SomeIp.tableFaults, List.filter_append, hpart, hinv]
    rcases List.mem_cons.mp hmem with heq | ht
    · subst hd
      have hdj : ∀ y ∈ tl, y.1 ≠ v ∧ y.2 ≠ v :=
        fun y hy => ⟨htail y hy, (hwire y hy).symm⟩
      rw [faults_append_disjoint f tl _ hrest hdj]
      simp [SomeIp.tableFaults, hvalid.1, hvalid.2]
    · have hw : hd.2 ≠ v := hwire (s, v) ht
      have hs := hfresh hd List.mem_cons_self
      rw [ih hrest ht htail]
      simp [hs, hw]

/-- Direct deployment checks conflicts before capacity. The capacity hint saturates
    only at the target usize limit. Every conflict identifies the sole exact fault. -/
def DirectRefusal (field : ids.IdentifierField) (N : Usize)
    (rows : List (Nat × Nat)) (e : error.TableError) : Prop :=
  error.TableError.casesOn (motive := fun _ => Prop) e
    (fun f needed cap =>
      f = field ∧ cap = N ∧ rows.length > N.val ∧
      needed.val = min Usize.max rows.length ∧ SomeIp.conflict (absField field) rows = none)
    (fun f first total =>
      f = field ∧ SomeIp.conflict (absField field) rows = some (absFault first) ∧
      total.val = (SomeIp.tableFaults (absField field) rows).length ∧ total.val = 1)

private theorem direct_conflict (field : ids.IdentifierField) (N : Usize)
    (rows : List (Nat × Nat)) (first : table.TableFault)
    (hf : SomeIp.tableFaults (absField field) rows = [absFault first]) :
    DirectRefusal field N rows (.Conflict field first 1#u128) := by
  refine ⟨rfl, ?_, ?_, rfl⟩
  · rw [SomeIp.conflict, hf]; rfl
  · rw [hf]; rfl

/-- Effective deployed table adding `value` as a mandatory direct use unless already mapped. -/
def deployedTable {N : Usize} (t : table.IdentifierTable N) (value : Nat) : SomeIp.Table :=
  { field := absField t.field
    direct := if ((absTable t).exceptions.lookup value).isSome then [] else [value]
    exceptions := (absTable t).exceptions }

/-- `table::IdentifierTable::with_direct` refines `SomeIp.deployed` / `SomeIp.conflict`:
    preserves any existing row for `value`, appends `(value, value)` when wire-valid and
    conflict-free within capacity `N`, and refuses domain/wire-collision/capacity violations. -/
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
        (DirectRefusal t.field N specTbl.rows) := by
  unfold table.IdentifierTable.impl.with_direct
  obtain ⟨ow, how_ok, how_eq⟩ := table_to_wire_refines t value hwf
  rw [how_ok]; simp only [bind_ok]
  have htr_eq : SomeIp.translate (absTable t) false value.val =
      ((absTable t).exceptions.lookup value.val) := by
    unfold SomeIp.translate
    rw [absTable_rows]
    simp only [absTable, hwf.2, Option.isNone_none, guard, Bind.bind, Pure.pure,
      Option.bind, ↓reduceIte, Bool.false_eq_true]
  cases ow with
  | some w =>
    simp only [core.option.Option.is_some]
    have hlu : (absTable t).exceptions.lookup value.val = some w.val := by
      rw [← htr_eq, ← how_eq]; rfl
    have hrows_eq : (deployedTable t value.val).rows = (absTable t).rows := by
      unfold deployedTable
      rw [hlu]
      simp [SomeIp.Table.rows, absTable]
    have hconf : SomeIp.conflict (absField t.field) (deployedTable t value.val).rows = none := by
      rw [hrows_eq, absTable_rows]; exact hwf.2
    refine ⟨_, rfl, rfl, hwf, hrows_eq.symm, hconf, ?_⟩
    intro inv y
    unfold SomeIp.translate
    rw [hrows_eq]
    rfl
  | none =>
    simp only [core.option.Option.is_some]
    have hlu : (absTable t).exceptions.lookup value.val = none := by
      rw [← htr_eq, ← how_eq]; rfl
    have hrows_spec : (deployedTable t value.val).rows =
        (absTable t).exceptions ++ [(value.val, value.val)] := by
      simp [deployedTable, hlu, SomeIp.Table.rows, List.eraseDups, List.eraseDupsBy,
        List.eraseDupsBy.loop]
    have hclean_old : SomeIp.tableFaults (absField t.field) (absTable t).exceptions = [] := by
      have h2 := hwf.2
      unfold SomeIp.conflict at h2
      cases htf : SomeIp.tableFaults (absField t.field) (absTable t).exceptions with
      | nil => rfl
      | cons _ _ => simp only [absTable] at htf; rw [htf] at h2; simp at h2
    obtain ⟨bs, hbs_ok, hbs_eq⟩ := is_source_valid_refines t.field value
    rw [hbs_ok]; simp only [bind_ok]
    cases bs with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, table.IdentifierRow.impl.new, bind_ok]
      refine ⟨_, rfl, direct_conflict _ _ _ _ ?_⟩
      rw [hrows_spec]
      exact faults_append_bad _ _ _ hclean_old hlu (by intro ⟨hs, _⟩; rw [← hbs_eq] at hs; cases hs)
    | true =>
      simp only [↓reduceIte]
      obtain ⟨bw, hbw_ok, hbw_eq⟩ := is_wire_valid_refines t.field value
      rw [hbw_ok]; simp only [bind_ok]
      cases bw with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, table.IdentifierRow.impl.new, bind_ok]
        refine ⟨_, rfl, direct_conflict _ _ _ _ ?_⟩
        rw [hrows_spec]
        exact faults_append_bad _ _ _ hclean_old hlu (by intro ⟨_, hw⟩; rw [← hbw_eq] at hw; cases hw)
      | true =>
        simp only [↓reduceIte]
        obtain ⟨oi, hoi_ok, hoi_eq⟩ := table_from_wire_refines t value hwf
        rw [hoi_ok]; simp only [bind_ok]
        have hinv_eq : SomeIp.translate (absTable t) true value.val =
            ((absTable t).exceptions.map Prod.swap).lookup value.val := by
          unfold SomeIp.translate
          rw [absTable_rows]
          simp only [absTable, hwf.2, Option.isNone_none, guard, Bind.bind, Pure.pure,
            Option.bind, ↓reduceIte]
        cases oi with
        | some existing_src =>
          simp only [table.IdentifierRow.impl.new, bind_ok]
          have hmem_swap := lookup_some_mem ((absTable t).exceptions.map Prod.swap) value.val existing_src.val
            (by rw [← hinv_eq, ← hoi_eq]; rfl)
          obtain ⟨p, hp_mem, hp_eq⟩ := List.mem_map.mp hmem_swap
          have hp : p = (existing_src.val, value.val) := by
            cases p; simp [Prod.swap] at hp_eq; obtain ⟨rfl, rfl⟩ := hp_eq; rfl
          subst p
          refine ⟨_, rfl, direct_conflict _ _ _ _ ?_⟩
          rw [hrows_spec]
          exact faults_append_collision _ _ _ _ hclean_old hp_mem
            (lookup_none_forall _ _ hlu) ⟨hbs_eq.symm, hbw_eq.symm⟩
        | none =>
          simp only [lift, bind_ok]
          have hinv_none : ((absTable t).exceptions.map Prod.swap).lookup value.val = none := by
            rw [← hinv_eq, ← hoi_eq]; rfl
          have hlen_spec : (deployedTable t value.val).rows.length = t.len.val + 1 := by
            rw [hrows_spec, List.length_append, List.length_singleton]
            simp [absTable, List.length_map, List.length_take, t.rows.property, Nat.min_eq_left hwf.1]
          have hdisj : ∀ y ∈ (absTable t).exceptions, y.1 ≠ value.val ∧ y.2 ≠ value.val := by
            intro y hy
            refine ⟨lookup_none_forall _ value.val hlu y hy, ?_⟩
            have hswap_mem : y.swap ∈ (absTable t).exceptions.map Prod.swap :=
              List.mem_map_of_mem hy
            have hne := lookup_none_forall _ value.val hinv_none y.swap hswap_mem
            simpa [Prod.swap] using hne
          have hclean_new : SomeIp.tableFaults (absField t.field)
              ((absTable t).exceptions ++ [(value.val, value.val)]) = [] := by
            rw [faults_append_disjoint _ _ _ hclean_old hdisj]
            simp [SomeIp.tableFaults, ← hbs_eq, ← hbw_eq]
          have hconf_new : SomeIp.conflict (absField t.field) (deployedTable t value.val).rows = none := by
            rw [hrows_spec]; simp [SomeIp.conflict, hclean_new]
          have hchk := Usize.checked_add_bv_spec t.len 1#usize
          cases hadd : Usize.checked_add t.len 1#usize with
          | none =>
            rw [hadd] at hchk
            have h1 : (1#usize).val = 1 := rfl
            have hN : N.val ≤ Usize.max := by scalar_tac
            refine ⟨_, rfl, rfl, rfl, by omega, ?_, hconf_new⟩
            rw [usize_sadd_val, h1, hlen_spec]
          | some n =>
            rw [hadd] at hchk
            have hn : n.val = t.len.val + 1 := by have h1 : (1#usize).val = 1 := rfl; omega
            by_cases hgt : n > N
            · simp only [hgt, ↓reduceIte]
              have : n.val > N.val := by scalar_tac
              have hmax : n.val ≤ Usize.max := by scalar_tac
              exact ⟨_, rfl, rfl, rfl, by omega, by omega, hconf_new⟩
            · have hfit : t.len.val + 1 ≤ N.val := by
                have : n.val ≤ N.val := by scalar_tac
                omega
              simp only [hgt, ↓reduceIte, table.IdentifierRow.impl.new, bind_ok]
              obtain ⟨⟨_, rows'⟩, hwr_ok, _, hrows'⟩ :=
                ok_of_spec (write_row_array_spec t.rows t.len { source := value, wire := value })
              rw [hwr_ok]; simp only [bind_ok]
              have hlt : t.len.val < N.val := by omega
              rw [ite_eq_left hlt] at hrows'
              have htake_new : (rows'.val.take n.val).map absRow =
                  (absTable t).exceptions ++ [(value.val, value.val)] := by
                rw [hrows', hn]
                apply List.ext_getElem
                · simp [absTable, t.rows.property, Nat.min_eq_left hfit, Nat.min_eq_left hwf.1]
                · intro k hk1 hk2
                  simp only [List.getElem_map, List.getElem_take]
                  by_cases hk : k = t.len.val
                  · subst hk
                    have hlen_ex : (absTable t).exceptions.length = t.len.val := by
                      simp [absTable, t.rows.property, Nat.min_eq_left hwf.1]
                    simp [List.getElem_set_self, List.getElem_append_right (by omega : (absTable t).exceptions.length ≤ t.len.val),
                      hlen_ex, absRow]
                  · have hkl : k < t.len.val := by simp [t.rows.property] at hk1; omega
                    have hlen_ex : (absTable t).exceptions.length = t.len.val := by
                      simp [absTable, t.rows.property, Nat.min_eq_left hwf.1]
                    rw [List.getElem_set_ne (Ne.symm hk), List.getElem_append_left (by omega)]
                    simp [absTable, List.getElem_map, List.getElem_take]
              refine ⟨_, rfl, rfl, ⟨?_, ?_⟩, ?_, hconf_new, ?_⟩
              · show n.val ≤ N.val; omega
              · simp [htake_new, SomeIp.conflict, hclean_new]
              · rw [absTable_rows, hrows_spec]; exact htake_new
              · intro inv y
                unfold SomeIp.translate
                rw [absTable_rows, htake_new, ← hrows_spec]
                simp [deployedTable, absTable]

end UpTransportSomeipCoreProofs
