import Mathlib.Tactic
import Std.Data.String.ToNat
import Init.Data.String.Lemmas
import AdventOfCode2026.Day07.GenSolution

/-!
# Day 07 — Machine-Checked Correctness & Complexity Proofs (`GenProof`)

Proves `AdventOfCode2026.Day07.Gen.Correctness`:
- Functional correctness of sparse Markowitz Gauss-Jordan elimination (`Gen.solvePart1`,
  `Gen.solvePart2`) against `Day07.specPart1` and `Day07.specPart2` for all uniquely-solvable
  inputs (`∃! r, specPart1 xs r` / `specPart2 xs r`), plus `part1_sample`.
- Exact general worst-case step upper bound `steps ≤ 6 * m^3 + m` (`=O[atTop] (m^3)`)
  for both Part 1 and Part 2.
- Exact linear-time step count `stepsPart1 (chainSystem m) = 2 * m + 1` (`=Θ[atTop] m`)
  on the `m`-step chain family `chainSystem m`.
-/

namespace AdventOfCode2026.Day07.Gen

open AdventOfCode2026.Day07
open Asymptotics Filter

/-! ## Section 1: Array & Loop Helpers -/

private lemma array_getElem!_set! {α : Type} [Inhabited α] (a : Array α) (i j : Nat) (v : α)
    (hi : i < a.size) (hj : j < a.size) :
    (a.set! i v)[j]! = if i = j then v else a[j]! := by
  have hsz : (a.set! i v).size = a.size := by simp [Array.size_setIfInBounds]
  rw [getElem!_pos _ j (hsz ▸ hj), getElem!_pos a j hj]
  by_cases hij : i = j
  · subst hij; simp
  · simp only [hij, ↓reduceIte, Array.set!, Array.setIfInBounds, hi, ↓reduceDIte]
    exact Array.getElem_set_ne hi hj hij

private lemma array_size_set! {α : Type} (a : Array α) (i : Nat) (v : α) :
    (a.set! i v).size = a.size := by
  simp [Array.set!, Array.size_setIfInBounds]

/-! ## Section 2: `SparseRow` Well-Formedness & Operations -/

private def Sorted : SparseRow → Prop
  | [] => True
  | (j, _) :: rest => (∀ p ∈ rest, j < p.1) ∧ Sorted rest

private structure WF (n : Nat) (row : SparseRow) : Prop where
  sorted : Sorted row
  lt_n : ∀ p ∈ row, p.1 < n
  nz : ∀ p ∈ row, p.2 ≠ 0

private lemma Sorted.nodup_fst : ∀ {row : SparseRow}, Sorted row → (row.map Prod.fst).Nodup
  | [], _ => List.nodup_nil
  | (j, _) :: rest, ⟨hlt, hrest⟩ => by
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hmem => ?_, Sorted.nodup_fst hrest⟩
    obtain ⟨p, hp, hpeq⟩ := List.mem_map.mp hmem
    have := hlt p hp
    omega

private lemma WF.length_le {n : Nat} {row : SparseRow} (h : WF n row) : row.length ≤ n := by
  have hnd : (row.map Prod.fst).Nodup := Sorted.nodup_fst h.sorted
  have hsub : (row.map Prod.fst) ⊆ List.range n := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (h.lt_n p hp)
  have hlen : (row.map Prod.fst).length ≤ (List.range n).length := by
    have h1 : (row.map Prod.fst).toFinset.card ≤ (List.range n).toFinset.card :=
      Finset.card_le_card (fun x hx => List.mem_toFinset.mpr (hsub (List.mem_toFinset.mp hx)))
    rw [List.toFinset_card_of_nodup hnd, List.toFinset_card_of_nodup List.nodup_range] at h1
    exact h1
  simpa using hlen

private lemma rowLookup_eq_zero_of_not_mem : ∀ {row : SparseRow} {c : Nat},
    (∀ p ∈ row, p.1 ≠ c) → rowLookup row c = 0
  | [], _, _ => rfl
  | (j, v) :: rest, c, h => by
    unfold rowLookup
    have hj : j ≠ c := h (j, v) List.mem_cons_self
    have hbeq : (j == c) = false := beq_false_of_ne hj
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    exact rowLookup_eq_zero_of_not_mem (fun p hp => h p (List.mem_cons_of_mem _ hp))

private lemma rowLookup_of_mem : ∀ {row : SparseRow} {c : Nat} {v : Rat},
    Sorted row → (c, v) ∈ row → rowLookup row c = v
  | [], _, _, _, h => by simp at h
  | (j, w) :: rest, c, v, ⟨hlt, hrest⟩, hmem => by
    unfold rowLookup
    rcases List.mem_cons.mp hmem with heq | hmem'
    · cases heq; simp
    · have hj : j < c := hlt (c, v) hmem'
      have hbeq : (j == c) = false := beq_false_of_ne (Nat.ne_of_lt hj)
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      exact rowLookup_of_mem hrest hmem'

private lemma mem_of_rowLookup_ne_zero : ∀ {row : SparseRow} {c : Nat},
    rowLookup row c ≠ 0 → (c, rowLookup row c) ∈ row
  | [], _, h => absurd rfl h
  | (j, v) :: rest, c, h => by
    unfold rowLookup at h ⊢
    by_cases hj : j = c
    · subst hj; simp
    · have hbeq : (j == c) = false := beq_false_of_ne hj
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact List.mem_cons_of_mem _ (mem_of_rowLookup_ne_zero h)

private lemma rowLookup_eq_zero_of_lt_head {j : Nat} {v : Rat} {rest : SparseRow} {c : Nat}
    (hs : Sorted ((j, v) :: rest)) (hc : c < j) :
    rowLookup ((j, v) :: rest) c = 0 :=
  rowLookup_eq_zero_of_not_mem fun p hp => by
    rcases List.mem_cons.mp hp with rfl | hp'
    · omega
    · have := hs.1 p hp'; omega

private lemma addTerm_mem_subset (j : Nat) (v : Rat) : ∀ (row : SparseRow) (p : Nat × Rat),
    p ∈ addTerm j v row → p.1 = j ∨ p ∈ row
  | [], p, hp => by
    unfold addTerm at hp
    split_ifs at hp with hv
    · simp at hp
    · simp only [List.mem_singleton] at hp; left; rw [hp]
  | (k, w) :: rest, p, hp => by
    unfold addTerm at hp
    by_cases hjk : j < k
    · simp only [hjk, ↓reduceIte] at hp
      by_cases hv : (v == 0) = true
      · simp only [hv, ↓reduceIte] at hp; exact Or.inr hp
      · simp only [hv, Bool.false_eq_true, ↓reduceIte] at hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact Or.inl rfl
        · exact Or.inr hp'
    · simp only [hjk, ↓reduceIte] at hp
      by_cases hkj : k < j
      · simp only [hkj, ↓reduceIte] at hp
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact Or.inr List.mem_cons_self
        · rcases addTerm_mem_subset j v rest p hp' with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (List.mem_cons_of_mem _ h2)
      · simp only [hkj, ↓reduceIte] at hp
        by_cases hnv : (v + w == 0) = true
        · simp only [hnv, ↓reduceIte] at hp
          exact Or.inr (List.mem_cons_of_mem _ hp)
        · simp only [hnv, Bool.false_eq_true, ↓reduceIte] at hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact Or.inl (by omega)
          · exact Or.inr (List.mem_cons_of_mem _ hp')

private lemma addTerm_wf {n : Nat} (j : Nat) (hj : j < n) (v : Rat) :
    ∀ {row : SparseRow}, WF n row → WF n (addTerm j v row)
  | [], _ => by
    unfold addTerm
    by_cases hv : (v == 0) = true
    · simp only [hv, ↓reduceIte]; exact ⟨trivial, fun _ h => by simp at h, fun _ h => by simp at h⟩
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      have hv0 : v ≠ 0 := by simpa using hv
      exact ⟨⟨fun _ h => by simp at h, trivial⟩,
        fun p hp => by simp only [List.mem_singleton] at hp; rw [hp]; exact hj,
        fun p hp => by simp only [List.mem_singleton] at hp; rw [hp]; exact hv0⟩
  | (k, w) :: rest, ⟨⟨hlt, hrest⟩, hlt_n, hnz⟩ => by
    unfold addTerm
    by_cases hjk : j < k
    · simp only [hjk, ↓reduceIte]
      by_cases hv : (v == 0) = true
      · simp only [hv, ↓reduceIte]; exact ⟨⟨hlt, hrest⟩, hlt_n, hnz⟩
      · simp only [hv, Bool.false_eq_true, ↓reduceIte]
        have hv0 : v ≠ 0 := by simpa using hv
        refine ⟨⟨fun p hp => ?_, ⟨hlt, hrest⟩⟩, fun p hp => ?_, fun p hp => ?_⟩
        · rcases List.mem_cons.mp hp with rfl | hp'
          · exact hjk
          · exact Nat.lt_trans hjk (hlt p hp')
        · rcases List.mem_cons.mp hp with rfl | hp'
          · exact hj
          · exact hlt_n p hp'
        · rcases List.mem_cons.mp hp with rfl | hp'
          · exact hv0
          · exact hnz p hp'
    · simp only [hjk, ↓reduceIte]
      by_cases hkj : k < j
      · simp only [hkj, ↓reduceIte]
        have hwf_rest : WF n rest :=
          ⟨hrest, fun p hp => hlt_n p (List.mem_cons_of_mem _ hp), fun p hp => hnz p (List.mem_cons_of_mem _ hp)⟩
        have hrec := addTerm_wf j hj v hwf_rest
        refine ⟨⟨fun p hp => ?_, hrec.sorted⟩, fun p hp => ?_, fun p hp => ?_⟩
        · rcases addTerm_mem_subset j v rest p hp with heq | hmem
          · omega
          · exact hlt p hmem
        · rcases List.mem_cons.mp hp with rfl | hp'
          · exact hlt_n _ List.mem_cons_self
          · exact hrec.lt_n p hp'
        · rcases List.mem_cons.mp hp with rfl | hp'
          · exact hnz _ List.mem_cons_self
          · exact hrec.nz p hp'
      · simp only [hkj, ↓reduceIte]
        by_cases hnv : (v + w == 0) = true
        · simp only [hnv, ↓reduceIte]
          exact ⟨hrest, fun p hp => hlt_n p (List.mem_cons_of_mem _ hp), fun p hp => hnz p (List.mem_cons_of_mem _ hp)⟩
        · simp only [hnv, Bool.false_eq_true, ↓reduceIte]
          have hnv0 : v + w ≠ 0 := by simpa using hnv
          refine ⟨⟨hlt, hrest⟩, fun p hp => ?_, fun p hp => ?_⟩
          · rcases List.mem_cons.mp hp with rfl | hp'
            · exact hlt_n (k, w) List.mem_cons_self
            · exact hlt_n p (List.mem_cons_of_mem _ hp')
          · rcases List.mem_cons.mp hp with rfl | hp'
            · exact hnv0
            · exact hnz p (List.mem_cons_of_mem _ hp')

private lemma addTerm_lookup (j : Nat) (v : Rat) (c : Nat) :
    ∀ {row : SparseRow}, Sorted row →
      rowLookup (addTerm j v row) c = (if c = j then v else 0) + rowLookup row c
  | [], _ => by
    unfold addTerm
    by_cases hv : (v == 0) = true
    · have hv0 : v = 0 := by simpa using hv
      simp [hv0, rowLookup]
    · simp only [hv, Bool.false_eq_true, ↓reduceIte, rowLookup]
      by_cases hcj : c = j
      · subst hcj; simp
      · have hne : (j == c) = false := beq_false_of_ne (Ne.symm hcj)
        simp [hcj, hne]
  | (k, w) :: rest, ⟨hlt, hrest⟩ => by
    unfold addTerm
    by_cases hjk : j < k
    · simp only [hjk, ↓reduceIte]
      by_cases hv : (v == 0) = true
      · have hv0 : v = 0 := by simpa using hv
        simp [hv0]
      · simp only [hv, Bool.false_eq_true, ↓reduceIte]
        unfold rowLookup
        by_cases hcj : c = j
        · subst hcj
          have hkc : (k == c) = false := beq_false_of_ne (Nat.ne_of_gt hjk)
          have h0 : rowLookup rest c = 0 := rowLookup_eq_zero_of_not_mem fun p hp => by
            have := hlt p hp; omega
          simp [hkc, h0]
        · have hjc : (j == c) = false := beq_false_of_ne (Ne.symm hcj)
          simp only [hcj, hjc, Bool.false_eq_true, ↓reduceIte, zero_add]
          rfl
    · simp only [hjk, ↓reduceIte]
      by_cases hkj : k < j
      · simp only [hkj, ↓reduceIte]
        unfold rowLookup
        by_cases hkc : k = c
        · subst hkc
          have hne : k ≠ j := Nat.ne_of_lt hkj
          simp [hne]
        · have hbeq : (k == c) = false := beq_false_of_ne hkc
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
          exact addTerm_lookup j v c hrest
      · simp only [hkj, ↓reduceIte]
        have hjeq : j = k := by omega
        subst hjeq
        by_cases hnv : (v + w == 0) = true
        · have hnv0 : v + w = 0 := by simpa using hnv
          simp only [hnv, ↓reduceIte]
          by_cases hcj : c = j
          · subst hcj
            have h0 : rowLookup rest c = 0 := rowLookup_eq_zero_of_not_mem fun p hp => by
              have := hlt p hp; omega
            rw [h0]
            conv_rhs => arg 2; unfold rowLookup
            simp only [beq_self_eq_true, ↓reduceIte]; linarith
          · have hjc : (j == c) = false := beq_false_of_ne (Ne.symm hcj)
            conv_rhs => arg 2; unfold rowLookup
            simp only [hcj, hjc, Bool.false_eq_true, ↓reduceIte, zero_add]
        · simp only [hnv, Bool.false_eq_true, ↓reduceIte]
          by_cases hcj : c = j
          · subst hcj; unfold rowLookup; simp
          · have hjc : (j == c) = false := beq_false_of_ne (Ne.symm hcj)
            conv_lhs => unfold rowLookup
            conv_rhs => arg 2; unfold rowLookup
            simp only [hcj, hjc, Bool.false_eq_true, ↓reduceIte, zero_add]

private lemma rowScale_mem_iff (inv : Rat) (row : SparseRow) (p : Nat × Rat) :
    p ∈ rowScale inv row ↔ ∃ w, (p.1, w) ∈ row ∧ p.2 = w * inv := by
  induction row with
  | nil => simp [rowScale]
  | cons hd tl ih =>
    rcases hd with ⟨j, v⟩
    simp only [rowScale, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨w, hw, heq⟩)
      · exact ⟨v, Or.inl rfl, rfl⟩
      · exact ⟨w, Or.inr hw, heq⟩
    · rintro ⟨w, (heq | hw), hp2⟩
      · left; rcases p with ⟨p1, p2⟩; simp only [Prod.mk.injEq] at heq hp2 ⊢; exact ⟨heq.1, by rw [hp2, heq.2]⟩
      · right; exact ⟨w, hw, hp2⟩

private lemma rowScale_wf {n : Nat} {inv : Rat} (hinv : inv ≠ 0) {row : SparseRow} (h : WF n row) :
    WF n (rowScale inv row) := by
  have hsorted : ∀ {r : SparseRow}, Sorted r → Sorted (rowScale inv r) := by
    intro r hr
    induction r with
    | nil => trivial
    | cons hd tl ih =>
      rcases hd with ⟨j, v⟩
      refine ⟨fun p hp => ?_, ih hr.2⟩
      obtain ⟨w, hw, _⟩ := (rowScale_mem_iff inv tl p).mp hp
      exact hr.1 (p.1, w) hw
  refine ⟨hsorted h.sorted, fun p hp => ?_, fun p hp => ?_⟩
  · obtain ⟨w, hw, _⟩ := (rowScale_mem_iff inv row p).mp hp
    exact h.lt_n (p.1, w) hw
  · obtain ⟨w, hw, hp2⟩ := (rowScale_mem_iff inv row p).mp hp
    rw [hp2]
    exact mul_ne_zero (h.nz (p.1, w) hw) hinv

private lemma rowScale_lookup (inv : Rat) (row : SparseRow) (c : Nat) :
    rowLookup (rowScale inv row) c = rowLookup row c * inv := by
  induction row with
  | nil => simp [rowScale, rowLookup]
  | cons hd tl ih =>
    rcases hd with ⟨j, v⟩
    unfold rowScale rowLookup
    split_ifs <;> simp [ih]

private lemma rowSubScaled_spec (fac : Rat) :
    ∀ (r1 r2 : SparseRow),
      (∀ {n : Nat}, WF n r1 → WF n r2 → WF n (rowSubScaled fac r1 r2).1) ∧
      (∀ (c : Nat), Sorted r1 → Sorted r2 →
        rowLookup (rowSubScaled fac r1 r2).1 c = rowLookup r1 c - fac * rowLookup r2 c) ∧
      (∀ (p : Nat × Rat), p ∈ (rowSubScaled fac r1 r2).1 →
        (∃ v1, (p.1, v1) ∈ r1) ∨ (∃ v2, (p.1, v2) ∈ r2)) ∧
      (rowSubScaled fac r1 r2).2 ≤ r1.length + r2.length := by
  intro r1 r2
  suffices h : ∀ (k : Nat) (r1 r2 : SparseRow), r1.length + r2.length ≤ k →
      (∀ {n : Nat}, WF n r1 → WF n r2 → WF n (rowSubScaled fac r1 r2).1) ∧
      (∀ (c : Nat), Sorted r1 → Sorted r2 →
        rowLookup (rowSubScaled fac r1 r2).1 c = rowLookup r1 c - fac * rowLookup r2 c) ∧
      (∀ (p : Nat × Rat), p ∈ (rowSubScaled fac r1 r2).1 →
        (∃ v1, (p.1, v1) ∈ r1) ∨ (∃ v2, (p.1, v2) ∈ r2)) ∧
      (rowSubScaled fac r1 r2).2 ≤ r1.length + r2.length by
    exact h (r1.length + r2.length) r1 r2 (le_refl _)
  intro k
  induction k with
  | zero =>
    intro r1 r2 hlen
    cases r1 with
    | nil =>
      cases r2 with
      | nil =>
        refine ⟨fun h1 _ => by simpa [rowSubScaled] using h1, fun _ _ _ => by simp [rowSubScaled, rowLookup],
          fun _ hp => by simp [rowSubScaled] at hp, by simp [rowSubScaled]⟩
      | cons _ _ => simp at hlen
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro r1 r2 hlen
    match r1, r2 with
    | [], [] =>
      refine ⟨fun h1 _ => by simpa [rowSubScaled] using h1, fun _ _ _ => by simp [rowSubScaled, rowLookup],
        fun _ hp => by simp [rowSubScaled] at hp, by simp [rowSubScaled]⟩
    | (j1, v1) :: t1, [] =>
      refine ⟨fun h1 _ => by simpa [rowSubScaled] using h1, fun _ _ _ => by simp [rowSubScaled, rowLookup],
        fun p hp => Or.inl ⟨p.2, by simpa [rowSubScaled] using hp⟩, by simp [rowSubScaled]⟩
    | [], (j2, v2) :: t2 =>
      have hrec := ih [] t2 (by simp at hlen ⊢; omega)
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro n h1 h2
        unfold rowSubScaled; dsimp only
        have hwf2 : WF n t2 :=
          ⟨h2.sorted.2, fun p hp => h2.lt_n p (List.mem_cons_of_mem _ hp), fun p hp => h2.nz p (List.mem_cons_of_mem _ hp)⟩
        have hwf_rec := hrec.1 h1 hwf2
        by_cases hnv : (-(fac * v2) == 0) = true
        · simp only [hnv, ↓reduceIte]; exact hwf_rec
        · simp only [hnv, Bool.false_eq_true, ↓reduceIte]
          have hnv0 : -(fac * v2) ≠ 0 := by simpa using hnv
          refine ⟨⟨fun p hp => ?_, hwf_rec.sorted⟩, fun p hp => ?_, fun p hp => ?_⟩
          · rcases hrec.2.2.1 p hp with ⟨_, hmem⟩ | ⟨v', hmem⟩
            · simp at hmem
            · exact h2.sorted.1 (p.1, v') hmem
          · rcases List.mem_cons.mp hp with rfl | hp'
            · exact h2.lt_n (j2, v2) List.mem_cons_self
            · exact hwf_rec.lt_n p hp'
          · rcases List.mem_cons.mp hp with rfl | hp'
            · exact hnv0
            · exact hwf_rec.nz p hp'
      · intro c _ hs2
        unfold rowSubScaled; dsimp only
        by_cases hnv : (-(fac * v2) == 0) = true
        · have hnv0 : -(fac * v2) = 0 := by simpa using hnv
          simp only [hnv, ↓reduceIte]
          rw [hrec.2.1 c trivial hs2.2]
          by_cases hjc : j2 = c
          · subst hjc
            have h0 : rowLookup t2 j2 = 0 := rowLookup_eq_zero_of_not_mem fun p hp => by
              have := hs2.1 p hp; omega
            rw [h0]
            conv_rhs => arg 2; arg 2; unfold rowLookup
            simp only [rowLookup, beq_self_eq_true, ↓reduceIte]
            linarith
          · have hbeq : (j2 == c) = false := beq_false_of_ne hjc
            conv_rhs => arg 2; arg 2; unfold rowLookup
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        · simp only [hnv, Bool.false_eq_true, ↓reduceIte]
          unfold rowLookup
          by_cases hjc : j2 = c
          · subst hjc; simp
          · have hbeq : (j2 == c) = false := beq_false_of_ne hjc
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
            exact hrec.2.1 c trivial hs2.2
      · intro p hp
        unfold rowSubScaled at hp; dsimp only at hp
        by_cases hnv : (-(fac * v2) == 0) = true
        · simp only [hnv, ↓reduceIte] at hp
          rcases hrec.2.2.1 p hp with ⟨_, h⟩ | ⟨v', h⟩
          · simp at h
          · exact Or.inr ⟨v', List.mem_cons_of_mem _ h⟩
        · simp only [hnv, Bool.false_eq_true, ↓reduceIte] at hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact Or.inr ⟨v2, List.mem_cons_self⟩
          · rcases hrec.2.2.1 p hp' with ⟨_, h⟩ | ⟨v', h⟩
            · simp at h
            · exact Or.inr ⟨v', List.mem_cons_of_mem _ h⟩
      · unfold rowSubScaled; dsimp only
        have hs := hrec.2.2.2
        split_ifs <;> simp at hs ⊢ <;> omega
    | (j1, v1) :: t1, (j2, v2) :: t2 =>
      by_cases h12 : j1 < j2
      · have hrec := ih t1 ((j2, v2) :: t2) (by simp at hlen ⊢; omega)
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro n h1 h2
          unfold rowSubScaled; simp only [h12, ↓reduceIte]
          have hwf1 : WF n t1 :=
            ⟨h1.sorted.2, fun p hp => h1.lt_n p (List.mem_cons_of_mem _ hp), fun p hp => h1.nz p (List.mem_cons_of_mem _ hp)⟩
          have hwf_rec := hrec.1 hwf1 h2
          refine ⟨⟨fun p hp => ?_, hwf_rec.sorted⟩, fun p hp => ?_, fun p hp => ?_⟩
          · rcases hrec.2.2.1 p hp with ⟨v', hmem⟩ | ⟨v', hmem⟩
            · exact h1.sorted.1 (p.1, v') hmem
            · rcases List.mem_cons.mp hmem with heq | hmem'
              · cases heq; exact h12
              · exact Nat.lt_trans h12 (h2.sorted.1 (p.1, v') hmem')
          · rcases List.mem_cons.mp hp with rfl | hp'
            · exact h1.lt_n _ List.mem_cons_self
            · exact hwf_rec.lt_n p hp'
          · rcases List.mem_cons.mp hp with rfl | hp'
            · exact h1.nz _ List.mem_cons_self
            · exact hwf_rec.nz p hp'
        · intro c hs1 hs2
          unfold rowSubScaled; simp only [h12, ↓reduceIte]
          unfold rowLookup
          by_cases hj1c : j1 = c
          · subst hj1c
            have hj2c : (j2 == j1) = false := beq_false_of_ne (Nat.ne_of_gt h12)
            have h0 : rowLookup t2 j1 = 0 := rowLookup_eq_zero_of_not_mem fun p hp => by
              have := hs2.1 p hp; omega
            simp [hj2c, h0]
          · have hbeq : (j1 == c) = false := beq_false_of_ne hj1c
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
            exact hrec.2.1 c hs1.2 hs2
        · intro p hp
          unfold rowSubScaled at hp; simp only [h12, ↓reduceIte] at hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact Or.inl ⟨v1, List.mem_cons_self⟩
          · rcases hrec.2.2.1 p hp' with ⟨v', h⟩ | ⟨v', h⟩
            · exact Or.inl ⟨v', List.mem_cons_of_mem _ h⟩
            · exact Or.inr ⟨v', h⟩
        · unfold rowSubScaled; simp only [h12, ↓reduceIte]
          have hs := hrec.2.2.2; simp at hs ⊢; omega
      · by_cases h21 : j2 < j1
        · have hrec := ih ((j1, v1) :: t1) t2 (by simp at hlen ⊢; omega)
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro n h1 h2
            unfold rowSubScaled; simp only [h12, h21, ↓reduceIte]
            have hwf2 : WF n t2 :=
              ⟨h2.sorted.2, fun p hp => h2.lt_n p (List.mem_cons_of_mem _ hp), fun p hp => h2.nz p (List.mem_cons_of_mem _ hp)⟩
            have hwf_rec := hrec.1 h1 hwf2
            by_cases hnv : (-(fac * v2) == 0) = true
            · simp only [hnv, ↓reduceIte]; exact hwf_rec
            · simp only [hnv, Bool.false_eq_true, ↓reduceIte]
              have hnv0 : -(fac * v2) ≠ 0 := by simpa using hnv
              refine ⟨⟨fun p hp => ?_, hwf_rec.sorted⟩, fun p hp => ?_, fun p hp => ?_⟩
              · rcases hrec.2.2.1 p hp with ⟨v', hmem⟩ | ⟨v', hmem⟩
                · rcases List.mem_cons.mp hmem with heq | hmem'
                  · cases heq; exact h21
                  · exact Nat.lt_trans h21 (h1.sorted.1 (p.1, v') hmem')
                · exact h2.sorted.1 (p.1, v') hmem
              · rcases List.mem_cons.mp hp with rfl | hp'
                · exact h2.lt_n (j2, v2) List.mem_cons_self
                · exact hwf_rec.lt_n p hp'
              · rcases List.mem_cons.mp hp with rfl | hp'
                · exact hnv0
                · exact hwf_rec.nz p hp'
          · intro c hs1 hs2
            unfold rowSubScaled; simp only [h12, h21, ↓reduceIte]
            by_cases hnv : (-(fac * v2) == 0) = true
            · have hnv0 : -(fac * v2) = 0 := by simpa using hnv
              simp only [hnv, ↓reduceIte]
              rw [hrec.2.1 c hs1 hs2.2]
              by_cases hj2c : j2 = c
              · subst hj2c
                have h01 : rowLookup ((j1, v1) :: t1) j2 = 0 := rowLookup_eq_zero_of_lt_head hs1 h21
                have h02 : rowLookup t2 j2 = 0 := rowLookup_eq_zero_of_not_mem fun p hp => by
                  have := hs2.1 p hp; omega
                rw [h01, h02]; unfold rowLookup; simp only [beq_self_eq_true, ↓reduceIte]; linarith
              · have hbeq : (j2 == c) = false := beq_false_of_ne hj2c
                conv_rhs => arg 2; arg 2; unfold rowLookup; simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
            · simp only [hnv, Bool.false_eq_true, ↓reduceIte]
              by_cases hj2c : j2 = c
              · subst hj2c
                have h01 : rowLookup ((j1, v1) :: t1) j2 = 0 := rowLookup_eq_zero_of_lt_head hs1 h21
                rw [h01]; unfold rowLookup; simp
              · have hbeq : (j2 == c) = false := beq_false_of_ne hj2c
                conv_lhs => unfold rowLookup; simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
                rw [hrec.2.1 c hs1 hs2.2]
                conv_rhs => arg 2; arg 2; unfold rowLookup; simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
          · intro p hp
            unfold rowSubScaled at hp; simp only [h12, h21, ↓reduceIte] at hp
            by_cases hnv : (-(fac * v2) == 0) = true
            · simp only [hnv, ↓reduceIte] at hp
              rcases hrec.2.2.1 p hp with ⟨v', h⟩ | ⟨v', h⟩
              · exact Or.inl ⟨v', h⟩
              · exact Or.inr ⟨v', List.mem_cons_of_mem _ h⟩
            · simp only [hnv, Bool.false_eq_true, ↓reduceIte] at hp
              rcases List.mem_cons.mp hp with rfl | hp'
              · exact Or.inr ⟨v2, List.mem_cons_self⟩
              · rcases hrec.2.2.1 p hp' with ⟨v', h⟩ | ⟨v', h⟩
                · exact Or.inl ⟨v', h⟩
                · exact Or.inr ⟨v', List.mem_cons_of_mem _ h⟩
          · unfold rowSubScaled; simp only [h12, h21, ↓reduceIte]
            have hs := hrec.2.2.2
            split_ifs <;> simp at hs ⊢ <;> omega
        · have hjeq : j1 = j2 := by omega
          subst hjeq
          have hrec := ih t1 t2 (by simp at hlen ⊢; omega)
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro n h1 h2
            unfold rowSubScaled; simp only [h12, ↓reduceIte]
            have hwf1 : WF n t1 :=
              ⟨h1.sorted.2, fun p hp => h1.lt_n p (List.mem_cons_of_mem _ hp), fun p hp => h1.nz p (List.mem_cons_of_mem _ hp)⟩
            have hwf2 : WF n t2 :=
              ⟨h2.sorted.2, fun p hp => h2.lt_n p (List.mem_cons_of_mem _ hp), fun p hp => h2.nz p (List.mem_cons_of_mem _ hp)⟩
            have hwf_rec := hrec.1 hwf1 hwf2
            by_cases hnv : (v1 - fac * v2 == 0) = true
            · simp only [hnv, ↓reduceIte]; exact hwf_rec
            · simp only [hnv, Bool.false_eq_true, ↓reduceIte]
              have hnv0 : v1 - fac * v2 ≠ 0 := by simpa using hnv
              refine ⟨⟨fun p hp => ?_, hwf_rec.sorted⟩, fun p hp => ?_, fun p hp => ?_⟩
              · rcases hrec.2.2.1 p hp with ⟨v', hmem⟩ | ⟨v', hmem⟩
                · exact h1.sorted.1 (p.1, v') hmem
                · exact h2.sorted.1 (p.1, v') hmem
              · rcases List.mem_cons.mp hp with rfl | hp'
                · exact h1.lt_n (j1, v1) List.mem_cons_self
                · exact hwf_rec.lt_n p hp'
              · rcases List.mem_cons.mp hp with rfl | hp'
                · exact hnv0
                · exact hwf_rec.nz p hp'
          · intro c hs1 hs2
            unfold rowSubScaled; simp only [h12, ↓reduceIte]
            by_cases hnv : (v1 - fac * v2 == 0) = true
            · have hnv0 : v1 - fac * v2 = 0 := by simpa using hnv
              simp only [hnv, ↓reduceIte]
              rw [hrec.2.1 c hs1.2 hs2.2]
              by_cases hjc : j1 = c
              · subst hjc
                have h01 : rowLookup t1 j1 = 0 := rowLookup_eq_zero_of_not_mem fun p hp => by
                  have := hs1.1 p hp; omega
                have h02 : rowLookup t2 j1 = 0 := rowLookup_eq_zero_of_not_mem fun p hp => by
                  have := hs2.1 p hp; omega
                rw [h01, h02]; unfold rowLookup; simp only [beq_self_eq_true, ↓reduceIte]; linarith
              · have hbeq : (j1 == c) = false := beq_false_of_ne hjc
                conv_rhs => unfold rowLookup; simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
            · simp only [hnv, Bool.false_eq_true, ↓reduceIte]
              by_cases hjc : j1 = c
              · subst hjc; unfold rowLookup; simp
              · have hbeq : (j1 == c) = false := beq_false_of_ne hjc
                unfold rowLookup; simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
                exact hrec.2.1 c hs1.2 hs2.2
          · intro p hp
            unfold rowSubScaled at hp; simp only [h12, ↓reduceIte] at hp
            by_cases hnv : (v1 - fac * v2 == 0) = true
            · simp only [hnv, ↓reduceIte] at hp
              rcases hrec.2.2.1 p hp with ⟨v', h⟩ | ⟨v', h⟩
              · exact Or.inl ⟨v', List.mem_cons_of_mem _ h⟩
              · exact Or.inr ⟨v', List.mem_cons_of_mem _ h⟩
            · simp only [hnv, Bool.false_eq_true, ↓reduceIte] at hp
              rcases List.mem_cons.mp hp with rfl | hp'
              · exact Or.inl ⟨v1, List.mem_cons_self⟩
              · rcases hrec.2.2.1 p hp' with ⟨v', h⟩ | ⟨v', h⟩
                · exact Or.inl ⟨v', List.mem_cons_of_mem _ h⟩
                · exact Or.inr ⟨v', List.mem_cons_of_mem _ h⟩
          · unfold rowSubScaled; simp only [h12, ↓reduceIte]
            have hs := hrec.2.2.2
            split_ifs <;> simp at hs ⊢ <;> omega

/-! ## Section 3: `collectNames` & `instToEqRow` Bridge to `specFor` -/

private def appearsIn (name : String) (instructions : List Instruction) : Prop :=
  ∃ inst ∈ instructions, match inst with
    | .fixed n _ _ => n = name
    | .relative n fn _ _ => n = name ∨ fn = name
    | .between n a b => n = name ∨ a = name ∨ b = name

private def specFor (instructions : List Instruction) (target : String) (result : Int × Int) : Prop :=
  ∃ solution : Std.HashMap String (Int × Int),
    (∀ name, name ∈ solution ↔ appearsIn name instructions) ∧
    (∀ inst ∈ instructions, match inst with
      | .fixed n x y => solution[n]! = ⟨x, y⟩
      | .relative n fn δx δy => solution[n]! = ⟨solution[fn]!.1 + δx, solution[fn]!.2 + δy⟩
      | .between n a b =>
          2 * solution[n]!.1 = solution[a]!.1 + solution[b]!.1 ∧
          2 * solution[n]!.2 = solution[a]!.2 + solution[b]!.2) ∧
    solution[target]? = some result

private lemma specPart1_iff (xs : List Instruction) (r : Int × Int) :
    Day07.specPart1 xs r ↔ specFor xs "SHOVEL" r := Iff.rfl

private lemma specPart2_iff (xs : List Instruction) (r : Int × Int) :
    Day07.specPart2 xs r ↔ specFor xs "X" r := Iff.rfl

private lemma hm_getElem!_of_getElem?_eq_some {α β : Type} [BEq α] [Hashable α] [EquivBEq α]
    [LawfulHashable α] [Inhabited β] (m : Std.HashMap α β) (k : α) (v : β) (h : m[k]? = some v) :
    m[k]! = v := by
  have hm : k ∈ m := Std.HashMap.mem_iff_isSome_getElem?.mpr (by simp [h])
  have h1 : m[k]! = m[k]'hm := getElem!_pos m k hm
  have h2 : m[k]? = some (m[k]'hm) := Std.HashMap.getElem?_eq_some_getElem hm
  rw [h] at h2
  exact h1.trans (Option.some.inj h2).symm

private def addNameStep (st : Array String × Std.HashMap String Nat) (s : String) :
    Array String × Std.HashMap String Nat :=
  if st.2.contains s then st else (st.1.push s, st.2.insert s st.1.size)

private def collectNamesStep (st : Array String × Std.HashMap String Nat) (inst : Instruction) :
    Array String × Std.HashMap String Nat :=
  match inst with
  | .fixed n _ _ => addNameStep st n
  | .relative n fn _ _ => addNameStep (addNameStep st n) fn
  | .between n a b => addNameStep (addNameStep (addNameStep st n) a) b

private lemma collectNames_eq_foldl (instructions : List Instruction) :
    collectNames instructions = instructions.foldl collectNamesStep (#[], {}) := by
  unfold collectNames
  dsimp only [Id.run, Bind.bind, Pure.pure]
  have hf : ∀ (l : List Instruction) (st : Array String × Std.HashMap String Nat),
      forIn (m := Id) l st (fun inst st =>
        let addName := fun (names : Array String) (idx : Std.HashMap String Nat) (s : String) =>
          if idx.contains s = true then (names, idx) else (names.push s, idx.insert s names.size)
        match inst with
        | .fixed n _ _ => ForInStep.yield (addName st.1 st.2 n)
        | .relative n fn _ _ =>
          let p := addName st.1 st.2 n
          ForInStep.yield (addName p.1 p.2 fn)
        | .between n a b =>
          let p := addName st.1 st.2 n
          let q := addName p.1 p.2 a
          ForInStep.yield (addName q.1 q.2 b)) =
      l.foldl collectNamesStep st := by
    intro l
    induction l with
    | nil => intro st; rfl
    | cons inst ls ih =>
      intro st
      simp only [List.forIn_cons, List.foldl_cons, Bind.bind]
      cases inst <;> exact ih _
  exact hf instructions (#[], ∅)

private lemma addNameStep_size_le (st : Array String × Std.HashMap String Nat) (s : String) :
    (addNameStep st s).1.size ≤ st.1.size + 1 := by
  unfold addNameStep
  split_ifs <;> simp

private lemma collectNames_size_le (instructions : List Instruction) :
    (collectNames instructions).1.size ≤ 3 * instructions.length := by
  rw [collectNames_eq_foldl]
  have hgen : ∀ (l : List Instruction) (st : Array String × Std.HashMap String Nat),
      (l.foldl collectNamesStep st).1.size ≤ st.1.size + 3 * l.length := by
    intro l
    induction l with
    | nil => intro st; simp
    | cons inst rest ih =>
      intro st
      simp only [List.foldl_cons, List.length_cons]
      have h1 := ih (collectNamesStep st inst)
      have hstep : (collectNamesStep st inst).1.size ≤ st.1.size + 3 := by
        cases inst with
        | fixed n _ _ => have := addNameStep_size_le st n; dsimp only [collectNamesStep]; omega
        | relative n fn _ _ =>
          have := addNameStep_size_le st n
          have := addNameStep_size_le (addNameStep st n) fn
          dsimp only [collectNamesStep]; omega
        | between n a b =>
          have := addNameStep_size_le st n
          have := addNameStep_size_le (addNameStep st n) a
          have := addNameStep_size_le (addNameStep (addNameStep st n) a) b
          dsimp only [collectNamesStep]; omega
      omega
  simpa using hgen instructions (#[], {})

private structure NameBijection (names : Array String) (idx : Std.HashMap String Nat) : Prop where
  mem_iff_lt : ∀ s j, idx[s]? = some j → j < names.size ∧ names[j]? = some s
  get_inv : ∀ j (hj : j < names.size), idx[names[j]'hj]? = some j

private lemma addNameStep_inv (st : Array String × Std.HashMap String Nat)
    (h : NameBijection st.1 st.2) (s : String) :
    NameBijection (addNameStep st s).1 (addNameStep st s).2 ∧
    (∀ x, x ∈ (addNameStep st s).2 ↔ x ∈ st.2 ∨ x = s) := by
  unfold addNameStep
  by_cases hc : st.2.contains s = true
  · simp only [hc, ↓reduceIte]
    refine ⟨h, fun x => ⟨Or.inl, fun hx => hx.elim id fun hxs => hxs ▸ Std.HashMap.contains_iff_mem.mp hc⟩⟩
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    have hnotmem : s ∉ st.2 := fun hm => hc (Std.HashMap.contains_iff_mem.mpr hm)
    constructor
    · refine ⟨?_, ?_⟩
      · intro x j hj
        rw [Std.HashMap.getElem?_insert] at hj
        by_cases hsx : (s == x) = true
        · have heq : s = x := eq_of_beq hsx
          subst heq
          simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hj
          subst hj
          exact ⟨by simp, by simp⟩
        · simp only [hsx, Bool.false_eq_true, ↓reduceIte] at hj
          obtain ⟨hjl, hnj⟩ := h.mem_iff_lt x j hj
          refine ⟨by simp; omega, ?_⟩
          rw [Array.getElem?_push_lt hjl]
          rw [Array.getElem?_eq_getElem hjl] at hnj
          exact hnj
      · intro j hj
        rw [Array.size_push] at hj
        by_cases hjeq : j = st.1.size
        · subst hjeq; simp [Array.getElem_push_eq]
        · have hjlt : j < st.1.size := by omega
          rw [Array.getElem_push_lt hjlt, Std.HashMap.getElem?_insert]
          have hne : (s == st.1[j]'hjlt) = false := by
            by_contra hbt
            simp only [Bool.not_eq_false] at hbt
            have heq : s = st.1[j]'hjlt := eq_of_beq hbt
            have hmem : st.1[j]'hjlt ∈ st.2 :=
              Std.HashMap.mem_iff_isSome_getElem?.mpr (by simp [h.get_inv j hjlt])
            exact hnotmem (heq ▸ hmem)
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          exact h.get_inv j hjlt
    · intro x
      rw [Std.HashMap.mem_insert]
      simp only [beq_iff_eq]
      tauto

private lemma collectNames_spec (instructions : List Instruction) :
    let (names, idx) := collectNames instructions
    NameBijection names idx ∧ (∀ s, s ∈ idx ↔ appearsIn s instructions) := by
  rw [collectNames_eq_foldl]
  have hgen : ∀ (l : List Instruction) (st : Array String × Std.HashMap String Nat),
      NameBijection st.1 st.2 →
      let res := l.foldl collectNamesStep st
      NameBijection res.1 res.2 ∧ (∀ s, s ∈ res.2 ↔ s ∈ st.2 ∨ appearsIn s l) := by
    intro l
    induction l with
    | nil =>
      intro st hst; refine ⟨hst, fun s => ?_⟩; simp [appearsIn]
    | cons inst rest ih =>
      intro st hst
      simp only [List.foldl_cons]
      have hstep : NameBijection (collectNamesStep st inst).1 (collectNamesStep st inst).2 ∧
          (∀ s, s ∈ (collectNamesStep st inst).2 ↔ s ∈ st.2 ∨
            match inst with
            | .fixed n _ _ => n = s
            | .relative n fn _ _ => n = s ∨ fn = s
            | .between n a b => n = s ∨ a = s ∨ b = s) := by
        cases inst with
        | fixed n _ _ =>
          have h1 := addNameStep_inv st hst n
          exact ⟨h1.1, fun s => by dsimp only [collectNamesStep]; rw [h1.2]; simp [eq_comm]⟩
        | relative n fn _ _ =>
          have h1 := addNameStep_inv st hst n
          have h2 := addNameStep_inv _ h1.1 fn
          refine ⟨h2.1, fun s => ?_⟩
          dsimp only [collectNamesStep]; rw [h2.2, h1.2]
          constructor
          · rintro ((hs | rfl) | rfl)
            · exact Or.inl hs
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
          · rintro (hs | rfl | rfl)
            · exact Or.inl (Or.inl hs)
            · exact Or.inl (Or.inr rfl)
            · exact Or.inr rfl
        | between n a b =>
          have h1 := addNameStep_inv st hst n
          have h2 := addNameStep_inv _ h1.1 a
          have h3 := addNameStep_inv _ h2.1 b
          refine ⟨h3.1, fun s => ?_⟩
          dsimp only [collectNamesStep]; rw [h3.2, h2.2, h1.2]
          constructor
          · rintro (((hs | rfl) | rfl) | rfl)
            · exact Or.inl hs
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr rfl))
          · rintro (hs | rfl | rfl | rfl)
            · exact Or.inl (Or.inl (Or.inl hs))
            · exact Or.inl (Or.inl (Or.inr rfl))
            · exact Or.inl (Or.inr rfl)
            · exact Or.inr rfl
      have hrec := ih (collectNamesStep st inst) hstep.1
      refine ⟨hrec.1, fun s => ?_⟩
      rw [hrec.2, hstep.2]
      constructor
      · rintro ((hs | hinst) | ⟨i, hi, hmatch⟩)
        · exact Or.inl hs
        · exact Or.inr ⟨inst, List.mem_cons_self, hinst⟩
        · exact Or.inr ⟨i, List.mem_cons_of_mem inst hi, hmatch⟩
      · rintro (hs | ⟨i, hi, hmatch⟩)
        · exact Or.inl (Or.inl hs)
        · rcases List.mem_cons.mp hi with rfl | hi'
          · exact Or.inl (Or.inr hmatch)
          · exact Or.inr ⟨i, hi', hmatch⟩
  have hinit : NameBijection (#[] : Array String) ({} : Std.HashMap String Nat) :=
    ⟨fun _ _ h => by simp at h, fun _ hj => by simp at hj⟩
  have h := hgen instructions (#[], {}) hinit
  exact ⟨h.1, fun s => by rw [h.2]; simp⟩

private lemma getD_lt_of_appearsIn {instructions : List Instruction}
    {names : Array String} {idx : Std.HashMap String Nat}
    (hbij : NameBijection names idx) (hmem : ∀ s, s ∈ idx ↔ appearsIn s instructions)
    {s : String} (happ : appearsIn s instructions) :
    idx.getD s names.size < names.size ∧ idx[s]? = some (idx.getD s names.size) := by
  have hm : s ∈ idx := (hmem s).mpr happ
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp (Std.HashMap.mem_iff_isSome_getElem?.mp hm)
  have hgd : idx.getD s names.size = j := by rw [Std.HashMap.getD_eq_getD_getElem?, hj]; rfl
  rw [hgd]
  exact ⟨(hbij.mem_iff_lt s j hj).1, hj⟩

private lemma instToEqRow_wf {instructions : List Instruction}
    {names : Array String} {idx : Std.HashMap String Nat}
    (hbij : NameBijection names idx) (hmem : ∀ s, s ∈ idx ↔ appearsIn s instructions)
    {inst : Instruction} (hinst : inst ∈ instructions) :
    WF names.size (instToEqRow idx names.size inst).1 := by
  have hwf0 : WF names.size [] := ⟨trivial, fun _ h => by simp at h, fun _ h => by simp at h⟩
  cases inst with
  | fixed name x y =>
    have h1 := (getD_lt_of_appearsIn hbij hmem ⟨.fixed name x y, hinst, rfl⟩).1
    exact addTerm_wf _ h1 1 hwf0
  | relative name fn dx dy =>
    have h1 := (getD_lt_of_appearsIn hbij hmem ⟨.relative name fn dx dy, hinst, Or.inl rfl⟩).1
    have h2 := (getD_lt_of_appearsIn hbij hmem ⟨.relative name fn dx dy, hinst, Or.inr rfl⟩).1
    exact addTerm_wf _ h1 1 (addTerm_wf _ h2 (-1) hwf0)
  | between name a b =>
    have h1 := (getD_lt_of_appearsIn hbij hmem ⟨.between name a b, hinst, Or.inl rfl⟩).1
    have h2 := (getD_lt_of_appearsIn hbij hmem ⟨.between name a b, hinst, Or.inr (Or.inl rfl)⟩).1
    have h3 := (getD_lt_of_appearsIn hbij hmem ⟨.between name a b, hinst, Or.inr (Or.inr rfl)⟩).1
    exact addTerm_wf _ h1 2 (addTerm_wf _ h2 (-1) (addTerm_wf _ h3 (-1) hwf0))

private lemma sum_rowLookup_addTerm {n : Nat} (k : Nat) (hk : k < n) (a : Rat)
    {row : SparseRow} (hs : Sorted row) (v : Fin n → Rat) :
    (∑ j : Fin n, rowLookup (addTerm k a row) j.val * v j) =
      a * v ⟨k, hk⟩ + ∑ j : Fin n, rowLookup row j.val * v j := by
  have h1 : ∀ j : Fin n, rowLookup (addTerm k a row) j.val * v j =
      (if j = ⟨k, hk⟩ then a * v j else 0) + rowLookup row j.val * v j := by
    intro j
    rw [addTerm_lookup k a j.val hs]
    by_cases hjk : j = ⟨k, hk⟩
    · subst hjk; simp [add_mul]
    · have hne : j.val ≠ k := fun h => hjk (Fin.ext h)
      simp [hjk, hne]
  simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma instToEqRow_eval {instructions : List Instruction}
    {names : Array String} {idx : Std.HashMap String Nat}
    (hbij : NameBijection names idx) (hmem : ∀ s, s ∈ idx ↔ appearsIn s instructions)
    {inst : Instruction} (hinst : inst ∈ instructions) (v : Fin names.size → Rat) :
    let eqr := instToEqRow idx names.size inst
    match inst with
    | .fixed name x y =>
      (∑ j : Fin names.size, rowLookup eqr.1 j.val * v j) =
        v ⟨idx.getD name names.size, (getD_lt_of_appearsIn hbij hmem ⟨.fixed name x y, hinst, rfl⟩).1⟩ ∧
      eqr.2.1 = (x : Rat) ∧ eqr.2.2 = (y : Rat)
    | .relative name fn dx dy =>
      (∑ j : Fin names.size, rowLookup eqr.1 j.val * v j) =
        v ⟨idx.getD name names.size, (getD_lt_of_appearsIn hbij hmem ⟨.relative name fn dx dy, hinst, Or.inl rfl⟩).1⟩ -
        v ⟨idx.getD fn names.size, (getD_lt_of_appearsIn hbij hmem ⟨.relative name fn dx dy, hinst, Or.inr rfl⟩).1⟩ ∧
      eqr.2.1 = (dx : Rat) ∧ eqr.2.2 = (dy : Rat)
    | .between name a b =>
      (∑ j : Fin names.size, rowLookup eqr.1 j.val * v j) =
        2 * v ⟨idx.getD name names.size, (getD_lt_of_appearsIn hbij hmem ⟨.between name a b, hinst, Or.inl rfl⟩).1⟩ -
        v ⟨idx.getD a names.size, (getD_lt_of_appearsIn hbij hmem ⟨.between name a b, hinst, Or.inr (Or.inl rfl)⟩).1⟩ -
        v ⟨idx.getD b names.size, (getD_lt_of_appearsIn hbij hmem ⟨.between name a b, hinst, Or.inr (Or.inr rfl)⟩).1⟩ ∧
      eqr.2.1 = 0 ∧ eqr.2.2 = 0 := by
  have hwf0 : WF names.size [] := ⟨trivial, fun _ h => by simp at h, fun _ h => by simp at h⟩
  cases inst with
  | fixed name x y =>
    have h1 := (getD_lt_of_appearsIn hbij hmem ⟨.fixed name x y, hinst, rfl⟩).1
    dsimp only [instToEqRow]
    rw [sum_rowLookup_addTerm _ h1 1 (show Sorted [] from trivial) v]
    simp [rowLookup]
  | relative name fn dx dy =>
    have h1 := (getD_lt_of_appearsIn hbij hmem ⟨.relative name fn dx dy, hinst, Or.inl rfl⟩).1
    have h2 := (getD_lt_of_appearsIn hbij hmem ⟨.relative name fn dx dy, hinst, Or.inr rfl⟩).1
    dsimp only [instToEqRow]
    rw [sum_rowLookup_addTerm _ h1 1 (addTerm_wf _ h2 (-1) hwf0).sorted v,
        sum_rowLookup_addTerm _ h2 (-1) (show Sorted [] from trivial) v]
    simp [rowLookup]; ring
  | between name a b =>
    have h1 := (getD_lt_of_appearsIn hbij hmem ⟨.between name a b, hinst, Or.inl rfl⟩).1
    have h2 := (getD_lt_of_appearsIn hbij hmem ⟨.between name a b, hinst, Or.inr (Or.inl rfl)⟩).1
    have h3 := (getD_lt_of_appearsIn hbij hmem ⟨.between name a b, hinst, Or.inr (Or.inr rfl)⟩).1
    dsimp only [instToEqRow]
    rw [sum_rowLookup_addTerm _ h1 2 (addTerm_wf _ h2 (-1) (addTerm_wf _ h3 (-1) hwf0)).sorted v,
        sum_rowLookup_addTerm _ h2 (-1) (addTerm_wf _ h3 (-1) hwf0).sorted v,
        sum_rowLookup_addTerm _ h3 (-1) (show Sorted [] from trivial) v]
    simp [rowLookup]; ring

private lemma initRows_sat (instructions : List Instruction) (target : String) (r : Int × Int)
    (hspec : specFor instructions target r) :
    let (names, idx) := collectNames instructions
    let n := names.size
    let instArr := instructions.toArray
    let initRows := Array.ofFn (n := instArr.size) fun i => instToEqRow idx n (instArr[i.val]'i.isLt)
    ∃ (sIdx : Nat) (hs : sIdx < n) (vx vy : Fin n → Rat),
      idx[target]? = some sIdx ∧
      vx ⟨sIdx, hs⟩ = (r.1 : Rat) ∧
      vy ⟨sIdx, hs⟩ = (r.2 : Rat) ∧
      (∀ i < instArr.size, (∑ j : Fin n, rowLookup initRows[i]!.1 j.val * vx j) = initRows[i]!.2.1) ∧
      (∀ i < instArr.size, (∑ j : Fin n, rowLookup initRows[i]!.1 j.val * vy j) = initRows[i]!.2.2) := by
  have hcs := collectNames_spec instructions
  rcases hcol : collectNames instructions with ⟨names, idx⟩
  rw [hcol] at hcs
  obtain ⟨hbij, hmem_iff⟩ := hcs
  rcases hspec with ⟨solution, hdom, heq, htarg⟩
  have htarg_mem : target ∈ solution := Std.HashMap.mem_iff_isSome_getElem?.mpr (by simp [htarg])
  have htarg_idx : target ∈ idx := (hmem_iff target).mpr ((hdom target).mp htarg_mem)
  obtain ⟨sIdx, hsIdx⟩ := Option.isSome_iff_exists.mp (Std.HashMap.mem_iff_isSome_getElem?.mp htarg_idx)
  obtain ⟨hs_lt, hnames_s⟩ := hbij.mem_iff_lt target sIdx hsIdx
  let vx : Fin names.size → Rat := fun j => (solution[names[j.val]'j.isLt]!.1 : Rat)
  let vy : Fin names.size → Rat := fun j => (solution[names[j.val]'j.isLt]!.2 : Rat)
  refine ⟨sIdx, hs_lt, vx, vy, hsIdx, ?_, ?_, ?_, ?_⟩
  · have hget : names[sIdx]? = some (names[sIdx]'hs_lt) := Array.getElem?_eq_getElem hs_lt
    rw [hget] at hnames_s
    have hns : names[sIdx]'hs_lt = target := Option.some.inj hnames_s
    have hsol : solution[target]! = r := hm_getElem!_of_getElem?_eq_some solution target r htarg
    simp only [vx, hns, hsol]
  · have hget : names[sIdx]? = some (names[sIdx]'hs_lt) := Array.getElem?_eq_getElem hs_lt
    rw [hget] at hnames_s
    have hns : names[sIdx]'hs_lt = target := Option.some.inj hnames_s
    have hsol : solution[target]! = r := hm_getElem!_of_getElem?_eq_some solution target r htarg
    simp only [vy, hns, hsol]
  · intro i hi
    have hinst_mem : instructions.toArray[i]'hi ∈ instructions := by simp
    have hget : (Array.ofFn (n := instructions.toArray.size) fun i =>
        instToEqRow idx names.size (instructions.toArray[i.val]'i.isLt))[i]! =
        instToEqRow idx names.size (instructions.toArray[i]'hi) := by
      rw [getElem!_pos _ i (by simpa using hi), Array.getElem_ofFn]
    rw [hget]
    have hname_eq : ∀ (s : String) (happ : appearsIn s instructions),
        names[idx.getD s names.size]'(getD_lt_of_appearsIn hbij hmem_iff happ).1 = s := by
      intro s happ
      have hj := (getD_lt_of_appearsIn hbij hmem_iff happ).2
      have hlt := (getD_lt_of_appearsIn hbij hmem_iff happ).1
      have hns := (hbij.mem_iff_lt s _ hj).2
      rw [Array.getElem?_eq_getElem hlt] at hns
      exact Option.some.inj hns
    generalize hinst : instructions.toArray[i]'hi = inst at hinst_mem ⊢
    have heval := instToEqRow_eval hbij hmem_iff hinst_mem vx
    have hsol := heq inst hinst_mem
    cases inst with
    | fixed name x y =>
      dsimp only at heval hsol ⊢
      simp only [vx, hname_eq name ⟨_, hinst_mem, rfl⟩, hsol] at heval
      exact heval.1.trans heval.2.1.symm
    | relative name fn dx dy =>
      dsimp only at heval hsol ⊢
      simp only [vx, hname_eq name ⟨_, hinst_mem, Or.inl rfl⟩,
        hname_eq fn ⟨_, hinst_mem, Or.inr rfl⟩, hsol] at heval
      rw [heval.1, heval.2.1]; push_cast; ring
    | between name a b =>
      dsimp only at heval hsol ⊢
      simp only [vx, hname_eq name ⟨_, hinst_mem, Or.inl rfl⟩,
        hname_eq a ⟨_, hinst_mem, Or.inr (Or.inl rfl)⟩,
        hname_eq b ⟨_, hinst_mem, Or.inr (Or.inr rfl)⟩] at heval
      have h1 := heval.1; have h2 := heval.2.1
      rw [h1, h2]
      have hx : (2 * solution[name]!.1 : Int) = solution[a]!.1 + solution[b]!.1 := hsol.1
      have hx' : ((2 * solution[name]!.1 : Int) : Rat) = ((solution[a]!.1 + solution[b]!.1 : Int) : Rat) :=
        congrArg Int.cast hx
      push_cast at hx'; linarith
  · intro i hi
    have hinst_mem : instructions.toArray[i]'hi ∈ instructions := by simp
    have hget : (Array.ofFn (n := instructions.toArray.size) fun i =>
        instToEqRow idx names.size (instructions.toArray[i.val]'i.isLt))[i]! =
        instToEqRow idx names.size (instructions.toArray[i]'hi) := by
      rw [getElem!_pos _ i (by simpa using hi), Array.getElem_ofFn]
    rw [hget]
    have hname_eq : ∀ (s : String) (happ : appearsIn s instructions),
        names[idx.getD s names.size]'(getD_lt_of_appearsIn hbij hmem_iff happ).1 = s := by
      intro s happ
      have hj := (getD_lt_of_appearsIn hbij hmem_iff happ).2
      have hlt := (getD_lt_of_appearsIn hbij hmem_iff happ).1
      have hns := (hbij.mem_iff_lt s _ hj).2
      rw [Array.getElem?_eq_getElem hlt] at hns
      exact Option.some.inj hns
    generalize hinst : instructions.toArray[i]'hi = inst at hinst_mem ⊢
    have heval := instToEqRow_eval hbij hmem_iff hinst_mem vy
    have hsol := heq inst hinst_mem
    cases inst with
    | fixed name x y =>
      dsimp only at heval hsol ⊢
      simp only [vy, hname_eq name ⟨_, hinst_mem, rfl⟩, hsol] at heval
      exact heval.1.trans heval.2.2.symm
    | relative name fn dx dy =>
      dsimp only at heval hsol ⊢
      simp only [vy, hname_eq name ⟨_, hinst_mem, Or.inl rfl⟩,
        hname_eq fn ⟨_, hinst_mem, Or.inr rfl⟩, hsol] at heval
      rw [heval.1, heval.2.2]; push_cast; ring
    | between name a b =>
      dsimp only at heval hsol ⊢
      simp only [vy, hname_eq name ⟨_, hinst_mem, Or.inl rfl⟩,
        hname_eq a ⟨_, hinst_mem, Or.inr (Or.inl rfl)⟩,
        hname_eq b ⟨_, hinst_mem, Or.inr (Or.inr rfl)⟩] at heval
      have h1 := heval.1; have h2 := heval.2.2
      rw [h1, h2]
      have hy : (2 * solution[name]!.2 : Int) = solution[a]!.2 + solution[b]!.2 := hsol.2
      have hy' : ((2 * solution[name]!.2 : Int) : Rat) = ((solution[a]!.2 + solution[b]!.2 : Int) : Rat) :=
        congrArg Int.cast hy
      push_cast at hy'; linarith

private lemma unique_hom_zero (instructions : List Instruction) (target : String) (r : Int × Int)
    (hspec : specFor instructions target r)
    (huniq : ∀ r', specFor instructions target r' → r' = r) :
    let (names, idx) := collectNames instructions
    let n := names.size
    let instArr := instructions.toArray
    let initRows := Array.ofFn (n := instArr.size) fun i => instToEqRow idx n (instArr[i.val]'i.isLt)
    ∀ (sIdx : Nat) (hs : sIdx < n), idx[target]? = some sIdx →
      ∀ (d : Fin n → Rat),
        (∀ i < instArr.size, (∑ j : Fin n, rowLookup initRows[i]!.1 j.val * d j) = 0) →
        d ⟨sIdx, hs⟩ = 0 := by
  have hcs := collectNames_spec instructions
  rcases hcol : collectNames instructions with ⟨names, idx⟩
  rw [hcol] at hcs
  obtain ⟨hbij, hmem_iff⟩ := hcs
  dsimp only
  intro sIdx hs hsIdx d hhom
  rcases hspec with ⟨solution, hdom, heq, htarg⟩
  let D : Nat := (List.finRange names.size).foldl (fun acc j => acc * (d j).den) 1
  have hD_pos : 0 < D := by
    have hgen : ∀ (l : List (Fin names.size)) (acc : Nat), 0 < acc →
        0 < l.foldl (fun a j => a * (d j).den) acc := by
      intro l
      induction l with
      | nil => intro acc h; exact h
      | cons a as ih =>
        intro acc hacc
        exact ih _ (Nat.mul_pos hacc (d a).den_pos)
    exact hgen (List.finRange names.size) 1 Nat.one_pos
  have hD_dvd : ∀ j : Fin names.size, (d j).den ∣ D := by
    have hgen : ∀ (l : List (Fin names.size)) (acc : Nat),
        (∀ k, k ∣ acc → k ∣ l.foldl (fun a j => a * (d j).den) acc) ∧
        (∀ j ∈ l, (d j).den ∣ l.foldl (fun a j => a * (d j).den) acc) := by
      intro l
      induction l with
      | nil => intro acc; exact ⟨fun _ h => h, fun _ h => by simp at h⟩
      | cons a as ih =>
        intro acc
        simp only [List.foldl_cons]
        have hrec := ih (acc * (d a).den)
        refine ⟨fun k hk => hrec.1 k (dvd_mul_of_dvd_left hk _), fun j hj => ?_⟩
        rcases List.mem_cons.mp hj with rfl | hj'
        · exact hrec.1 _ (dvd_mul_left _ _)
        · exact hrec.2 j hj'
    intro j
    exact (hgen (List.finRange names.size) 1).2 j (List.mem_finRange j)
  let z : Fin names.size → Int := fun j => (d j).num * ((D / (d j).den : Nat) : Int)
  have hz_cast : ∀ j : Fin names.size, (z j : Rat) = (D : Rat) * d j := by
    intro j
    have hdvd := hD_dvd j
    have hmul : (D / (d j).den) * (d j).den = D := Nat.div_mul_cancel hdvd
    have hden_ne : ((d j).den : Rat) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (d j).den_pos)
    have hnum_div : d j = ((d j).num : Rat) / ((d j).den : Rat) := (Rat.num_div_den (d j)).symm
    have hcast_mul : ((D / (d j).den : Nat) : Rat) * ((d j).den : Rat) = (D : Rat) := by
      exact_mod_cast hmul
    change (((d j).num * ((D / (d j).den : Nat) : Int) : Int) : Rat) = (D : Rat) * d j
    rw [Int.cast_mul, Int.cast_natCast]
    conv_rhs => rw [hnum_div, ← hcast_mul]
    field_simp
  let solution' : Std.HashMap String (Int × Int) :=
    (List.finRange names.size).foldl (fun m j =>
      let nm := names[j.val]'j.isLt
      let old := solution[nm]!
      m.insert nm (old.1 + z j, old.2)) {}
  have hs' : (∀ k, k ∈ solution' ↔ ∃ j ∈ List.finRange names.size, names[j.val]'j.isLt = k) ∧
      (∀ j : Fin names.size, solution'[names[j.val]'j.isLt]? = some (solution[names[j.val]'j.isLt]!.1 + z j, solution[names[j.val]'j.isLt]!.2)) := by
    have hgen : ∀ (l : List (Fin names.size)) (m : Std.HashMap String (Int × Int)),
        l.Nodup →
        (∀ j ∈ l, names[j.val]'j.isLt ∉ m) →
        let m' := l.foldl (fun m j =>
          let nm := names[j.val]'j.isLt
          let old := solution[nm]!
          m.insert nm (old.1 + z j, old.2)) m
        (∀ k, k ∈ m' ↔ k ∈ m ∨ ∃ j ∈ l, names[j.val]'j.isLt = k) ∧
        (∀ j ∈ l, m'[names[j.val]'j.isLt]? = some (solution[names[j.val]'j.isLt]!.1 + z j, solution[names[j.val]'j.isLt]!.2)) ∧
        (∀ k, (∀ j ∈ l, names[j.val]'j.isLt ≠ k) → m'[k]? = m[k]?) := by
      intro l
      induction l with
      | nil =>
        intro m _ _
        exact ⟨fun k => by simp, fun _ h => by simp at h, fun _ _ => rfl⟩
      | cons a as ih =>
        intro m hnd hfresh
        simp only [List.foldl_cons]
        have hnd' := List.nodup_cons.mp hnd
        have hnames_inj : ∀ j1 j2 : Fin names.size, names[j1.val]'j1.isLt = names[j2.val]'j2.isLt → j1 = j2 := by
          intro j1 j2 heq
          have h1 := hbij.get_inv j1.val j1.isLt
          have h2 := hbij.get_inv j2.val j2.isLt
          rw [heq] at h1
          rw [h1] at h2
          exact Fin.ext (Option.some.inj h2)
        have hfresh' : ∀ j ∈ as, names[j.val]'j.isLt ∉
            m.insert (names[a.val]'a.isLt) (solution[names[a.val]'a.isLt]!.1 + z a, solution[names[a.val]'a.isLt]!.2) := by
          intro j hj hmem
          rw [Std.HashMap.mem_insert] at hmem
          rcases hmem with heq | hmem
          · have hja := hnames_inj a j (eq_of_beq heq)
            exact hnd'.1 (hja ▸ hj)
          · exact hfresh j (List.mem_cons_of_mem a hj) hmem
        have hrec := ih _ hnd'.2 hfresh'
        refine ⟨fun k => ?_, fun j hj => ?_, fun k hk => ?_⟩
        · rw [hrec.1 k, Std.HashMap.mem_insert]
          simp only [beq_iff_eq]
          constructor
          · rintro ((rfl | hm) | ⟨j, hj, rfl⟩)
            · exact Or.inr ⟨a, List.mem_cons_self, rfl⟩
            · exact Or.inl hm
            · exact Or.inr ⟨j, List.mem_cons_of_mem a hj, rfl⟩
          · rintro (hm | ⟨j, hj, rfl⟩)
            · exact Or.inl (Or.inr hm)
            · rcases List.mem_cons.mp hj with rfl | hj'
              · exact Or.inl (Or.inl rfl)
              · exact Or.inr ⟨j, hj', rfl⟩
        · rcases List.mem_cons.mp hj with hja | hj'
          · subst hja
            rw [hrec.2.2 (names[j.val]'j.isLt) (fun j' hj' heq => hnd'.1 (hnames_inj j' j heq ▸ hj'))]
            simp
          · exact hrec.2.1 j hj'
        · rw [hrec.2.2 k (fun j hj => hk j (List.mem_cons_of_mem a hj)), Std.HashMap.getElem?_insert]
          have hne : (names[a.val]'a.isLt == k) = false := beq_false_of_ne (hk a List.mem_cons_self)
          simp [hne]
    have h := hgen (List.finRange names.size) {} (List.nodup_finRange _) (fun _ _ => by simp)
    refine ⟨fun k => by rw [h.1 k]; simp, fun j => h.2.1 j (List.mem_finRange j)⟩
  have hsol'_get : ∀ (s : String) (happ : appearsIn s instructions),
      solution'[s]! = (solution[s]!.1 + z ⟨idx.getD s names.size, (getD_lt_of_appearsIn hbij hmem_iff happ).1⟩, solution[s]!.2) := by
    intro s happ
    have hlt := (getD_lt_of_appearsIn hbij hmem_iff happ).1
    have hj := (getD_lt_of_appearsIn hbij hmem_iff happ).2
    have hns := (hbij.mem_iff_lt s _ hj).2
    rw [Array.getElem?_eq_getElem hlt] at hns
    have heq_nm : names[idx.getD s names.size]'hlt = s := Option.some.inj hns
    have hq := hs'.2 ⟨idx.getD s names.size, hlt⟩
    rw [heq_nm] at hq
    exact hm_getElem!_of_getElem?_eq_some solution' s _ hq
  have hspec' : specFor instructions target (r.1 + z ⟨sIdx, hs⟩, r.2) := by
    refine ⟨solution', ?_, ?_, ?_⟩
    · intro k
      rw [hs'.1 k]
      constructor
      · rintro ⟨j, _, rfl⟩
        have hm : names[j.val]'j.isLt ∈ idx :=
          Std.HashMap.mem_iff_isSome_getElem?.mpr (by simp [hbij.get_inv j.val j.isLt])
        exact (hmem_iff _).mp hm
      · intro happ
        have hm : k ∈ idx := (hmem_iff k).mpr happ
        obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp (Std.HashMap.mem_iff_isSome_getElem?.mp hm)
        obtain ⟨hj_lt, hnames_j⟩ := hbij.mem_iff_lt k j hj
        rw [Array.getElem?_eq_getElem hj_lt] at hnames_j
        exact ⟨⟨j, hj_lt⟩, List.mem_finRange _, Option.some.inj hnames_j⟩
    · intro inst hinst_mem
      have hinst_arr : inst ∈ instructions.toArray.toList := by simpa using hinst_mem
      obtain ⟨i_idx, hi_lt, hi_eq⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hinst_arr)
      have hhom_i := hhom i_idx hi_lt
      have hget : (Array.ofFn (n := instructions.toArray.size) fun i =>
          instToEqRow idx names.size (instructions.toArray[i.val]'i.isLt))[i_idx]! =
          instToEqRow idx names.size inst := by
        rw [getElem!_pos _ i_idx (by simpa using hi_lt), Array.getElem_ofFn]; simp only [hi_eq]
      rw [hget] at hhom_i
      have heval := instToEqRow_eval hbij hmem_iff hinst_mem d
      have hsol := heq inst hinst_mem
      cases inst with
      | fixed name x y =>
        dsimp only at heval hsol ⊢
        rw [heval.1] at hhom_i
        have hzn : (z ⟨idx.getD name names.size, (getD_lt_of_appearsIn hbij hmem_iff ⟨_, hinst_mem, rfl⟩).1⟩ : Rat) = 0 := by
          rw [hz_cast, hhom_i, mul_zero]
        have hzn_int : z ⟨idx.getD name names.size, (getD_lt_of_appearsIn hbij hmem_iff ⟨_, hinst_mem, rfl⟩).1⟩ = 0 := by
          exact_mod_cast hzn
        rw [hsol'_get name ⟨_, hinst_mem, rfl⟩, hzn_int, add_zero, hsol]
      | relative name fn dx dy =>
        dsimp only at heval hsol ⊢
        rw [heval.1] at hhom_i
        have h1 : (z ⟨idx.getD name names.size, (getD_lt_of_appearsIn hbij hmem_iff ⟨_, hinst_mem, Or.inl rfl⟩).1⟩ : Rat) -
            (z ⟨idx.getD fn names.size, (getD_lt_of_appearsIn hbij hmem_iff ⟨_, hinst_mem, Or.inr rfl⟩).1⟩ : Rat) = 0 := by
          rw [hz_cast, hz_cast, ← mul_sub, hhom_i, mul_zero]
        have h1_int : z ⟨idx.getD name names.size, (getD_lt_of_appearsIn hbij hmem_iff ⟨_, hinst_mem, Or.inl rfl⟩).1⟩ =
            z ⟨idx.getD fn names.size, (getD_lt_of_appearsIn hbij hmem_iff ⟨_, hinst_mem, Or.inr rfl⟩).1⟩ := by
          have : (z ⟨idx.getD name names.size, (getD_lt_of_appearsIn hbij hmem_iff ⟨_, hinst_mem, Or.inl rfl⟩).1⟩ : Rat) =
              (z ⟨idx.getD fn names.size, (getD_lt_of_appearsIn hbij hmem_iff ⟨_, hinst_mem, Or.inr rfl⟩).1⟩ : Rat) := by linarith
          exact_mod_cast this
        rw [hsol'_get name ⟨_, hinst_mem, Or.inl rfl⟩, hsol'_get fn ⟨_, hinst_mem, Or.inr rfl⟩, h1_int, hsol]
        simp [add_right_comm]
      | between name a b =>
        dsimp only at heval hsol ⊢
        rw [heval.1] at hhom_i
        have hlt_n := (getD_lt_of_appearsIn hbij hmem_iff ⟨_, hinst_mem, Or.inl rfl⟩).1
        have hlt_a := (getD_lt_of_appearsIn hbij hmem_iff ⟨_, hinst_mem, Or.inr (Or.inl rfl)⟩).1
        have hlt_b := (getD_lt_of_appearsIn hbij hmem_iff ⟨_, hinst_mem, Or.inr (Or.inr rfl)⟩).1
        have h1 : 2 * (z ⟨idx.getD name names.size, hlt_n⟩ : Rat) -
            (z ⟨idx.getD a names.size, hlt_a⟩ : Rat) -
            (z ⟨idx.getD b names.size, hlt_b⟩ : Rat) = 0 := by
          rw [hz_cast, hz_cast, hz_cast]
          have : (D : Rat) * (2 * d ⟨idx.getD name names.size, hlt_n⟩ - d ⟨idx.getD a names.size, hlt_a⟩ - d ⟨idx.getD b names.size, hlt_b⟩) = 0 := by
            rw [hhom_i, mul_zero]
          linarith
        have h1_int : 2 * z ⟨idx.getD name names.size, hlt_n⟩ =
            z ⟨idx.getD a names.size, hlt_a⟩ +
            z ⟨idx.getD b names.size, hlt_b⟩ := by
          have : ((2 * z ⟨idx.getD name names.size, hlt_n⟩ : Int) : Rat) =
              ((z ⟨idx.getD a names.size, hlt_a⟩ + z ⟨idx.getD b names.size, hlt_b⟩ : Int) : Rat) := by
            push_cast; linarith
          exact_mod_cast this
        rw [hsol'_get name ⟨_, hinst_mem, Or.inl rfl⟩,
            hsol'_get a ⟨_, hinst_mem, Or.inr (Or.inl rfl)⟩,
            hsol'_get b ⟨_, hinst_mem, Or.inr (Or.inr rfl)⟩]
        exact ⟨by dsimp only; linarith [hsol.1, h1_int], hsol.2⟩
    · have hnames_s := (hbij.mem_iff_lt target sIdx hsIdx).2
      rw [Array.getElem?_eq_getElem hs] at hnames_s
      have heq_nm : names[sIdx]'hs = target := Option.some.inj hnames_s
      have hq := hs'.2 ⟨sIdx, hs⟩
      rw [heq_nm] at hq
      have hsol : solution[target]! = r := hm_getElem!_of_getElem?_eq_some solution target r htarg
      rw [hsol] at hq
      exact hq
  have hr_eq := huniq _ hspec'
  have hz_s : z ⟨sIdx, hs⟩ = 0 := by
    have := congrArg Prod.fst hr_eq
    dsimp only at this; omega
  have hD_ne : (D : Rat) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hD_pos)
  have hDd : (D : Rat) * d ⟨sIdx, hs⟩ = 0 := by
    rw [← hz_cast ⟨sIdx, hs⟩, hz_s]; rfl
  exact (mul_eq_zero.mp hDd).resolve_left hD_ne

/-! ## Section 4: Sparse Gauss-Jordan Invariants & Step Bounds -/

private lemma popBucketList_spec (m sz : Nat) (hsz : 1 ≤ sz) (used : Array Bool) (rows : Array EqRow)
    (b : List Nat) :
    ∀ p, (popBucketList m sz used rows b).1 = some p →
      p < m ∧ used[p]! = false ∧ rows[p]!.1 ≠ [] := by
  induction b with
  | nil => intro p hp; simp [popBucketList] at hp
  | cons r rest ih =>
    intro p hp
    unfold popBucketList at hp
    by_cases hcond : (r < m && !used[r]! && rows[r]!.1.length == sz) = true
    · simp only [hcond, ↓reduceIte, Option.some.injEq] at hp
      subst hp
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_iff_eq] at hcond
      refine ⟨hcond.1.1, hcond.1.2, ?_⟩
      intro hemp; rw [hemp] at hcond; simp at hcond; omega
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hp
      exact ih p hp

private lemma scanBestRow_spec (m : Nat) (used : Array Bool) (rows : Array EqRow) :
    (∀ p, scanBestRow m used rows = some p → p < m ∧ used[p]! = false ∧ rows[p]!.1 ≠ []) ∧
    (scanBestRow m used rows = none → ∀ r < m, used[r]! = false → rows[r]!.1 = []) := by
  have hgo : ∀ (i : Nat) (best : Option (Nat × Nat)),
      (∀ p bLen, best = some (p, bLen) → p < m ∧ used[p]! = false ∧ rows[p]!.1 ≠ []) →
      (best = none → ∀ r < i, used[r]! = false → rows[r]!.1 = []) →
      (∀ p, scanBestRow.go m used rows i best = some p → p < m ∧ used[p]! = false ∧ rows[p]!.1 ≠ []) ∧
      (scanBestRow.go m used rows i best = none → ∀ r < m, used[r]! = false → rows[r]!.1 = []) := by
    intro i
    suffices h : ∀ (d : Nat) (i : Nat), m - i = d → ∀ (best : Option (Nat × Nat)),
        (∀ p bLen, best = some (p, bLen) → p < m ∧ used[p]! = false ∧ rows[p]!.1 ≠ []) →
        (best = none → ∀ r < i, used[r]! = false → rows[r]!.1 = []) →
        (∀ p, scanBestRow.go m used rows i best = some p → p < m ∧ used[p]! = false ∧ rows[p]!.1 ≠ []) ∧
        (scanBestRow.go m used rows i best = none → ∀ r < m, used[r]! = false → rows[r]!.1 = []) by
      exact h (m - i) i rfl
    intro d
    induction d with
    | zero =>
      intro i hi best hbest hnone
      have hge : ¬ i < m := by omega
      unfold scanBestRow.go
      simp only [hge, ↓reduceIte]
      constructor
      · intro p hp
        cases best with
        | none => simp at hp
        | some pb =>
          simp only [Option.map_some, Option.some.injEq] at hp
          exact hp ▸ hbest pb.1 pb.2 rfl
      · intro hn r hr huf
        cases best with
        | none => exact hnone rfl r (by omega) huf
        | some _ => simp at hn
    | succ d ih =>
      intro i hi best hbest hnone
      have hilt : i < m := by omega
      unfold scanBestRow.go
      simp only [hilt, ↓reduceIte]
      apply ih (i + 1) (by omega)
      · intro p bLen hbp
        by_cases hu : (!used[i]!) = true
        · simp only [hu, ↓reduceIte] at hbp
          by_cases hlen : rows[i]!.1.length > 0
          · simp only [hlen, ↓reduceIte] at hbp
            cases best with
            | none =>
              simp only [Option.some.injEq, Prod.mk.injEq] at hbp
              rcases hbp with ⟨rfl, _⟩
              exact ⟨hilt, by simpa using hu, List.ne_nil_of_length_pos hlen⟩
            | some pb =>
              dsimp only at hbp
              by_cases hlt : rows[i]!.1.length < pb.2
              · simp only [hlt, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hbp
                rcases hbp with ⟨rfl, _⟩
                exact ⟨hilt, by simpa using hu, List.ne_nil_of_length_pos hlen⟩
              · simp only [hlt, ↓reduceIte] at hbp; exact hbest p bLen hbp
          · simp only [hlen, ↓reduceIte] at hbp; exact hbest p bLen hbp
        · simp only [hu, Bool.false_eq_true, ↓reduceIte] at hbp; exact hbest p bLen hbp
      · intro hbn r hr huf
        by_cases hri : r < i
        · have hbest_none : best = none := by
            cases best with
            | none => rfl
            | some pb =>
              by_cases hu : (!used[i]!) = true <;> simp [hu] at hbn
              split_ifs at hbn
          exact hnone hbest_none r hri huf
        · have heq : r = i := by omega
          subst heq
          have hu : (!used[r]!) = true := by simp [huf]
          simp only [hu, ↓reduceIte] at hbn
          by_contra hne
          have hpos : rows[r]!.1.length > 0 := List.length_pos_of_ne_nil hne
          simp only [hpos, ↓reduceIte] at hbn
          cases best with
          | none => simp at hbn
          | some pb => dsimp only at hbn; split_ifs at hbn
  exact hgo 0 none (fun _ _ h => by simp at h) (fun _ _ hr => by omega)

private lemma findPivotRow_spec (m : Nat) (used : Array Bool) (rows : Array EqRow) (buckets : Array (List Nat)) :
    (∀ p, (findPivotRow m used rows buckets).1 = some p → p < m ∧ used[p]! = false ∧ rows[p]!.1 ≠ []) ∧
    ((findPivotRow m used rows buckets).1 = none → ∀ r < m, used[r]! = false → rows[r]!.1 = []) := by
  unfold findPivotRow
  dsimp only
  cases h1 : (popBucketList m 1 used rows buckets[1]!).1 with
  | some p1 =>
    refine ⟨fun p hp => ?_, fun h => by simp at h⟩
    simp only [Option.some.injEq] at hp; subst hp
    exact popBucketList_spec m 1 (by omega) used rows buckets[1]! p1 h1
  | none =>
    dsimp only
    cases h2 : (popBucketList m 2 used rows (buckets.set! 1 (popBucketList m 1 used rows buckets[1]!).2)[2]!).1 with
    | some p2 =>
      refine ⟨fun p hp => ?_, fun h => by simp at h⟩
      simp only [Option.some.injEq] at hp; subst hp
      exact popBucketList_spec m 2 (by omega) used rows _ p2 h2
    | none =>
      dsimp only
      cases h3 : (popBucketList m 3 used rows _).1 with
      | some p3 =>
        refine ⟨fun p hp => ?_, fun h => by simp at h⟩
        simp only [Option.some.injEq] at hp; subst hp
        exact popBucketList_spec m 3 (by omega) used rows _ p3 h3
      | none =>
        exact scanBestRow_spec m used rows

private lemma pickMinDegCol_spec (colRows : Array (List Nat)) (entries : SparseRow) :
    (∀ col coeff, pickMinDegCol colRows entries = some (col, coeff) → (col, coeff) ∈ entries) ∧
    (entries ≠ [] → ∃ col coeff, pickMinDegCol colRows entries = some (col, coeff)) := by
  cases entries with
  | nil => exact ⟨fun _ _ h => by simp [pickMinDegCol] at h, fun h => absurd rfl h⟩
  | cons hd tl =>
    rcases hd with ⟨j, v⟩
    have hgo : ∀ (bestJ : Nat) (bestV : Rat) (bestDeg : Nat) (rest : SparseRow),
        pickMinDegCol.go colRows bestJ bestV bestDeg rest = (bestJ, bestV) ∨
        pickMinDegCol.go colRows bestJ bestV bestDeg rest ∈ rest := by
      intro bestJ bestV bestDeg rest
      induction rest generalizing bestJ bestV bestDeg with
      | nil => left; rfl
      | cons x xs ih =>
        rcases x with ⟨k, w⟩
        unfold pickMinDegCol.go
        dsimp only
        split_ifs
        · rcases ih k w colRows[k]!.length with h | h
          · right; rw [h]; exact List.mem_cons_self
          · right; exact List.mem_cons_of_mem _ h
        · rcases ih bestJ bestV bestDeg with h | h
          · left; exact h
          · right; exact List.mem_cons_of_mem _ h
    refine ⟨fun col coeff h => ?_, fun _ => ⟨_, _, rfl⟩⟩
    unfold pickMinDegCol at h
    simp only [Option.some.injEq] at h
    rcases hgo j v colRows[j]!.length tl with h1 | h2
    · rw [h1] at h; rw [← h]; exact List.mem_cons_self
    · rw [← h]; exact List.mem_cons_of_mem _ h2

private lemma registerRowCols_spec (r : Nat) (n : Nat) :
    ∀ (entries : SparseRow) (cr : Array (List Nat)), cr.size = n →
      let cr' := registerRowCols r cr entries
      cr'.size = n ∧
      (∀ c < n, ∀ x ∈ cr[c]!, x ∈ cr'[c]!) ∧
      (∀ p ∈ entries, p.1 < n → r ∈ cr'[p.1]!) := by
  intro entries
  induction entries with
  | nil => intro cr hsz; exact ⟨hsz, fun _ _ _ hx => hx, fun _ hp => by simp at hp⟩
  | cons hd tl ih =>
    rcases hd with ⟨j, v⟩
    intro cr hsz
    unfold registerRowCols
    by_cases hj : j < n
    · have hj' : j < cr.size := hsz ▸ hj
      simp only [hj', ↓reduceIte]
      have hrec := ih (cr.set! j (r :: cr[j]!)) (by rw [array_size_set!, hsz])
      refine ⟨hrec.1, fun c hc x hx => ?_, fun p hp hpn => ?_⟩
      · apply hrec.2.1 c hc
        rw [array_getElem!_set! cr j c _ hj' (hsz ▸ hc)]
        by_cases hjc : j = c
        · subst hjc; simp [hx]
        · simp [hjc, hx]
      · rcases List.mem_cons.mp hp with rfl | hp'
        · apply hrec.2.1 j hj
          rw [array_getElem!_set! cr j j _ hj' hj']; simp
        · exact hrec.2.2 p hp' hpn
    · have hj' : ¬ j < cr.size := by omega
      simp only [hj', ↓reduceIte]
      have hrec := ih cr hsz
      refine ⟨hrec.1, hrec.2.1, fun p hp hpn => ?_⟩
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact absurd hpn hj
      · exact hrec.2.2 p hp' hpn

private lemma registerNewCols_spec (r col n : Nat) (oldRow : SparseRow) :
    ∀ (scaled : SparseRow) (cr : Array (List Nat)), cr.size = n →
      let cr' := registerNewCols r col oldRow cr scaled
      cr'.size = n ∧
      (∀ c < n, ∀ x ∈ cr[c]!, x ∈ cr'[c]!) ∧
      (∀ p ∈ scaled, p.1 < n → p.1 ≠ col → rowLookup oldRow p.1 = 0 → r ∈ cr'[p.1]!) := by
  intro scaled
  induction scaled with
  | nil => intro cr hsz; exact ⟨hsz, fun _ _ _ hx => hx, fun _ hp => by simp at hp⟩
  | cons hd tl ih =>
    rcases hd with ⟨j, v⟩
    intro cr hsz
    unfold registerNewCols
    by_cases hcond : (j != col && rowLookup oldRow j == 0 && j < cr.size) = true
    · simp only [hcond, ↓reduceIte]
      have hj' : j < cr.size := by simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond; exact hcond.2
      have hrec := ih (cr.set! j (r :: cr[j]!)) (by rw [array_size_set!, hsz])
      refine ⟨hrec.1, fun c hc x hx => ?_, fun p hp hpn hpne hp0 => ?_⟩
      · apply hrec.2.1 c hc
        rw [array_getElem!_set! cr j c _ hj' (hsz ▸ hc)]
        by_cases hjc : j = c
        · subst hjc; simp [hx]
        · simp [hjc, hx]
      · rcases List.mem_cons.mp hp with rfl | hp'
        · apply hrec.2.1 j (hsz ▸ hj')
          rw [array_getElem!_set! cr j j _ hj' hj']; simp
        · exact hrec.2.2 p hp' hpn hpne hp0
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      have hrec := ih cr hsz
      refine ⟨hrec.1, hrec.2.1, fun p hp hpn hpne hp0 => ?_⟩
      rcases List.mem_cons.mp hp with rfl | hp'
      · exfalso
        have htrue : (j != col && rowLookup oldRow j == 0 && j < cr.size) = true := by
          simp [hpne, hp0, hsz ▸ hpn]
        exact hcond htrue
      · exact hrec.2.2 p hp' hpn hpne hp0

private structure SparseInv (m n : Nat) (initRows : Array EqRow) (st : SparseState) : Prop where
  rows_size : st.rows.size = m
  used_size : st.used.size = m
  colRows_size : st.colRows.size = n
  wf : ∀ r < m, WF n st.rows[r]!.1
  colRows_complete : ∀ r < m, ∀ c < n, rowLookup st.rows[r]!.1 c ≠ 0 → r ∈ st.colRows[c]!
  sol_iff_x : ∀ (v : Fin n → Rat) (c : Rat),
    (∀ r < m, (∑ j : Fin n, rowLookup st.rows[r]!.1 j.val * v j) = c * st.rows[r]!.2.1) ↔
    (∀ r < m, (∑ j : Fin n, rowLookup initRows[r]!.1 j.val * v j) = c * initRows[r]!.2.1)
  sol_iff_y : ∀ (v : Fin n → Rat) (c : Rat),
    (∀ r < m, (∑ j : Fin n, rowLookup st.rows[r]!.1 j.val * v j) = c * st.rows[r]!.2.2) ↔
    (∀ r < m, (∑ j : Fin n, rowLookup initRows[r]!.1 j.val * v j) = c * initRows[r]!.2.2)
  pivots : ∀ r < m, st.used[r]! = true →
    ∃ col < n, rowLookup st.rows[r]!.1 col = 1 ∧
      ∀ r' < m, r' ≠ r → rowLookup st.rows[r']!.1 col = 0

private lemma countP_nzCol_dec (m p col : Nat) (rows : Array EqRow) (r : Nat) (hr : r < m)
    (hrp : r ≠ p) (hnz : rowLookup rows[r]!.1 col ≠ 0) (newRow : EqRow)
    (hnew0 : rowLookup newRow.1 col = 0) (hsz : rows.size = m) :
    (List.range m).countP (fun i => i != p && rowLookup (rows.set! r newRow)[i]!.1 col != 0) + 1 =
    (List.range m).countP (fun i => i != p && rowLookup rows[i]!.1 col != 0) := by
  have hgen : ∀ (l : List Nat), l.Nodup → (∀ x ∈ l, x < m) → r ∈ l →
      l.countP (fun i => i != p && rowLookup (rows.set! r newRow)[i]!.1 col != 0) + 1 =
      l.countP (fun i => i != p && rowLookup rows[i]!.1 col != 0) := by
    intro l
    induction l with
    | nil => intro _ _ h; simp at h
    | cons a as ih =>
      intro hnd hlt hmem
      have hnd' := List.nodup_cons.mp hnd
      have ha_lt : a < m := hlt a List.mem_cons_self
      have has_lt : ∀ x ∈ as, x < m := fun x hx => hlt x (List.mem_cons_of_mem a hx)
      simp only [List.countP_cons]
      rw [array_getElem!_set! rows r a newRow (hsz ▸ hr) (hsz ▸ ha_lt)]
      rcases List.mem_cons.mp hmem with hreq | hmem'
      · subst hreq
        have h1 : (r != p && rowLookup newRow.1 col != 0) = false := by simp [hnew0]
        have h2 : (r != p && rowLookup rows[r]!.1 col != 0) = true := by simp [hrp, hnz]
        simp only [↓reduceIte, h1, h2]
        have hsame : as.countP (fun i => i != p && rowLookup (rows.set! r newRow)[i]!.1 col != 0) =
            as.countP (fun i => i != p && rowLookup rows[i]!.1 col != 0) := by
          apply List.countP_congr
          intro i hi
          have hne : r ≠ i := fun h => hnd'.1 (h ▸ hi)
          rw [array_getElem!_set! rows r i newRow (hsz ▸ hr) (hsz ▸ has_lt i hi)]
          simp [hne]
        rw [hsame]; simp
      · have hne : r ≠ a := fun h => hnd'.1 (h ▸ hmem')
        simp only [hne, ↓reduceIte]
        have hrec := ih hnd'.2 has_lt hmem'
        rw [← hrec]
        cases (a != p && rowLookup rows[a]!.1 col != 0) <;> simp
  exact hgen (List.range m) List.nodup_range (fun x hx => List.mem_range.mp hx) (List.mem_range.mpr hr)

private lemma elimCandidates_spec (m n p col : Nat) (hp : p < m) (hcol : col < n)
    (scaledEntries : SparseRow) (scaledRx scaledRy : Rat)
    (hscaled_wf : WF n scaledEntries) (hscaled_col : rowLookup scaledEntries col = 1)
    (used : Array Bool) :
    ∀ (cands : List Nat) (rows : Array EqRow) (colRows : Array (List Nat))
      (buckets : Array (List Nat)) (steps : Nat),
      rows.size = m →
      colRows.size = n →
      (∀ r < m, WF n rows[r]!.1) →
      rows[p]! = (scaledEntries, scaledRx, scaledRy) →
      (∀ r < m, ∀ c < n, c ≠ col → rowLookup rows[r]!.1 c ≠ 0 → r ∈ colRows[c]!) →
      p ∈ colRows[col]! →
      let res := elimCandidates m p col scaledEntries scaledRx scaledRy used cands rows colRows buckets steps
      res.1.size = m ∧
      res.2.1.size = n ∧
      (∀ r < m, WF n res.1[r]!.1) ∧
      res.1[p]! = (scaledEntries, scaledRx, scaledRy) ∧
      (∀ r < m, ∀ c < n, c ≠ col → rowLookup res.1[r]!.1 c ≠ 0 → r ∈ res.2.1[c]!) ∧
      p ∈ res.2.1[col]! ∧
      (∀ r < m, r ≠ p →
        (∃ fac : Rat,
          (∀ c, rowLookup res.1[r]!.1 c = rowLookup rows[r]!.1 c - fac * rowLookup scaledEntries c) ∧
          res.1[r]!.2.1 = rows[r]!.2.1 - fac * scaledRx ∧
          res.1[r]!.2.2 = rows[r]!.2.2 - fac * scaledRy) ∧
        ((r ∈ cands ∨ rowLookup rows[r]!.1 col = 0) → rowLookup res.1[r]!.1 col = 0)) ∧
      res.2.2.2 + (List.range m).countP (fun i => i != p && rowLookup res.1[i]!.1 col != 0) * (2 * n) ≤
        steps + (List.range m).countP (fun i => i != p && rowLookup rows[i]!.1 col != 0) * (2 * n) := by
  intro cands
  induction cands with
  | nil =>
    intro rows colRows buckets steps hrm hcn hwf hp_eq hcr hp_cr
    refine ⟨hrm, hcn, hwf, hp_eq, hcr, hp_cr, fun r _ _ => ⟨⟨0, fun c => by simp [elimCandidates], by simp [elimCandidates], by simp [elimCandidates]⟩, fun h => ?_⟩, le_refl _⟩
    rcases h with hmem | h0
    · simp at hmem
    · exact h0
  | cons a rest ih =>
    intro rows colRows buckets steps hrm hcn hwf hp_eq hcr hp_cr
    unfold elimCandidates
    by_cases hcond : (a < m && a != p) = true
    · simp only [hcond, ↓reduceIte]
      have ha_lt : a < m := by simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond; exact hcond.1
      have hap : a ≠ p := by simp only [Bool.and_eq_true, bne_iff_ne] at hcond; exact hcond.2
      by_cases hfac : (rowLookup rows[a]!.1 col != 0) = true
      · simp only [hfac, ↓reduceIte]
        have hfac0 : rowLookup rows[a]!.1 col ≠ 0 := by simpa using hfac
        set fac := rowLookup rows[a]!.1 col
        set oldEntries := rows[a]!.1
        set oldRx := rows[a]!.2.1
        set oldRy := rows[a]!.2.2
        set subRes := rowSubScaled fac oldEntries scaledEntries
        have hsub := rowSubScaled_spec fac oldEntries scaledEntries
        have hwf_new : WF n subRes.1 := hsub.1 (hwf a ha_lt) hscaled_wf
        have hnew_lookup : ∀ c, rowLookup subRes.1 c = rowLookup oldEntries c - fac * rowLookup scaledEntries c :=
          fun c => hsub.2.1 c (hwf a ha_lt).sorted hscaled_wf.sorted
        have hnew_col0 : rowLookup subRes.1 col = 0 := by
          rw [hnew_lookup col, hscaled_col, mul_one]; simp [fac, oldEntries]
        have hmerge_le : subRes.2 ≤ 2 * n := by
          have h1 : subRes.2 ≤ oldEntries.length + scaledEntries.length := hsub.2.2.2
          have h2 : oldEntries.length ≤ n := (hwf a ha_lt).length_le
          have h3 : scaledEntries.length ≤ n := hscaled_wf.length_le
          omega
        set newRow : EqRow := (subRes.1, oldRx - fac * scaledRx, oldRy - fac * scaledRy)
        set rows' := rows.set! a newRow
        set colRows' := registerNewCols a col oldEntries colRows scaledEntries
        have hcr_new := registerNewCols_spec a col n oldEntries scaledEntries colRows hcn
        have hrm' : rows'.size = m := by rw [array_size_set!, hrm]
        have hwf' : ∀ r < m, WF n rows'[r]!.1 := by
          intro r hr
          rw [array_getElem!_set! rows a r newRow (hrm ▸ ha_lt) (hrm ▸ hr)]
          split_ifs; exact hwf_new; exact hwf r hr
        have hp_eq' : rows'[p]! = (scaledEntries, scaledRx, scaledRy) := by
          rw [array_getElem!_set! rows a p newRow (hrm ▸ ha_lt) (hrm ▸ hp)]
          simp [hap, hp_eq]
        have hcr' : ∀ r < m, ∀ c < n, c ≠ col → rowLookup rows'[r]!.1 c ≠ 0 → r ∈ colRows'[c]! := by
          intro r hr c hc hcne hnz
          rw [array_getElem!_set! rows a r newRow (hrm ▸ ha_lt) (hrm ▸ hr)] at hnz
          by_cases har : a = r
          · subst har
            simp only [↓reduceIte] at hnz
            by_cases hold0 : rowLookup oldEntries c = 0
            · have hsc_nz : rowLookup scaledEntries c ≠ 0 := by
                intro h0; rw [hnew_lookup c, hold0, h0, mul_zero, sub_zero] at hnz; exact hnz rfl
              have hmem_sc : (c, rowLookup scaledEntries c) ∈ scaledEntries := mem_of_rowLookup_ne_zero hsc_nz
              exact hcr_new.2.2 (c, rowLookup scaledEntries c) hmem_sc hc hcne hold0
            · exact hcr_new.2.1 c hc a (hcr a ha_lt c hc hcne hold0)
          · simp only [har, ↓reduceIte] at hnz
            exact hcr_new.2.1 c hc r (hcr r hr c hc hcne hnz)
        have hp_cr' : p ∈ colRows'[col]! := hcr_new.2.1 col hcol p hp_cr
        have hrec := ih rows' colRows' (if !used[a]! then pushBucket buckets a subRes.1.length else buckets)
          (steps + subRes.2) hrm' hcr_new.1 hwf' hp_eq' hcr' hp_cr'
        have hdec := countP_nzCol_dec m p col rows a ha_lt hap hfac0 newRow hnew_col0 hrm
        refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1, hrec.2.2.2.2.2.1, ?_, ?_⟩
        · intro r hr hrp
          obtain ⟨⟨fac2, hfl, hfx, hfy⟩, hmem_rest⟩ := hrec.2.2.2.2.2.2.1 r hr hrp
          by_cases har : a = r
          · subst har
            have hra : rows'[a]! = newRow := by
              rw [array_getElem!_set! rows a a newRow (hrm ▸ ha_lt) (hrm ▸ ha_lt)]; simp
            refine ⟨⟨fac + fac2, fun c => ?_, ?_, ?_⟩, fun _ => ?_⟩
            · rw [hfl c, hra]; dsimp only [newRow]; rw [hnew_lookup c]; ring
            · rw [hfx, hra]; dsimp only [newRow]; ring
            · rw [hfy, hra]; dsimp only [newRow]; ring
            · exact hmem_rest (Or.inr (by rw [hra]; exact hnew_col0))
          · have hrr : rows'[r]! = rows[r]! := by
              rw [array_getElem!_set! rows a r newRow (hrm ▸ ha_lt) (hrm ▸ hr)]; simp [har]
            refine ⟨⟨fac2, fun c => by rw [hfl c, hrr], by rw [hfx, hrr], by rw [hfy, hrr]⟩, fun hm => ?_⟩
            rcases hm with hmem | h0
            · rcases List.mem_cons.mp hmem with rfl | hm'
              · exact absurd rfl har
              · exact hmem_rest (Or.inl hm')
            · exact hmem_rest (Or.inr (by rw [hrr]; exact h0))
        · have hstep_rec := hrec.2.2.2.2.2.2.2
          have hmul_eq : (List.range m).countP (fun i => i != p && rowLookup rows'[i]!.1 col != 0) * (2 * n) + 2 * n =
              (List.range m).countP (fun i => i != p && rowLookup rows[i]!.1 col != 0) * (2 * n) := by
            rw [← hdec]; ring
          omega
      · simp only [hfac, Bool.false_eq_true, ↓reduceIte]
        have hfac0 : rowLookup rows[a]!.1 col = 0 := by simpa using hfac
        have hrec := ih rows colRows buckets steps hrm hcn hwf hp_eq hcr hp_cr
        refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1, hrec.2.2.2.2.2.1, ?_, hrec.2.2.2.2.2.2.2⟩
        intro r hr hrp
        obtain ⟨hlin, hmem_rest⟩ := hrec.2.2.2.2.2.2.1 r hr hrp
        refine ⟨hlin, fun hm => ?_⟩
        rcases hm with hmem | h0
        · rcases List.mem_cons.mp hmem with rfl | hm'
          · exact hmem_rest (Or.inr hfac0)
          · exact hmem_rest (Or.inl hm')
        · exact hmem_rest (Or.inr h0)
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      have hrec := ih rows colRows buckets steps hrm hcn hwf hp_eq hcr hp_cr
      refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1, hrec.2.2.2.2.2.1, ?_, hrec.2.2.2.2.2.2.2⟩
      intro r hr hrp
      obtain ⟨hlin, hmem_rest⟩ := hrec.2.2.2.2.2.2.1 r hr hrp
      refine ⟨hlin, fun hm => ?_⟩
      rcases hm with hmem | h0
      · rcases List.mem_cons.mp hmem with rfl | hm'
        · exfalso
          have : (r < m && r != p) = true := by simp [hr, hrp]
          exact hcond this
        · exact hmem_rest (Or.inl hm')
      · exact hmem_rest (Or.inr h0)

private lemma sparseGJStep_preserves (m n : Nat) (initRows : Array EqRow) (st : SparseState)
    (hinv : SparseInv m n initRows st) :
    let st' := sparseGJStep m st
    SparseInv m n initRows st' ∧
    st'.steps ≤ st.steps + 1 + m * (2 * n) ∧
    ((∀ r < m, st.used[r]! = false → st.rows[r]!.1 = []) ∨
     (List.range m).countP (fun r => st'.used[r]!) = (List.range m).countP (fun r => st.used[r]!) + 1) := by
  dsimp only [sparseGJStep]
  have hfp := findPivotRow_spec m st.used st.rows st.buckets
  cases hbr : (findPivotRow m st.used st.rows st.buckets).1 with
  | none =>
    dsimp only
    refine ⟨⟨hinv.rows_size, hinv.used_size, hinv.colRows_size, hinv.wf, hinv.colRows_complete,
      hinv.sol_iff_x, hinv.sol_iff_y, hinv.pivots⟩, by omega, Or.inl (hfp.2 hbr)⟩
  | some p =>
    dsimp only
    obtain ⟨hp_lt, hp_unused, hp_ne⟩ := hfp.1 p hbr
    have hpm := pickMinDegCol_spec st.colRows st.rows[p]!.1
    cases hpc : pickMinDegCol st.colRows st.rows[p]!.1 with
    | none =>
      exfalso
      obtain ⟨col, coeff, hsome⟩ := hpm.2 hp_ne
      rw [hpc] at hsome; simp at hsome
    | some colCoeff =>
      rcases colCoeff with ⟨col, coeff⟩
      dsimp only
      have hmem_p : (col, coeff) ∈ st.rows[p]!.1 := hpm.1 col coeff hpc
      have hcol_lt : col < n := (hinv.wf p hp_lt).lt_n (col, coeff) hmem_p
      have hcoeff_ne : coeff ≠ 0 := (hinv.wf p hp_lt).nz (col, coeff) hmem_p
      have hp_col_val : rowLookup st.rows[p]!.1 col = coeff :=
        rowLookup_of_mem (hinv.wf p hp_lt).sorted hmem_p
      let used' := st.used.set! p true
      let inv : Rat := coeff⁻¹
      have hinv_ne : inv ≠ 0 := inv_ne_zero hcoeff_ne
      let scaledEntries := rowScale inv st.rows[p]!.1
      let scaledRx := st.rows[p]!.2.1 * inv
      let scaledRy := st.rows[p]!.2.2 * inv
      have hsc_wf : WF n scaledEntries := rowScale_wf hinv_ne (hinv.wf p hp_lt)
      have hsc_lookup : ∀ c, rowLookup scaledEntries c = rowLookup st.rows[p]!.1 c * inv :=
        rowScale_lookup inv st.rows[p]!.1
      have hsc_col : rowLookup scaledEntries col = 1 := by
        rw [hsc_lookup col, hp_col_val]; exact mul_inv_cancel₀ hcoeff_ne
      let rows1 := st.rows.set! p (scaledEntries, scaledRx, scaledRy)
      let cands := st.colRows[col]!
      let colRows1 := if col < st.colRows.size then st.colRows.set! col [p] else st.colRows
      have hrows1_sz : rows1.size = m := by rw [array_size_set!, hinv.rows_size]
      have hcol_sz : col < st.colRows.size := hinv.colRows_size ▸ hcol_lt
      have hcolRows1_eq : colRows1 = st.colRows.set! col [p] := by simp [colRows1, hcol_sz]
      have hcolRows1_sz : colRows1.size = n := by rw [hcolRows1_eq, array_size_set!, hinv.colRows_size]
      have hrows1_wf : ∀ r < m, WF n rows1[r]!.1 := by
        intro r hr
        rw [array_getElem!_set! st.rows p r _ (hinv.rows_size ▸ hp_lt) (hinv.rows_size ▸ hr)]
        split_ifs; exact hsc_wf; exact hinv.wf r hr
      have hrows1_p : rows1[p]! = (scaledEntries, scaledRx, scaledRy) := by
        rw [array_getElem!_set! st.rows p p _ (hinv.rows_size ▸ hp_lt) (hinv.rows_size ▸ hp_lt)]; simp
      have hrows1_ne : ∀ r < m, r ≠ p → rows1[r]! = st.rows[r]! := by
        intro r hr hrp
        rw [array_getElem!_set! st.rows p r _ (hinv.rows_size ▸ hp_lt) (hinv.rows_size ▸ hr)]
        simp [Ne.symm hrp]
      have hcr1 : ∀ r < m, ∀ c < n, c ≠ col → rowLookup rows1[r]!.1 c ≠ 0 → r ∈ colRows1[c]! := by
        intro r hr c hc hcne hnz
        rw [hcolRows1_eq, array_getElem!_set! st.colRows col c [p] hcol_sz (hinv.colRows_size ▸ hc)]
        simp only [Ne.symm hcne, ↓reduceIte]
        by_cases hrp : r = p
        · subst hrp
          rw [hrows1_p, hsc_lookup c] at hnz
          have hnz' : rowLookup st.rows[r]!.1 c ≠ 0 := fun h0 => hnz (by rw [h0, zero_mul])
          exact hinv.colRows_complete r hr c hc hnz'
        · rw [hrows1_ne r hr hrp] at hnz
          exact hinv.colRows_complete r hr c hc hnz
      have hp_cr1 : p ∈ colRows1[col]! := by
        rw [hcolRows1_eq, array_getElem!_set! st.colRows col col [p] hcol_sz hcol_sz]; simp
      have helim := elimCandidates_spec m n p col hp_lt hcol_lt scaledEntries scaledRx scaledRy
        hsc_wf hsc_col used' cands rows1 colRows1 (findPivotRow m st.used st.rows st.buckets).2 (st.steps + 1)
        hrows1_sz hcolRows1_sz hrows1_wf hrows1_p hcr1 hp_cr1
      set res := elimCandidates m p col scaledEntries scaledRx scaledRy used' cands rows1 colRows1
        (findPivotRow m st.used st.rows st.buckets).2 (st.steps + 1)
      have hcol_zero_all : ∀ r < m, r ≠ p → rowLookup res.1[r]!.1 col = 0 := by
        intro r hr hrp
        have hr_elim := (helim.2.2.2.2.2.2.1 r hr hrp).2
        by_cases hnz : rowLookup st.rows[r]!.1 col = 0
        · exact hr_elim (Or.inr (by rw [hrows1_ne r hr hrp]; exact hnz))
        · exact hr_elim (Or.inl (hinv.colRows_complete r hr col hcol_lt hnz))
      change SparseInv m n initRows { rows := res.1, used := used', colRows := res.2.1, buckets := res.2.2.1, steps := res.2.2.2 } ∧ _
      refine ⟨?_, ?_, Or.inr ?_⟩
      · refine ⟨helim.1, by rw [array_size_set!, hinv.used_size], helim.2.1, helim.2.2.1, ?_, ?_, ?_, ?_⟩
        · intro r hr c hc hnz
          by_cases hcc : c = col
          · subst hcc
            by_cases hrp : r = p
            · subst hrp; exact helim.2.2.2.2.2.1
            · exact absurd (hcol_zero_all r hr hrp) hnz
          · exact helim.2.2.2.2.1 r hr c hc hcc hnz
        · intro v c
          rw [← hinv.sol_iff_x v c]
          constructor
          · intro hnew r hr
            have hrow_p : (∑ j : Fin n, rowLookup st.rows[p]!.1 j.val * v j) = c * st.rows[p]!.2.1 := by
              have hp_eq := hnew p hp_lt
              rw [helim.2.2.2.1] at hp_eq
              have h1 : (∑ j : Fin n, rowLookup scaledEntries j.val * v j) =
                  (∑ j : Fin n, rowLookup st.rows[p]!.1 j.val * v j) * inv := by
                rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro j _; rw [hsc_lookup j.val]; ring
              rw [h1] at hp_eq
              have : (∑ j : Fin n, rowLookup st.rows[p]!.1 j.val * v j) * inv = (c * st.rows[p]!.2.1) * inv := by
                dsimp only [scaledRx] at hp_eq; linarith
              exact mul_right_cancel₀ hinv_ne this
            by_cases hrp : r = p
            · subst hrp; exact hrow_p
            · obtain ⟨fac, hfl, hfx, _⟩ := (helim.2.2.2.2.2.2.1 r hr hrp).1
              have hr_eq := hnew r hr
              have h1 : (∑ j : Fin n, rowLookup res.1[r]!.1 j.val * v j) =
                  (∑ j : Fin n, rowLookup st.rows[r]!.1 j.val * v j) -
                  fac * inv * (∑ j : Fin n, rowLookup st.rows[p]!.1 j.val * v j) := by
                rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
                apply Finset.sum_congr rfl; intro j _
                rw [hfl j.val, hrows1_ne r hr hrp, hsc_lookup j.val]; ring
              rw [h1, hfx, hrows1_ne r hr hrp, hrow_p] at hr_eq
              dsimp only [scaledRx] at hr_eq; linarith
          · intro hold r hr
            by_cases hrp : r = p
            · subst hrp
              rw [helim.2.2.2.1]
              have h1 : (∑ j : Fin n, rowLookup scaledEntries j.val * v j) =
                  (∑ j : Fin n, rowLookup st.rows[r]!.1 j.val * v j) * inv := by
                rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro j _; rw [hsc_lookup j.val]; ring
              rw [h1, hold r hr]; dsimp only [scaledRx]; ring
            · obtain ⟨fac, hfl, hfx, _⟩ := (helim.2.2.2.2.2.2.1 r hr hrp).1
              have h1 : (∑ j : Fin n, rowLookup res.1[r]!.1 j.val * v j) =
                  (∑ j : Fin n, rowLookup st.rows[r]!.1 j.val * v j) -
                  fac * inv * (∑ j : Fin n, rowLookup st.rows[p]!.1 j.val * v j) := by
                rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
                apply Finset.sum_congr rfl; intro j _
                rw [hfl j.val, hrows1_ne r hr hrp, hsc_lookup j.val]; ring
              rw [h1, hfx, hrows1_ne r hr hrp, hold r hr, hold p hp_lt]
              dsimp only [scaledRx]; ring
        · intro v c
          rw [← hinv.sol_iff_y v c]
          constructor
          · intro hnew r hr
            have hrow_p : (∑ j : Fin n, rowLookup st.rows[p]!.1 j.val * v j) = c * st.rows[p]!.2.2 := by
              have hp_eq := hnew p hp_lt
              rw [helim.2.2.2.1] at hp_eq
              have h1 : (∑ j : Fin n, rowLookup scaledEntries j.val * v j) =
                  (∑ j : Fin n, rowLookup st.rows[p]!.1 j.val * v j) * inv := by
                rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro j _; rw [hsc_lookup j.val]; ring
              rw [h1] at hp_eq
              have : (∑ j : Fin n, rowLookup st.rows[p]!.1 j.val * v j) * inv = (c * st.rows[p]!.2.2) * inv := by
                dsimp only [scaledRy] at hp_eq; linarith
              exact mul_right_cancel₀ hinv_ne this
            by_cases hrp : r = p
            · subst hrp; exact hrow_p
            · obtain ⟨fac, hfl, _, hfy⟩ := (helim.2.2.2.2.2.2.1 r hr hrp).1
              have hr_eq := hnew r hr
              have h1 : (∑ j : Fin n, rowLookup res.1[r]!.1 j.val * v j) =
                  (∑ j : Fin n, rowLookup st.rows[r]!.1 j.val * v j) -
                  fac * inv * (∑ j : Fin n, rowLookup st.rows[p]!.1 j.val * v j) := by
                rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
                apply Finset.sum_congr rfl; intro j _
                rw [hfl j.val, hrows1_ne r hr hrp, hsc_lookup j.val]; ring
              rw [h1, hfy, hrows1_ne r hr hrp, hrow_p] at hr_eq
              dsimp only [scaledRy] at hr_eq; linarith
          · intro hold r hr
            by_cases hrp : r = p
            · subst hrp
              rw [helim.2.2.2.1]
              have h1 : (∑ j : Fin n, rowLookup scaledEntries j.val * v j) =
                  (∑ j : Fin n, rowLookup st.rows[r]!.1 j.val * v j) * inv := by
                rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro j _; rw [hsc_lookup j.val]; ring
              rw [h1, hold r hr]; dsimp only [scaledRy]; ring
            · obtain ⟨fac, hfl, _, hfy⟩ := (helim.2.2.2.2.2.2.1 r hr hrp).1
              have h1 : (∑ j : Fin n, rowLookup res.1[r]!.1 j.val * v j) =
                  (∑ j : Fin n, rowLookup st.rows[r]!.1 j.val * v j) -
                  fac * inv * (∑ j : Fin n, rowLookup st.rows[p]!.1 j.val * v j) := by
                rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
                apply Finset.sum_congr rfl; intro j _
                rw [hfl j.val, hrows1_ne r hr hrp, hsc_lookup j.val]; ring
              rw [h1, hfy, hrows1_ne r hr hrp, hold r hr, hold p hp_lt]
              dsimp only [scaledRy]; ring
        · intro r hr hused_r
          rw [array_getElem!_set! st.used p r true (hinv.used_size ▸ hp_lt) (hinv.used_size ▸ hr)] at hused_r
          by_cases hpr : p = r
          · subst hpr
            refine ⟨col, hcol_lt, ?_, hcol_zero_all⟩
            rw [helim.2.2.2.1]; exact hsc_col
          · simp only [hpr, ↓reduceIte] at hused_r
            obtain ⟨c_old, hc_lt, hc_one, hc_zero⟩ := hinv.pivots r hr hused_r
            have hp_c0 : rowLookup scaledEntries c_old = 0 := by
              rw [hsc_lookup c_old, hc_zero p hp_lt hpr, zero_mul]
            obtain ⟨fac, hfl, _, _⟩ := (helim.2.2.2.2.2.2.1 r hr (Ne.symm hpr)).1
            refine ⟨c_old, hc_lt, ?_, ?_⟩
            · rw [hfl c_old, hrows1_ne r hr (Ne.symm hpr), hp_c0, hc_one]; ring
            · intro r' hr' hne
              by_cases hr'p : r' = p
              · subst hr'p; rw [helim.2.2.2.1]; exact hp_c0
              · obtain ⟨fac', hfl', _, _⟩ := (helim.2.2.2.2.2.2.1 r' hr' hr'p).1
                rw [hfl' c_old, hrows1_ne r' hr' hr'p, hp_c0, hc_zero r' hr' hne]; ring
      · have hcnt_le : (List.range m).countP (fun i => i != p && rowLookup rows1[i]!.1 col != 0) ≤ m :=
          le_trans List.countP_le_length (by simp)
        have hstep_b : res.2.2.2 + (List.range m).countP (fun i => i != p && rowLookup res.1[i]!.1 col != 0) * (2 * n) ≤
            st.steps + 1 + (List.range m).countP (fun i => i != p && rowLookup rows1[i]!.1 col != 0) * (2 * n) :=
          helim.2.2.2.2.2.2.2
        have hmul_le : (List.range m).countP (fun i => i != p && rowLookup rows1[i]!.1 col != 0) * (2 * n) ≤ m * (2 * n) :=
          Nat.mul_le_mul_right (2 * n) hcnt_le
        change res.2.2.2 ≤ st.steps + 1 + m * (2 * n)
        omega
      · have hcount_inc : ∀ (l : List Nat), l.Nodup → (∀ x ∈ l, x < m) → p ∈ l →
            l.countP (fun r => used'[r]!) = l.countP (fun r => st.used[r]!) + 1 := by
          intro l
          induction l with
          | nil => intro _ _ h; simp at h
          | cons a as ih =>
            intro hnd hlt hmem
            have hnd' := List.nodup_cons.mp hnd
            have ha_lt : a < m := hlt a List.mem_cons_self
            have has_lt : ∀ x ∈ as, x < m := fun x hx => hlt x (List.mem_cons_of_mem a hx)
            simp only [List.countP_cons, used']
            rw [array_getElem!_set! st.used p a true (hinv.used_size ▸ hp_lt) (hinv.used_size ▸ ha_lt)]
            rcases List.mem_cons.mp hmem with rfl | hmem'
            · simp only [↓reduceIte, hp_unused]
              have hsame : as.countP (fun r => (st.used.set! p true)[r]!) = as.countP (fun r => st.used[r]!) := by
                apply List.countP_congr
                intro r hr
                have hne : p ≠ r := fun heq => hnd'.1 (heq ▸ hr)
                rw [array_getElem!_set! st.used p r true (hinv.used_size ▸ hp_lt) (hinv.used_size ▸ has_lt r hr)]
                simp [hne]
              rw [hsame]; simp
            · have hne : p ≠ a := fun heq => hnd'.1 (heq ▸ hmem')
              simp only [hne, ↓reduceIte]
              have hrec := ih hnd'.2 has_lt hmem'
              simp only [used'] at hrec
              rw [hrec]
              cases st.used[a]! <;> simp
        exact hcount_inc (List.range m) List.nodup_range (fun x hx => List.mem_range.mp hx) (List.mem_range.mpr hp_lt)

private lemma initSparseState_inv (instArr : Array Instruction) (idx : Std.HashMap String Nat) (n : Nat)
    (hwf_all : ∀ r (hr : r < instArr.size), WF n (instToEqRow idx n (instArr[r]'hr)).1) :
    let initRows := Array.ofFn (n := instArr.size) fun i => instToEqRow idx n (instArr[i.val]'i.isLt)
    SparseInv instArr.size n initRows (initSparseState instArr idx n) ∧
    (initSparseState instArr idx n).steps = 0 := by
  dsimp only [initSparseState]
  set m := instArr.size
  set initRows : Array EqRow := Array.ofFn (n := m) fun i => instToEqRow idx n (instArr[i.val]'i.isLt)
  have hrows_sz : initRows.size = m := by simp [initRows]
  have hwf_init : ∀ r < m, WF n initRows[r]!.1 := by
    intro r hr
    rw [getElem!_pos initRows r (hrows_sz ▸ hr)]
    simpa [initRows] using hwf_all r hr
  have hfold : ∀ (l : List Nat) (cr : Array (List Nat)) (bk : Array (List Nat)),
      cr.size = n →
      let res := l.foldl (fun (p : Array (List Nat) × Array (List Nat)) r =>
        (registerRowCols r p.1 initRows[r]!.1, pushBucket p.2 r initRows[r]!.1.length)) (cr, bk)
      res.1.size = n ∧
      (∀ c < n, ∀ x ∈ cr[c]!, x ∈ res.1[c]!) ∧
      (∀ r ∈ l, r < m → ∀ c < n, rowLookup initRows[r]!.1 c ≠ 0 → r ∈ res.1[c]!) := by
    intro l
    induction l with
    | nil => intro cr bk hsz; exact ⟨hsz, fun _ _ _ hx => hx, fun _ h => by simp at h⟩
    | cons a as ih =>
      intro cr bk hsz
      simp only [List.foldl_cons]
      have hreg := registerRowCols_spec a n initRows[a]!.1 cr hsz
      have hrec := ih (registerRowCols a cr initRows[a]!.1) (pushBucket bk a initRows[a]!.1.length) hreg.1
      refine ⟨hrec.1, fun c hc x hx => hrec.2.1 c hc x (hreg.2.1 c hc x hx), fun r hr hrm c hc hnz => ?_⟩
      rcases List.mem_cons.mp hr with rfl | hr'
      · exact hrec.2.1 c hc r (hreg.2.2 (c, rowLookup initRows[r]!.1 c) (mem_of_rowLookup_ne_zero hnz) hc)
      · exact hrec.2.2 r hr' hrm c hc hnz
  have hf := hfold (List.range m) (Array.replicate n []) (Array.replicate 4 []) (by simp)
  refine ⟨⟨hrows_sz, by simp, hf.1, hwf_init, ?_, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, ?_⟩, rfl⟩
  · intro r hr c hc hnz
    exact hf.2.2 r (List.mem_range.mpr hr) hr c hc hnz
  · intro r hr hu
    rw [getElem!_pos _ r (by simp [hr])] at hu
    simp at hu

private lemma sparseGaussJordan_spec (instArr : Array Instruction) (idx : Std.HashMap String Nat) (n : Nat)
    (hwf_all : ∀ r (hr : r < instArr.size), WF n (instToEqRow idx n (instArr[r]'hr)).1) :
    let m := instArr.size
    let initRows := Array.ofFn (n := m) fun i => instToEqRow idx n (instArr[i.val]'i.isLt)
    let stFin := sparseGaussJordan instArr idx n
    SparseInv m n initRows stFin ∧
    (∀ r < m, stFin.used[r]! = false → stFin.rows[r]!.1 = []) ∧
    stFin.steps ≤ m * (1 + m * (2 * n)) := by
  dsimp only [sparseGaussJordan]
  set m := instArr.size
  set initRows : Array EqRow := Array.ofFn (n := m) fun i => instToEqRow idx n (instArr[i.val]'i.isLt)
  have hinit := initSparseState_inv instArr idx n hwf_all
  have hsteps : ∀ (t : Nat) (st : SparseState), SparseInv m n initRows st →
      let st' := (List.range t).foldl (fun s _ => sparseGJStep m s) st
      SparseInv m n initRows st' ∧
      st'.steps ≤ st.steps + t * (1 + m * (2 * n)) ∧
      ((∀ r < m, st'.used[r]! = false → st'.rows[r]!.1 = []) ∨
       (List.range m).countP (fun r => st'.used[r]!) ≥ (List.range m).countP (fun r => st.used[r]!) + t) := by
    intro t
    induction t with
    | zero => intro st hst; exact ⟨hst, by simp, Or.inr (by simp)⟩
    | succ t ih =>
      intro st hst
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have h1 := ih st hst
      set s1 := (List.range t).foldl (fun s _ => sparseGJStep m s) st
      have h2 := sparseGJStep_preserves m n initRows s1 h1.1
      refine ⟨h2.1, ?_, ?_⟩
      · have hb1 := h1.2.1; have hb2 := h2.2.1
        have : (t + 1) * (1 + m * (2 * n)) = t * (1 + m * (2 * n)) + (1 + m * (2 * n)) := by ring
        omega
      · rcases h2.2.2 with hdone | hinc
        · left
          have hnoop : (sparseGJStep m s1).rows = s1.rows ∧ (sparseGJStep m s1).used = s1.used := by
            dsimp only [sparseGJStep]
            have hfp := findPivotRow_spec m s1.used s1.rows s1.buckets
            cases hbr : (findPivotRow m s1.used s1.rows s1.buckets).1 with
            | none => exact ⟨rfl, rfl⟩
            | some p =>
              obtain ⟨hp_lt, hp_u, hp_ne⟩ := hfp.1 p hbr
              exact absurd (hdone p hp_lt hp_u) hp_ne
          rw [hnoop.1, hnoop.2]; exact hdone
        · rcases h1.2.2 with hdone1 | hge1
          · left
            have hnoop : (sparseGJStep m s1).rows = s1.rows ∧ (sparseGJStep m s1).used = s1.used := by
              dsimp only [sparseGJStep]
              have hfp := findPivotRow_spec m s1.used s1.rows s1.buckets
              cases hbr : (findPivotRow m s1.used s1.rows s1.buckets).1 with
              | none => exact ⟨rfl, rfl⟩
              | some p =>
                obtain ⟨hp_lt, hp_u, hp_ne⟩ := hfp.1 p hbr
                exact absurd (hdone1 p hp_lt hp_u) hp_ne
            rw [hnoop.1, hnoop.2]; exact hdone1
          · right; omega
  have hfin := hsteps m (initSparseState instArr idx n) hinit.1
  set stFin := (List.range m).foldl (fun s _ => sparseGJStep m s) (initSparseState instArr idx n)
  have hterm : ∀ r < m, stFin.used[r]! = false → stFin.rows[r]!.1 = [] := by
    rcases hfin.2.2 with hdone | hge
    · exact hdone
    · intro r hr huf
      exfalso
      have heq : (List.range m).countP (fun r => stFin.used[r]!) = (List.range m).length :=
        le_antisymm List.countP_le_length (by simp; omega)
      rw [List.countP_eq_length] at heq
      have htrue := heq r (List.mem_range.mpr hr)
      rw [huf] at htrue; simp at htrue
  refine ⟨hfin.1, hterm, ?_⟩
  have hst : stFin.steps ≤ (initSparseState instArr idx n).steps + m * (1 + m * (2 * n)) := hfin.2.1
  rw [hinit.2, Nat.zero_add] at hst
  exact hst

/-! ## Section 5: Functional Correctness & General Worst-Case Complexity -/

private lemma solveWithSteps_correct (instructions : List Instruction) (target : String)
    (h : ∃! r, specFor instructions target r) :
    specFor instructions target (solveWithSteps instructions target).1 := by
  rcases h with ⟨r, hspec, huniq_r⟩
  have hcs := collectNames_spec instructions
  have hsat := initRows_sat instructions target r hspec
  have hhom_zero := unique_hom_zero instructions target r hspec (fun r' hr' => huniq_r r' hr')
  unfold solveWithSteps
  rcases hcol : collectNames instructions with ⟨names, idx⟩
  rw [hcol] at hcs hsat hhom_zero
  obtain ⟨hbij, hmem_iff⟩ := hcs
  rcases hsat with ⟨sIdx, hs_lt, vx, vy, hsIdx, hvx_s, hvy_s, hvx_sat, hvy_sat⟩
  dsimp only
  rw [hsIdx]
  simp only [hs_lt, ↓reduceIte]
  let instArr := instructions.toArray
  let m := instArr.size
  let n := names.size
  have hwf_all : ∀ r (hr : r < m), WF n (instToEqRow idx n (instArr[r]'hr)).1 := by
    intro r hr
    have hmem : instArr[r]'hr ∈ instructions := by simp [instArr]
    exact instToEqRow_wf hbij hmem_iff hmem
  have hgj := sparseGaussJordan_spec instArr idx n hwf_all
  set stFin := sparseGaussJordan instArr idx n
  obtain ⟨hinv, hunused, _⟩ := hgj
  let pivCol (r : Nat) : Nat :=
    if h : r < m ∧ stFin.used[r]! = true then Classical.choose (hinv.pivots r h.1 h.2) else 0
  have hpivCol_spec : ∀ r < m, stFin.used[r]! = true →
      pivCol r < n ∧ rowLookup stFin.rows[r]!.1 (pivCol r) = 1 ∧
      ∀ r' < m, r' ≠ r → rowLookup stFin.rows[r']!.1 (pivCol r) = 0 := by
    intro r hr hu
    have h : r < m ∧ stFin.used[r]! = true := ⟨hr, hu⟩
    simp only [pivCol, h]
    exact Classical.choose_spec (hinv.pivots r hr hu)
  let isCanonPiv (c : Nat) : Prop := ∃ r < m, stFin.used[r]! = true ∧ pivCol r = c
  have hnonpiv_zero : ∀ f < n, ¬ isCanonPiv f →
      (∀ r0 < m, stFin.used[r0]! = true → pivCol r0 = sIdx → rowLookup stFin.rows[r0]!.1 f = 0) ∧ f ≠ sIdx := by
    intro f hf hnotpiv
    let d : Fin n → Rat := fun j =>
      if j.val = f then 1
      else if h : isCanonPiv j.val then
        - (rowLookup stFin.rows[Classical.choose h]!.1 f)
      else 0
    have hd_f : d ⟨f, hf⟩ = 1 := by simp [d]
    have hd_piv : ∀ r (hr : r < m) (hu : stFin.used[r]! = true),
        d ⟨pivCol r, (hpivCol_spec r hr hu).1⟩ = - (rowLookup stFin.rows[r]!.1 f) := by
      intro r hr hu
      have hcf : pivCol r ≠ f := fun heq => hnotpiv ⟨r, hr, hu, heq⟩
      have hpc : isCanonPiv (pivCol r) := ⟨r, hr, hu, rfl⟩
      simp only [d, hcf, ↓reduceIte, hpc, ↓reduceDIte]
      have hch := Classical.choose_spec hpc
      have heq_r : Classical.choose hpc = r := by
        by_contra hne
        have h1 : rowLookup stFin.rows[Classical.choose hpc]!.1 (pivCol (Classical.choose hpc)) = 1 :=
          (hpivCol_spec (Classical.choose hpc) hch.1 hch.2.1).2.1
        have h2 : rowLookup stFin.rows[Classical.choose hpc]!.1 (pivCol r) = 0 :=
          (hpivCol_spec r hr hu).2.2 (Classical.choose hpc) hch.1 hne
        rw [hch.2.2] at h1
        rw [h1] at h2; norm_num at h2
      rw [heq_r]
    have hd_hom_fin : ∀ r < m, (∑ j : Fin n, rowLookup stFin.rows[r]!.1 j.val * d j) = 0 := by
      intro r hr
      cases hu : stFin.used[r]! with
      | false =>
        apply Finset.sum_eq_zero; intro j _
        rw [hunused r hr hu, rowLookup, zero_mul]
      | true =>
        have hps := hpivCol_spec r hr hu
        have hcf : pivCol r ≠ f := fun heq => hnotpiv ⟨r, hr, hu, heq⟩
        have hne_fin : (⟨pivCol r, hps.1⟩ : Fin n) ≠ ⟨f, hf⟩ := fun h => hcf (congrArg Fin.val h)
        have hother : ∀ j : Fin n, j ≠ ⟨pivCol r, hps.1⟩ → j ≠ ⟨f, hf⟩ →
            rowLookup stFin.rows[r]!.1 j.val * d j = 0 := by
          intro j hjc hjf
          have hjf' : j.val ≠ f := fun h => hjf (Fin.ext h)
          have hjc' : j.val ≠ pivCol r := fun h => hjc (Fin.ext h)
          by_cases hpc : isCanonPiv j.val
          · obtain ⟨p', hp', hu', hp'_eq⟩ := hpc
            have hrp' : r ≠ p' := fun heq => hjc' (heq ▸ hp'_eq.symm)
            rw [← hp'_eq, (hpivCol_spec p' hp' hu').2.2 r hr hrp', zero_mul]
          · simp only [d, hjf', ↓reduceIte, hpc, ↓reduceDIte, mul_zero]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨pivCol r, hps.1⟩ : Fin n))]
        have hsum_er : (∑ x ∈ Finset.univ.erase (⟨pivCol r, hps.1⟩ : Fin n),
            rowLookup stFin.rows[r]!.1 x.val * d x) = rowLookup stFin.rows[r]!.1 f * d ⟨f, hf⟩ :=
          Finset.sum_eq_single (⟨f, hf⟩ : Fin n)
            (fun j hj hjne => hother j (Finset.mem_erase.mp hj).1 hjne)
            (fun hnot => absurd (Finset.mem_erase.mpr ⟨hne_fin.symm, Finset.mem_univ _⟩) hnot)
        have hterm : rowLookup stFin.rows[r]!.1 (pivCol r) * d ⟨pivCol r, hps.1⟩ =
            -(rowLookup stFin.rows[r]!.1 f) := by
          have h1 : rowLookup stFin.rows[r]!.1 (pivCol r) = 1 := hps.2.1
          have hdp : d ⟨pivCol r, hps.1⟩ = -(rowLookup stFin.rows[r]!.1 f) := hd_piv r hr hu
          rw [hdp, h1, one_mul]
        rw [hsum_er, hterm, hd_f]; ring
    have hd_hom_init : ∀ i < m, (∑ j : Fin n, rowLookup (Array.ofFn (n := m) fun k =>
        instToEqRow idx n (instArr[k.val]'k.isLt))[i]!.1 j.val * d j) = 0 := by
      have hiff := hinv.sol_iff_x d 0
      simp only [zero_mul] at hiff
      exact hiff.mp hd_hom_fin
    have hds0 : d ⟨sIdx, hs_lt⟩ = 0 := hhom_zero sIdx hs_lt hsIdx d hd_hom_init
    constructor
    · intro r0 hr0 hu0 hpr0
      have hdp := hd_piv r0 hr0 hu0
      have hfin_eq : (⟨pivCol r0, (hpivCol_spec r0 hr0 hu0).1⟩ : Fin n) = ⟨sIdx, hs_lt⟩ := Fin.ext hpr0
      rw [hfin_eq, hds0] at hdp; linarith
    · intro heq; subst heq; rw [hd_f] at hds0; norm_num at hds0
  have hs_piv : isCanonPiv sIdx := by
    by_contra hnot
    exact (hnonpiv_zero sIdx hs_lt hnot).2 rfl
  obtain ⟨r0, hr0_lt, hr0_used, hr0_piv⟩ := hs_piv
  have hr0_spec := hpivCol_spec r0 hr0_lt hr0_used
  rw [hr0_piv] at hr0_spec
  have hr0_other : ∀ j : Fin n, j.val ≠ sIdx → rowLookup stFin.rows[r0]!.1 j.val = 0 := by
    intro j hjne
    by_cases hpc : isCanonPiv j.val
    · obtain ⟨p', hp', hu', hp'_eq⟩ := hpc
      have hrp' : r0 ≠ p' := by intro heq; subst heq; exact hjne (hp'_eq.symm.trans hr0_piv)
      rw [← hp'_eq]; exact (hpivCol_spec p' hp' hu').2.2 r0 hr0_lt hrp'
    · exact (hnonpiv_zero j.val j.isLt hpc).1 r0 hr0_lt hr0_used hr0_piv
  have hr0_rx : stFin.rows[r0]!.2.1 = (r.1 : Rat) := by
    have hiff := hinv.sol_iff_x vx 1
    simp only [one_mul] at hiff
    have hrow := (hiff.mpr hvx_sat) r0 hr0_lt
    rw [← hrow, Finset.sum_eq_single ⟨sIdx, hs_lt⟩]
    · rw [hr0_spec.2.1, one_mul, hvx_s]
    · intro j _ hjne; rw [hr0_other j (fun h => hjne (Fin.ext h)), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hr0_ry : stFin.rows[r0]!.2.2 = (r.2 : Rat) := by
    have hiff := hinv.sol_iff_y vy 1
    simp only [one_mul] at hiff
    have hrow := (hiff.mpr hvy_sat) r0 hr0_lt
    rw [← hrow, Finset.sum_eq_single ⟨sIdx, hs_lt⟩]
    · rw [hr0_spec.2.1, one_mul, hvy_s]
    · intro j _ hjne; rw [hr0_other j (fun h => hjne (Fin.ext h)), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hfind : findTargetRow m sIdx stFin.rows = some r0 := by
    unfold findTargetRow
    have hpred : ∀ r' < m, (rowLookup stFin.rows[r']!.1 sIdx == 1) = true ↔ r' = r0 := by
      intro r' hr'
      simp only [beq_iff_eq]
      constructor
      · intro h1
        by_contra hne
        have h0 := hr0_spec.2.2 r' hr' hne
        rw [h0] at h1; norm_num at h1
      · intro heq; subst heq; exact hr0_spec.2.1
    cases hf : (List.range m).find? (fun r' => rowLookup stFin.rows[r']!.1 sIdx == 1) with
    | none =>
      exfalso
      have hnone := List.find?_eq_none.mp hf r0 (List.mem_range.mpr hr0_lt)
      exact hnone ((hpred r0 hr0_lt).mpr rfl)
    | some r' =>
      have hmem := List.mem_of_find?_eq_some hf
      have hok := List.find?_some hf
      rw [(hpred r' (List.mem_range.mp hmem)).mp hok]
  rw [hfind]
  dsimp only
  rw [hr0_rx, hr0_ry]
  exact hspec

private lemma solveWithSteps_steps_upper (instructions : List Instruction) (target : String) :
    (solveWithSteps instructions target).2 ≤ 6 * instructions.length ^ 3 + instructions.length := by
  have hcs := collectNames_spec instructions
  have hsz_le := collectNames_size_le instructions
  unfold solveWithSteps
  rcases hcol : collectNames instructions with ⟨names, idx⟩
  rw [hcol] at hcs hsz_le
  obtain ⟨hbij, hmem_iff⟩ := hcs
  cases hidx : idx[target]? with
  | none => simp [hidx]
  | some sIdx =>
    dsimp only
    rw [hidx]; dsimp only
    by_cases hs : sIdx < names.size
    · simp only [hs, ↓reduceIte]
      let instArr := instructions.toArray
      have hm_eq : instArr.size = instructions.length := by simp [instArr]
      have hwf_all : ∀ r (hr : r < instArr.size), WF names.size (instToEqRow idx names.size (instArr[r]'hr)).1 := by
        intro r hr
        have hmem : instArr[r]'hr ∈ instructions := by simp [instArr]
        exact instToEqRow_wf hbij hmem_iff hmem
      have hgj := (sparseGaussJordan_spec instArr idx names.size hwf_all).2.2
      rw [hm_eq] at hgj
      have hmul : instructions.length * (1 + instructions.length * (2 * names.size)) ≤
          6 * instructions.length ^ 3 + instructions.length := by
        dsimp only at hsz_le
        have h1 : 2 * names.size ≤ 6 * instructions.length := by omega
        have h2 : instructions.length * (2 * names.size) ≤ instructions.length * (6 * instructions.length) :=
          Nat.mul_le_mul_left _ h1
        have h3 : instructions.length * (1 + instructions.length * (2 * names.size)) ≤
            instructions.length * (1 + instructions.length * (6 * instructions.length)) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_left h2 1)
        calc instructions.length * (1 + instructions.length * (2 * names.size))
            ≤ instructions.length * (1 + instructions.length * (6 * instructions.length)) := h3
          _ = 6 * instructions.length ^ 3 + instructions.length := by ring
      exact le_trans hgj hmul
    · simp only [hs, ↓reduceIte]; exact Nat.zero_le _

/-! ## Section 6: Exact Linear-Time $\Theta(m)$ Analysis on `chainSystem m` -/

private def chainVar (m i : Nat) : String :=
  if i == m then "SHOVEL" else String.ofList (List.replicate (i + 1) 'v')

private lemma chainVar_inj (m i j : Nat) (_hi : i ≤ m) (_hj : j ≤ m)
    (heq : chainVar m i = chainVar m j) : i = j := by
  unfold chainVar at heq
  by_cases him : i = m <;> by_cases hjm : j = m
  · omega
  · simp only [him, beq_self_eq_true, ↓reduceIte, beq_false_of_ne hjm, Bool.false_eq_true] at heq
    have hhead := congrArg (fun s => s.toList.head?) heq
    simp [String.toList_ofList, List.replicate_succ] at hhead
  · simp only [hjm, beq_self_eq_true, ↓reduceIte, beq_false_of_ne him, Bool.false_eq_true] at heq
    have hhead := congrArg (fun s => s.toList.head?) heq
    simp [String.toList_ofList, List.replicate_succ] at hhead
  · simp only [beq_false_of_ne him, beq_false_of_ne hjm, Bool.false_eq_true, ↓reduceIte] at heq
    have hlen := congrArg (fun s => s.toList.length) heq
    simp at hlen; omega

private lemma collectNames_chainSystem (m : Nat) :
    let (names, idx) := collectNames (chainSystem m)
    names.size = m + 1 ∧
    (∀ i ≤ m, idx[chainVar m i]? = some i) ∧
    (∀ i ≤ m, idx.getD (chainVar m i) (m + 1) = i) := by
  rw [collectNames_eq_foldl]
  have hprefix : ∀ (k : Nat), k ≤ m →
      let st := (List.range k).foldl (fun st i =>
        collectNamesStep st (.relative (chainVar m (i + 1)) (chainVar m i) 1 0))
        (addNameStep (#[], {}) (chainVar m 0))
      st.1.size = k + 1 ∧
      (∀ i ≤ k, st.2[chainVar m i]? = some i) ∧
      (∀ i, k < i → i ≤ m → chainVar m i ∉ st.2) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [List.range_zero, List.foldl_nil, addNameStep]
      have h0 : ({} : Std.HashMap String Nat).contains (chainVar m 0) = false := by simp
      simp only [h0, Bool.false_eq_true, ↓reduceIte]
      refine ⟨by simp, ?_, ?_⟩
      · intro i hi
        have : i = 0 := by omega
        subst this; simp
      · intro i hi him hmem
        rw [Std.HashMap.mem_insert] at hmem
        rcases hmem with heq | hmem
        · have := chainVar_inj m 0 i (Nat.zero_le m) him (eq_of_beq heq); omega
        · simp at hmem
    | succ k ih =>
      intro hkm
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hrec := ih (by omega)
      set st := (List.range k).foldl (fun st i =>
        collectNamesStep st (.relative (chainVar m (i + 1)) (chainVar m i) 1 0))
        (addNameStep (#[], {}) (chainVar m 0))
      dsimp only [collectNamesStep]
      have hnot_k1 : st.2.contains (chainVar m (k + 1)) = false := by
        rw [Bool.eq_false_iff]; intro hc
        exact hrec.2.2 (k + 1) (by omega) hkm (Std.HashMap.contains_iff_mem.mp hc)
      have hst1 : addNameStep st (chainVar m (k + 1)) =
          (st.1.push (chainVar m (k + 1)), st.2.insert (chainVar m (k + 1)) (k + 1)) := by
        unfold addNameStep
        simp only [hnot_k1, Bool.false_eq_true, ↓reduceIte, hrec.1]
      rw [hst1]
      have hhas_k : (st.2.insert (chainVar m (k + 1)) (k + 1)).contains (chainVar m k) = true := by
        rw [Std.HashMap.contains_iff_mem, Std.HashMap.mem_insert]
        right
        exact Std.HashMap.mem_iff_isSome_getElem?.mpr (by simp [hrec.2.1 k (le_refl k)])
      have hst2 : addNameStep (st.1.push (chainVar m (k + 1)), st.2.insert (chainVar m (k + 1)) (k + 1)) (chainVar m k) =
          (st.1.push (chainVar m (k + 1)), st.2.insert (chainVar m (k + 1)) (k + 1)) := by
        unfold addNameStep; simp [hhas_k]
      rw [hst2]
      refine ⟨by simp [hrec.1], ?_, ?_⟩
      · intro i hi
        rw [Std.HashMap.getElem?_insert]
        by_cases hik : i = k + 1
        · subst hik; simp
        · have hne : (chainVar m (k + 1) == chainVar m i) = false :=
            beq_false_of_ne (fun heq => hik (chainVar_inj m (k + 1) i hkm (by omega) heq).symm)
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          exact hrec.2.1 i (by omega)
      · intro i hi him hmem
        rw [Std.HashMap.mem_insert] at hmem
        rcases hmem with heq | hmem
        · have := chainVar_inj m (k + 1) i hkm him (eq_of_beq heq); omega
        · exact hrec.2.2 i (by omega) him hmem
  have hm := hprefix m (le_refl m)
  have hfold_eq : (chainSystem m).foldl collectNamesStep (#[], {}) =
      (List.range m).foldl (fun st i =>
        collectNamesStep st (.relative (chainVar m (i + 1)) (chainVar m i) 1 0))
        (addNameStep (#[], {}) (chainVar m 0)) := by
    unfold chainSystem
    simp only [List.foldl_cons, List.foldl_map]
    rfl
  rw [hfold_eq]
  refine ⟨hm.1, hm.2.1, fun i hi => ?_⟩
  rw [Std.HashMap.getD_eq_getD_getElem?, hm.2.1 i hi]; rfl

private lemma stepsPart1_chainSystem (m : Nat) :
    stepsPart1 (chainSystem m) = 2 * m + 1 := by
  unfold stepsPart1 solvePart1WithSteps solveWithSteps
  have hcol_spec := collectNames_chainSystem m
  rcases hcol : collectNames (chainSystem m) with ⟨names, idx⟩
  rw [hcol] at hcol_spec
  obtain ⟨hnames_sz, hidx_get, hidx_getD⟩ := hcol_spec
  have hsh : idx["SHOVEL"]? = some m := by
    have := hidx_get m (le_refl m)
    simpa [chainVar] using this
  dsimp only
  rw [hsh, hnames_sz]
  simp only [Nat.lt_succ_self, ↓reduceIte]
  unfold sparseGaussJordan
  set instArr := (chainSystem m).toArray
  have hm_sz : instArr.size = m + 1 := by simp [instArr, chainSystem]
  set st0 := initSparseState instArr idx (m + 1)
  have hrow0 : ∀ r (hr : r < m + 1), st0.rows[r]! =
      if r = 0 then ([(0, 1)], 0, 0)
      else ([(r - 1, -1), (r, 1)], 1, 0) := by
    intro r hr
    dsimp only [st0, initSparseState]
    rw [getElem!_pos _ r (by simp [hm_sz, hr])]
    simp only [Array.getElem_ofFn]
    have hinst : instArr[r]'(hm_sz ▸ hr) =
        if r = 0 then .fixed (chainVar m 0) 0 0
        else .relative (chainVar m r) (chainVar m (r - 1)) 1 0 := by
      cases r with
      | zero => simp [instArr, chainSystem, chainVar]
      | succ k =>
        simp [instArr, chainSystem, chainVar]
    rw [hinst]
    cases r with
    | zero =>
      simp only [↓reduceIte, instToEqRow, hidx_getD 0 (Nat.zero_le m)]
      rfl
    | succ k =>
      have hk : k < m := by omega
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, instToEqRow,
        hidx_getD (k + 1) (by omega), hidx_getD k (by omega)]
      have h1 : addTerm k (-1) [] = [(k, -1)] := by unfold addTerm; simp
      rw [h1]
      unfold addTerm
      have hlt : k < k + 1 := Nat.lt_succ_self k
      have hngt : ¬ (k + 1 < k) := by omega
      simp [hlt, hngt, addTerm]
  -- Track the exact state of `st0` after initialization
  have hinit_cr : st0.colRows.size = m + 1 ∧
      (∀ c < m, st0.colRows[c]! = [c + 1, c]) ∧
      st0.colRows[m]! = [m] ∧
      st0.buckets.size = 4 ∧
      st0.buckets[1]! = [0] := by
    dsimp only [st0, initSparseState]
    set initRows : Array EqRow := Array.ofFn (n := instArr.size) fun i => instToEqRow idx (m + 1) (instArr[i.val]'i.isLt)
    have hinit_row : ∀ r < m + 1, initRows[r]! =
        if r = 0 then ([(0, 1)], 0, 0) else ([(r - 1, -1), (r, 1)], 1, 0) := hrow0
    have hfold : ∀ (t : Nat), t ≤ m + 1 →
        let res := (List.range t).foldl (fun (p : Array (List Nat) × Array (List Nat)) r =>
          (registerRowCols r p.1 initRows[r]!.1, pushBucket p.2 r initRows[r]!.1.length))
          (Array.replicate (m + 1) [], Array.replicate 4 [])
        res.1.size = m + 1 ∧ res.2.size = 4 ∧
        (∀ c < m + 1, res.1[c]! =
          if c + 1 < t then [c + 1, c]
          else if c < t then [c]
          else []) ∧
        (res.2[1]! = if 0 < t then [0] else []) := by
      intro t
      induction t with
      | zero =>
        intro _; simp only [List.range_zero, List.foldl_nil]
        refine ⟨by simp, by simp, fun c hc => ?_, by simp⟩
        rw [getElem!_pos _ c (by simp [hc])]; simp
      | succ t ih =>
        intro ht
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hrec := ih (by omega)
        set res := (List.range t).foldl (fun (p : Array (List Nat) × Array (List Nat)) r =>
          (registerRowCols r p.1 initRows[r]!.1, pushBucket p.2 r initRows[r]!.1.length))
          (Array.replicate (m + 1) [], Array.replicate 4 [])
        rw [hinit_row t (by omega)]
        cases t with
        | zero =>
          simp only [↓reduceIte, List.length_singleton, registerRowCols, pushBucket, le_refl, Nat.one_le_ofNat, and_self]
          have h0lt : 0 < res.1.size := by omega
          have h1lt : 1 < res.2.size := by omega
          simp only [h0lt, ↓reduceIte]
          refine ⟨by rw [array_size_set!, hrec.1], by rw [array_size_set!, hrec.2.1], fun c hc => ?_, ?_⟩
          · rw [array_getElem!_set! res.1 0 c _ h0lt (hrec.1 ▸ hc)]
            cases c with
            | zero => simp [hrec.2.2.1 0 hc]
            | succ c' => simp [hrec.2.2.1 (c' + 1) hc]
          · rw [array_getElem!_set! res.2 1 1 _ h1lt h1lt]; simp [hrec.2.2.2]
        | succ k =>
          have h2in : 1 ≤ 2 ∧ 2 ≤ 3 := by omega
          have h011 : 0 + 1 + 1 = 2 := rfl
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, List.length_cons, List.length_nil,
            h011, registerRowCols, pushBucket, h2in, and_self]
          have hk_lt : k < res.1.size := by omega
          have hk1_lt : k + 1 < res.1.size := by omega
          have hk1_lt' : k + 1 < (res.1.set! k ((k + 1) :: res.1[k]!)).size := by rw [array_size_set!]; exact hk1_lt
          simp only [hk_lt, hk1_lt', ↓reduceIte]
          have h2lt : 2 < res.2.size := by omega
          have h1lt : 1 < res.2.size := by omega
          refine ⟨by rw [array_size_set!, array_size_set!, hrec.1], by rw [array_size_set!, hrec.2.1], fun c hc => ?_, ?_⟩
          · rw [array_getElem!_set! _ (k + 1) c _ hk1_lt' (by rw [array_size_set!, hrec.1]; exact hc)]
            rw [array_getElem!_set! res.1 k c _ hk_lt (hrec.1 ▸ hc)]
            by_cases hc1 : k + 1 = c
            · subst hc1
              have hne : k ≠ k + 1 := by omega
              rw [array_getElem!_set! res.1 k (k + 1) _ hk_lt (hrec.1 ▸ hc)]
              simp only [↓reduceIte, hne, hrec.2.2.1 (k + 1) hc]
              have h1 : ¬ k + 1 + 1 < k + 1 := by omega
              have h4 : k + 1 < k + 2 := by omega
              simp [h1, h4]
            · by_cases hck : k = c
              · subst hck
                simp only [hc1, ↓reduceIte, hrec.2.2.1 k hc]
                have h2 : k < k + 1 := by omega
                have h3 : k + 1 < k + 2 := by omega
                simp [h2, h3]
              · simp only [hc1, hck, ↓reduceIte, hrec.2.2.1 c hc]
                by_cases hlt1 : c + 1 < k + 1
                · have hlt2 : c + 1 < k + 2 := by omega
                  simp [hlt1, hlt2]
                · have hlt2 : ¬ c + 1 < k + 2 := by omega
                  by_cases hlt3 : c < k + 1
                  · have hlt4 : c < k + 2 := by omega
                    simp [hlt1, hlt2, hlt3, hlt4]
                  · have hlt4 : ¬ c < k + 2 := by omega
                    simp [hlt1, hlt2, hlt3, hlt4]
          · rw [array_getElem!_set! res.2 2 1 _ h2lt h1lt]
            simp [hrec.2.2.2]
    rw [hm_sz]
    have hf := hfold (m + 1) (le_refl _)
    refine ⟨hf.1, fun c hc => ?_, ?_, hf.2.1, by simpa using hf.2.2.2⟩
    · have := hf.2.2.1 c (by omega); simp [Nat.add_lt_add_right hc 1] at this; exact this
    · have := hf.2.2.1 m (Nat.lt_succ_self m); simp at this; exact this
  -- Exact induction over the `m + 1` steps of `sparseGJStep`
  have hrun : ∀ (t : Nat), t ≤ m + 1 →
      let st := (List.range t).foldl (fun s _ => sparseGJStep (m + 1) s) st0
      st.rows.size = m + 1 ∧ st.used.size = m + 1 ∧ st.colRows.size = m + 1 ∧ st.buckets.size = 4 ∧
      (∀ r < m + 1, st.used[r]! = decide (r < t)) ∧
      (∀ r < m + 1, st.rows[r]!.1 =
        if r ≤ t then [(r, 1)] else [(r - 1, -1), (r, 1)]) ∧
      (∀ c < m, t ≤ c → st.colRows[c]! = [c + 1, c]) ∧
      (t ≤ m → st.colRows[m]! = [m]) ∧
      (t ≤ m → st.buckets[1]! = [t]) ∧
      st.steps = if t ≤ m then 2 * t else 2 * m + 1 := by
    intro t
    induction t with
    | zero =>
      intro _
      simp only [List.range_zero, List.foldl_nil]
      refine ⟨by simp [st0, initSparseState, hm_sz], by simp [st0, initSparseState, hm_sz],
        hinit_cr.1, hinit_cr.2.2.2.1, ?_, ?_, fun c hc _ => hinit_cr.2.1 c hc,
        fun _ => hinit_cr.2.2.1, fun _ => hinit_cr.2.2.2.2, by simp [st0, initSparseState]⟩
      · intro r hr; dsimp only [st0, initSparseState]
        rw [getElem!_pos _ r (by simp [hm_sz, hr])]; simp
      · intro r hr; rw [hrow0 r hr]; cases r <;> simp
    | succ t ih =>
      intro ht
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hrec := ih (by omega)
      set st := (List.range t).foldl (fun s _ => sparseGJStep (m + 1) s) st0
      have htm : t ≤ m := by omega
      have ht_lt : t < m + 1 := by omega
      have hused_t : st.used[t]! = false := by rw [hrec.2.2.2.2.1 t ht_lt]; simp
      have hrow_t : st.rows[t]!.1 = [(t, 1)] := by rw [hrec.2.2.2.2.2.1 t ht_lt]; simp
      have hbk1 : st.buckets[1]! = [t] := hrec.2.2.2.2.2.2.2.2.1 htm
      have hfp : findPivotRow (m + 1) st.used st.rows st.buckets = (some t, st.buckets.set! 1 []) := by
        unfold findPivotRow popBucketList
        simp [hbk1, ht_lt, hused_t, hrow_t]
      have hpmd : pickMinDegCol st.colRows st.rows[t]!.1 = some (t, 1) := by
        rw [hrow_t]; rfl
      have hstep_eq : sparseGJStep (m + 1) st =
          let used' := st.used.set! t true
          let scaledEntries := rowScale (1 : Rat)⁻¹ st.rows[t]!.1
          let scaledRx := st.rows[t]!.2.1 * (1 : Rat)⁻¹
          let scaledRy := st.rows[t]!.2.2 * (1 : Rat)⁻¹
          let rows1 := st.rows.set! t (scaledEntries, scaledRx, scaledRy)
          let cands := st.colRows[t]!
          let colRows1 := if t < st.colRows.size then st.colRows.set! t [t] else st.colRows
          let res := elimCandidates (m + 1) t t scaledEntries scaledRx scaledRy used' cands rows1 colRows1 (st.buckets.set! 1 []) (st.steps + 1)
          { rows := res.1, used := used', colRows := res.2.1, buckets := res.2.2.1, steps := res.2.2.2 } := by
        unfold sparseGJStep
        rw [hfp]; dsimp only
        rw [hpmd]
      rw [hstep_eq]
      dsimp only
      have hsc_e : rowScale (1 : Rat)⁻¹ st.rows[t]!.1 = [(t, 1)] := by rw [hrow_t]; simp [rowScale]
      have ht_cr_sz : t < st.colRows.size := hrec.2.2.1 ▸ ht_lt
      simp only [hsc_e, ht_cr_sz, ↓reduceIte]
      have hbk1_sz : (st.buckets.set! 1 []).size = 4 := by rw [array_size_set!, hrec.2.2.2.1]
      have hst_steps : st.steps = 2 * t := by rw [hrec.2.2.2.2.2.2.2.2.2]; simp [htm]
      by_cases hltm : t < m
      · -- Case t < m: cands = [t + 1, t], eliminates row t + 1 in 1 merge step, pushes t + 1 to bucket 1
        have hcands : st.colRows[t]! = [t + 1, t] := hrec.2.2.2.2.2.2.1 t hltm (le_refl t)
        rw [hcands]
        have ht1_lt : t + 1 < m + 1 := by omega
        have ht1_ne : t + 1 ≠ t := by omega
        have hrows1_t1 : (st.rows.set! t ([(t, 1)], st.rows[t]!.2.1 * 1⁻¹, st.rows[t]!.2.2 * 1⁻¹))[t + 1]! =
            ([(t, -1), (t + 1, 1)], st.rows[t + 1]!.2.1, st.rows[t + 1]!.2.2) := by
          rw [array_getElem!_set! st.rows t (t + 1) _ (hrec.1 ▸ ht_lt) (hrec.1 ▸ ht1_lt)]
          simp only [Ne.symm ht1_ne, ↓reduceIte]
          have hr1 := hrec.2.2.2.2.2.1 (t + 1) ht1_lt
          have hnot : ¬ t + 1 ≤ t := by omega
          simp only [hnot, ↓reduceIte, Nat.add_sub_cancel] at hr1
          rcases h : st.rows[t + 1]! with ⟨e, rx, ry⟩
          rw [h] at hr1; dsimp only at hr1; rw [hr1]
        have hfac : rowLookup [(t, -1), (t + 1, 1)] t = -1 := by simp [rowLookup]
        have hsub : rowSubScaled (-1) [(t, -1), (t + 1, 1)] [(t, 1)] = ([(t + 1, 1)], 1) := by
          unfold rowSubScaled
          simp only [Nat.lt_irrefl, ↓reduceIte]
          unfold rowSubScaled
          simp
        have hreg_noop : registerNewCols (t + 1) t [(t, -1), (t + 1, 1)] (st.colRows.set! t [t]) [(t, 1)] =
            st.colRows.set! t [t] := by
          simp [registerNewCols]
        have hused'_t1 : (st.used.set! t true)[t + 1]! = false := by
          rw [array_getElem!_set! st.used t (t + 1) true (hrec.2.1 ▸ ht_lt) (hrec.2.1 ▸ ht1_lt)]
          simp [hrec.2.2.2.2.1 (t + 1) ht1_lt]
        have hbk_push : pushBucket (st.buckets.set! 1 []) (t + 1) 1 = (st.buckets.set! 1 []).set! 1 [t + 1] := by
          unfold pushBucket
          simp only [le_refl, Nat.one_le_ofNat, and_self, ↓reduceIte]
          rw [array_getElem!_set! st.buckets 1 1 [] (by omega) (by omega)]; simp
        have hcond_t1 : (t + 1 < m + 1 && t + 1 != t) = true := by simp [ht1_lt]
        have hm1_ne0 : ((-1 : Rat) != 0) = true := by decide
        unfold elimCandidates
        simp only [hcond_t1, ↓reduceIte, hrows1_t1, hfac, hm1_ne0, hsub, hreg_noop, hused'_t1,
          Bool.not_false, List.length_singleton, hbk_push]
        unfold elimCandidates
        simp only [ht_lt, bne_self_eq_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        unfold elimCandidates
        refine ⟨by rw [array_size_set!, array_size_set!, hrec.1], by rw [array_size_set!, hrec.2.1],
          by rw [array_size_set!, hrec.2.2.1], by rw [array_size_set!, hbk1_sz], ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro r hr
          rw [array_getElem!_set! st.used t r true (hrec.2.1 ▸ ht_lt) (hrec.2.1 ▸ hr)]
          by_cases htr : t = r
          · subst htr; simp
          · simp only [htr, ↓reduceIte, hrec.2.2.2.2.1 r hr]
            by_cases hrt : r < t
            · have : r < t + 1 := by omega
              simp [hrt, this]
            · have : ¬ r < t + 1 := by omega
              simp [hrt, this]
        · intro r hr
          rw [array_getElem!_set! _ (t + 1) r _ (by rw [array_size_set!, hrec.1]; exact ht1_lt) (by rw [array_size_set!, hrec.1]; exact hr)]
          by_cases hr1 : t + 1 = r
          · subst hr1; simp
          · simp only [hr1, ↓reduceIte]
            rw [array_getElem!_set! st.rows t r _ (hrec.1 ▸ ht_lt) (hrec.1 ▸ hr)]
            by_cases hrt : t = r
            · subst hrt; simp
            · simp only [hrt, ↓reduceIte, hrec.2.2.2.2.2.1 r hr]
              have hiff : (r ≤ t) ↔ (r ≤ t + 1) := by omega
              simp [hiff]
        · intro c hc htc
          rw [array_getElem!_set! st.colRows t c [t] ht_cr_sz (hrec.2.2.1 ▸ Nat.lt_succ_of_lt hc)]
          have hne : t ≠ c := by omega
          simp [hne, hrec.2.2.2.2.2.2.1 c hc (by omega)]
        · intro _
          rw [array_getElem!_set! st.colRows t m [t] ht_cr_sz (hrec.2.2.1 ▸ Nat.lt_succ_self m)]
          have hne : t ≠ m := by omega
          simp [hne, hrec.2.2.2.2.2.2.2.1 htm]
        · intro _
          rw [array_getElem!_set! _ 1 1 [t + 1] (by omega) (by omega)]; simp
        · have ht1m : t + 1 ≤ m := by omega
          simp [ht1m, hst_steps]; omega
      · -- Case t = m: cands = [m], 0 merges, +1 step → 2*m + 1
        have hteq : t = m := by omega
        subst t
        have hcands : st.colRows[m]! = [m] := hrec.2.2.2.2.2.2.2.1 (le_refl m)
        rw [hcands]
        unfold elimCandidates
        simp only [ht_lt, bne_self_eq_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        unfold elimCandidates
        refine ⟨by rw [array_size_set!, hrec.1], by rw [array_size_set!, hrec.2.1],
          by rw [array_size_set!, hrec.2.2.1], hbk1_sz, ?_, ?_, fun _ _ h => by omega,
          fun h => by omega, fun h => by omega, ?_⟩
        · intro r hr
          rw [array_getElem!_set! st.used m r true (hrec.2.1 ▸ ht_lt) (hrec.2.1 ▸ hr)]
          by_cases hmr : m = r
          · subst hmr; simp
          · simp only [hmr, ↓reduceIte, hrec.2.2.2.2.1 r hr]
            have : r < m := by omega
            simp [this, hr]
        · intro r hr
          rw [array_getElem!_set! st.rows m r _ (hrec.1 ▸ ht_lt) (hrec.1 ▸ hr)]
          by_cases hmr : m = r
          · subst hmr; simp
          · simp only [hmr, ↓reduceIte, hrec.2.2.2.2.2.1 r hr]
            have h1 : r ≤ m := by omega
            have h2 : r ≤ m + 1 := by omega
            simp [h1, h2]
        · have hnot : ¬ m + 1 ≤ m := by omega
          simp [hnot, hst_steps]
  rw [hm_sz]
  have hfin := (hrun (m + 1) (le_refl _)).2.2.2.2.2.2.2.2.2
  have hnot : ¬ m + 1 ≤ m := by omega
  simpa [hnot] using hfin

/-! ## Section 7: Asymptotic Bounds (`=O[atTop]` & `=Θ[atTop]`) -/

private lemma maxStepsPart1_nonneg (m : Nat) : 0 ≤ maxStepsPart1 m := by
  unfold maxStepsPart1
  apply Real.sSup_nonneg
  rintro x ⟨ys, _, rfl⟩
  exact Nat.cast_nonneg _

private lemma maxStepsPart2_nonneg (m : Nat) : 0 ≤ maxStepsPart2 m := by
  unfold maxStepsPart2
  apply Real.sSup_nonneg
  rintro x ⟨ys, _, rfl⟩
  exact Nat.cast_nonneg _

private lemma maxStepsPart1_le (m : Nat) : maxStepsPart1 m ≤ (6 * m ^ 3 + m : Nat) := by
  unfold maxStepsPart1
  apply csSup_le
  · refine ⟨(stepsPart1 (List.replicate m (.fixed "A" 0 0)) : ℝ),
      ⟨List.replicate m (.fixed "A" 0 0), by simp, rfl⟩⟩
  · rintro x ⟨ys, hylen, rfl⟩
    have h := solveWithSteps_steps_upper ys "SHOVEL"
    rw [hylen] at h
    exact_mod_cast h

private lemma maxStepsPart2_le (m : Nat) : maxStepsPart2 m ≤ (6 * m ^ 3 + m : Nat) := by
  unfold maxStepsPart2
  apply csSup_le
  · refine ⟨(stepsPart2 (List.replicate m (.fixed "A" 0 0)) : ℝ),
      ⟨List.replicate m (.fixed "A" 0 0), by simp, rfl⟩⟩
  · rintro x ⟨ys, hylen, rfl⟩
    have h := solveWithSteps_steps_upper ys "X"
    rw [hylen] at h
    exact_mod_cast h

private theorem part1_steps_isBigO_proof :
    maxStepsPart1 =O[atTop] (fun m : Nat => (m : ℝ) ^ 3) := by
  refine IsBigO.of_bound 7 (Filter.eventually_atTop.mpr ⟨1, fun m hm => ?_⟩)
  have hm_pos : (1 : ℝ) ≤ m := by exact_mod_cast hm
  rw [Real.norm_of_nonneg (maxStepsPart1_nonneg m),
      Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg m) 3)]
  have hle := maxStepsPart1_le m
  have hcast : ((6 * m ^ 3 + m : Nat) : ℝ) = 6 * (m : ℝ) ^ 3 + (m : ℝ) := by push_cast; ring
  rw [hcast] at hle
  nlinarith [sq_nonneg ((m : ℝ) - 1)]

private theorem part2_steps_isBigO_proof :
    maxStepsPart2 =O[atTop] (fun m : Nat => (m : ℝ) ^ 3) := by
  refine IsBigO.of_bound 7 (Filter.eventually_atTop.mpr ⟨1, fun m hm => ?_⟩)
  have hm_pos : (1 : ℝ) ≤ m := by exact_mod_cast hm
  rw [Real.norm_of_nonneg (maxStepsPart2_nonneg m),
      Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg m) 3)]
  have hle := maxStepsPart2_le m
  have hcast : ((6 * m ^ 3 + m : Nat) : ℝ) = 6 * (m : ℝ) ^ 3 + (m : ℝ) := by push_cast; ring
  rw [hcast] at hle
  nlinarith [sq_nonneg ((m : ℝ) - 1)]

private theorem chain_steps_isTheta_proof :
    (fun m : Nat => (stepsPart1 (chainSystem m) : ℝ)) =Θ[atTop] (fun m : Nat => (m : ℝ)) := by
  constructor
  · refine IsBigO.of_bound 3 (Filter.eventually_atTop.mpr ⟨1, fun m hm => ?_⟩)
    rw [stepsPart1_chainSystem m]
    have hm_pos : (1 : ℝ) ≤ m := by exact_mod_cast hm
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    push_cast; linarith
  · refine IsBigO.of_bound (1 / 2) (Filter.eventually_atTop.mpr ⟨1, fun m hm => ?_⟩)
    rw [stepsPart1_chainSystem m]
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
    push_cast; linarith

/-! ## Section 8: Sample Proof & Top-Level `Correctness` -/

private theorem list_dropWhile_eq_of_append {α : Type} (p : α → Bool)
    {a b w d : List α} (happ : a ++ b = w ++ d)
    (ha : a.all p = true) (hw : w.all p = true)
    (hb : Option.any p b.head? = false) (hd : Option.any p d.head? = false) :
    b = d := by
  have hdrop : ∀ {x y : List α}, x.all p = true → Option.any p y.head? = false →
      (x ++ y).dropWhile p = y := by
    intro x y hx hy
    induction x with
    | nil =>
      cases y with
      | nil => simp
      | cons c cs =>
        simp only [List.head?_cons, Option.any_some] at hy
        simp [hy]
    | cons c cs ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hx
      simp [hx.1, ih hx.2]
  calc
    b = (a ++ b).dropWhile p := (hdrop ha hb).symm
    _ = (w ++ d).dropWhile p := by rw [happ]
    _ = d := hdrop hw hd

private theorem trimAscii_toString_eq (s w d : String)
    (hs : s = w ++ d)
    (hw : w.toList.all Char.isWhitespace = true)
    (hd_head : Option.any Char.isWhitespace d.toList.head? = false)
    (hd_end : Option.any Char.isWhitespace d.toList.getLast? = false) :
    s.trimAscii.toString = d := by
  have hdrop : (s.toSlice.dropWhile Char.isWhitespace).copy = d := by
    have hsplit : (s.toSlice.takeWhile Char.isWhitespace).copy ++
        (s.toSlice.dropWhile Char.isWhitespace).copy = w ++ d := by
      have h := String.Slice.takeWhile_append_dropWhile
        (pat := Char.isWhitespace) (s := s.toSlice)
      rw [String.copy_toSlice] at h
      exact h.trans hs
    have ha : (s.toSlice.takeWhile Char.isWhitespace).copy.toList.all Char.isWhitespace = true := by
      rw [← String.Slice.all_bool_eq]
      exact String.Slice.all_takeWhile
    have hb : Option.any Char.isWhitespace (s.toSlice.dropWhile Char.isWhitespace).copy.toList.head? = false := by
      rw [← String.Slice.startsWith_bool_eq_head?]
      exact String.Slice.startsWith_dropWhile
    have htl : (s.toSlice.takeWhile Char.isWhitespace).copy.toList ++
        (s.toSlice.dropWhile Char.isWhitespace).copy.toList = w.toList ++ d.toList := by
      have := congrArg String.toList hsplit
      simpa only [String.toList_append] using this
    exact String.toList_injective (list_dropWhile_eq_of_append Char.isWhitespace htl ha hw hb hd_head)
  change ((s.toSlice.dropWhile Char.isWhitespace).dropEndWhile Char.isWhitespace).copy = d
  rw [← String.Slice.dropEndWhile_copy, hdrop, String.dropEndWhile_eq_dropEndWhile_toSlice]
  have hend : d.toSlice.endsWith Char.isWhitespace = false := by
    rw [String.Slice.endsWith_bool_eq_getLast?, String.copy_toSlice]
    exact hd_end
  rw [String.Slice.dropEndWhile_eq_self hend, String.copy_toSlice]

private def stepSplitOnAux (fuel : Nat) (s sep : String)
    (b i j : String.Pos.Raw) (r : List String) :
    Sum (String.Pos.Raw × String.Pos.Raw × String.Pos.Raw × List String) (List String) :=
  match fuel with
  | 0 => Sum.inl (b, i, j, r)
  | fuel + 1 =>
    if String.Pos.Raw.atEnd s i then
      Sum.inr (String.Pos.Raw.extract s b i :: r).reverse
    else if (String.Pos.Raw.get s i == String.Pos.Raw.get sep j) then
      let i' := String.Pos.Raw.next s i
      let j' := String.Pos.Raw.next sep j
      if String.Pos.Raw.atEnd sep j' then
        stepSplitOnAux fuel s sep i' i' 0 (String.Pos.Raw.extract s b (i'.unoffsetBy j') :: r)
      else
        stepSplitOnAux fuel s sep b i' j' r
    else
      stepSplitOnAux fuel s sep b (String.Pos.Raw.next s (i.unoffsetBy j)) 0 r

private theorem splitOnAux_eq_of_step {fuel s sep b i j r} :
    match stepSplitOnAux fuel s sep b i j r with
    | Sum.inl (b', i', j', r') => String.splitOnAux s sep b i j r = String.splitOnAux s sep b' i' j' r'
    | Sum.inr out => String.splitOnAux s sep b i j r = out := by
  induction fuel generalizing b i j r with
  | zero => rfl
  | succ fuel ih =>
    unfold stepSplitOnAux
    rw [String.splitOnAux.eq_def]
    by_cases h1 : String.Pos.Raw.atEnd s i = true
    · simp [h1]
    · simp only [h1]
      by_cases h2 : (String.Pos.Raw.get s i == String.Pos.Raw.get sep j) = true
      · simp only [h2, ↓reduceIte]
        by_cases h3 : String.Pos.Raw.atEnd sep (String.Pos.Raw.next sep j) = true
        · simp only [h3, ↓reduceIte]; exact ih
        · simp only [h3]; exact ih
      · simp only [h2]; exact ih

private theorem splitOn_eq_of_step {fuel s sep out}
    (hsep : (sep == "") = false)
    (h : stepSplitOnAux fuel s sep 0 0 0 [] = Sum.inr out) :
    s.splitOn sep = out := by
  unfold String.splitOn
  simp only [hsep, Bool.false_eq_true, ↓reduceIte]
  have hm := splitOnAux_eq_of_step (fuel := fuel) (s := s) (sep := sep) (b := 0) (i := 0) (j := 0) (r := [])
  rw [h] at hm
  exact hm

private theorem toInt?_nat (s : String) (n : Nat)
    (h0 : s.toList.head? ≠ some '-')
    (hne : s ≠ "")
    (hdig : ∀ c ∈ s.toList, c.isDigit = true)
    (hval : Nat.ofDigitChars 10 (s.toList.filter (fun x => x != '_')) 0 = n) :
    s.toInt? = some (Int.ofNat n) := by
  unfold String.toInt? String.Slice.toInt?
  have hst : s.toSlice.startsWith '-' = false := by
    rw [String.Slice.startsWith_char_eq_head?, String.copy_toSlice]
    cases h : s.toList with
    | nil => simp
    | cons c cs =>
      simp only [h, List.head?_cons, ne_eq, Option.some.injEq] at h0
      simp [h0]
  rw [String.Slice.dropPrefix?_eq_none_iff.mpr hst]
  have hnat : s.toSlice.toNat? = some n := by
    change s.toNat? = some n
    rw [String.toNat?_eq_some_ofDigitChars (String.isNat_of_isDigit hne hdig), hval]
  simp [hnat]

private theorem toInt?_neg (s d : String) (n : Nat)
    (hs : s.toList = '-' :: d.toList)
    (hne : d.isEmpty = false)
    (hdig : ∀ c ∈ d.toList, c.isDigit = true)
    (hval : Nat.ofDigitChars 10 (d.toList.filter (fun x => x != '_')) 0 = n) :
    s.toInt? = some (Int.negOfNat n) := by
  unfold String.toInt? String.Slice.toInt?
  cases hdp : s.toSlice.dropPrefix? '-' with
  | none =>
    have hns := String.Slice.dropPrefix?_eq_none_iff.mp hdp
    rw [String.Slice.startsWith_char_eq_head?, String.copy_toSlice, hs] at hns
    simp at hns
  | some rest =>
    have hcopy : rest.copy = d := by
      rw [String.Slice.dropPrefix?_char_eq_dropPrefix?_beq] at hdp
      obtain ⟨c, happ, _hc⟩ := String.Slice.eq_append_of_dropPrefix?_bool_eq_some hdp
      rw [String.copy_toSlice] at happ
      have htl := congrArg String.toList happ
      simp only [String.toList_append, String.toList_singleton, List.singleton_append, hs] at htl
      exact String.toList_injective (List.cons.inj htl).2.symm
    have hnat : rest.toNat? = some n := by
      have his : rest.isNat = true := by
        rw [String.Slice.isNat_iff]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · by_contra hne'
          simp only [Bool.not_eq_false] at hne'
          have hempty : rest.copy = "" := String.Slice.copy_eq_empty_iff.mpr hne'
          rw [hcopy] at hempty
          simp [hempty] at hne
        · rw [hcopy]; intro c hc; exact Or.inl (hdig c hc)
        · rw [hcopy]; intro hsub
          have hmem : '_' ∈ d.toList := List.Sublist.subset (by simpa using hsub.sublist) (by simp)
          have := hdig '_' hmem; simp [Char.isDigit] at this
        · rw [hcopy]; intro hhead
          have hmem : '_' ∈ d.toList := List.mem_of_head? hhead
          have := hdig '_' hmem; simp [Char.isDigit] at this
        · rw [hcopy]; intro hlast
          have hmem : '_' ∈ d.toList := List.mem_of_getLast? hlast
          have := hdig '_' hmem; simp [Char.isDigit] at this
      rw [String.Slice.toNat?_eq_some_ofDigitChars his, hcopy, hval]
    simp [hnat]

private theorem parseInt_nat (s : String) (n : Nat)
    (hplus : s.startsWith "+" = false)
    (hminus : s.toList.head? ≠ some '-')
    (hne : s ≠ "")
    (hdig : ∀ c ∈ s.toList, c.isDigit = true)
    (hval : Nat.ofDigitChars 10 (s.toList.filter (fun x => x != '_')) 0 = n) :
    parseInt s = some (Int.ofNat n) := by
  unfold parseInt
  simp only [hplus, Bool.false_eq_true, ↓reduceIte]
  exact toInt?_nat s n hminus hne hdig hval

private theorem parseInt_plus (s d : String) (n : Nat)
    (hplus : s.startsWith "+" = true)
    (hdrop : (s.drop 1).toString = d)
    (hminus : d.toList.head? ≠ some '-')
    (hne : d ≠ "")
    (hdig : ∀ c ∈ d.toList, c.isDigit = true)
    (hval : Nat.ofDigitChars 10 (d.toList.filter (fun x => x != '_')) 0 = n) :
    parseInt s = some (Int.ofNat n) := by
  unfold parseInt
  simp only [hplus, ↓reduceIte, hdrop]
  exact toInt?_nat d n hminus hne hdig hval

private theorem parseInt_neg (s d : String) (n : Nat)
    (hplus : s.startsWith "+" = false)
    (hs : s.toList = '-' :: d.toList)
    (hne : d.isEmpty = false)
    (hdig : ∀ c ∈ d.toList, c.isDigit = true)
    (hval : Nat.ofDigitChars 10 (d.toList.filter (fun x => x != '_')) 0 = n) :
    parseInt s = some (Int.negOfNat n) := by
  unfold parseInt
  simp only [hplus, Bool.false_eq_true, ↓reduceIte]
  exact toInt?_neg s d n hs hne hdig hval

set_option maxRecDepth 8000 in
private lemma parse_sampleInputPart1 :
    Day07.parse Day07.sampleInputPart1 = [
      .fixed "A" 10606 13707,
      .relative "B" "A" 17 (-161),
      .relative "C" "D" (-91) 60,
      .fixed "E" 10379 13888,
      .relative "G" "H" 0 0,
      .between "SHOVEL" "F" "C",
      .fixed "F" 9960 13817,
      .between "D" "E" "B"
    ] := by
  unfold Day07.parse
  have hlines : Day07.sampleInputPart1.splitOn "\n" = [
      "A is at 10606,13707",
      "   B is +17,-161 from A",
      "   C is -91,+60 from D",
      "   E is at 10379,13888",
      "   G is +0,-0 from H",
      "   SHOVEL is between F and C",
      "   F is at 9960,13817",
      "   D is between E and B"
    ] := by
    unfold Day07.sampleInputPart1
    exact splitOn_eq_of_step (fuel := 250) (by decide) (by decide)
  rw [hlines]
  have ht1 : ("A is at 10606,13707").trimAscii.toString = "A is at 10606,13707" :=
    trimAscii_toString_eq _ "" _ (by decide) (by decide) (by decide) (by decide)
  have ht2 : ("   B is +17,-161 from A").trimAscii.toString = "B is +17,-161 from A" :=
    trimAscii_toString_eq _ "   " _ (by decide) (by decide) (by decide) (by decide)
  have ht3 : ("   C is -91,+60 from D").trimAscii.toString = "C is -91,+60 from D" :=
    trimAscii_toString_eq _ "   " _ (by decide) (by decide) (by decide) (by decide)
  have ht4 : ("   E is at 10379,13888").trimAscii.toString = "E is at 10379,13888" :=
    trimAscii_toString_eq _ "   " _ (by decide) (by decide) (by decide) (by decide)
  have ht5 : ("   G is +0,-0 from H").trimAscii.toString = "G is +0,-0 from H" :=
    trimAscii_toString_eq _ "   " _ (by decide) (by decide) (by decide) (by decide)
  have ht6 : ("   SHOVEL is between F and C").trimAscii.toString = "SHOVEL is between F and C" :=
    trimAscii_toString_eq _ "   " _ (by decide) (by decide) (by decide) (by decide)
  have ht7 : ("   F is at 9960,13817").trimAscii.toString = "F is at 9960,13817" :=
    trimAscii_toString_eq _ "   " _ (by decide) (by decide) (by decide) (by decide)
  have ht8 : ("   D is between E and B").trimAscii.toString = "D is between E and B" :=
    trimAscii_toString_eq _ "   " _ (by decide) (by decide) (by decide) (by decide)
  have hl1 : parseLine "A is at 10606,13707" = some (.fixed "A" 10606 13707) := by
    unfold parseLine parseCoords
    rw [splitOn_eq_of_step (fuel := 30) (by decide) (show stepSplitOnAux 30 "A is at 10606,13707" " " 0 0 0 [] = Sum.inr ["A", "is", "at", "10606,13707"] by decide)]
    simp only
    rw [splitOn_eq_of_step (fuel := 20) (by decide) (show stepSplitOnAux 20 "10606,13707" "," 0 0 0 [] = Sum.inr ["10606", "13707"] by decide)]
    simp only
    rw [parseInt_nat "10606" 10606 (by simp) (by decide) (by decide) (by decide) (by decide),
        parseInt_nat "13707" 13707 (by simp) (by decide) (by decide) (by decide) (by decide)]; rfl
  have hl2 : parseLine "B is +17,-161 from A" = some (.relative "B" "A" 17 (-161)) := by
    unfold parseLine parseCoords
    rw [splitOn_eq_of_step (fuel := 30) (by decide) (show stepSplitOnAux 30 "B is +17,-161 from A" " " 0 0 0 [] = Sum.inr ["B", "is", "+17,-161", "from", "A"] by decide)]
    simp only
    rw [splitOn_eq_of_step (fuel := 20) (by decide) (show stepSplitOnAux 20 "+17,-161" "," 0 0 0 [] = Sum.inr ["+17", "-161"] by decide)]
    simp only
    rw [parseInt_plus "+17" "17" 17 (by simp) (String.toList_injective (by simp)) (by decide) (by decide) (by decide) (by decide),
        parseInt_neg "-161" "161" 161 (by simp) (by decide) (by decide) (by decide) (by decide)]; rfl
  have hl3 : parseLine "C is -91,+60 from D" = some (.relative "C" "D" (-91) 60) := by
    unfold parseLine parseCoords
    rw [splitOn_eq_of_step (fuel := 30) (by decide) (show stepSplitOnAux 30 "C is -91,+60 from D" " " 0 0 0 [] = Sum.inr ["C", "is", "-91,+60", "from", "D"] by decide)]
    simp only
    rw [splitOn_eq_of_step (fuel := 20) (by decide) (show stepSplitOnAux 20 "-91,+60" "," 0 0 0 [] = Sum.inr ["-91", "+60"] by decide)]
    simp only
    rw [parseInt_neg "-91" "91" 91 (by simp) (by decide) (by decide) (by decide) (by decide),
        parseInt_plus "+60" "60" 60 (by simp) (String.toList_injective (by simp)) (by decide) (by decide) (by decide) (by decide)]; rfl
  have hl4 : parseLine "E is at 10379,13888" = some (.fixed "E" 10379 13888) := by
    unfold parseLine parseCoords
    rw [splitOn_eq_of_step (fuel := 30) (by decide) (show stepSplitOnAux 30 "E is at 10379,13888" " " 0 0 0 [] = Sum.inr ["E", "is", "at", "10379,13888"] by decide)]
    simp only
    rw [splitOn_eq_of_step (fuel := 20) (by decide) (show stepSplitOnAux 20 "10379,13888" "," 0 0 0 [] = Sum.inr ["10379", "13888"] by decide)]
    simp only
    rw [parseInt_nat "10379" 10379 (by simp) (by decide) (by decide) (by decide) (by decide),
        parseInt_nat "13888" 13888 (by simp) (by decide) (by decide) (by decide) (by decide)]; rfl
  have hl5 : parseLine "G is +0,-0 from H" = some (.relative "G" "H" 0 0) := by
    unfold parseLine parseCoords
    rw [splitOn_eq_of_step (fuel := 30) (by decide) (show stepSplitOnAux 30 "G is +0,-0 from H" " " 0 0 0 [] = Sum.inr ["G", "is", "+0,-0", "from", "H"] by decide)]
    simp only
    rw [splitOn_eq_of_step (fuel := 20) (by decide) (show stepSplitOnAux 20 "+0,-0" "," 0 0 0 [] = Sum.inr ["+0", "-0"] by decide)]
    simp only
    rw [parseInt_plus "+0" "0" 0 (by simp) (String.toList_injective (by simp)) (by decide) (by decide) (by decide) (by decide),
        parseInt_neg "-0" "0" 0 (by simp) (by decide) (by decide) (by decide) (by decide)]; rfl
  have hl6 : parseLine "SHOVEL is between F and C" = some (.between "SHOVEL" "F" "C") := by
    unfold parseLine
    rw [splitOn_eq_of_step (fuel := 40) (by decide) (show stepSplitOnAux 40 "SHOVEL is between F and C" " " 0 0 0 [] = Sum.inr ["SHOVEL", "is", "between", "F", "and", "C"] by decide)]
    rfl
  have hl7 : parseLine "F is at 9960,13817" = some (.fixed "F" 9960 13817) := by
    unfold parseLine parseCoords
    rw [splitOn_eq_of_step (fuel := 30) (by decide) (show stepSplitOnAux 30 "F is at 9960,13817" " " 0 0 0 [] = Sum.inr ["F", "is", "at", "9960,13817"] by decide)]
    simp only
    rw [splitOn_eq_of_step (fuel := 20) (by decide) (show stepSplitOnAux 20 "9960,13817" "," 0 0 0 [] = Sum.inr ["9960", "13817"] by decide)]
    simp only
    rw [parseInt_nat "9960" 9960 (by simp) (by decide) (by decide) (by decide) (by decide),
        parseInt_nat "13817" 13817 (by simp) (by decide) (by decide) (by decide) (by decide)]; rfl
  have hl8 : parseLine "D is between E and B" = some (.between "D" "E" "B") := by
    unfold parseLine
    rw [splitOn_eq_of_step (fuel := 30) (by decide) (show stepSplitOnAux 30 "D is between E and B" " " 0 0 0 [] = Sum.inr ["D", "is", "between", "E", "and", "B"] by decide)]
    rfl
  simp only [List.filterMap_cons, List.filterMap_nil, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8,
    hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8]
  simp

private lemma part1_sample_proof : solvePart1 (Day07.parse Day07.sampleInputPart1) = ⟨10185, 13797⟩ := by
  rw [parse_sampleInputPart1]
  let xs : List Instruction := [
    .fixed "A" 10606 13707,
    .relative "B" "A" 17 (-161),
    .relative "C" "D" (-91) 60,
    .fixed "E" 10379 13888,
    .relative "G" "H" 0 0,
    .between "SHOVEL" "F" "C",
    .fixed "F" 9960 13817,
    .between "D" "E" "B"
  ]
  have huniq : ∀ r', specFor xs "SHOVEL" r' → r' = (10185, 13797) := by
    rintro r' ⟨sol, _, heq, hsh⟩
    have hA : sol["A"]! = (10606, 13707) := heq (.fixed "A" 10606 13707) (by simp [xs])
    have hB : sol["B"]! = (sol["A"]!.1 + 17, sol["A"]!.2 + (-161)) := heq (.relative "B" "A" 17 (-161)) (by simp [xs])
    have hC : sol["C"]! = (sol["D"]!.1 + (-91), sol["D"]!.2 + 60) := heq (.relative "C" "D" (-91) 60) (by simp [xs])
    have hE : sol["E"]! = (10379, 13888) := heq (.fixed "E" 10379 13888) (by simp [xs])
    have hS : 2 * sol["SHOVEL"]!.1 = sol["F"]!.1 + sol["C"]!.1 ∧
              2 * sol["SHOVEL"]!.2 = sol["F"]!.2 + sol["C"]!.2 := heq (.between "SHOVEL" "F" "C") (by simp [xs])
    have hF : sol["F"]! = (9960, 13817) := heq (.fixed "F" 9960 13817) (by simp [xs])
    have hD : 2 * sol["D"]!.1 = sol["E"]!.1 + sol["B"]!.1 ∧
              2 * sol["D"]!.2 = sol["E"]!.2 + sol["B"]!.2 := heq (.between "D" "E" "B") (by simp [xs])
    have hSh : sol["SHOVEL"]! = r' := hm_getElem!_of_getElem?_eq_some sol "SHOVEL" r' hsh
    rw [hA] at hB
    rw [hE, hB] at hD
    rw [hF, hC] at hS
    rw [hSh] at hS
    ext <;> dsimp only at hD hS ⊢ <;> omega
  have hex : specFor xs "SHOVEL" (10185, 13797) := by
    let sol : Std.HashMap String (Int × Int) :=
      ((((((((∅ : Std.HashMap String (Int × Int)).insert "A" (10606, 13707)).insert
        "B" (10623, 13546)).insert "C" (10410, 13777)).insert "D" (10501, 13717)).insert
        "E" (10379, 13888)).insert "F" (9960, 13817)).insert "G" (0, 0)).insert
        "H" (0, 0) |>.insert "SHOVEL" (10185, 13797)
    have hlookup : ∀ (k : String) (v : Int × Int), sol[k]? = some v → sol[k]! = v :=
      fun k v h => hm_getElem!_of_getElem?_eq_some sol k v h
    have hA : sol["A"]! = (10606, 13707) := hlookup _ _ (by simp only [sol, Std.HashMap.getElem?_insert, beq_iff_eq, String.reduceEq, ↓reduceIte])
    have hB : sol["B"]! = (10623, 13546) := hlookup _ _ (by simp only [sol, Std.HashMap.getElem?_insert, beq_iff_eq, String.reduceEq, ↓reduceIte])
    have hC : sol["C"]! = (10410, 13777) := hlookup _ _ (by simp only [sol, Std.HashMap.getElem?_insert, beq_iff_eq, String.reduceEq, ↓reduceIte])
    have hD : sol["D"]! = (10501, 13717) := hlookup _ _ (by simp only [sol, Std.HashMap.getElem?_insert, beq_iff_eq, String.reduceEq, ↓reduceIte])
    have hE : sol["E"]! = (10379, 13888) := hlookup _ _ (by simp only [sol, Std.HashMap.getElem?_insert, beq_iff_eq, String.reduceEq, ↓reduceIte])
    have hF : sol["F"]! = (9960, 13817) := hlookup _ _ (by simp only [sol, Std.HashMap.getElem?_insert, beq_iff_eq, String.reduceEq, ↓reduceIte])
    have hG : sol["G"]! = (0, 0) := hlookup _ _ (by simp only [sol, Std.HashMap.getElem?_insert, beq_iff_eq, String.reduceEq, ↓reduceIte])
    have hH : sol["H"]! = (0, 0) := hlookup _ _ (by simp only [sol, Std.HashMap.getElem?_insert, beq_iff_eq, String.reduceEq, ↓reduceIte])
    have hS : sol["SHOVEL"]! = (10185, 13797) := hlookup _ _ (by simp only [sol, Std.HashMap.getElem?_insert, beq_iff_eq, ↓reduceIte])
    refine ⟨sol, ?_, ?_, by simp only [sol, Std.HashMap.getElem?_insert, beq_iff_eq, ↓reduceIte]⟩
    · intro name
      simp only [sol, Std.HashMap.mem_insert, Std.HashMap.not_mem_empty, or_false, beq_iff_eq,
        appearsIn, xs, List.mem_cons, List.not_mem_nil, exists_eq_or_imp, exists_eq_left]
      constructor
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
      · rintro (rfl | (rfl | rfl) | (rfl | rfl) | rfl | (rfl | rfl) | (rfl | rfl | rfl) | rfl | (rfl | rfl | rfl)) <;> simp
    · intro inst hinst
      simp only [xs, List.mem_cons, List.not_mem_nil, or_false] at hinst
      rcases hinst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [hA, hB, hC, hD, hE, hF, hG, hH, hS]
  exact huniq _ (solveWithSteps_correct xs "SHOVEL" ⟨(10185, 13797), hex, huniq⟩)

theorem correctness : Correctness where
  part1_correct := fun xs h => (specPart1_iff xs _).mpr (solveWithSteps_correct xs "SHOVEL" h)
  part2_correct := fun xs h => (specPart2_iff xs _).mpr (solveWithSteps_correct xs "X" h)
  part1_sample := part1_sample_proof
  part1_steps_upper := fun xs => solveWithSteps_steps_upper xs "SHOVEL"
  part2_steps_upper := fun xs => solveWithSteps_steps_upper xs "X"
  part1_steps_isBigO := part1_steps_isBigO_proof
  part2_steps_isBigO := part2_steps_isBigO_proof
  chain_steps_isTheta := chain_steps_isTheta_proof

end AdventOfCode2026.Day07.Gen

