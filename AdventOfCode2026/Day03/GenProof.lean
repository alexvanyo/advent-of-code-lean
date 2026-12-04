import Mathlib.Tactic
import AdventOfCode2026.Day03.GenSolution
import AdventOfCode2026.Day03.Proof

/-!
# Day 03 — Machine-Checked Correctness & Runtime-Optimality Proofs (`GenProof`)

Proves `AdventOfCode2026.Day03.Gen.Correctness`:
- Functional correctness of `Gen.solvePart1` and `Gen.solvePart2` against
  `Day03.specPart1` and `Day03.specPart2` (plus both sample tests).
- Exact upper bounds:
  - `stepsPart1 trees ≤ n * Nat.sqrt n` (`O(n^(3/2))`)
  - `stepsPart2 trees = n * (n - 1) / 2` (`O(n^2)`)
- Matching worst-case output lower bounds on the `k × k` grid (`n = k²` points):
  - `6 * solvePart1 (grid k) = (k - 1) * k * (2 * k - 1)` (`Θ(n^(3/2))`)
  - `12 * solvePart2 (grid k) = (k * k) * (k * k - 1)` (`Θ(n^2)`)
-/

namespace AdventOfCode2026.Day03.Gen

open AdventOfCode2026.Day03
open Asymptotics Filter

/-! ### Helper Lemmas on `foldl`, `HashSet`, and `groupByY` -/

private theorem foldl_pair_add {α : Type} (l : List α) (fc fs : α → Nat) (c0 s0 : Nat) :
    l.foldl (fun (c, st) a => (c + fc a, st + fs a)) (c0, s0) =
      (c0 + (l.map fc).sum, s0 + (l.map fs).sum) := by
  induction l generalizing c0 s0 with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    ext <;> dsimp only <;> omega

private theorem mem_hashSet_ofList_iff {α : Type} [BEq α] [Hashable α] [LawfulBEq α]
    [LawfulHashable α] (l : List α) (x : α) :
    x ∈ Std.HashSet.ofList l ↔ x ∈ l := by
  rw [Std.HashSet.mem_ofList, List.contains_iff_mem]

private theorem nodup_hashSet_toList {α : Type} [BEq α] [Hashable α] [LawfulBEq α]
    [LawfulHashable α] (s : Std.HashSet α) : s.toList.Nodup := by
  rw [List.Nodup]
  exact Std.HashSet.distinct_toList.imp (fun {a b} h hab => by simp [hab] at h)

private theorem hashSet_toList_length {α : Type} [BEq α] [Hashable α] [LawfulBEq α]
    [LawfulHashable α] (s : Std.HashSet α) : s.toList.length = s.size := by
  simp [Std.HashSet.length_toList]

private theorem groupByY_getElem?_eq_filter (pts : List (Nat × Nat)) (y : Nat) :
    (groupByY pts)[y]?.getD [] = (pts.filter (fun p => p.2 == y)).map Prod.fst := by
  induction pts with
  | nil =>
    simp [groupByY]
  | cons p pts ih =>
    rcases p with ⟨x, py⟩
    have hcons : groupByY ((x, py) :: pts) =
        (groupByY pts).alter py (fun v => some (x :: v.getD [])) := rfl
    rw [hcons, Std.HashMap.getElem?_alter, List.filter_cons]
    by_cases h : py = y
    · subst h
      simp [ih]
    · have hne : (py == y) = false := beq_false_of_ne h
      simp [hne, ih]

private theorem groupByY_mem_iff (pts : List (Nat × Nat)) (y : Nat) (xs : List Nat) :
    (y, xs) ∈ (groupByY pts).toList ↔
      xs ≠ [] ∧ xs = (pts.filter (fun p => p.2 == y)).map Prod.fst := by
  rw [Std.HashMap.mem_toList_iff_getElem?_eq_some]
  have hnonempty : ∀ v, (groupByY pts)[y]? = some v → v ≠ [] := by
    intro v hv
    induction pts generalizing v with
    | nil => simp [groupByY] at hv
    | cons p pts ih =>
      rcases p with ⟨x, py⟩
      have hcons : groupByY ((x, py) :: pts) =
          (groupByY pts).alter py (fun u => some (x :: u.getD [])) := rfl
      rw [hcons, Std.HashMap.getElem?_alter] at hv
      by_cases h : py = y
      · subst h
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hv
        rw [← hv]
        exact List.cons_ne_nil _ _
      · have hne : (py == y) = false := beq_false_of_ne h
        simp only [hne, Bool.false_eq_true, ↓reduceIte] at hv
        exact ih v hv
  have hfilt := groupByY_getElem?_eq_filter pts y
  constructor
  · intro hget
    refine ⟨hnonempty xs hget, ?_⟩
    rw [← hfilt, hget]
    rfl
  · rintro ⟨hne, hxs⟩
    cases hget : (groupByY pts)[y]? with
    | none =>
      rw [hget] at hfilt
      simp only [Option.getD_none] at hfilt
      exact False.elim (hne (hxs.trans hfilt.symm))
    | some v =>
      rw [hget] at hfilt
      simp only [Option.getD_some] at hfilt
      rw [hxs, ← hfilt]

private theorem groupByY_mem_xs_iff (pts : List (Nat × Nat)) {y : Nat} {xs : List Nat}
    (hrow : (y, xs) ∈ (groupByY pts).toList) (x : Nat) :
    x ∈ xs ↔ (x, y) ∈ pts := by
  have h := (groupByY_mem_iff pts y xs).mp hrow
  rw [h.2]
  simp only [List.mem_map, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨⟨x', y'⟩, ⟨hmem, rfl⟩, rfl⟩
    exact hmem
  · intro hmem
    exact ⟨(x, y), ⟨hmem, rfl⟩, rfl⟩

private theorem groupByY_xs_nodup (pts : List (Nat × Nat)) (hnodup : pts.Nodup)
    {y : Nat} {xs : List Nat} (hrow : (y, xs) ∈ (groupByY pts).toList) :
    xs.Nodup := by
  have h := (groupByY_mem_iff pts y xs).mp hrow
  rw [h.2]
  apply List.Nodup.map_on
  · intro p1 hp1 p2 hp2 heq
    simp only [List.mem_filter, beq_iff_eq] at hp1 hp2
    exact Prod.ext heq (hp1.2.trans hp2.2.symm)
  · exact hnodup.filter _

private theorem groupByY_keys_nodup (pts : List (Nat × Nat)) :
    ((groupByY pts).toList.map Prod.fst).Nodup := by
  rw [List.Nodup, List.pairwise_map]
  exact Std.HashMap.distinct_keys_toList.imp (fun {a b} h hab => by simp [hab] at h)

private theorem groupByY_sum_lengths (pts : List (Nat × Nat)) (hnodup : pts.Nodup) :
    ((groupByY pts).toList.map (fun (_, xs) => xs.length)).sum = pts.length := by
  let flat := (groupByY pts).toList.flatMap (fun (y, xs) => xs.map fun x => (x, y))
  have hlen : flat.length = ((groupByY pts).toList.map (fun (_, xs) => xs.length)).sum := by
    simp [flat, List.length_flatMap]
  rw [← hlen]
  have hflat_nodup : flat.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro ⟨y, xs⟩ hrow
      exact (groupByY_xs_nodup pts hnodup hrow).map (fun _ _ h => (Prod.mk.inj h).1)
    · exact Std.HashMap.distinct_keys_toList.imp fun {a b} hab => by
        intro p hp1 hp2
        simp only [List.mem_map] at hp1 hp2
        obtain ⟨_, _, rfl⟩ := hp1
        obtain ⟨_, _, hEq⟩ := hp2
        have hy : a.1 = b.1 := (Prod.mk.inj hEq).2.symm
        simp [hy] at hab
  have hperm : flat.Perm pts := by
    rw [List.perm_ext_iff_of_nodup hflat_nodup hnodup]
    intro ⟨x, y⟩
    simp only [flat, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨y', xs⟩, hrow, x', hx', rfl, rfl⟩
      exact (groupByY_mem_xs_iff pts hrow x').mp hx'
    · intro hmem
      have hne : ((pts.filter (fun p => p.2 == y)).map Prod.fst) ≠ [] := by
        intro hemp
        have : x ∈ (pts.filter (fun p => p.2 == y)).map Prod.fst := by
          simp only [List.mem_map, List.mem_filter, beq_iff_eq]
          exact ⟨(x, y), ⟨hmem, rfl⟩, rfl⟩
        rw [hemp] at this
        exact List.not_mem_nil this
      refine ⟨(y, (pts.filter (fun p => p.2 == y)).map Prod.fst),
        (groupByY_mem_iff pts y _).mpr ⟨hne, rfl⟩, x, ?_, rfl, rfl⟩
      simp only [List.mem_map, List.mem_filter, beq_iff_eq]
      exact ⟨(x, y), ⟨hmem, rfl⟩, rfl⟩
  exact hperm.length_eq

private theorem sum_filter_add_filter_not {α : Type} (l : List α) (p : α → Bool) (f : α → Nat) :
    ((l.filter p).map f).sum + ((l.filter (fun a => !p a)).map f).sum = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    cases p a <;> simp <;> omega

private theorem list_sum_le_mul {α : Type} (l : List α) (f : α → Nat) (M : Nat)
    (hle : ∀ a ∈ l, f a ≤ M) :
    (l.map f).sum ≤ l.length * M := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have ha := hle a (by simp)
    have hl := ih (fun b hb => hle b (List.mem_cons_of_mem _ hb))
    omega

private theorem list_mul_le_sum {α : Type} (l : List α) (f : α → Nat) (M : Nat)
    (hge : ∀ a ∈ l, M ≤ f a) :
    l.length * M ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have ha := hge a (by simp)
    have hl := ih (fun b hb => hge b (List.mem_cons_of_mem _ hb))
    omega

/-! ### Bounding-Box & Sorting Helpers -/

private theorem maxXOf_foldl_ge (pts : List (Nat × Nat)) (acc : Nat) :
    acc ≤ pts.foldl (fun a p => max a p.1) acc ∧
    ∀ p ∈ pts, p.1 ≤ pts.foldl (fun a p => max a p.1) acc := by
  induction pts generalizing acc with
  | nil => simp
  | cons q rest ih =>
    simp only [List.foldl_cons]
    obtain ⟨hacc, hall⟩ := ih (max acc q.1)
    refine ⟨le_trans (le_max_left _ _) hacc, ?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact le_trans (le_max_right _ _) hacc
    · exact hall p hp'

private theorem maxXOf_ge (pts : List (Nat × Nat)) {p : Nat × Nat} (hp : p ∈ pts) :
    p.1 ≤ maxXOf pts :=
  (maxXOf_foldl_ge pts 0).2 p hp

private theorem maxYOf_foldl_ge (pts : List (Nat × Nat)) (acc : Nat) :
    acc ≤ pts.foldl (fun a p => max a p.2) acc ∧
    ∀ p ∈ pts, p.2 ≤ pts.foldl (fun a p => max a p.2) acc := by
  induction pts generalizing acc with
  | nil => simp
  | cons q rest ih =>
    simp only [List.foldl_cons]
    obtain ⟨hacc, hall⟩ := ih (max acc q.2)
    refine ⟨le_trans (le_max_left _ _) hacc, ?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact le_trans (le_max_right _ _) hacc
    · exact hall p hp'

private theorem maxYOf_ge (pts : List (Nat × Nat)) {p : Nat × Nat} (hp : p ∈ pts) :
    p.2 ≤ maxYOf pts :=
  (maxYOf_foldl_ge pts 0).2 p hp

private theorem mergeSort_nat_pairwise_le (l : List Nat) :
    (l.mergeSort (· ≤ ·)).Pairwise (· ≤ ·) := by
  have h := List.pairwise_mergeSort
    (le := fun a b : Nat => decide (a ≤ b))
    (fun a b c h1 h2 => by simp at h1 h2 ⊢; omega)
    (fun a b => by simp; omega) l
  exact h.imp (by intro a b hab; simpa using hab)

private theorem pairwise_lt_of_le_nodup {l : List Nat}
    (hle : l.Pairwise (· ≤ ·)) (hnodup : l.Nodup) : l.Pairwise (· < ·) := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    rw [List.pairwise_cons] at hle ⊢
    rw [List.nodup_cons] at hnodup
    refine ⟨fun b hb => ?_, ih hle.2 hnodup.2⟩
    have h1 := hle.1 b hb
    have h2 : a ≠ b := fun heq => hnodup.1 (heq ▸ hb)
    omega

private theorem mergeSort_rows_pairwise_le (l : List (Nat × List Nat)) :
    (l.mergeSort (fun a b => a.1 ≤ b.1)).Pairwise (fun a b => a.1 ≤ b.1) := by
  have h := List.pairwise_mergeSort
    (le := fun a b : Nat × List Nat => decide (a.1 ≤ b.1))
    (fun a b c h1 h2 => by simp at h1 h2 ⊢; omega)
    (fun a b => by simp; omega) l
  exact h.imp (by intro a b hab; simpa using hab)

private theorem pairwise_fst_lt_of_le_nodup {l : List (Nat × List Nat)}
    (hle : l.Pairwise (fun a b => a.1 ≤ b.1)) (hnodup : (l.map Prod.fst).Nodup) :
    l.Pairwise (fun a b => a.1 < b.1) := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    rw [List.pairwise_cons] at hle ⊢
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnodup
    refine ⟨fun b hb => ?_, ih hle.2 hnodup.2⟩
    have h1 := hle.1 b hb
    have h2 : a.1 ≠ b.1 := fun heq => hnodup.1 ⟨b, hb, heq.symm⟩
    omega

private theorem sum_ite_one_zero {α : Type} (l : List α) (p : α → Prop) [DecidablePred p] :
    (l.map fun a => if p a then 1 else 0).sum = (l.filter fun a => decide (p a)).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    by_cases h : p a
    · simp [h, ih]; omega
    · simp [h, ih]

private theorem sum_add_map {α : Type*} (l : List α) (f g : α → Nat) :
    (l.map fun a => f a + g a).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

/-! ### Part 1: Functional Correctness & Tight $n \sqrt{n} / 2$ Upper Bound -/

private theorem scanLightX2_bounds (treesSet : Std.HashSet (Nat × Nat)) (heavySet : Std.HashSet Nat)
    (y x1 maxD : Nat) (xs : List Nat) (c st : Nat) :
    let res := scanLightX2 treesSet heavySet y x1 maxD xs c st
    st ≤ res.2 ∧ res.2 ≤ st + xs.length ∧ res.1 + 2 * st ≤ c + 2 * res.2 := by
  induction xs generalizing c st with
  | nil => simp [scanLightX2]
  | cons x2 rest ih =>
    simp only [scanLightX2, List.length_cons]
    by_cases hbr : x2 - x1 > maxD
    · simp only [hbr, ↓reduceIte]
      refine ⟨le_rfl, by omega, by omega⟩
    · simp only [hbr, ↓reduceIte]
      set add1 := if (x1, y + (x2 - x1)) ∈ treesSet ∧ (x2, y + (x2 - x1)) ∈ treesSet then 1 else 0
      set add2 := if x2 - x1 ≤ y ∧ (y - (x2 - x1)) ∈ heavySet ∧
          (x1, y - (x2 - x1)) ∈ treesSet ∧ (x2, y - (x2 - x1)) ∈ treesSet then 1 else 0
      have hadd1 : add1 ≤ 1 := by dsimp only [add1]; split_ifs <;> omega
      have hadd2 : add2 ≤ 1 := by dsimp only [add2]; split_ifs <;> omega
      obtain ⟨h1, h2, h3⟩ := ih (c + add1 + add2) (st + 1)
      refine ⟨by omega, by omega, by omega⟩

private theorem scanLightX2_count (treesSet : Std.HashSet (Nat × Nat)) (heavySet : Std.HashSet Nat)
    (y x1 maxY maxD : Nat) (xs : List Nat) (c st : Nat)
    (hs : xs.Pairwise (· ≤ ·))
    (hmaxY : ∀ p ∈ treesSet, p.2 ≤ maxY)
    (hD : max y (maxY - y) ≤ maxD) :
    (scanLightX2 treesSet heavySet y x1 maxD xs c st).1 =
      c + (xs.map fun x2 =>
        (if (x1, y + (x2 - x1)) ∈ treesSet ∧ (x2, y + (x2 - x1)) ∈ treesSet then 1 else 0) +
        (if x2 - x1 ≤ y ∧ (y - (x2 - x1)) ∈ heavySet ∧
            (x1, y - (x2 - x1)) ∈ treesSet ∧ (x2, y - (x2 - x1)) ∈ treesSet then 1 else 0)).sum := by
  induction xs generalizing c st with
  | nil => simp [scanLightX2]
  | cons x2 rest ih =>
    rw [List.pairwise_cons] at hs
    simp only [scanLightX2, List.map_cons, List.sum_cons]
    by_cases hbr : x2 - x1 > maxD
    · simp only [hbr, ↓reduceIte]
      have hzero : ∀ x' ∈ x2 :: rest,
          (if (x1, y + (x' - x1)) ∈ treesSet ∧ (x', y + (x' - x1)) ∈ treesSet then 1 else 0) +
          (if x' - x1 ≤ y ∧ (y - (x' - x1)) ∈ heavySet ∧
              (x1, y - (x' - x1)) ∈ treesSet ∧ (x', y - (x' - x1)) ∈ treesSet then 1 else 0) = 0 := by
        intro x' hx'
        have hx2_le : x2 ≤ x' := by
          rcases List.mem_cons.mp hx' with rfl | hx''
          · exact le_rfl
          · exact hs.1 x' hx''
        have hgt : maxD < x' - x1 := by omega
        have h1 : ¬ ((x1, y + (x' - x1)) ∈ treesSet ∧ (x', y + (x' - x1)) ∈ treesSet) := by
          intro ⟨hm, _⟩
          have hle := hmaxY _ hm
          dsimp only at hle
          omega
        have h2 : ¬ (x' - x1 ≤ y ∧ (y - (x' - x1)) ∈ heavySet ∧
            (x1, y - (x' - x1)) ∈ treesSet ∧ (x', y - (x' - x1)) ∈ treesSet) := by
          intro ⟨hle, _⟩; omega
        simp only [h1, h2, ↓reduceIte]
      have hhead := hzero x2 (List.mem_cons_self ..)
      have htail : (rest.map fun x' =>
          (if (x1, y + (x' - x1)) ∈ treesSet ∧ (x', y + (x' - x1)) ∈ treesSet then 1 else 0) +
          (if x' - x1 ≤ y ∧ (y - (x' - x1)) ∈ heavySet ∧
              (x1, y - (x' - x1)) ∈ treesSet ∧ (x', y - (x' - x1)) ∈ treesSet then 1 else 0)).sum = 0 := by
        apply List.sum_eq_zero
        intro v hv
        simp only [List.mem_map] at hv
        obtain ⟨x', hx', rfl⟩ := hv
        exact hzero x' (List.mem_cons_of_mem x2 hx')
      omega
    · simp only [hbr, ↓reduceIte]
      rw [ih _ _ hs.2]
      omega

private theorem countLightRowTail_bounds (treesSet : Std.HashSet (Nat × Nat))
    (heavySet : Std.HashSet Nat) (y maxD : Nat) (xs : List Nat) (c st : Nat) :
    let res := countLightRowTail treesSet heavySet y maxD xs c st
    st ≤ res.2 ∧ 2 * res.2 ≤ 2 * st + xs.length * (xs.length - 1) ∧
    res.1 + 2 * st ≤ c + 2 * res.2 := by
  induction xs generalizing c st with
  | nil => simp [countLightRowTail]
  | cons x1 rest ih =>
    simp only [countLightRowTail, List.length_cons]
    obtain ⟨h1, h2, h3⟩ := scanLightX2_bounds treesSet heavySet y x1 maxD rest c st
    obtain ⟨h4, h5, h6⟩ := ih (scanLightX2 treesSet heavySet y x1 maxD rest c st).1
      (scanLightX2 treesSet heavySet y x1 maxD rest c st).2
    have hmul : (rest.length + 1) * rest.length = rest.length * (rest.length - 1) + 2 * rest.length := by
      cases rest.length with
      | zero => simp
      | succ m => simp only [Nat.add_sub_cancel]; ring
    simp only [Nat.add_sub_cancel]
    refine ⟨by omega, by omega, by omega⟩

private theorem countLightRowTail_count (treesSet : Std.HashSet (Nat × Nat))
    (heavySet : Std.HashSet Nat) (y maxY maxD : Nat) (xs : List Nat) (c st : Nat)
    (hs : xs.Pairwise (· < ·))
    (hmaxY : ∀ p ∈ treesSet, p.2 ≤ maxY)
    (hD : max y (maxY - y) ≤ maxD) :
    (countLightRowTail treesSet heavySet y maxD xs c st).1 =
      c + (xs.map fun x1 =>
        (xs.map fun x2 =>
          if x1 < x2 then
            (if (x1, y + (x2 - x1)) ∈ treesSet ∧ (x2, y + (x2 - x1)) ∈ treesSet then 1 else 0) +
            (if x2 - x1 ≤ y ∧ (y - (x2 - x1)) ∈ heavySet ∧
                (x1, y - (x2 - x1)) ∈ treesSet ∧ (x2, y - (x2 - x1)) ∈ treesSet then 1 else 0)
          else 0).sum).sum := by
  induction xs generalizing c st with
  | nil => simp [countLightRowTail]
  | cons x1 rest ih =>
    rw [List.pairwise_cons] at hs
    simp only [countLightRowTail, List.map_cons, List.sum_cons]
    rw [ih _ _ hs.2, scanLightX2_count treesSet heavySet y x1 maxY maxD rest c st
      (hs.2.imp fun h => Nat.le_of_lt h) hmaxY hD]
    have hhead : (rest.map fun x2 =>
        if x1 < x2 then
          (if (x1, y + (x2 - x1)) ∈ treesSet ∧ (x2, y + (x2 - x1)) ∈ treesSet then 1 else 0) +
          (if x2 - x1 ≤ y ∧ (y - (x2 - x1)) ∈ heavySet ∧
              (x1, y - (x2 - x1)) ∈ treesSet ∧ (x2, y - (x2 - x1)) ∈ treesSet then 1 else 0)
        else 0) =
      (rest.map fun x2 =>
        (if (x1, y + (x2 - x1)) ∈ treesSet ∧ (x2, y + (x2 - x1)) ∈ treesSet then 1 else 0) +
        (if x2 - x1 ≤ y ∧ (y - (x2 - x1)) ∈ heavySet ∧
            (x1, y - (x2 - x1)) ∈ treesSet ∧ (x2, y - (x2 - x1)) ∈ treesSet then 1 else 0)) := by
      apply List.map_congr_left
      intro x2 hx2
      have hlt := hs.1 x2 hx2
      simp [hlt]
    have htail : (rest.map fun a =>
        ((if a < x1 then
            (if (a, y + (x1 - a)) ∈ treesSet ∧ (x1, y + (x1 - a)) ∈ treesSet then 1 else 0) +
            (if x1 - a ≤ y ∧ (y - (x1 - a)) ∈ heavySet ∧
                (a, y - (x1 - a)) ∈ treesSet ∧ (x1, y - (x1 - a)) ∈ treesSet then 1 else 0)
          else 0) +
        (rest.map fun x2 =>
          if a < x2 then
            (if (a, y + (x2 - a)) ∈ treesSet ∧ (x2, y + (x2 - a)) ∈ treesSet then 1 else 0) +
            (if x2 - a ≤ y ∧ (y - (x2 - a)) ∈ heavySet ∧
                (a, y - (x2 - a)) ∈ treesSet ∧ (x2, y - (x2 - a)) ∈ treesSet then 1 else 0)
          else 0).sum)) =
      (rest.map fun a =>
        (rest.map fun x2 =>
          if a < x2 then
            (if (a, y + (x2 - a)) ∈ treesSet ∧ (x2, y + (x2 - a)) ∈ treesSet then 1 else 0) +
            (if x2 - a ≤ y ∧ (y - (x2 - a)) ∈ heavySet ∧
                (a, y - (x2 - a)) ∈ treesSet ∧ (x2, y - (x2 - a)) ∈ treesSet then 1 else 0)
          else 0).sum) := by
      apply List.map_congr_left
      intro a ha
      have hlt := hs.1 a ha
      have hnot : ¬ a < x1 := by omega
      simp [hnot]
    simp only [lt_irrefl, ↓reduceIte, Nat.zero_add, hhead, htail]
    omega

private theorem scanHeavyXs_bounds (treesSet : Std.HashSet (Nat × Nat))
    (y1 y2 d maxX : Nat) (fromBottom : Bool) (xs : List Nat) (c st : Nat) :
    let res := scanHeavyXs treesSet y1 y2 d maxX fromBottom xs c st
    st ≤ res.2 ∧ res.2 ≤ st + xs.length ∧ res.1 + st ≤ c + res.2 := by
  induction xs generalizing c st with
  | nil => simp [scanHeavyXs]
  | cons x1 rest ih =>
    simp only [scanHeavyXs, List.length_cons]
    by_cases hbr : x1 + d > maxX
    · simp only [hbr, ↓reduceIte]
      refine ⟨le_rfl, by omega, by omega⟩
    · simp only [hbr, ↓reduceIte]
      set c' := if (if fromBottom then
            (x1 + d, y1) ∈ treesSet ∧ (x1, y2) ∈ treesSet ∧ (x1 + d, y2) ∈ treesSet
          else
            (x1, y1) ∈ treesSet ∧ (x1 + d, y1) ∈ treesSet ∧ (x1 + d, y2) ∈ treesSet) then c + 1 else c
      have hc' : c' ≤ c + 1 := by dsimp only [c']; split_ifs <;> omega
      obtain ⟨h1, h2, h3⟩ := ih c' (st + 1)
      refine ⟨by omega, by omega, by omega⟩

private theorem scanHeavyXs_count (treesSet : Std.HashSet (Nat × Nat))
    (y1 y2 d maxX : Nat) (fromBottom : Bool) (xs : List Nat) (c st : Nat)
    (hs : xs.Pairwise (· ≤ ·))
    (hmaxX : ∀ p ∈ treesSet, p.1 ≤ maxX) :
    (scanHeavyXs treesSet y1 y2 d maxX fromBottom xs c st).1 =
      c + (xs.map fun x1 =>
        if (if fromBottom then
            (x1 + d, y1) ∈ treesSet ∧ (x1, y2) ∈ treesSet ∧ (x1 + d, y2) ∈ treesSet
          else
            (x1, y1) ∈ treesSet ∧ (x1 + d, y1) ∈ treesSet ∧ (x1 + d, y2) ∈ treesSet)
        then 1 else 0).sum := by
  induction xs generalizing c st with
  | nil => simp [scanHeavyXs]
  | cons x1 rest ih =>
    rw [List.pairwise_cons] at hs
    simp only [scanHeavyXs, List.map_cons, List.sum_cons]
    by_cases hbr : x1 + d > maxX
    · simp only [hbr, ↓reduceIte]
      have hzero : ∀ x' ∈ x1 :: rest,
          (if (if fromBottom then
              (x' + d, y1) ∈ treesSet ∧ (x', y2) ∈ treesSet ∧ (x' + d, y2) ∈ treesSet
            else
              (x', y1) ∈ treesSet ∧ (x' + d, y1) ∈ treesSet ∧ (x' + d, y2) ∈ treesSet)
          then 1 else 0) = 0 := by
        intro x' hx'
        have hx1_le : x1 ≤ x' := by
          rcases List.mem_cons.mp hx' with rfl | hx''
          · exact le_rfl
          · exact hs.1 x' hx''
        cases fromBottom
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hnot : ¬ ((x', y1) ∈ treesSet ∧ (x' + d, y1) ∈ treesSet ∧ (x' + d, y2) ∈ treesSet) := by
            intro ⟨_, hm, _⟩
            have hle := hmaxX _ hm
            dsimp only at hle
            omega
          simp only [hnot, ↓reduceIte]
        · simp only [↓reduceIte]
          have hnot : ¬ ((x' + d, y1) ∈ treesSet ∧ (x', y2) ∈ treesSet ∧ (x' + d, y2) ∈ treesSet) := by
            intro ⟨hm, _⟩
            have hle := hmaxX _ hm
            dsimp only at hle
            omega
          simp only [hnot, ↓reduceIte]
      have hhead := hzero x1 (List.mem_cons_self ..)
      have htail : (rest.map fun x' =>
          if (if fromBottom then
              (x' + d, y1) ∈ treesSet ∧ (x', y2) ∈ treesSet ∧ (x' + d, y2) ∈ treesSet
            else
              (x', y1) ∈ treesSet ∧ (x' + d, y1) ∈ treesSet ∧ (x' + d, y2) ∈ treesSet)
          then 1 else 0).sum = 0 := by
        apply List.sum_eq_zero
        intro v hv
        simp only [List.mem_map] at hv
        obtain ⟨x', hx', rfl⟩ := hv
        exact hzero x' (List.mem_cons_of_mem x1 hx')
      omega
    · simp only [hbr, ↓reduceIte]
      rw [ih _ _ hs.2]
      split_ifs <;> omega

private theorem heavy_row_swap_sum (treesSet : Std.HashSet (Nat × Nat))
    (y1 y2 d : Nat) (xs1 xs2 : List Nat)
    (hn1 : xs1.Nodup) (hn2 : xs2.Nodup)
    (hm1 : ∀ x, x ∈ xs1 ↔ (x, y1) ∈ treesSet)
    (hm2 : ∀ x, x ∈ xs2 ↔ (x, y2) ∈ treesSet) :
    (xs2.map fun x1 =>
      if (x1, y1) ∈ treesSet ∧ (x1 + d, y1) ∈ treesSet ∧ (x1 + d, y2) ∈ treesSet then 1 else 0).sum =
    (xs1.map fun x1 =>
      if (x1 + d, y1) ∈ treesSet ∧ (x1, y2) ∈ treesSet ∧ (x1 + d, y2) ∈ treesSet then 1 else 0).sum := by
  rw [sum_ite_one_zero, sum_ite_one_zero]
  rw [← List.toFinset_card_of_nodup (hn2.filter _), ← List.toFinset_card_of_nodup (hn1.filter _)]
  congr 1
  ext x
  simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, hm1, hm2]
  tauto

private theorem countHeavyPairList_bounds (treesSet : Std.HashSet (Nat × Nat)) (maxX : Nat)
    (r1 : Nat × List Nat) (rest : List (Nat × List Nat)) (c st : Nat) :
    let res := countHeavyPairList treesSet maxX r1 rest c st
    st ≤ res.2 ∧
    2 * res.2 ≤ 2 * st + rest.length * r1.2.length + (rest.map fun r => r.2.length).sum ∧
    res.1 + st ≤ c + res.2 := by
  induction rest generalizing c st with
  | nil => simp [countHeavyPairList]
  | cons r2 rest ih =>
    simp only [countHeavyPairList, List.length_cons, List.map_cons, List.sum_cons]
    by_cases hle : r1.2.length ≤ r2.2.length
    · simp only [hle, ↓reduceIte]
      have hscan := scanHeavyXs_bounds treesSet r1.1 r2.1 (r2.1 - r1.1) maxX true r1.2 c st
      rcases hmid : scanHeavyXs treesSet r1.1 r2.1 (r2.1 - r1.1) maxX true r1.2 c st with ⟨c', st'⟩
      rw [hmid] at hscan
      dsimp only at hscan ⊢
      obtain ⟨h1, h2, h3⟩ := hscan
      obtain ⟨h4, h5, h6⟩ := ih c' st'
      have hmul : (rest.length + 1) * r1.2.length = rest.length * r1.2.length + r1.2.length := by ring
      refine ⟨by omega, by omega, by omega⟩
    · simp only [hle, ↓reduceIte]
      have hscan := scanHeavyXs_bounds treesSet r1.1 r2.1 (r2.1 - r1.1) maxX false r2.2 c st
      rcases hmid : scanHeavyXs treesSet r1.1 r2.1 (r2.1 - r1.1) maxX false r2.2 c st with ⟨c', st'⟩
      rw [hmid] at hscan
      dsimp only at hscan ⊢
      obtain ⟨h1, h2, h3⟩ := hscan
      obtain ⟨h4, h5, h6⟩ := ih c' st'
      have hmul : (rest.length + 1) * r1.2.length = rest.length * r1.2.length + r1.2.length := by ring
      refine ⟨by omega, by omega, by omega⟩

private theorem countHeavyPairList_count (treesSet : Std.HashSet (Nat × Nat)) (maxX : Nat)
    (r1 : Nat × List Nat) (rest : List (Nat × List Nat)) (c st : Nat)
    (hmaxX : ∀ p ∈ treesSet, p.1 ≤ maxX)
    (hs1 : r1.2.Pairwise (· ≤ ·)) (hn1 : r1.2.Nodup)
    (hm1 : ∀ x, x ∈ r1.2 ↔ (x, r1.1) ∈ treesSet)
    (hs_rest : ∀ r ∈ rest, r.2.Pairwise (· ≤ ·) ∧ r.2.Nodup ∧ (∀ x, x ∈ r.2 ↔ (x, r.1) ∈ treesSet)) :
    (countHeavyPairList treesSet maxX r1 rest c st).1 =
      c + (rest.map fun r2 =>
        (r1.2.map fun x1 =>
          if (x1 + (r2.1 - r1.1), r1.1) ∈ treesSet ∧ (x1, r2.1) ∈ treesSet ∧
              (x1 + (r2.1 - r1.1), r2.1) ∈ treesSet then 1 else 0).sum).sum := by
  induction rest generalizing c st with
  | nil => simp [countHeavyPairList]
  | cons r2 rest ih =>
    obtain ⟨hs2, hn2, hm2⟩ := hs_rest r2 (List.mem_cons_self ..)
    have hs_tail := fun r hr => hs_rest r (List.mem_cons_of_mem r2 hr)
    simp only [countHeavyPairList, List.map_cons, List.sum_cons]
    split_ifs with hle
    · rw [ih _ _ hs_tail, scanHeavyXs_count treesSet r1.1 r2.1 (r2.1 - r1.1) maxX true r1.2 c st hs1 hmaxX]
      simp only [↓reduceIte]
      omega
    · rw [ih _ _ hs_tail, scanHeavyXs_count treesSet r1.1 r2.1 (r2.1 - r1.1) maxX false r2.2 c st hs2 hmaxX]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [heavy_row_swap_sum treesSet r1.1 r2.1 (r2.1 - r1.1) r1.2 r2.2 hn1 hn2 hm1 hm2]
      omega

private theorem countHeavyRowsTail_bounds (treesSet : Std.HashSet (Nat × Nat)) (maxX : Nat)
    (hs : List (Nat × List Nat)) (c st : Nat) :
    let res := countHeavyRowsTail treesSet maxX hs c st
    st ≤ res.2 ∧
    2 * res.2 ≤ 2 * st + (hs.length - 1) * (hs.map fun r => r.2.length).sum ∧
    res.1 + st ≤ c + res.2 := by
  induction hs generalizing c st with
  | nil => simp [countHeavyRowsTail]
  | cons r1 rest ih =>
    simp only [countHeavyRowsTail, List.length_cons, Nat.add_sub_cancel, List.map_cons, List.sum_cons]
    have hpair := countHeavyPairList_bounds treesSet maxX r1 rest c st
    rcases hmid : countHeavyPairList treesSet maxX r1 rest c st with ⟨c', st'⟩
    rw [hmid] at hpair
    obtain ⟨h1, h2, h3⟩ := hpair
    obtain ⟨h4, h5, h6⟩ := ih c' st'
    cases rest with
    | nil =>
      simp only [List.length_nil, List.map_nil, List.sum_nil] at h1 h2 h3 h4 h5 h6 ⊢
      refine ⟨by omega, by omega, by omega⟩
    | cons r2 rest' =>
      simp only [List.length_cons, Nat.add_sub_cancel] at h2 h5 ⊢
      set S := ((r2 :: rest').map fun r => r.2.length).sum
      have hmul : (rest'.length + 1) * (r1.2.length + S) =
          (rest'.length + 1) * r1.2.length + S + rest'.length * S := by ring
      refine ⟨by omega, by omega, by omega⟩

private theorem sum_map_swap {α β : Type*} (l1 : List α) (l2 : List β) (f : α → β → Nat) :
    (l1.map fun a => (l2.map fun b => f a b).sum).sum =
    (l2.map fun b => (l1.map fun a => f a b).sum).sum := by
  induction l1 with
  | nil => simp
  | cons a l1 ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [← sum_add_map]

private theorem countHeavyRowsTail_count (treesSet : Std.HashSet (Nat × Nat)) (maxX : Nat)
    (hs : List (Nat × List Nat)) (c st : Nat)
    (hmaxX : ∀ p ∈ treesSet, p.1 ≤ maxX)
    (hpw : hs.Pairwise (fun a b => a.1 < b.1))
    (hrows : ∀ r ∈ hs, r.2.Pairwise (· ≤ ·) ∧ r.2.Nodup ∧ (∀ x, x ∈ r.2 ↔ (x, r.1) ∈ treesSet)) :
    (countHeavyRowsTail treesSet maxX hs c st).1 =
      c + (hs.map fun r1 =>
        (r1.2.map fun x1 =>
          (hs.map fun r2 =>
            if r1.1 < r2.1 then
              if (x1 + (r2.1 - r1.1), r1.1) ∈ treesSet ∧ (x1, r2.1) ∈ treesSet ∧
                  (x1 + (r2.1 - r1.1), r2.1) ∈ treesSet then 1 else 0
            else 0).sum).sum).sum := by
  induction hs generalizing c st with
  | nil => simp [countHeavyRowsTail]
  | cons r1 rest ih =>
    rw [List.pairwise_cons] at hpw
    obtain ⟨hs1, hn1, hm1⟩ := hrows r1 (List.mem_cons_self ..)
    have hrows_tail := fun r hr => hrows r (List.mem_cons_of_mem r1 hr)
    simp only [countHeavyRowsTail, List.map_cons, List.sum_cons]
    rw [ih _ _ hpw.2 hrows_tail,
      countHeavyPairList_count treesSet maxX r1 rest c st hmaxX hs1 hn1 hm1 hrows_tail]
    have hhead :
        (r1.2.map fun x1 =>
          (if r1.1 < r1.1 then
            if (x1 + (r1.1 - r1.1), r1.1) ∈ treesSet ∧ (x1, r1.1) ∈ treesSet ∧
                (x1 + (r1.1 - r1.1), r1.1) ∈ treesSet then 1 else 0
          else 0) +
          (rest.map fun r2 =>
            if r1.1 < r2.1 then
              if (x1 + (r2.1 - r1.1), r1.1) ∈ treesSet ∧ (x1, r2.1) ∈ treesSet ∧
                  (x1 + (r2.1 - r1.1), r2.1) ∈ treesSet then 1 else 0
            else 0).sum).sum =
        (rest.map fun r2 =>
          (r1.2.map fun x1 =>
            if (x1 + (r2.1 - r1.1), r1.1) ∈ treesSet ∧ (x1, r2.1) ∈ treesSet ∧
                (x1 + (r2.1 - r1.1), r2.1) ∈ treesSet then 1 else 0).sum).sum := by
      simp only [lt_irrefl, ↓reduceIte, Nat.zero_add]
      rw [sum_map_swap]
      congr 1
      apply List.map_congr_left
      intro r2 hr2
      have hlt := hpw.1 r2 hr2
      simp [hlt]
    have htail :
        (rest.map fun r =>
          (r.2.map fun x1 =>
            (if r.1 < r1.1 then
              if (x1 + (r1.1 - r.1), r.1) ∈ treesSet ∧ (x1, r1.1) ∈ treesSet ∧
                  (x1 + (r1.1 - r.1), r1.1) ∈ treesSet then 1 else 0
            else 0) +
            (rest.map fun r2 =>
              if r.1 < r2.1 then
                if (x1 + (r2.1 - r.1), r.1) ∈ treesSet ∧ (x1, r2.1) ∈ treesSet ∧
                    (x1 + (r2.1 - r.1), r2.1) ∈ treesSet then 1 else 0
              else 0).sum).sum) =
        (rest.map fun r =>
          (r.2.map fun x1 =>
            (rest.map fun r2 =>
              if r.1 < r2.1 then
                if (x1 + (r2.1 - r.1), r.1) ∈ treesSet ∧ (x1, r2.1) ∈ treesSet ∧
                    (x1 + (r2.1 - r.1), r2.1) ∈ treesSet then 1 else 0
              else 0).sum).sum) := by
      apply List.map_congr_left
      intro r hr
      have hlt := hpw.1 r hr
      have hnot : ¬ r.1 < r1.1 := by omega
      simp [hnot]
    rw [hhead, htail]
    omega

private theorem foldl_lightRows_bounds (treesSet : Std.HashSet (Nat × Nat))
    (heavySet : Std.HashSet Nat) (maxY : Nat) (l : List (Nat × List Nat)) (c st : Nat) :
    let res := l.foldl (fun (c, st) (y, xs) =>
      countLightRowTail treesSet heavySet y (max y (maxY - y)) xs c st) (c, st)
    st ≤ res.2 ∧
    2 * res.2 ≤ 2 * st + (l.map fun r => r.2.length * (r.2.length - 1)).sum ∧
    res.1 + 2 * st ≤ c + 2 * res.2 := by
  induction l generalizing c st with
  | nil => simp
  | cons r rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have hrow := countLightRowTail_bounds treesSet heavySet r.1 (max r.1 (maxY - r.1)) r.2 c st
    rcases hmid : countLightRowTail treesSet heavySet r.1 (max r.1 (maxY - r.1)) r.2 c st with ⟨c', st'⟩
    rw [hmid] at hrow
    obtain ⟨h1, h2, h3⟩ := hrow
    obtain ⟨h4, h5, h6⟩ := ih c' st'
    have hfn : (fun (p : Nat × Nat) (q : Nat × List Nat) =>
        match p with
        | (c, st) => match q with
          | (y, xs) => countLightRowTail treesSet heavySet y (max y (maxY - y)) xs c st) =
      (fun (p : Nat × Nat) (q : Nat × List Nat) =>
        countLightRowTail treesSet heavySet q.1 (max q.1 (maxY - q.1)) q.2 p.1 p.2) := by
      funext ⟨_, _⟩ ⟨_, _⟩; rfl
    rw [hfn] at h4 h5 h6
    refine ⟨by omega, by omega, by omega⟩

private theorem foldl_lightRows_count (treesSet : Std.HashSet (Nat × Nat))
    (heavySet : Std.HashSet Nat) (maxY : Nat) (l : List (Nat × List Nat)) (c st : Nat)
    (hmaxY : ∀ p ∈ treesSet, p.2 ≤ maxY)
    (hl : ∀ r ∈ l, r.2.Pairwise (· < ·)) :
    (l.foldl (fun (c, st) (y, xs) =>
      countLightRowTail treesSet heavySet y (max y (maxY - y)) xs c st) (c, st)).1 =
      c + (l.map fun r =>
        (r.2.map fun x1 =>
          (r.2.map fun x2 =>
            if x1 < x2 then
              (if (x1, r.1 + (x2 - x1)) ∈ treesSet ∧ (x2, r.1 + (x2 - x1)) ∈ treesSet then 1 else 0) +
              (if x2 - x1 ≤ r.1 ∧ (r.1 - (x2 - x1)) ∈ heavySet ∧
                  (x1, r.1 - (x2 - x1)) ∈ treesSet ∧ (x2, r.1 - (x2 - x1)) ∈ treesSet then 1 else 0)
            else 0).sum).sum).sum := by
  induction l generalizing c st with
  | nil => simp
  | cons r rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih _ _ (fun r' hr' => hl r' (List.mem_cons_of_mem r hr')),
      countLightRowTail_count treesSet heavySet r.1 maxY (max r.1 (maxY - r.1)) r.2 c st
        (hl r (List.mem_cons_self ..)) hmaxY le_rfl]
    omega

private theorem solvePart1_le_two_stepsPart1 (trees : List (Nat × Nat)) :
    solvePart1 trees ≤ 2 * stepsPart1 trees := by
  unfold solvePart1 stepsPart1 solvePart1WithSteps
  dsimp only
  set treesSet := Std.HashSet.ofList trees
  set pts := treesSet.toList
  set threshold := Nat.sqrt treesSet.size
  set maxX := maxXOf pts
  set maxY := maxYOf pts
  set rows := (groupByY pts).toList.map fun (y, xs) => (y, xs.mergeSort (· ≤ ·))
  set lightRows := rows.filter (fun (_, xs) => xs.length ≤ threshold)
  set heavyRows :=
    (rows.filter (fun (_, xs) => threshold < xs.length)).mergeSort (fun a b => a.1 ≤ b.1)
  set heavySet := Std.HashSet.ofList (heavyRows.map Prod.fst)
  obtain ⟨h1, _, h3⟩ := foldl_lightRows_bounds treesSet heavySet maxY lightRows 0 0
  set lightRes := lightRows.foldl (fun (c, st) (y, xs) =>
    countLightRowTail treesSet heavySet y (max y (maxY - y)) xs c st) (0, 0)
  obtain ⟨h4, _, h6⟩ := countHeavyRowsTail_bounds treesSet maxX heavyRows lightRes.1 lightRes.2
  omega

theorem part1_steps_upper : ∀ trees : List (Nat × Nat),
    let n := (Std.HashSet.ofList trees).size
    2 * stepsPart1 trees ≤ n * Nat.sqrt n := by
  intro trees
  unfold stepsPart1 solvePart1WithSteps
  dsimp only
  set treesSet := Std.HashSet.ofList trees
  set pts := treesSet.toList
  set n := treesSet.size
  set T := Nat.sqrt n
  set maxX := maxXOf pts
  set maxY := maxYOf pts
  set rawRows := (groupByY pts).toList
  set rows := rawRows.map fun (y, xs) => (y, xs.mergeSort (· ≤ ·))
  set lightRows := rows.filter (fun (_, xs) => xs.length ≤ T)
  set heavyRowsUnsorted := rows.filter (fun (_, xs) => T < xs.length)
  set heavyRows := heavyRowsUnsorted.mergeSort (fun a b => a.1 ≤ b.1)
  set heavySet := Std.HashSet.ofList (heavyRows.map Prod.fst)
  set nL := (lightRows.map fun r => r.2.length).sum
  set nH := (heavyRows.map fun r => r.2.length).sum
  have hpts_nodup : pts.Nodup := nodup_hashSet_toList treesSet
  have hrows_sum : (rows.map fun r => r.2.length).sum = n := by
    have hmap : (rows.map fun r => r.2.length) = (rawRows.map fun r => r.2.length) := by
      simp only [rows, List.map_map]
      congr 1; funext ⟨y, xs⟩
      exact List.length_mergeSort xs
    rw [hmap, groupByY_sum_lengths pts hpts_nodup, hashSet_toList_length]
  have hheavy_perm : heavyRows.Perm heavyRowsUnsorted := List.mergeSort_perm _ _
  have hheavy_sum : nH = (heavyRowsUnsorted.map fun r => r.2.length).sum :=
    (hheavy_perm.map _).sum_eq
  have hpart : nL + nH = n := by
    have hcomp : heavyRowsUnsorted = rows.filter (fun r => !(decide (r.2.length ≤ T))) := by
      change rows.filter (fun (_, xs) => decide (T < xs.length)) =
        rows.filter (fun r => !decide (r.2.length ≤ T))
      congr 1; funext ⟨_, xs⟩
      by_cases h : xs.length ≤ T
      · simp [h, Nat.not_lt.mpr h]
      · simp [h, Nat.lt_of_not_ge h]
    rw [hheavy_sum, hcomp]
    change (rows.filter (fun r => decide (r.2.length ≤ T)) |>.map fun r => r.2.length).sum +
        (rows.filter (fun r => !decide (r.2.length ≤ T)) |>.map fun r => r.2.length).sum = n
    rw [sum_filter_add_filter_not, hrows_sum]
  have hlight_bound :
      (lightRows.map fun r => r.2.length * (r.2.length - 1)).sum ≤ nL * T := by
    have haux : ∀ l : List (Nat × List Nat),
        (∀ r ∈ l, r.2.length ≤ T) →
        (l.map fun r => r.2.length * (r.2.length - 1)).sum ≤
          (l.map fun r => r.2.length).sum * T := by
      intro l hl
      induction l with
      | nil => simp
      | cons r l ih =>
        simp only [List.map_cons, List.sum_cons, Nat.add_mul]
        have hr : r.2.length ≤ T := hl r (List.mem_cons_self ..)
        have h1 : r.2.length * (r.2.length - 1) ≤ r.2.length * T :=
          Nat.mul_le_mul_left _ (by omega)
        have h2 := ih (fun a ha => hl a (List.mem_cons_of_mem _ ha))
        omega
    exact haux lightRows (fun r hr => by
      simp only [lightRows, List.mem_filter, decide_eq_true_eq] at hr
      exact hr.2)
  have hheavy_count : heavyRows.length ≤ T := by
    have hge : ∀ r ∈ heavyRows, T + 1 ≤ r.2.length := by
      intro ⟨y, xs⟩ hr
      have hr' : (y, xs) ∈ heavyRowsUnsorted := hheavy_perm.subset hr
      simp only [heavyRowsUnsorted, List.mem_filter, decide_eq_true_eq] at hr'
      dsimp only
      omega
    have hlb : heavyRows.length * (T + 1) ≤ nH :=
      list_mul_le_sum heavyRows (fun r => r.2.length) (T + 1) hge
    have hlt : n < (T + 1) * (T + 1) := Nat.lt_succ_sqrt n
    have hle : heavyRows.length * (T + 1) < (T + 1) * (T + 1) := by omega
    have : heavyRows.length < T + 1 := Nat.lt_of_mul_lt_mul_right hle
    omega
  obtain ⟨_, hlight_st, _⟩ := foldl_lightRows_bounds treesSet heavySet maxY lightRows 0 0
  set lightRes := lightRows.foldl (fun (c, st) (y, xs) =>
    countLightRowTail treesSet heavySet y (max y (maxY - y)) xs c st) (0, 0)
  obtain ⟨_, hheavy_st, _⟩ := countHeavyRowsTail_bounds treesSet maxX heavyRows lightRes.1 lightRes.2
  change 2 * _ ≤ 2 * lightRes.2 + (heavyRows.length - 1) * nH at hheavy_st
  have hheavy_le : (heavyRows.length - 1) * nH ≤ nH * T := by
    calc (heavyRows.length - 1) * nH = nH * (heavyRows.length - 1) := Nat.mul_comm _ _
      _ ≤ nH * T := Nat.mul_le_mul_left nH (by omega)
  have hsum_mul : nL * T + nH * T = n * T := by
    rw [← Nat.add_mul, hpart]
  omega

private theorem part1_sorted_sum_eq_raw_sum
    (treesSet : Std.HashSet (Nat × Nat)) (heavySet rawHeavySet : Std.HashSet Nat)
    (lightRows heavyRows rawLightRows rawHeavyRows : List (Nat × List Nat))
    (hheavySet_eq : ∀ y : Nat, y ∈ heavySet ↔ y ∈ rawHeavySet)
    (hlight_map : lightRows = rawLightRows.map fun (y, xs) => (y, xs.mergeSort (· ≤ ·)))
    (hperm_all : heavyRows.Perm (rawHeavyRows.map fun (y, xs) => (y, xs.mergeSort (· ≤ ·)))) :
    (lightRows.map fun r =>
        (r.2.map fun x1 =>
          (r.2.map fun x2 =>
            if x1 < x2 then
              (if (x1, r.1 + (x2 - x1)) ∈ treesSet ∧ (x2, r.1 + (x2 - x1)) ∈ treesSet then 1 else 0) +
              (if x2 - x1 ≤ r.1 ∧ (r.1 - (x2 - x1)) ∈ heavySet ∧
                  (x1, r.1 - (x2 - x1)) ∈ treesSet ∧ (x2, r.1 - (x2 - x1)) ∈ treesSet then 1 else 0)
            else 0).sum).sum).sum +
      (heavyRows.map fun r1 =>
        (r1.2.map fun x1 =>
          (heavyRows.map fun r2 =>
            if r1.1 < r2.1 then
              if (x1 + (r2.1 - r1.1), r1.1) ∈ treesSet ∧ (x1, r2.1) ∈ treesSet ∧
                  (x1 + (r2.1 - r1.1), r2.1) ∈ treesSet then 1 else 0
            else 0).sum).sum).sum =
    (rawLightRows.map fun r =>
        (r.2.map fun x1 =>
          (r.2.map fun x2 =>
            if x1 < x2 then
              (if (x1, r.1 + (x2 - x1)) ∈ treesSet ∧ (x2, r.1 + (x2 - x1)) ∈ treesSet then 1 else 0) +
              (if x2 - x1 ≤ r.1 ∧ (r.1 - (x2 - x1)) ∈ rawHeavySet ∧
                  (x1, r.1 - (x2 - x1)) ∈ treesSet ∧ (x2, r.1 - (x2 - x1)) ∈ treesSet then 1 else 0)
            else 0).sum).sum).sum +
      (rawHeavyRows.map fun r1 =>
        (r1.2.map fun x1 =>
          (rawHeavyRows.map fun r2 =>
            if r1.1 < r2.1 then
              if (x1 + (r2.1 - r1.1), r1.1) ∈ treesSet ∧ (x1, r2.1) ∈ treesSet ∧
                  (x1 + (r2.1 - r1.1), r2.1) ∈ treesSet then 1 else 0
            else 0).sum).sum).sum := by
  congr 1
  · rw [hlight_map, List.map_map]
    congr 1
    apply List.map_congr_left
    intro ⟨y, xs⟩ _
    dsimp only [Function.comp_def]
    have hperm : (xs.mergeSort (· ≤ ·)).Perm xs := List.mergeSort_perm xs _
    have hinner : ∀ x1,
        ((xs.mergeSort (· ≤ ·)).map fun x2 =>
          if x1 < x2 then
            (if (x1, y + (x2 - x1)) ∈ treesSet ∧ (x2, y + (x2 - x1)) ∈ treesSet then 1 else 0) +
            (if x2 - x1 ≤ y ∧ (y - (x2 - x1)) ∈ heavySet ∧
                (x1, y - (x2 - x1)) ∈ treesSet ∧ (x2, y - (x2 - x1)) ∈ treesSet then 1 else 0)
          else 0).sum =
        (xs.map fun x2 =>
          if x1 < x2 then
            (if (x1, y + (x2 - x1)) ∈ treesSet ∧ (x2, y + (x2 - x1)) ∈ treesSet then 1 else 0) +
            (if x2 - x1 ≤ y ∧ (y - (x2 - x1)) ∈ rawHeavySet ∧
                (x1, y - (x2 - x1)) ∈ treesSet ∧ (x2, y - (x2 - x1)) ∈ treesSet then 1 else 0)
          else 0).sum := by
      intro x1
      rw [(hperm.map _).sum_eq]
      congr 1
      apply List.map_congr_left
      intro x2 _
      simp only [hheavySet_eq]
    rw [(hperm.map _).sum_eq]
    congr 1
    apply List.map_congr_left
    intro x1 _
    exact hinner x1
  · rw [(hperm_all.map _).sum_eq, List.map_map]
    congr 1
    apply List.map_congr_left
    intro ⟨y1, xs1⟩ _
    dsimp only [Function.comp_def]
    have hperm1 : (xs1.mergeSort (· ≤ ·)).Perm xs1 := List.mergeSort_perm xs1 _
    rw [(hperm1.map _).sum_eq]
    congr 1
    apply List.map_congr_left
    intro x1 _
    rw [(hperm_all.map _).sum_eq, List.map_map]
    congr 1

private theorem solvePart1_eq_raw_sum (trees : List (Nat × Nat)) :
    let treesSet := Std.HashSet.ofList trees
    let pts := treesSet.toList
    let T := Nat.sqrt treesSet.size
    let rawRows := (groupByY pts).toList
    let rawLightRows := rawRows.filter (fun (_, xs) => xs.length ≤ T)
    let rawHeavyRows := rawRows.filter (fun (_, xs) => T < xs.length)
    let rawHeavySet := Std.HashSet.ofList (rawHeavyRows.map Prod.fst)
    solvePart1 trees =
      (rawLightRows.map fun r =>
        (r.2.map fun x1 =>
          (r.2.map fun x2 =>
            if x1 < x2 then
              (if (x1, r.1 + (x2 - x1)) ∈ treesSet ∧ (x2, r.1 + (x2 - x1)) ∈ treesSet then 1 else 0) +
              (if x2 - x1 ≤ r.1 ∧ (r.1 - (x2 - x1)) ∈ rawHeavySet ∧
                  (x1, r.1 - (x2 - x1)) ∈ treesSet ∧ (x2, r.1 - (x2 - x1)) ∈ treesSet then 1 else 0)
            else 0).sum).sum).sum +
      (rawHeavyRows.map fun r1 =>
        (r1.2.map fun x1 =>
          (rawHeavyRows.map fun r2 =>
            if r1.1 < r2.1 then
              if (x1 + (r2.1 - r1.1), r1.1) ∈ treesSet ∧ (x1, r2.1) ∈ treesSet ∧
                  (x1 + (r2.1 - r1.1), r2.1) ∈ treesSet then 1 else 0
            else 0).sum).sum).sum := by
  unfold solvePart1 solvePart1WithSteps
  dsimp only
  set treesSet := Std.HashSet.ofList trees
  set pts := treesSet.toList
  set T := Nat.sqrt treesSet.size
  set maxX := maxXOf pts
  set maxY := maxYOf pts
  set rawRows := (groupByY pts).toList
  set rows := rawRows.map fun (y, xs) => (y, xs.mergeSort (· ≤ ·))
  set lightRows := rows.filter (fun (_, xs) => xs.length ≤ T)
  set heavyRowsUnsorted := rows.filter (fun (_, xs) => T < xs.length)
  set heavyRows := heavyRowsUnsorted.mergeSort (fun a b => a.1 ≤ b.1)
  set heavySet := Std.HashSet.ofList (heavyRows.map Prod.fst)
  set rawLightRows := rawRows.filter (fun (_, xs) => xs.length ≤ T)
  set rawHeavyRows := rawRows.filter (fun (_, xs) => T < xs.length)
  set rawHeavySet := Std.HashSet.ofList (rawHeavyRows.map Prod.fst)
  have hpts_nodup : pts.Nodup := nodup_hashSet_toList treesSet
  have hmaxX : ∀ p ∈ treesSet, p.1 ≤ maxX := fun p hp =>
    maxXOf_ge pts (Std.HashSet.mem_toList.mpr hp)
  have hmaxY : ∀ p ∈ treesSet, p.2 ≤ maxY := fun p hp =>
    maxYOf_ge pts (Std.HashSet.mem_toList.mpr hp)
  have hrows_info : ∀ r ∈ rows,
      r.2.Pairwise (· ≤ ·) ∧ r.2.Nodup ∧ (∀ x, x ∈ r.2 ↔ (x, r.1) ∈ treesSet) := by
    intro r hr
    simp only [rows, List.mem_map] at hr
    obtain ⟨⟨y, xs⟩, hraw, rfl⟩ := hr
    have hperm : (xs.mergeSort (· ≤ ·)).Perm xs := List.mergeSort_perm xs _
    have hnodup : (xs.mergeSort (· ≤ ·)).Nodup := hperm.nodup_iff.mpr (groupByY_xs_nodup pts hpts_nodup hraw)
    refine ⟨mergeSort_nat_pairwise_le xs, hnodup, ?_⟩
    intro x
    rw [hperm.mem_iff, groupByY_mem_xs_iff pts hraw x, Std.HashSet.mem_toList]
  have hheavy_perm : heavyRows.Perm heavyRowsUnsorted := List.mergeSort_perm _ _
  have hheavy_keys_nodup : (heavyRows.map Prod.fst).Nodup := by
    rw [(hheavy_perm.map Prod.fst).nodup_iff]
    rw [List.Nodup, List.pairwise_map]
    have hrows_pw : rows.Pairwise (fun a b => a.1 ≠ b.1) := by
      have := groupByY_keys_nodup pts
      rw [List.Nodup, List.pairwise_map] at this
      rw [List.pairwise_map]
      exact this
    exact hrows_pw.filter _
  have hheavy_pw : heavyRows.Pairwise (fun a b => a.1 < b.1) :=
    pairwise_fst_lt_of_le_nodup (mergeSort_rows_pairwise_le heavyRowsUnsorted) hheavy_keys_nodup
  have hheavy_info : ∀ r ∈ heavyRows,
      r.2.Pairwise (· ≤ ·) ∧ r.2.Nodup ∧ (∀ x, x ∈ r.2 ↔ (x, r.1) ∈ treesSet) := fun r hr =>
    hrows_info r (List.mem_of_mem_filter (hheavy_perm.subset hr))
  have hlight_pw : ∀ r ∈ lightRows, r.2.Pairwise (· < ·) := by
    intro r hr
    obtain ⟨hle, hn, _⟩ := hrows_info r (List.mem_of_mem_filter hr)
    exact pairwise_lt_of_le_nodup hle hn
  rw [countHeavyRowsTail_count treesSet maxX heavyRows _ _ hmaxX hheavy_pw hheavy_info,
    foldl_lightRows_count treesSet heavySet maxY lightRows 0 0 hmaxY hlight_pw, Nat.zero_add]
  have hheavySet_eq : ∀ y : Nat, y ∈ heavySet ↔ y ∈ rawHeavySet := by
    intro y
    rw [mem_hashSet_ofList_iff, mem_hashSet_ofList_iff]
    simp only [List.mem_map, Prod.exists, exists_and_right, exists_eq_right]
    constructor
    · rintro ⟨xs, hmem⟩
      have h1 := hheavy_perm.subset hmem
      simp only [heavyRowsUnsorted, rows, List.mem_filter, List.mem_map, decide_eq_true_eq] at h1
      obtain ⟨⟨⟨y', xs0⟩, hraw, heq⟩, hgt⟩ := h1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      rw [List.length_mergeSort] at hgt
      exact ⟨xs0, List.mem_filter.mpr ⟨hraw, decide_eq_true hgt⟩⟩
    · rintro ⟨xs0, hmem⟩
      simp only [rawHeavyRows, List.mem_filter, decide_eq_true_eq] at hmem
      refine ⟨xs0.mergeSort (· ≤ ·), hheavy_perm.mem_iff.mpr ?_⟩
      simp only [heavyRowsUnsorted, rows, List.mem_filter, List.mem_map, decide_eq_true_eq]
      exact ⟨⟨(y, xs0), hmem.1, rfl⟩, by rw [List.length_mergeSort]; exact hmem.2⟩
  have hlight_map : lightRows = rawLightRows.map fun (y, xs) => (y, xs.mergeSort (· ≤ ·)) := by
    simp only [lightRows, rawLightRows, rows, List.filter_map]
    congr 1
    apply List.filter_congr
    intro ⟨y, xs⟩ _
    simp [List.length_mergeSort]
  have hheavy_map : heavyRowsUnsorted = rawHeavyRows.map fun (y, xs) => (y, xs.mergeSort (· ≤ ·)) := by
    simp only [heavyRowsUnsorted, rawHeavyRows, rows, List.filter_map]
    congr 1
    apply List.filter_congr
    intro ⟨y, xs⟩ _
    simp [List.length_mergeSort]
  have hperm_all : heavyRows.Perm (rawHeavyRows.map fun (y, xs) => (y, xs.mergeSort (· ≤ ·))) :=
    hheavy_map ▸ hheavy_perm
  exact part1_sorted_sum_eq_raw_sum treesSet heavySet rawHeavySet lightRows heavyRows
    rawLightRows rawHeavyRows hheavySet_eq hlight_map hperm_all

private theorem part1_count_eq_lengths
    (treesSet : Std.HashSet (Nat × Nat)) (heavySet : Std.HashSet Nat)
    (lightRows heavyRows : List (Nat × List Nat)) :
    (lightRows.map fun r =>
        (r.2.map fun x1 =>
          (r.2.map fun x2 =>
            if x1 < x2 then
              (if (x1, r.1 + (x2 - x1)) ∈ treesSet ∧ (x2, r.1 + (x2 - x1)) ∈ treesSet then 1 else 0) +
              (if x2 - x1 ≤ r.1 ∧ (r.1 - (x2 - x1)) ∈ heavySet ∧
                  (x1, r.1 - (x2 - x1)) ∈ treesSet ∧ (x2, r.1 - (x2 - x1)) ∈ treesSet then 1 else 0)
            else 0).sum).sum).sum +
      (heavyRows.map fun r1 =>
        (r1.2.map fun x1 =>
          (heavyRows.map fun r2 =>
            if r1.1 < r2.1 then
              if (x1 + (r2.1 - r1.1), r1.1) ∈ treesSet ∧ (x1, r2.1) ∈ treesSet ∧
                  (x1 + (r2.1 - r1.1), r2.1) ∈ treesSet then 1 else 0
            else 0).sum).sum).sum =
      ((lightRows.flatMap fun (r : Nat × List Nat) =>
          match r with
          | (y, xs) =>
            xs.flatMap fun x1 =>
              (xs.filter fun x2 =>
                decide (x1 < x2 ∧ (x1, y + (x2 - x1)) ∈ treesSet ∧ (x2, y + (x2 - x1)) ∈ treesSet)).map
                fun x2 => ((x1, y), (x2, y + (x2 - x1)))) ++
        (lightRows.flatMap fun (r : Nat × List Nat) =>
          match r with
          | (y, xs) =>
            xs.flatMap fun x1 =>
              (xs.filter fun x2 =>
                decide (x1 < x2 ∧ x2 - x1 ≤ y ∧ (y - (x2 - x1)) ∈ heavySet ∧
                  (x1, y - (x2 - x1)) ∈ treesSet ∧ (x2, y - (x2 - x1)) ∈ treesSet)).map
                fun x2 => ((x1, y - (x2 - x1)), (x2, y))) ++
        (heavyRows.flatMap fun (r1 : Nat × List Nat) =>
          match r1 with
          | (y1, xs) =>
            xs.flatMap fun x1 =>
              (heavyRows.filter fun (r2 : Nat × List Nat) =>
                match r2 with
                | (y2, _) =>
                  decide (y1 < y2 ∧ (x1 + (y2 - y1), y1) ∈ treesSet ∧ (x1, y2) ∈ treesSet ∧
                    (x1 + (y2 - y1), y2) ∈ treesSet)).map
                fun (r2 : Nat × List Nat) =>
                  match r2 with
                  | (y2, _) => ((x1, y1), (x1 + (y2 - y1), y2)))).length := by
  simp only [List.length_append]
  congr 1
  · rw [List.length_flatMap, List.length_flatMap, ← sum_add_map]
    congr 1; apply List.map_congr_left
    intro ⟨y, xs⟩ _
    dsimp only
    rw [List.length_flatMap, List.length_flatMap, ← sum_add_map]
    congr 1; apply List.map_congr_left
    intro x1 _
    rw [List.length_map, List.length_map]
    have hsplit : (fun x2 =>
        if x1 < x2 then
          (if (x1, y + (x2 - x1)) ∈ treesSet ∧ (x2, y + (x2 - x1)) ∈ treesSet then 1 else 0) +
          (if x2 - x1 ≤ y ∧ (y - (x2 - x1)) ∈ heavySet ∧
              (x1, y - (x2 - x1)) ∈ treesSet ∧ (x2, y - (x2 - x1)) ∈ treesSet then 1 else 0)
        else 0) =
        (fun x2 =>
          (if x1 < x2 ∧ (x1, y + (x2 - x1)) ∈ treesSet ∧ (x2, y + (x2 - x1)) ∈ treesSet then 1 else 0) +
          (if x1 < x2 ∧ x2 - x1 ≤ y ∧ (y - (x2 - x1)) ∈ heavySet ∧
              (x1, y - (x2 - x1)) ∈ treesSet ∧ (x2, y - (x2 - x1)) ∈ treesSet then 1 else 0)) := by
      funext x2
      by_cases hx : x1 < x2 <;> simp [hx]
    rw [hsplit, sum_add_map, sum_ite_one_zero, sum_ite_one_zero]
  · rw [List.length_flatMap]
    congr 1; apply List.map_congr_left
    intro ⟨y1, xs⟩ _
    dsimp only
    rw [List.length_flatMap]
    congr 1; apply List.map_congr_left
    intro x1 _
    rw [List.length_map]
    have hite : (fun (r2 : Nat × List Nat) =>
        if y1 < r2.1 then
          if (x1 + (r2.1 - y1), y1) ∈ treesSet ∧ (x1, r2.1) ∈ treesSet ∧
              (x1 + (r2.1 - y1), r2.1) ∈ treesSet then 1 else 0
        else 0) =
        (fun (r2 : Nat × List Nat) =>
          if y1 < r2.1 ∧ (x1 + (r2.1 - y1), y1) ∈ treesSet ∧ (x1, r2.1) ∈ treesSet ∧
              (x1 + (r2.1 - y1), r2.1) ∈ treesSet then 1 else 0) := by
      funext ⟨y2, _⟩
      by_cases hy : y1 < y2 <;> simp [hy]
    rw [hite, sum_ite_one_zero]

theorem part1_correct : ∀ trees : List (Nat × Nat), Day03.specPart1 trees (solvePart1 trees) := by
  intro trees
  unfold Day03.specPart1
  rw [solvePart1_eq_raw_sum]
  dsimp only
  set treesSet := Std.HashSet.ofList trees
  set pts := treesSet.toList
  set T := Nat.sqrt treesSet.size
  set rows := (groupByY pts).toList
  set lightRows := rows.filter (fun (_, xs) => xs.length ≤ T)
  set heavyRows := rows.filter (fun (_, xs) => T < xs.length)
  set heavySet := Std.HashSet.ofList (heavyRows.map Prod.fst)
  have hpts_nodup : pts.Nodup := nodup_hashSet_toList treesSet
  have hmem_pts : ∀ p : Nat × Nat, p ∈ pts ↔ p ∈ trees := by
    intro p
    rw [Std.HashSet.mem_toList, mem_hashSet_ofList_iff]
  have hmem_set : ∀ p : Nat × Nat, p ∈ treesSet ↔ p ∈ trees := mem_hashSet_ofList_iff trees
  -- Construct the 3 disjoint square lists corresponding to the 3 counted branches:
  -- L1: light bottom row `y`
  let sqL1 : List ((Nat × Nat) × (Nat × Nat)) :=
    lightRows.flatMap fun (y, xs) =>
      xs.flatMap fun x1 =>
        (xs.filter fun x2 =>
          decide (x1 < x2 ∧ (x1, y + (x2 - x1)) ∈ treesSet ∧ (x2, y + (x2 - x1)) ∈ treesSet)).map
          fun x2 => ((x1, y), (x2, y + (x2 - x1)))
  -- L2: light top row `y`, heavy bottom row `y - d`
  let sqL2 : List ((Nat × Nat) × (Nat × Nat)) :=
    lightRows.flatMap fun (y, xs) =>
      xs.flatMap fun x1 =>
        (xs.filter fun x2 =>
          decide (x1 < x2 ∧ x2 - x1 ≤ y ∧ (y - (x2 - x1)) ∈ heavySet ∧
            (x1, y - (x2 - x1)) ∈ treesSet ∧ (x2, y - (x2 - x1)) ∈ treesSet)).map
          fun x2 => ((x1, y - (x2 - x1)), (x2, y))
  -- H: heavy bottom row `y1`, heavy top row `y2 > y1`
  let sqH : List ((Nat × Nat) × (Nat × Nat)) :=
    heavyRows.flatMap fun (y1, xs) =>
      xs.flatMap fun x1 =>
        (heavyRows.filter fun (y2, _) =>
          decide (y1 < y2 ∧ (x1 + (y2 - y1), y1) ∈ treesSet ∧ (x1, y2) ∈ treesSet ∧
            (x1 + (y2 - y1), y2) ∈ treesSet)).map
          fun (y2, _) => ((x1, y1), (x1 + (y2 - y1), y2))
  let sqAll := sqL1 ++ sqL2 ++ sqH
  rw [part1_count_eq_lengths treesSet heavySet lightRows heavyRows]
  change _ = sqAll.length
  -- Helper lemmas on light/heavy row membership.
  have hlight_keys_nodup : (lightRows.map Prod.fst).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    have hrows_pw : rows.Pairwise (fun a b => a.1 ≠ b.1) := by
      have := groupByY_keys_nodup pts
      rw [List.Nodup, List.pairwise_map] at this
      exact this
    exact hrows_pw.filter _
  have hheavy_keys_nodup : (heavyRows.map Prod.fst).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    have hrows_pw : rows.Pairwise (fun a b => a.1 ≠ b.1) := by
      have := groupByY_keys_nodup pts
      rw [List.Nodup, List.pairwise_map] at this
      exact this
    exact hrows_pw.filter _
  have hheavySet_mem : ∀ y : Nat, y ∈ heavySet ↔ ∃ xs, (y, xs) ∈ heavyRows := by
    intro y
    rw [mem_hashSet_ofList_iff]
    simp only [List.mem_map, Prod.exists, exists_and_right, exists_eq_right]
  have hdisj_lh : ∀ y xs1 xs2, (y, xs1) ∈ lightRows → (y, xs2) ∈ heavyRows → False := by
    intro y xs1 xs2 h1 h2
    simp only [lightRows, heavyRows, List.mem_filter, decide_eq_true_eq] at h1 h2
    have heq1 := (groupByY_mem_iff pts y xs1).mp h1.1
    have heq2 := (groupByY_mem_iff pts y xs2).mp h2.1
    have : xs1 = xs2 := heq1.2.trans heq2.2.symm
    subst this
    omega
  -- Prove `sqL1.Nodup`, `sqL2.Nodup`, `sqH.Nodup`, and pairwise disjointness.
  have hnodup_L1 : sqL1.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro ⟨y, xs⟩ hrow
      have hxs_nodup : xs.Nodup :=
        groupByY_xs_nodup pts hpts_nodup (List.mem_of_mem_filter hrow)
      rw [List.nodup_flatMap]
      refine ⟨?_, ?_⟩
      · intro x1 _
        exact (hxs_nodup.filter _).map (fun a b hab => by simp only [Prod.mk.injEq] at hab; exact hab.2.1)
      · exact hxs_nodup.imp fun {a b} hab => by
          intro p hp1 hp2
          simp only [List.mem_map] at hp1 hp2
          obtain ⟨_, _, rfl⟩ := hp1
          obtain ⟨_, _, hEq⟩ := hp2
          exact hab (Prod.mk.inj (Prod.mk.inj hEq).1).1.symm
    · have hpw : lightRows.Pairwise (fun a b => a.1 ≠ b.1) := by
        rw [List.Nodup, List.pairwise_map] at hlight_keys_nodup
        exact hlight_keys_nodup
      exact hpw.imp fun {a b} hab => by
        intro p hp1 hp2
        simp only [List.mem_flatMap, List.mem_map] at hp1 hp2
        obtain ⟨_, _, _, _, rfl⟩ := hp1
        obtain ⟨_, _, _, _, hEq⟩ := hp2
        exact hab (Prod.mk.inj (Prod.mk.inj hEq).1).2.symm
  have hnodup_L2 : sqL2.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro ⟨y, xs⟩ hrow
      have hxs_nodup : xs.Nodup :=
        groupByY_xs_nodup pts hpts_nodup (List.mem_of_mem_filter hrow)
      rw [List.nodup_flatMap]
      refine ⟨?_, ?_⟩
      · intro x1 _
        exact (hxs_nodup.filter _).map (fun a b hab => by simp only [Prod.mk.injEq] at hab; exact hab.2.1)
      · exact hxs_nodup.imp fun {a b} hab => by
          intro p hp1 hp2
          simp only [List.mem_map] at hp1 hp2
          obtain ⟨_, _, rfl⟩ := hp1
          obtain ⟨_, _, hEq⟩ := hp2
          exact hab (Prod.mk.inj (Prod.mk.inj hEq).1).1.symm
    · have hpw : lightRows.Pairwise (fun a b => a.1 ≠ b.1) := by
        rw [List.Nodup, List.pairwise_map] at hlight_keys_nodup
        exact hlight_keys_nodup
      exact hpw.imp fun {a b} hab => by
        intro p hp1 hp2
        simp only [List.mem_flatMap, List.mem_map] at hp1 hp2
        obtain ⟨_, _, _, _, rfl⟩ := hp1
        obtain ⟨_, _, _, _, hEq⟩ := hp2
        exact hab (Prod.mk.inj (Prod.mk.inj hEq).2).2.symm
  have hnodup_H : sqH.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro ⟨y1, xs⟩ hrow
      have hxs_nodup : xs.Nodup :=
        groupByY_xs_nodup pts hpts_nodup (List.mem_of_mem_filter hrow)
      rw [List.nodup_flatMap]
      refine ⟨?_, ?_⟩
      · intro x1 _
        have hpw : heavyRows.Pairwise (fun a b => a.1 ≠ b.1) := by
          rw [List.Nodup, List.pairwise_map] at hheavy_keys_nodup
          exact hheavy_keys_nodup
        have hnodup_f : (heavyRows.filter fun (y2, _) =>
            decide (y1 < y2 ∧ (x1 + (y2 - y1), y1) ∈ treesSet ∧ (x1, y2) ∈ treesSet ∧
              (x1 + (y2 - y1), y2) ∈ treesSet)).Nodup := by
          rw [List.Nodup]
          exact (hpw.filter _).imp (fun {a b} h hab => h (by rw [hab]))
        apply hnodup_f.map_on
        intro ⟨ya, xsa⟩ ha ⟨yb, xsb⟩ hb heq
        simp only [Prod.mk.injEq] at heq
        have hy : ya = yb := heq.2.2
        subst hy
        have h1 := (groupByY_mem_iff pts ya xsa).mp (List.mem_of_mem_filter (List.mem_of_mem_filter ha))
        have h2 := (groupByY_mem_iff pts ya xsb).mp (List.mem_of_mem_filter (List.mem_of_mem_filter hb))
        exact Prod.ext rfl (h1.2.trans h2.2.symm)
      · exact hxs_nodup.imp fun {a b} hab => by
          intro p hp1 hp2
          simp only [List.mem_map] at hp1 hp2
          obtain ⟨_, _, rfl⟩ := hp1
          obtain ⟨_, _, hEq⟩ := hp2
          exact hab (Prod.mk.inj (Prod.mk.inj hEq).1).1.symm
    · have hpw : heavyRows.Pairwise (fun a b => a.1 ≠ b.1) := by
        rw [List.Nodup, List.pairwise_map] at hheavy_keys_nodup
        exact hheavy_keys_nodup
      exact hpw.imp fun {a b} hab => by
        intro p hp1 hp2
        simp only [List.mem_flatMap, List.mem_map] at hp1 hp2
        obtain ⟨_, _, _, _, rfl⟩ := hp1
        obtain ⟨_, _, _, _, hEq⟩ := hp2
        exact hab (Prod.mk.inj (Prod.mk.inj hEq).1).2.symm
  have hnodup_all : sqAll.Nodup := by
    simp only [sqAll, List.nodup_append]
    refine ⟨⟨hnodup_L1, hnodup_L2, ?_⟩, hnodup_H, ?_⟩
    · intro p hp1 p2 hp2 heq
      subst heq
      simp only [sqL1, sqL2, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq] at hp1 hp2
      obtain ⟨⟨y1, xs1⟩, hl1, _, _, _, _, rfl⟩ := hp1
      obtain ⟨⟨y2, xs2⟩, _, _, _, _, ⟨_, _, _, hheavy, _⟩, hEq⟩ := hp2
      have hy : y2 - _ = y1 := (Prod.mk.inj (Prod.mk.inj hEq).1).2
      rw [hy] at hheavy
      obtain ⟨xsh, hh⟩ := (hheavySet_mem y1).mp hheavy
      exact hdisj_lh y1 xs1 xsh hl1 hh
    · intro p hp12 p2 hpH heq
      subst heq
      simp only [sqH, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq] at hpH
      obtain ⟨⟨y1, xs1⟩, hh1, _, _, ⟨y2, xs2⟩, ⟨hh2, _⟩, rfl⟩ := hpH
      rcases List.mem_append.mp hp12 with hp1 | hp2
      · simp only [sqL1, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq] at hp1
        obtain ⟨⟨yl, xsl⟩, hl, _, _, _, _, hEq⟩ := hp1
        have hy : yl = y1 := (Prod.mk.inj (Prod.mk.inj hEq).1).2
        subst hy
        exact hdisj_lh yl xsl xs1 hl hh1
      · simp only [sqL2, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq] at hp2
        obtain ⟨⟨yl, xsl⟩, hl, _, _, _, _, hEq⟩ := hp2
        have hy : yl = y2 := (Prod.mk.inj (Prod.mk.inj hEq).2).2
        subst hy
        exact hdisj_lh yl xsl xs2 hl hh2
  -- Show `specPart1` set equals `sqAll.toFinset`.
  have hrow_exists : ∀ (x y : Nat), (x, y) ∈ trees →
      ∃ xs, (y, xs) ∈ rows ∧ x ∈ xs := by
    intro x y hxy
    have hpts : (x, y) ∈ pts := (hmem_pts (x, y)).mpr hxy
    have hne : ((pts.filter (fun p => p.2 == y)).map Prod.fst) ≠ [] := by
      intro hemp
      have hx : x ∈ (pts.filter (fun p => p.2 == y)).map Prod.fst := by
        simp only [List.mem_map, List.mem_filter, beq_iff_eq]
        exact ⟨(x, y), ⟨hpts, rfl⟩, rfl⟩
      rw [hemp] at hx
      exact List.not_mem_nil hx
    have hrow : (y, (pts.filter (fun p => p.2 == y)).map Prod.fst) ∈ rows :=
      (groupByY_mem_iff pts y _).mpr ⟨hne, rfl⟩
    exact ⟨_, hrow, (groupByY_mem_xs_iff pts hrow x).mpr hpts⟩
  have hset_eq :
      { ((x1, y1), (x2, y2)) : (Nat × Nat) × (Nat × Nat) |
        x2 > x1 ∧ y2 > y1 ∧ x2 - x1 = y2 - y1 ∧
        (x1, y1) ∈ trees ∧ (x2, y2) ∈ trees ∧ (x1, y2) ∈ trees ∧ (x2, y1) ∈ trees } =
      (sqAll.toFinset : Set ((Nat × Nat) × (Nat × Nat))) := by
    ext ⟨⟨x1, y1⟩, ⟨x2, y2⟩⟩
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset, sqAll, List.mem_append,
      sqL1, sqL2, sqH, lightRows, heavyRows, List.mem_flatMap, List.mem_map, List.mem_filter,
      decide_eq_true_eq, hmem_set]
    constructor
    · rintro ⟨hx, hy, hdiff, h11, h22, h12, h21⟩
      obtain ⟨xs1, hrow1, hx1_in⟩ := hrow_exists x1 y1 h11
      have hx2_in1 : x2 ∈ xs1 := (groupByY_mem_xs_iff pts hrow1 x2).mpr ((hmem_pts _).mpr h21)
      by_cases h1light : xs1.length ≤ T
      · -- Case 1: bottom row `y1` is light -> `sqL1`
        left; left
        refine ⟨(y1, xs1), ⟨hrow1, h1light⟩, x1, hx1_in, x2, ⟨hx2_in1, hx, ?_, ?_⟩, ?_⟩
        · have hy2 : y1 + (x2 - x1) = y2 := by omega
          rw [hy2]; exact h12
        · have hy2 : y1 + (x2 - x1) = y2 := by omega
          rw [hy2]; exact h22
        · have hy2 : y1 + (x2 - x1) = y2 := by omega
          rw [hy2]
      · -- Bottom row `y1` is heavy
        have h1heavy : T < xs1.length := by omega
        obtain ⟨xs2, hrow2, hx1_in2⟩ := hrow_exists x1 y2 h12
        have hx2_in2 : x2 ∈ xs2 := (groupByY_mem_xs_iff pts hrow2 x2).mpr ((hmem_pts _).mpr h22)
        by_cases h2light : xs2.length ≤ T
        · -- Case 2: bottom row `y1` is heavy, top row `y2` is light -> `sqL2`
          left; right
          have hy1 : y2 - (x2 - x1) = y1 := by omega
          refine ⟨(y2, xs2), ⟨hrow2, h2light⟩, x1, hx1_in2, x2,
            ⟨hx2_in2, hx, by omega, ?_, ?_, ?_⟩, ?_⟩
          · rw [hy1]
            exact (hheavySet_mem y1).mpr ⟨xs1, List.mem_filter.mpr ⟨hrow1, decide_eq_true h1heavy⟩⟩
          · rw [hy1]; exact h11
          · rw [hy1]; exact h21
          · rw [hy1]
        · -- Case 3: both `y1` and `y2` are heavy -> `sqH`
          right
          have h2heavy : T < xs2.length := by omega
          have hx2' : x1 + (y2 - y1) = x2 := by omega
          refine ⟨(y1, xs1), ⟨hrow1, h1heavy⟩, x1, hx1_in, (y2, xs2),
            ⟨⟨hrow2, h2heavy⟩, hy, ?_, h12, ?_⟩, ?_⟩
          · rw [hx2']; exact h21
          · rw [hx2']; exact h22
          · rw [hx2']
    · rintro ((⟨⟨y, xs⟩, ⟨hrow, _⟩, xa, hxa, xb, ⟨hxb, hlt, h12, h22⟩, hEq⟩ |
               ⟨⟨y, xs⟩, ⟨hrow, _⟩, xa, hxa, xb, ⟨hxb, hlt, hle, _, h11, h21⟩, hEq⟩) |
               ⟨⟨ya, xs⟩, ⟨hrow, _⟩, xa, hxa, ⟨yb, xsb⟩, ⟨_, hlt, h21, h12, h22⟩, hEq⟩)
      · simp only [Prod.mk.injEq] at hEq
        obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := hEq
        have h11 : (xa, y) ∈ trees := (hmem_pts _).mp ((groupByY_mem_xs_iff pts hrow xa).mp hxa)
        have h21 : (xb, y) ∈ trees := (hmem_pts _).mp ((groupByY_mem_xs_iff pts hrow xb).mp hxb)
        exact ⟨hlt, by omega, by omega, h11, h22, h12, h21⟩
      · simp only [Prod.mk.injEq] at hEq
        obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := hEq
        have h12 : (xa, y) ∈ trees := (hmem_pts _).mp ((groupByY_mem_xs_iff pts hrow xa).mp hxa)
        have h22 : (xb, y) ∈ trees := (hmem_pts _).mp ((groupByY_mem_xs_iff pts hrow xb).mp hxb)
        exact ⟨hlt, by omega, by omega, h11, h22, h12, h21⟩
      · simp only [Prod.mk.injEq] at hEq
        obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := hEq
        have h11 : (xa, ya) ∈ trees := (hmem_pts _).mp ((groupByY_mem_xs_iff pts hrow xa).mp hxa)
        exact ⟨by omega, hlt, by omega, h11, h22, h12, h21⟩
  rw [hset_eq, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnodup_all]

/-! ### Part 2: Functional Correctness & $n(n-1)/2$ Upper Bound with Early Exit -/

private theorem checkCanonicalEdge_le_one (treesSet : Std.HashSet (Nat × Nat)) (p1 p2 : Nat × Nat) :
    checkCanonicalEdge treesSet p1 p2 ≤ 1 := by
  rcases p1 with ⟨x1, y1⟩
  rcases p2 with ⟨x2, y2⟩
  unfold checkCanonicalEdge
  dsimp only
  split_ifs <;> omega

private theorem mergeSort_ptLe_pairwise_x (l : List (Nat × Nat)) :
    (l.mergeSort ptLe).Pairwise (fun a b => a.1 ≤ b.1) := by
  have h := List.pairwise_mergeSort
    (le := ptLe)
    (fun a b c h1 h2 => by simp only [ptLe, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1 h2 ⊢; omega)
    (fun a b => by simp only [ptLe, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]; omega) l
  exact h.imp (by
    intro a b hab
    simp only [ptLe, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hab
    omega)

private theorem scanPart2P2_bounds (treesSet : Std.HashSet (Nat × Nat)) (x1 y1 xLimit : Nat)
    (l : List (Nat × Nat)) (c st : Nat) :
    let res := scanPart2P2 treesSet x1 y1 xLimit l c st
    st ≤ res.2 ∧ res.2 ≤ st + l.length ∧ res.1 + st ≤ c + res.2 := by
  induction l generalizing c st with
  | nil => simp [scanPart2P2]
  | cons p2 rest ih =>
    simp only [scanPart2P2, List.length_cons]
    split_ifs with hbr
    · refine ⟨le_rfl, by omega, by omega⟩
    · have hadd := checkCanonicalEdge_le_one treesSet (x1, y1) p2
      obtain ⟨h1, h2, h3⟩ := ih (c + checkCanonicalEdge treesSet (x1, y1) p2) (st + 1)
      refine ⟨by omega, by omega, by omega⟩

private theorem scanPart2P2_count (treesSet : Std.HashSet (Nat × Nat)) (x1 y1 maxY xLimit : Nat)
    (l : List (Nat × Nat)) (c st : Nat)
    (hs : l.Pairwise (fun a b => a.1 ≤ b.1))
    (hmaxY : ∀ p ∈ treesSet, p.2 ≤ maxY)
    (hlim : x1 + (maxY - y1) ≤ xLimit) :
    (scanPart2P2 treesSet x1 y1 xLimit l c st).1 =
      c + (l.map fun p2 => checkCanonicalEdge treesSet (x1, y1) p2).sum := by
  induction l generalizing c st with
  | nil => simp [scanPart2P2]
  | cons p2 rest ih =>
    rw [List.pairwise_cons] at hs
    simp only [scanPart2P2, List.map_cons, List.sum_cons]
    split_ifs with hbr
    · have hzero : ∀ p ∈ p2 :: rest, checkCanonicalEdge treesSet (x1, y1) p = 0 := by
        intro ⟨x2, y2⟩ hp
        have hx_le : p2.1 ≤ x2 := by
          rcases List.mem_cons.mp hp with heq | hp'
          · exact le_of_eq (congrArg Prod.fst heq).symm
          · exact hs.1 (x2, y2) hp'
        unfold checkCanonicalEdge
        dsimp only
        split_ifs with h1 h2
        · have hle := hmaxY _ h2.2.1
          dsimp only at hle
          omega
        · rfl
        · rfl
      have hhead := hzero p2 (List.mem_cons_self ..)
      have htail : (rest.map fun p => checkCanonicalEdge treesSet (x1, y1) p).sum = 0 := by
        apply List.sum_eq_zero
        intro v hv
        simp only [List.mem_map] at hv
        obtain ⟨p, hp, rfl⟩ := hv
        exact hzero p (List.mem_cons_of_mem p2 hp)
      omega
    · rw [ih _ _ hs.2]
      omega

private theorem countPairsSorted_bounds (treesSet : Std.HashSet (Nat × Nat)) (maxY : Nat)
    (l : List (Nat × Nat)) (c st : Nat) :
    let res := countPairsSorted treesSet maxY l c st
    st ≤ res.2 ∧ res.2 ≤ st + l.length * (l.length - 1) / 2 ∧ res.1 + st ≤ c + res.2 := by
  induction l generalizing c st with
  | nil => simp [countPairsSorted]
  | cons p1 rest ih =>
    simp only [countPairsSorted, List.length_cons, Nat.add_sub_cancel]
    have hscan := scanPart2P2_bounds treesSet p1.1 p1.2 (p1.1 + (maxY - p1.2)) rest c st
    rcases hmid : scanPart2P2 treesSet p1.1 p1.2 (p1.1 + (maxY - p1.2)) rest c st with ⟨c', st'⟩
    rw [hmid] at hscan
    dsimp only at hscan ⊢
    obtain ⟨h1, h2, h3⟩ := hscan
    obtain ⟨h4, h5, h6⟩ := ih c' st'
    have hmul : (rest.length + 1) * rest.length = rest.length * (rest.length - 1) + 2 * rest.length := by
      cases rest.length with
      | zero => simp
      | succ m => simp only [Nat.add_sub_cancel]; ring
    rw [hmul, Nat.add_mul_div_left _ _ (by decide)]
    refine ⟨by omega, by omega, by omega⟩

private theorem solvePart2_le_stepsPart2 (trees : List (Nat × Nat)) :
    solvePart2 trees ≤ stepsPart2 trees := by
  unfold solvePart2 stepsPart2 solvePart2WithSteps
  dsimp only
  set treesSet := Std.HashSet.ofList trees
  set sortedPts := treesSet.toList.mergeSort ptLe
  set maxY := maxYOf sortedPts
  obtain ⟨_, _, h3⟩ := countPairsSorted_bounds treesSet maxY sortedPts 0 0
  omega

theorem part2_steps_upper : ∀ trees : List (Nat × Nat),
    let n := (Std.HashSet.ofList trees).size
    stepsPart2 trees ≤ n * (n - 1) / 2 := by
  intro trees
  unfold stepsPart2 solvePart2WithSteps
  dsimp only
  set treesSet := Std.HashSet.ofList trees
  set sortedPts := treesSet.toList.mergeSort ptLe
  set maxY := maxYOf sortedPts
  obtain ⟨_, h2, _⟩ := countPairsSorted_bounds treesSet maxY sortedPts 0 0
  rw [show sortedPts.length = treesSet.size by rw [List.length_mergeSort, hashSet_toList_length]] at h2
  omega

/-- Ordered pairs `(p1, p2)` with `p1` appearing strictly before `p2` in `l`. -/
private def tailPairs : List (Nat × Nat) → List ((Nat × Nat) × (Nat × Nat))
  | [] => []
  | p1 :: rest => rest.map (fun p2 => (p1, p2)) ++ tailPairs rest

private theorem countPairsSorted_count (treesSet : Std.HashSet (Nat × Nat)) (maxY : Nat)
    (l : List (Nat × Nat)) (c st : Nat)
    (hs : l.Pairwise (fun a b => a.1 ≤ b.1))
    (hmaxY : ∀ p ∈ treesSet, p.2 ≤ maxY) :
    (countPairsSorted treesSet maxY l c st).1 =
      c + ((tailPairs l).map fun (p1, p2) =>
        checkCanonicalEdge treesSet p1 p2 + checkCanonicalEdge treesSet p2 p1).sum := by
  induction l generalizing c st with
  | nil => simp [countPairsSorted, tailPairs]
  | cons p1 rest ih =>
    rcases p1 with ⟨x1, y1⟩
    rw [List.pairwise_cons] at hs
    simp only [countPairsSorted, tailPairs, List.map_append, List.sum_append, List.map_map]
    rw [ih _ _ hs.2,
      scanPart2P2_count treesSet x1 y1 maxY (x1 + (maxY - y1)) rest c st hs.2 hmaxY le_rfl]
    have hrev : (rest.map fun p2 => checkCanonicalEdge treesSet (x1, y1) p2) =
        (rest.map fun p2 => checkCanonicalEdge treesSet (x1, y1) p2 + checkCanonicalEdge treesSet p2 (x1, y1)) := by
      apply List.map_congr_left
      intro ⟨x2, y2⟩ hp2
      have hle : x1 ≤ x2 := hs.1 (x2, y2) hp2
      have h0 : checkCanonicalEdge treesSet (x2, y2) (x1, y1) = 0 := by
        unfold checkCanonicalEdge
        have hnot : ¬ (x2 < x1 ∧ y2 ≤ y1) := by omega
        simp [hnot]
      omega
    have hcomp : (rest.map ((fun x : (Nat × Nat) × (Nat × Nat) =>
        checkCanonicalEdge treesSet x.1 x.2 + checkCanonicalEdge treesSet x.2 x.1) ∘ fun p2 => ((x1, y1), p2))) =
        (rest.map fun p2 => checkCanonicalEdge treesSet (x1, y1) p2 + checkCanonicalEdge treesSet p2 (x1, y1)) := rfl
    rw [hcomp, ← hrev, Nat.add_assoc]

private theorem mem_tailPairs_or_swap {l : List (Nat × Nat)} (hnodup : l.Nodup)
    {p1 p2 : Nat × Nat} :
    ((p1, p2) ∈ tailPairs l ∨ (p2, p1) ∈ tailPairs l) ↔ p1 ∈ l ∧ p2 ∈ l ∧ p1 ≠ p2 := by
  induction l with
  | nil => simp [tailPairs]
  | cons a rest ih =>
    simp only [List.nodup_cons] at hnodup
    obtain ⟨ha_not, hrest_nodup⟩ := hnodup
    simp only [tailPairs, List.mem_append, List.mem_map, Prod.mk.injEq, List.mem_cons]
    constructor
    · rintro ((⟨b, hb, rfl, rfl⟩ | htp) | (⟨b, hb, rfl, rfl⟩ | htp))
      · exact ⟨Or.inl rfl, Or.inr hb, fun heq => ha_not (heq ▸ hb)⟩
      · obtain ⟨h1, h2, hne⟩ := (ih hrest_nodup).mp (Or.inl htp)
        exact ⟨Or.inr h1, Or.inr h2, hne⟩
      · exact ⟨Or.inr hb, Or.inl rfl, fun heq => ha_not (heq ▸ hb)⟩
      · obtain ⟨h1, h2, hne⟩ := (ih hrest_nodup).mp (Or.inr htp)
        exact ⟨Or.inr h1, Or.inr h2, hne⟩
    · rintro ⟨rfl | h1, rfl | h2, hne⟩
      · exact False.elim (hne rfl)
      · left; left; exact ⟨p2, h2, rfl, rfl⟩
      · right; left; exact ⟨p1, h1, rfl, rfl⟩
      · rcases (ih hrest_nodup).mpr ⟨h1, h2, hne⟩ with h | h
        · left; right; exact h
        · right; right; exact h

private theorem tailPairs_nodup {l : List (Nat × Nat)} (hnodup : l.Nodup) :
    (tailPairs l).Nodup := by
  induction l with
  | nil => simp [tailPairs]
  | cons a rest ih =>
    simp only [List.nodup_cons] at hnodup
    obtain ⟨ha_not, hrest_nodup⟩ := hnodup
    simp only [tailPairs, List.nodup_append]
    refine ⟨hrest_nodup.map (fun _ _ h => (Prod.mk.inj h).2), ih hrest_nodup, ?_⟩
    intro p1 h1 p2 h2 heq
    subst heq
    simp only [List.mem_map] at h1
    obtain ⟨b, _, rfl⟩ := h1
    have hmem := (mem_tailPairs_or_swap hrest_nodup).mp (Or.inl h2)
    exact ha_not hmem.1

private theorem tailPairs_antisym {l : List (Nat × Nat)} (hnodup : l.Nodup)
    {p1 p2 : Nat × Nat} (h1 : (p1, p2) ∈ tailPairs l) (h2 : (p2, p1) ∈ tailPairs l) : False := by
  induction l with
  | nil => simp [tailPairs] at h1
  | cons a rest ih =>
    simp only [List.nodup_cons] at hnodup
    obtain ⟨ha_not, hrest_nodup⟩ := hnodup
    simp only [tailPairs, List.mem_append, List.mem_map, Prod.mk.injEq] at h1 h2
    rcases h1 with ⟨b, hb, rfl, rfl⟩ | h1
    · rcases h2 with ⟨c, hc, hca, _⟩ | h2
      · subst hca; exact ha_not hb
      · exact ha_not ((mem_tailPairs_or_swap hrest_nodup).mp (Or.inr h2)).1
    · rcases h2 with ⟨c, hc, rfl, rfl⟩ | h2
      · exact ha_not ((mem_tailPairs_or_swap hrest_nodup).mp (Or.inl h1)).2.1
      · exact ih hrest_nodup h1 h2

/-- Build the 4-corner `Finset` from a canonical edge `(p1, p2)` with `p1.1 < p2.1 ∧ p1.2 ≤ p2.2`. -/
private def edgeToSquare (p1 p2 : Nat × Nat) : Finset (Nat × Nat) :=
  let (x1, y1) := p1
  let (x2, y2) := p2
  let i := x2 - x1
  let j := y2 - y1
  {(x1, y1), (x2, y2), (x2 - j, y2 + i), (x1 - j, y1 + i)}

private theorem edgeToSquare_min_corner {p1 p2 q : Nat × Nat}
    (hx : p1.1 < p2.1) (hy : p1.2 ≤ p2.2) (hq : q ∈ edgeToSquare p1 p2) :
    p1.2 < q.2 ∨ (q.2 = p1.2 ∧ p1.1 ≤ q.1) := by
  rcases p1 with ⟨x1, y1⟩; rcases p2 with ⟨x2, y2⟩; rcases q with ⟨a, b⟩
  simp only [edgeToSquare, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hq
  rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

private theorem edgeToSquare_max_x_corner {p1 p2 q : Nat × Nat}
    (hx : p1.1 < p2.1) (hy : p1.2 ≤ p2.2) (hj : p2.2 - p1.2 ≤ p1.1)
    (hq : q ∈ edgeToSquare p1 p2) :
    q.1 < p2.1 ∨ (q.1 = p2.1 ∧ p2.2 ≤ q.2) := by
  rcases p1 with ⟨x1, y1⟩; rcases p2 with ⟨x2, y2⟩; rcases q with ⟨a, b⟩
  simp only [edgeToSquare, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hq
  rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

private theorem edgeToSquare_inj {p1 p2 q1 q2 : Nat × Nat}
    (hx1 : p1.1 < p2.1) (hy1 : p1.2 ≤ p2.2) (hj1 : p2.2 - p1.2 ≤ p1.1)
    (hx2 : q1.1 < q2.1) (hy2 : q1.2 ≤ q2.2) (hj2 : q2.2 - q1.2 ≤ q1.1)
    (heq : edgeToSquare p1 p2 = edgeToSquare q1 q2) :
    p1 = q1 ∧ p2 = q2 := by
  have h1 : p1 ∈ edgeToSquare q1 q2 := by rw [← heq]; simp [edgeToSquare]
  have h2 : q1 ∈ edgeToSquare p1 p2 := by rw [heq]; simp [edgeToSquare]
  have hm1 := edgeToSquare_min_corner hx2 hy2 h1
  have hm2 := edgeToSquare_min_corner hx1 hy1 h2
  have hp1 : p1 = q1 := Prod.ext (by omega) (by omega)
  subst hp1
  have h3 : p2 ∈ edgeToSquare p1 q2 := by rw [← heq]; simp [edgeToSquare]
  have h4 : q2 ∈ edgeToSquare p1 p2 := by rw [heq]; simp [edgeToSquare]
  have hM1 := edgeToSquare_max_x_corner hx2 hy2 hj2 h3
  have hM2 := edgeToSquare_max_x_corner hx1 hy1 hj1 h4
  exact ⟨rfl, Prod.ext (by omega) (by omega)⟩

/-- Reuse `Day03.Proof`'s `part2_correct` to bridge `Day03.specPart2` and canonical edges! -/
private theorem int_square_vectors_gen
    {x1 y1 x2 y2 x3 y3 x4 y4 lenSq : Int}
    (h12 : (x1 - x2) ^ 2 + (y1 - y2) ^ 2 = lenSq)
    (h23 : (x2 - x3) ^ 2 + (y2 - y3) ^ 2 = lenSq)
    (h34 : (x3 - x4) ^ 2 + (y3 - y4) ^ 2 = lenSq)
    (h41 : (x4 - x1) ^ 2 + (y4 - y1) ^ 2 = lenSq)
    (h13 : (x1 - x3) ^ 2 + (y1 - y3) ^ 2 = 2 * lenSq)
    (h24 : (x2 - x4) ^ 2 + (y2 - y4) ^ 2 = 2 * lenSq) :
    (x3 - x1 = (x2 - x1) + (x4 - x1) ∧ y3 - y1 = (y2 - y1) + (y4 - y1)) ∧
    ((x4 - x1 = -(y2 - y1) ∧ y4 - y1 = x2 - x1) ∨
     (x4 - x1 = y2 - y1 ∧ y4 - y1 = -(x2 - x1))) := by
  set ux := x2 - x1; set uy := y2 - y1
  set vx := x4 - x1; set vy := y4 - y1
  set wx := x3 - x1; set wy := y3 - y1
  have hu2 : ux ^ 2 + uy ^ 2 = lenSq := by linarith [show (x1 - x2) ^ 2 + (y1 - y2) ^ 2 = ux ^ 2 + uy ^ 2 by ring]
  have hv2 : vx ^ 2 + vy ^ 2 = lenSq := by linarith [show (x4 - x1) ^ 2 + (y4 - y1) ^ 2 = vx ^ 2 + vy ^ 2 by ring]
  have hw2 : wx ^ 2 + wy ^ 2 = 2 * lenSq := by linarith [show (x1 - x3) ^ 2 + (y1 - y3) ^ 2 = wx ^ 2 + wy ^ 2 by ring]
  have hwu : (wx - ux) ^ 2 + (wy - uy) ^ 2 = lenSq := by
    linarith [show (x2 - x3) ^ 2 + (y2 - y3) ^ 2 = (wx - ux) ^ 2 + (wy - uy) ^ 2 by ring]
  have hwv : (wx - vx) ^ 2 + (wy - vy) ^ 2 = lenSq := by
    linarith [show (x3 - x4) ^ 2 + (y3 - y4) ^ 2 = (wx - vx) ^ 2 + (wy - vy) ^ 2 by ring]
  have huv : (ux - vx) ^ 2 + (uy - vy) ^ 2 = 2 * lenSq := by
    linarith [show (x2 - x4) ^ 2 + (y2 - y4) ^ 2 = (ux - vx) ^ 2 + (uy - vy) ^ 2 by ring]
  have hpara : (wx - ux - vx) ^ 2 + (wy - uy - vy) ^ 2 = 0 := by
    have hid : (wx - ux - vx) ^ 2 + (wy - uy - vy) ^ 2 =
        ((wx - ux) ^ 2 + (wy - uy) ^ 2) + ((wx - vx) ^ 2 + (wy - vy) ^ 2) -
        ((ux - vx) ^ 2 + (uy - vy) ^ 2) - (wx ^ 2 + wy ^ 2) +
        (ux ^ 2 + uy ^ 2) + (vx ^ 2 + vy ^ 2) := by ring
    linarith
  have hwx : wx = ux + vx := by
    have h0 : wx - ux - vx = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (wx - ux - vx), sq_nonneg (wy - uy - vy)])
    linarith
  have hwy : wy = uy + vy := by
    have h0 : wy - uy - vy = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (wx - ux - vx), sq_nonneg (wy - uy - vy)])
    linarith
  have hdot : ux * vx + uy * vy = 0 := by
    have hid : 2 * (ux * vx + uy * vy) =
        (ux ^ 2 + uy ^ 2) + (vx ^ 2 + vy ^ 2) - ((ux - vx) ^ 2 + (uy - vy) ^ 2) := by ring
    linarith
  have hdet2 : (ux * vy - uy * vx) ^ 2 = lenSq ^ 2 := by
    have hid : (ux * vy - uy * vx) ^ 2 + (ux * vx + uy * vy) ^ 2 =
        (ux ^ 2 + uy ^ 2) * (vx ^ 2 + vy ^ 2) := by ring
    rw [hdot, hu2, hv2] at hid; linarith
  have hdet : ux * vy - uy * vx = lenSq ∨ ux * vy - uy * vx = -lenSq := by
    have hfac : (ux * vy - uy * vx - lenSq) * (ux * vy - uy * vx + lenSq) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h | h
    · left; linarith
    · right; linarith
  refine ⟨⟨hwx, hwy⟩, ?_⟩
  rcases hdet with hpos | hneg
  · left
    have hsq : (vx + uy) ^ 2 + (vy - ux) ^ 2 = 0 := by
      have hid : (vx + uy) ^ 2 + (vy - ux) ^ 2 =
          (ux ^ 2 + uy ^ 2) + (vx ^ 2 + vy ^ 2) - 2 * (ux * vy - uy * vx) := by ring
      linarith
    have h1 : vx + uy = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (vx + uy), sq_nonneg (vy - ux)])
    have h2 : vy - ux = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (vx + uy), sq_nonneg (vy - ux)])
    exact ⟨by linarith, by linarith⟩
  · right
    have hsq : (vx - uy) ^ 2 + (vy + ux) ^ 2 = 0 := by
      have hid : (vx - uy) ^ 2 + (vy + ux) ^ 2 =
          (ux ^ 2 + uy ^ 2) + (vx ^ 2 + vy ^ 2) + 2 * (ux * vy - uy * vx) := by ring
      linarith
    have h1 : vx - uy = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (vx - uy), sq_nonneg (vy + ux)])
    have h2 : vy + ux = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (vx - uy), sq_nonneg (vy + ux)])
    exact ⟨by linarith, by linarith⟩

private theorem canonical_edge_of_oriented
    {p1 p2 p3 p4 : Nat × Nat} {a b : Int}
    (hne : a ≠ 0 ∨ b ≠ 0)
    (hp2x : (p2.1 : Int) = p1.1 + a) (hp2y : (p2.2 : Int) = p1.2 + b)
    (hp3x : (p3.1 : Int) = p1.1 + a - b) (hp3y : (p3.2 : Int) = p1.2 + a + b)
    (hp4x : (p4.1 : Int) = p1.1 - b) (hp4y : (p4.2 : Int) = p1.2 + a) :
    ∃ q1 q2 : Nat × Nat,
      q1.1 < q2.1 ∧ q1.2 ≤ q2.2 ∧ q2.2 - q1.2 ≤ q1.1 ∧
      edgeToSquare q1 q2 = {p1, p2, p3, p4} := by
  rcases p1 with ⟨x1, y1⟩; rcases p2 with ⟨x2, y2⟩; rcases p3 with ⟨x3, y3⟩; rcases p4 with ⟨x4, y4⟩
  dsimp only at hp2x hp2y hp3x hp3y hp4x hp4y
  by_cases ha : 1 ≤ a
  · by_cases hb : 0 ≤ b
    · refine ⟨(x1, y1), (x2, y2), by omega, by omega, by omega, ?_⟩
      unfold edgeToSquare
      have h3 : (x2 - (y2 - y1), y2 + (x2 - x1)) = (x3, y3) := by ext <;> omega
      have h4 : (x1 - (y2 - y1), y1 + (x2 - x1)) = (x4, y4) := by ext <;> omega
      dsimp only; rw [h3, h4]
    · refine ⟨(x2, y2), (x3, y3), by omega, by omega, by omega, ?_⟩
      unfold edgeToSquare
      have h4 : (x3 - (y3 - y2), y3 + (x3 - x2)) = (x4, y4) := by ext <;> omega
      have h1 : (x2 - (y3 - y2), y2 + (x3 - x2)) = (x1, y1) := by ext <;> omega
      dsimp only; rw [h4, h1]; ext q; simp; tauto
  · by_cases hb : 1 ≤ b
    · refine ⟨(x4, y4), (x1, y1), by omega, by omega, by omega, ?_⟩
      unfold edgeToSquare
      have h2 : (x1 - (y1 - y4), y1 + (x1 - x4)) = (x2, y2) := by ext <;> omega
      have h3 : (x4 - (y1 - y4), y4 + (x1 - x4)) = (x3, y3) := by ext <;> omega
      dsimp only; rw [h2, h3]; ext q; simp; tauto
    · by_cases ha0 : a ≤ -1
      · refine ⟨(x3, y3), (x4, y4), by omega, by omega, by omega, ?_⟩
        unfold edgeToSquare
        have h1 : (x4 - (y4 - y3), y4 + (x4 - x3)) = (x1, y1) := by ext <;> omega
        have h2 : (x3 - (y4 - y3), y3 + (x4 - x3)) = (x2, y2) := by ext <;> omega
        dsimp only; rw [h1, h2]; ext q; simp; tauto
      · refine ⟨(x2, y2), (x3, y3), by omega, by omega, by omega, ?_⟩
        unfold edgeToSquare
        have h4 : (x3 - (y3 - y2), y3 + (x3 - x2)) = (x4, y4) := by ext <;> omega
        have h1 : (x2 - (y3 - y2), y2 + (x3 - x2)) = (x1, y1) := by ext <;> omega
        dsimp only; rw [h4, h1]; ext q; simp; tauto

private theorem exists_canonical_edge_of_isSquare
    {p1 p2 p3 p4 : Nat × Nat} {lenSq : Int}
    (hlen : lenSq ≥ 1)
    (h12 : distSq p1 p2 = lenSq) (h23 : distSq p2 p3 = lenSq)
    (h34 : distSq p3 p4 = lenSq) (h41 : distSq p4 p1 = lenSq)
    (h13 : distSq p1 p3 = 2 * lenSq) (h24 : distSq p2 p4 = 2 * lenSq) :
    ∃ q1 q2 : Nat × Nat,
      q1.1 < q2.1 ∧ q1.2 ≤ q2.2 ∧ q2.2 - q1.2 ≤ q1.1 ∧
      edgeToSquare q1 q2 = {p1, p2, p3, p4} := by
  obtain ⟨⟨hwx, hwy⟩, hrot⟩ := int_square_vectors_gen h12 h23 h34 h41 h13 h24
  rcases hrot with ⟨hvx, hvy⟩ | ⟨hvx, hvy⟩
  · have hne : (p2.1 : Int) - p1.1 ≠ 0 ∨ (p2.2 : Int) - p1.2 ≠ 0 := by
      by_contra h; push Not at h; unfold distSq at h12; nlinarith
    exact canonical_edge_of_oriented hne (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · have hne : (p4.1 : Int) - p1.1 ≠ 0 ∨ (p4.2 : Int) - p1.2 ≠ 0 := by
      by_contra h; push Not at h; unfold distSq at h41; nlinarith
    obtain ⟨q1, q2, hx, hy, hj, heq⟩ :=
      canonical_edge_of_oriented (p1 := p1) (p2 := p4) (p3 := p3) (p4 := p2)
        (a := (p4.1 : Int) - p1.1) (b := (p4.2 : Int) - p1.2)
        hne (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    refine ⟨q1, q2, hx, hy, hj, ?_⟩
    rw [heq]; ext q; simp; tauto

private theorem edgeToSquare_isSquare {trees : List (Nat × Nat)} {p1 p2 : Nat × Nat}
    (hx : p1.1 < p2.1) (hy : p1.2 ≤ p2.2) (hj : p2.2 - p1.2 ≤ p1.1)
    (h1 : p1 ∈ trees) (h2 : p2 ∈ trees)
    (h3 : (p2.1 - (p2.2 - p1.2), p2.2 + (p2.1 - p1.1)) ∈ trees)
    (h4 : (p1.1 - (p2.2 - p1.2), p1.2 + (p2.1 - p1.1)) ∈ trees) :
    ∃ a b c d : Nat × Nat, ∃ lenSq : Int,
      lenSq ≥ 1 ∧ edgeToSquare p1 p2 = {a, b, c, d} ∧
      distSq a b = lenSq ∧ distSq b c = lenSq ∧
      distSq c d = lenSq ∧ distSq d a = lenSq ∧
      distSq a c = 2 * lenSq ∧ distSq b d = 2 * lenSq ∧
      a ∈ trees ∧ b ∈ trees ∧ c ∈ trees ∧ d ∈ trees := by
  rcases p1 with ⟨x1, y1⟩; rcases p2 with ⟨x2, y2⟩
  dsimp only at hx hy hj h3 h4
  set i := x2 - x1; set j := y2 - y1
  refine ⟨(x1, y1), (x2, y2), (x2 - j, y2 + i), (x1 - j, y1 + i),
    (i : Int) ^ 2 + (j : Int) ^ 2, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, h1, h2, h3, h4⟩
  · have hi : (1 : Int) ≤ (i : Int) := by omega
    nlinarith
  all_goals
    unfold distSq
    have hi_z : (i : Int) = (x2 : Int) - (x1 : Int) := by omega
    have hj_z : (j : Int) = (y2 : Int) - (y1 : Int) := by omega
    have hx1j : ((x1 - j : Nat) : Int) = (x1 : Int) - (j : Int) := by omega
    have hx2j : ((x2 - j : Nat) : Int) = (x2 : Int) - (j : Int) := by omega
    push_cast
    try simp only [hx1j, hx2j]
    rw [hi_z, hj_z]
    ring

theorem part2_correct : ∀ trees : List (Nat × Nat), Day03.specPart2 trees (solvePart2 trees) := by
  intro trees
  unfold Day03.specPart2 solvePart2 solvePart2WithSteps
  dsimp only
  set treesSet := Std.HashSet.ofList trees
  set pts := treesSet.toList.mergeSort ptLe
  set maxY := maxYOf pts
  have hperm : pts.Perm treesSet.toList := List.mergeSort_perm _ _
  have hpts_nodup : pts.Nodup := hperm.nodup_iff.mpr (nodup_hashSet_toList treesSet)
  have hmem_set : ∀ p : Nat × Nat, p ∈ treesSet ↔ p ∈ trees := mem_hashSet_ofList_iff trees
  have hmem_pts : ∀ p : Nat × Nat, p ∈ pts ↔ p ∈ trees := by
    intro p; rw [hperm.mem_iff, Std.HashSet.mem_toList, hmem_set]
  have hmaxY : ∀ p ∈ treesSet, p.2 ≤ maxY := fun p hp =>
    maxYOf_ge pts (hperm.mem_iff.mpr (Std.HashSet.mem_toList.mpr hp))
  rw [countPairsSorted_count treesSet maxY pts 0 0 (mergeSort_ptLe_pairwise_x _) hmaxY, Nat.zero_add]
  let isCanonEdge (p1 p2 : Nat × Nat) : Prop :=
    p1.1 < p2.1 ∧ p1.2 ≤ p2.2 ∧ p2.2 - p1.2 ≤ p1.1 ∧
    (p1.1 - (p2.2 - p1.2), p1.2 + (p2.1 - p1.1)) ∈ treesSet ∧
    (p2.1 - (p2.2 - p1.2), p2.2 + (p2.1 - p1.1)) ∈ treesSet
  let sqFwd : List (Finset (Nat × Nat)) :=
    ((tailPairs pts).filter fun (p1, p2) => decide (isCanonEdge p1 p2)).map
      fun (p1, p2) => edgeToSquare p1 p2
  let sqRev : List (Finset (Nat × Nat)) :=
    ((tailPairs pts).filter fun (p1, p2) => decide (isCanonEdge p2 p1)).map
      fun (p1, p2) => edgeToSquare p2 p1
  let sqAll := sqFwd ++ sqRev
  have hcheck_eq : ∀ p1 p2,
      checkCanonicalEdge treesSet p1 p2 = if isCanonEdge p1 p2 then 1 else 0 := by
    intro ⟨x1, y1⟩ ⟨x2, y2⟩
    unfold checkCanonicalEdge
    dsimp only [isCanonEdge]
    by_cases h1 : x1 < x2 ∧ y1 ≤ y2
    · simp [h1]
    · simp only [h1, ↓reduceIte]
      split_ifs with h2
      · exact False.elim (h1 ⟨h2.1, h2.2.1⟩)
      · rfl
  have hcount_eq :
      ((tailPairs pts).map fun (p1, p2) =>
        checkCanonicalEdge treesSet p1 p2 + checkCanonicalEdge treesSet p2 p1).sum =
      sqAll.length := by
    have hfun : (fun (p : (Nat × Nat) × (Nat × Nat)) =>
        checkCanonicalEdge treesSet p.1 p.2 + checkCanonicalEdge treesSet p.2 p.1) =
        (fun p => (if isCanonEdge p.1 p.2 then 1 else 0) + (if isCanonEdge p.2 p.1 then 1 else 0)) := by
      funext ⟨p1, p2⟩; rw [hcheck_eq, hcheck_eq]
    rw [hfun, sum_add_map, sum_ite_one_zero, sum_ite_one_zero]
    simp [sqAll, sqFwd, sqRev]
  rw [hcount_eq]
  have htp_nodup : (tailPairs pts).Nodup := tailPairs_nodup hpts_nodup
  have hnodup_fwd : sqFwd.Nodup := by
    apply (htp_nodup.filter _).map_on
    intro ⟨a1, a2⟩ ha ⟨b1, b2⟩ hb heq
    simp only [List.mem_filter, decide_eq_true_eq] at ha hb
    obtain ⟨rfl, rfl⟩ := edgeToSquare_inj ha.2.1 ha.2.2.1 ha.2.2.2.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 heq
    rfl
  have hnodup_rev : sqRev.Nodup := by
    apply (htp_nodup.filter _).map_on
    intro ⟨a1, a2⟩ ha ⟨b1, b2⟩ hb heq
    simp only [List.mem_filter, decide_eq_true_eq] at ha hb
    obtain ⟨rfl, rfl⟩ := edgeToSquare_inj ha.2.1 ha.2.2.1 ha.2.2.2.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 heq
    rfl
  have hnodup_all : sqAll.Nodup := by
    rw [List.nodup_append]
    refine ⟨hnodup_fwd, hnodup_rev, ?_⟩
    intro s1 hs1 s2 hs2 heq
    subst heq
    simp only [sqFwd, sqRev, List.mem_map, List.mem_filter, decide_eq_true_eq] at hs1 hs2
    obtain ⟨⟨a1, a2⟩, ⟨ha_tp, ha_e⟩, rfl⟩ := hs1
    obtain ⟨⟨b1, b2⟩, ⟨hb_tp, hb_e⟩, heq⟩ := hs2
    obtain ⟨rfl, rfl⟩ := edgeToSquare_inj ha_e.1 ha_e.2.1 ha_e.2.2.1 hb_e.1 hb_e.2.1 hb_e.2.2.1 heq.symm
    exact tailPairs_antisym hpts_nodup ha_tp hb_tp
  have hset_eq :
      { s : Finset (Nat × Nat) |
        ∃ p1 p2 p3 p4 : Nat × Nat, ∃ lenSq : Int,
          lenSq ≥ 1 ∧ s = {p1, p2, p3, p4} ∧
          distSq p1 p2 = lenSq ∧ distSq p2 p3 = lenSq ∧
          distSq p3 p4 = lenSq ∧ distSq p4 p1 = lenSq ∧
          distSq p1 p3 = 2 * lenSq ∧ distSq p2 p4 = 2 * lenSq ∧
          p1 ∈ trees ∧ p2 ∈ trees ∧ p3 ∈ trees ∧ p4 ∈ trees } =
      (sqAll.toFinset : Set (Finset (Nat × Nat))) := by
    ext s
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset, sqAll, List.mem_append,
      sqFwd, sqRev, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨p1, p2, p3, p4, lenSq, hlen, rfl, h12, h23, h34, h41, h13, h24, hp1, hp2, hp3, hp4⟩
      obtain ⟨q1, q2, hx, hy, hj, hsq⟩ :=
        exists_canonical_edge_of_isSquare hlen h12 h23 h34 h41 h13 h24
      have hmem_corner : ∀ q ∈ edgeToSquare q1 q2, q ∈ trees := by
        intro q hq
        rw [hsq] at hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl <;> assumption
      have hq1 : q1 ∈ pts := (hmem_pts _).mpr (hmem_corner q1 (by simp [edgeToSquare]))
      have hq2 : q2 ∈ pts := (hmem_pts _).mpr (hmem_corner q2 (by simp [edgeToSquare]))
      have hq3 : (q2.1 - (q2.2 - q1.2), q2.2 + (q2.1 - q1.1)) ∈ treesSet :=
        (hmem_set _).mpr (hmem_corner _ (by simp [edgeToSquare]))
      have hq4 : (q1.1 - (q2.2 - q1.2), q1.2 + (q2.1 - q1.1)) ∈ treesSet :=
        (hmem_set _).mpr (hmem_corner _ (by simp [edgeToSquare]))
      have hne : q1 ≠ q2 := fun heq => by rw [heq] at hx; omega
      have hce : isCanonEdge q1 q2 := ⟨hx, hy, hj, hq4, hq3⟩
      rcases (mem_tailPairs_or_swap hpts_nodup).mpr ⟨hq1, hq2, hne⟩ with htp | htp
      · left; exact ⟨(q1, q2), ⟨htp, hce⟩, hsq⟩
      · right; exact ⟨(q2, q1), ⟨htp, hce⟩, hsq⟩
    · rintro (⟨⟨q1, q2⟩, ⟨htp, hx, hy, hj, h4, h3⟩, rfl⟩ | ⟨⟨q2, q1⟩, ⟨htp, hx, hy, hj, h4, h3⟩, rfl⟩)
      · obtain ⟨hq1, hq2, _⟩ := (mem_tailPairs_or_swap hpts_nodup).mp (Or.inl htp)
        exact edgeToSquare_isSquare hx hy hj ((hmem_pts _).mp hq1) ((hmem_pts _).mp hq2)
          ((hmem_set _).mp h3) ((hmem_set _).mp h4)
      · obtain ⟨hq2, hq1, _⟩ := (mem_tailPairs_or_swap hpts_nodup).mp (Or.inl htp)
        exact edgeToSquare_isSquare hx hy hj ((hmem_pts _).mp hq1) ((hmem_pts _).mp hq2)
          ((hmem_set _).mp h3) ((hmem_set _).mp h4)
  rw [hset_eq, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnodup_all]

/-! ### Sample Input Proofs (via Spec Uniqueness + `Day03.Proof`) -/

theorem part1_sample : solvePart1 (Day03.parse Day03.sampleInputPart1) = 5 := by
  have h1 := part1_correct (Day03.parse Day03.sampleInputPart1)
  have h2 := Day03.part1_correct (Day03.parse Day03.sampleInputPart1)
  unfold Day03.specPart1 at h1 h2
  rw [← h1, h2, Day03.part1_sample]

theorem part2_sample : solvePart2 (Day03.parse Day03.sampleInputPart2) = 5 := by
  have h1 := part2_correct (Day03.parse Day03.sampleInputPart2)
  have h2 := Day03.part2_correct (Day03.parse Day03.sampleInputPart2)
  unfold Day03.specPart2 at h1 h2
  rw [← h1, h2, Day03.part2_sample]

/-! ### Worst-Case Lower Bounds on the $k \times k$ Grid -/

private theorem mem_grid_iff (k : Nat) (p : Nat × Nat) :
    p ∈ grid k ↔ p.1 < k ∧ p.2 < k := by
  rcases p with ⟨x, y⟩
  simp only [grid, List.mem_flatMap, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨y', hy', x', hx', rfl, rfl⟩
    exact ⟨hx', hy'⟩
  · rintro ⟨hx, hy⟩
    exact ⟨y, hy, x, hx, rfl, rfl⟩

private theorem grid_nodup (k : Nat) : (grid k).Nodup := by
  rw [grid, List.nodup_flatMap]
  refine ⟨?_, ?_⟩
  · intro y _
    exact List.nodup_range.map (fun _ _ h => (Prod.mk.inj h).1)
  · exact List.nodup_range.imp fun {a b} hab => by
      intro p hp1 hp2
      simp only [List.mem_map] at hp1 hp2
      obtain ⟨_, _, rfl⟩ := hp1
      obtain ⟨_, _, hEq⟩ := hp2
      exact hab (Prod.mk.inj hEq).2.symm

private theorem grid_length (k : Nat) : (grid k).length = k * k := by
  simp [grid, List.length_flatMap, List.sum_replicate]

private theorem grid_hashSet_size (k : Nat) :
    (Std.HashSet.ofList (grid k)).size = k * k := by
  rw [← hashSet_toList_length]
  have hperm : (Std.HashSet.ofList (grid k)).toList.Perm (grid k) := by
    rw [List.perm_ext_iff_of_nodup (nodup_hashSet_toList _) (grid_nodup k)]
    intro p
    rw [Std.HashSet.mem_toList, mem_hashSet_ofList_iff]
  rw [hperm.length_eq, grid_length]

private theorem sum_sq_range (k : Nat) :
    6 * ((List.range k).map fun m => m * m).sum = (k - 1) * k * (2 * k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    cases k with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel] at ih ⊢
      have hmul : 6 * (((List.range (m + 1)).map fun x => x * x).sum + (m + 1) * (m + 1)) =
          6 * ((List.range (m + 1)).map fun x => x * x).sum + 6 * ((m + 1) * (m + 1)) := by ring
      rw [hmul, ih]
      zify [show 1 ≤ 2 * (m + 1) by omega, show 1 ≤ 2 * (m + 2) by omega]
      ring

private theorem sum_weighted_sq_range (k : Nat) :
    12 * ((List.range k).map fun m => (k - m) * (m * m)).sum = (k * k) * (k * k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    have hstep :
        ((List.range k).map fun m => (k + 1 - m) * (m * m)).sum =
          ((List.range k).map fun m => (k - m) * (m * m)).sum +
          ((List.range k).map fun m => m * m).sum := by
      rw [← sum_add_map]
      congr 1; apply List.map_congr_left
      intro m hm
      rw [List.mem_range] at hm
      have : k + 1 - m = (k - m) + 1 := by omega
      rw [this, Nat.add_mul, one_mul]
    rw [hstep]
    have hsum_succ : ((List.range k).map fun m => m * m).sum + (k + 1 - k) * (k * k) =
        ((List.range (k + 1)).map fun m => m * m).sum := by
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      simp
    have hrew : 12 * (((List.range k).map fun m => (k - m) * (m * m)).sum +
        ((List.range k).map fun m => m * m).sum + (k + 1 - k) * (k * k)) =
        12 * ((List.range k).map fun m => (k - m) * (m * m)).sum +
        2 * (6 * ((List.range (k + 1)).map fun m => m * m).sum) := by
      rw [← hsum_succ]; ring
    rw [hrew, ih, sum_sq_range (k + 1)]
    cases k with
    | zero => simp
    | succ m =>
      have hge1 : 1 ≤ (m + 1) * (m + 1) := by nlinarith
      have hge2 : 1 ≤ (m + 2) * (m + 2) := by nlinarith
      have hge3 : 1 ≤ 2 * (m + 2) := by omega
      simp only [Nat.add_sub_cancel]
      zify [hge1, hge2, hge3]
      ring

theorem part1_grid_lower : ∀ k : Nat,
    (Std.HashSet.ofList (grid k)).size = k * k ∧
    6 * solvePart1 (grid k) = (k - 1) * k * (2 * k - 1) := by
  intro k
  refine ⟨grid_hashSet_size k, ?_⟩
  have hspec := part1_correct (grid k)
  unfold Day03.specPart1 at hspec
  rw [← hspec]
  -- Enumerate all axis-aligned squares in `grid k` by `m = k - d ∈ {1, ..., k - 1}` (equivalently `m ∈ range k`).
  let sqGrid1 : List ((Nat × Nat) × (Nat × Nat)) :=
    (List.range k).flatMap fun m =>
      (List.range m).flatMap fun x =>
        (List.range m).map fun y =>
          ((x, y), (x + (k - m), y + (k - m)))
  have hlen : sqGrid1.length = ((List.range k).map fun m => m * m).sum := by
    simp [sqGrid1, List.length_flatMap, List.sum_replicate]
  have hnodup : sqGrid1.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro m hm
      rw [List.mem_range] at hm
      rw [List.nodup_flatMap]
      refine ⟨?_, ?_⟩
      · intro x _
        exact List.nodup_range.map (fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).1).2)
      · exact List.nodup_range.imp fun {a b} hab => by
          intro p hp1 hp2
          simp only [List.mem_map] at hp1 hp2
          obtain ⟨_, _, rfl⟩ := hp1
          obtain ⟨_, _, hEq⟩ := hp2
          exact hab (Prod.mk.inj (Prod.mk.inj hEq).1).1.symm
    · exact List.nodup_range.imp_of_mem fun {m1 m2} hm1 hm2 hne => by
        rw [List.mem_range] at hm1 hm2
        intro p hp1 hp2
        simp only [List.mem_flatMap, List.mem_map] at hp1 hp2
        obtain ⟨x1, _, y1, _, rfl⟩ := hp1
        obtain ⟨x2, _, y2, _, hEq⟩ := hp2
        simp only [Prod.mk.injEq] at hEq
        omega
  have hset_eq :
      { ((x1, y1), (x2, y2)) : (Nat × Nat) × (Nat × Nat) |
        x2 > x1 ∧ y2 > y1 ∧ x2 - x1 = y2 - y1 ∧
        (x1, y1) ∈ grid k ∧ (x2, y2) ∈ grid k ∧ (x1, y2) ∈ grid k ∧ (x2, y1) ∈ grid k } =
      (sqGrid1.toFinset : Set ((Nat × Nat) × (Nat × Nat))) := by
    ext ⟨⟨x1, y1⟩, ⟨x2, y2⟩⟩
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset, sqGrid1, List.mem_flatMap,
      List.mem_map, List.mem_range, mem_grid_iff, Prod.mk.injEq]
    constructor
    · rintro ⟨hx, hy, hdiff, ⟨hx1, hy1⟩, ⟨hx2, hy2⟩, _, _⟩
      refine ⟨k - (x2 - x1), by omega, x1, by omega, y1, by omega, ⟨rfl, rfl⟩, by omega, by omega⟩
    · rintro ⟨m, hm, x, hx, y, hy, ⟨rfl, rfl⟩, rfl, rfl⟩
      exact ⟨by omega, by omega, by omega, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
        ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  rw [hset_eq, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnodup, hlen, sum_sq_range]

theorem part2_grid_lower : ∀ k : Nat,
    (Std.HashSet.ofList (grid k)).size = k * k ∧
    12 * solvePart2 (grid k) = (k * k) * (k * k - 1) := by
  intro k
  refine ⟨grid_hashSet_size k, ?_⟩
  have hspec := part2_correct (grid k)
  unfold Day03.specPart2 at hspec
  rw [← hspec]
  -- Parameterize all canonical squares in `grid k` by:
  -- `m = k - (i + j) ∈ {0, ..., k - 1}` (bounding box slack),
  -- `j ∈ {0, ..., k - m - 1}` (so `i = k - m - j ≥ 1`),
  -- `dx ∈ {0, ..., m - 1}` (with `x = j + dx`, so `j ≤ x` and `x + i < k`),
  -- `y ∈ {0, ..., m - 1}` (so `y + i + j < k`).
  let sqGrid2 : List (Finset (Nat × Nat)) :=
    (List.range k).flatMap fun m =>
      (List.range (k - m)).flatMap fun j =>
        (List.range m).flatMap fun dx =>
          (List.range m).map fun y =>
            edgeToSquare (j + dx, y) (j + dx + (k - m - j), y + j)
  have hlen : sqGrid2.length = ((List.range k).map fun m => (k - m) * (m * m)).sum := by
    simp [sqGrid2, List.length_flatMap, List.sum_replicate]
  have hnodup : sqGrid2.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro m hm
      rw [List.mem_range] at hm
      rw [List.nodup_flatMap]
      refine ⟨?_, ?_⟩
      · intro j hj
        rw [List.mem_range] at hj
        rw [List.nodup_flatMap]
        refine ⟨?_, ?_⟩
        · intro dx hdx
          rw [List.mem_range] at hdx
          apply List.nodup_range.map_on
          intro y1 hy1 y2 hy2 heq
          have hinj := edgeToSquare_inj (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) heq
          exact (Prod.mk.inj hinj.1).2
        · exact List.nodup_range.imp_of_mem fun {dx1 dx2} _ _ hne => by
            intro s hs1 hs2
            simp only [List.mem_map, List.mem_range] at hs1 hs2
            obtain ⟨y1, _, rfl⟩ := hs1
            obtain ⟨y2, _, heq⟩ := hs2
            have hinj := edgeToSquare_inj (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) heq.symm
            have hx := (Prod.mk.inj hinj.1).1
            omega
      · exact List.nodup_range.imp_of_mem fun {j1 j2} hj1 hj2 hne => by
          rw [List.mem_range] at hj1 hj2
          intro s hs1 hs2
          simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hs1 hs2
          obtain ⟨dx1, _, y1, _, rfl⟩ := hs1
          obtain ⟨dx2, _, y2, _, heq⟩ := hs2
          have hinj := edgeToSquare_inj (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) heq.symm
          have hy1 := (Prod.mk.inj hinj.1).2
          have hy2 := (Prod.mk.inj hinj.2).2
          omega
    · exact List.nodup_range.imp_of_mem fun {m1 m2} hm1 hm2 hne => by
        rw [List.mem_range] at hm1 hm2
        intro s hs1 hs2
        simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hs1 hs2
        obtain ⟨j1, hj1, dx1, _, y1, _, rfl⟩ := hs1
        obtain ⟨j2, hj2, dx2, _, y2, _, heq⟩ := hs2
        have hinj := edgeToSquare_inj (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) heq.symm
        have hx1 := (Prod.mk.inj hinj.1).1
        have hy1 := (Prod.mk.inj hinj.1).2
        have hx2 := (Prod.mk.inj hinj.2).1
        have hy2 := (Prod.mk.inj hinj.2).2
        omega
  have hset_eq :
      { s : Finset (Nat × Nat) |
        ∃ p1 p2 p3 p4 : Nat × Nat, ∃ lenSq : Int,
          lenSq ≥ 1 ∧ s = {p1, p2, p3, p4} ∧
          distSq p1 p2 = lenSq ∧ distSq p2 p3 = lenSq ∧
          distSq p3 p4 = lenSq ∧ distSq p4 p1 = lenSq ∧
          distSq p1 p3 = 2 * lenSq ∧ distSq p2 p4 = 2 * lenSq ∧
          p1 ∈ grid k ∧ p2 ∈ grid k ∧ p3 ∈ grid k ∧ p4 ∈ grid k } =
      (sqGrid2.toFinset : Set (Finset (Nat × Nat))) := by
    ext s
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset, sqGrid2, List.mem_flatMap,
      List.mem_map, List.mem_range]
    constructor
    · rintro ⟨p1, p2, p3, p4, lenSq, hlen, rfl, h12, h23, h34, h41, h13, h24, hp1, hp2, hp3, hp4⟩
      obtain ⟨q1, q2, hx, hy, hj, hsq⟩ :=
        exists_canonical_edge_of_isSquare hlen h12 h23 h34 h41 h13 h24
      have hmem_corner : ∀ q ∈ edgeToSquare q1 q2, q.1 < k ∧ q.2 < k := by
        intro q hq
        rw [hsq] at hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · exact (mem_grid_iff k _).mp hp1
        · exact (mem_grid_iff k _).mp hp2
        · exact (mem_grid_iff k _).mp hp3
        · exact (mem_grid_iff k _).mp hp4
      have hq1 := hmem_corner q1 (by simp [edgeToSquare])
      have hq2 := hmem_corner q2 (by simp [edgeToSquare])
      have hq3 := hmem_corner (q2.1 - (q2.2 - q1.2), q2.2 + (q2.1 - q1.1)) (by simp [edgeToSquare])
      set i := q2.1 - q1.1
      set j := q2.2 - q1.2
      have hsum_lt : i + j < k := by dsimp only at hq3; omega
      refine ⟨k - (i + j), by omega, j, by omega, q1.1 - j, by omega, q1.2, by omega, ?_⟩
      have heq1 : (j + (q1.1 - j), q1.2) = q1 := Prod.ext (by omega) rfl
      have heq2 : (j + (q1.1 - j) + (k - (k - (i + j)) - j), q1.2 + j) = q2 :=
        Prod.ext (by omega) (by omega)
      rw [heq1, heq2, hsq]
    · rintro ⟨m, hm, j, hj, dx, hdx, y, hy, rfl⟩
      apply edgeToSquare_isSquare (by omega) (by omega) (by omega)
      · exact (mem_grid_iff k _).mpr ⟨by omega, by omega⟩
      · exact (mem_grid_iff k _).mpr ⟨by omega, by omega⟩
      · exact (mem_grid_iff k _).mpr ⟨by omega, by omega⟩
      · exact (mem_grid_iff k _).mpr ⟨by omega, by omega⟩
  rw [hset_eq, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnodup, hlen, sum_weighted_sq_range]

/-! ### Asymptotic Big-$O$ and Big-$\Theta$ Runtime Optimality -/

private theorem solvePart1_mono {trees₁ trees₂ : List (Nat × Nat)}
    (hsub : ∀ p ∈ trees₁, p ∈ trees₂) :
    solvePart1 trees₁ ≤ solvePart1 trees₂ := by
  have h1 := part1_correct trees₁
  have h2 := part1_correct trees₂
  unfold Day03.specPart1 at h1 h2
  rw [← h1, ← h2]
  apply Set.ncard_le_ncard
  · rintro ⟨⟨x1, y1⟩, ⟨x2, y2⟩⟩ ⟨hx, hy, hd, h11, h22, h12, h21⟩
    exact ⟨hx, hy, hd, hsub _ h11, hsub _ h22, hsub _ h12, hsub _ h21⟩
  · apply (Finset.finite_toSet (trees₂.toFinset ×ˢ trees₂.toFinset)).subset
    rintro ⟨⟨x1, y1⟩, ⟨x2, y2⟩⟩ ⟨_, _, _, h11, h22, _, _⟩
    simp only [Finset.mem_coe, Finset.mem_product, List.mem_toFinset]
    exact ⟨h11, h22⟩

private theorem solvePart2_mono {trees₁ trees₂ : List (Nat × Nat)}
    (hsub : ∀ p ∈ trees₁, p ∈ trees₂) :
    solvePart2 trees₁ ≤ solvePart2 trees₂ := by
  have h1 := part2_correct trees₁
  have h2 := part2_correct trees₂
  unfold Day03.specPart2 at h1 h2
  rw [← h1, ← h2]
  apply Set.ncard_le_ncard
  · rintro s ⟨p1, p2, p3, p4, lenSq, hlen, rfl, h12, h23, h34, h41, h13, h24, hp1, hp2, hp3, hp4⟩
    exact ⟨p1, p2, p3, p4, lenSq, hlen, rfl, h12, h23, h34, h41, h13, h24,
      hsub _ hp1, hsub _ hp2, hsub _ hp3, hsub _ hp4⟩
  · apply (Finset.finite_toSet trees₂.toFinset.powerset).subset
    rintro s ⟨p1, p2, p3, p4, _, _, rfl, _, _, _, _, _, _, hp1, hp2, hp3, hp4⟩
    simp only [Finset.mem_coe, Finset.mem_powerset]
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> exact List.mem_toFinset.mpr ‹_›

/-- An input of exact distinct size `n` obtained by padding `grid (Nat.sqrt n)` with
    `n - (Nat.sqrt n)²` points on distinct new rows `y ≥ Nat.sqrt n`. -/
private def paddedGrid (n : Nat) : List (Nat × Nat) :=
  let k := Nat.sqrt n
  grid k ++ (List.range (n - k * k)).map fun i => (0, k + i)

private theorem mem_paddedGrid_of_mem_grid (n : Nat) {p : Nat × Nat}
    (hp : p ∈ grid (Nat.sqrt n)) : p ∈ paddedGrid n :=
  List.mem_append_left _ hp

private theorem paddedGrid_nodup (n : Nat) : (paddedGrid n).Nodup := by
  unfold paddedGrid
  rw [List.nodup_append]
  refine ⟨grid_nodup _, ?_, ?_⟩
  · exact List.nodup_range.map (fun a b hab => by simp only [Prod.mk.injEq] at hab; omega)
  · intro a ha b hb heq
    subst heq
    have hlt := ((mem_grid_iff (Nat.sqrt n) a).mp ha).2
    simp only [List.mem_map, List.mem_range] at hb
    obtain ⟨i, _, hi⟩ := hb
    have hy : a.2 = Nat.sqrt n + i := by rw [← hi]
    omega

private theorem paddedGrid_size (n : Nat) :
    (Std.HashSet.ofList (paddedGrid n)).size = n := by
  rw [← hashSet_toList_length]
  have hperm : (Std.HashSet.ofList (paddedGrid n)).toList.Perm (paddedGrid n) := by
    rw [List.perm_ext_iff_of_nodup (nodup_hashSet_toList _) (paddedGrid_nodup n)]
    intro p
    rw [Std.HashSet.mem_toList, mem_hashSet_ofList_iff]
  rw [hperm.length_eq]
  unfold paddedGrid
  rw [List.length_append, grid_length, List.length_map, List.length_range]
  have hle : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
  omega

private theorem rpow_three_halves (n : Nat) :
    (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) * Real.sqrt n := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
  rw [h1, Real.rpow_add' hn (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow]

private theorem nat_sqrt_le_real_sqrt (n : Nat) :
    (Nat.sqrt n : ℝ) ≤ Real.sqrt n := by
  rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
  exact_mod_cast Nat.sqrt_le n

private theorem real_sqrt_div_two_le_nat_sqrt {n : Nat} (hn : 4 ≤ n) :
    Real.sqrt n / 2 ≤ (Nat.sqrt n : ℝ) := by
  have hk2 : 2 ≤ Nat.sqrt n := by
    rw [Nat.le_sqrt]; omega
  have hlt : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
  have hle : n ≤ 4 * (Nat.sqrt n * Nat.sqrt n) := by nlinarith
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2), Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have hleR : (n : ℝ) ≤ 4 * ((Nat.sqrt n : ℝ) * (Nat.sqrt n : ℝ)) := by exact_mod_cast hle
  linarith

private theorem maxStepsPart1_nonneg (n : Nat) : 0 ≤ maxStepsPart1 n := by
  unfold maxStepsPart1
  apply Real.sSup_nonneg
  rintro x ⟨trees, _, rfl⟩
  exact Nat.cast_nonneg _

private theorem maxStepsPart1_le (n : Nat) :
    maxStepsPart1 n ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) := by
  unfold maxStepsPart1
  apply csSup_le
  · exact ⟨(stepsPart1 (paddedGrid n) : ℝ), paddedGrid n, paddedGrid_size n, rfl⟩
  · rintro x ⟨trees, hsz, rfl⟩
    have hnat : 2 * stepsPart1 trees ≤ n * Nat.sqrt n := by
      have := part1_steps_upper trees
      simpa [hsz] using this
    have hR : 2 * (stepsPart1 trees : ℝ) ≤ (n : ℝ) * (Nat.sqrt n : ℝ) := by exact_mod_cast hnat
    rw [rpow_three_halves]
    have hmul := mul_le_mul_of_nonneg_left (nat_sqrt_le_real_sqrt n) (Nat.cast_nonneg n)
    linarith

private theorem maxSquaresPart1_nonneg (n : Nat) : 0 ≤ maxSquaresPart1 n := by
  unfold maxSquaresPart1
  apply Real.sSup_nonneg
  rintro x ⟨trees, _, rfl⟩
  exact Nat.cast_nonneg _

private theorem maxSquaresPart1_le_two_maxStepsPart1 (n : Nat) :
    maxSquaresPart1 n ≤ 2 * maxStepsPart1 n := by
  have hbdd : BddAbove { (stepsPart1 trees : ℝ) |
      (trees : List (Nat × Nat)) (_ : (Std.HashSet.ofList trees).size = n) } := by
    refine ⟨(n * Nat.sqrt n : Nat), ?_⟩
    rintro x ⟨trees, hsz, rfl⟩
    have h := part1_steps_upper trees
    have h' : 2 * stepsPart1 trees ≤ n * Nat.sqrt n := by simpa [hsz] using h
    exact_mod_cast (by omega : stepsPart1 trees ≤ n * Nat.sqrt n)
  unfold maxSquaresPart1
  apply csSup_le
  · exact ⟨(solvePart1 (paddedGrid n) : ℝ), paddedGrid n, paddedGrid_size n, rfl⟩
  · rintro x ⟨trees, hsz, rfl⟩
    have h1 : (solvePart1 trees : ℝ) ≤ 2 * (stepsPart1 trees : ℝ) := by
      exact_mod_cast solvePart1_le_two_stepsPart1 trees
    have h2 : (stepsPart1 trees : ℝ) ≤ maxStepsPart1 n :=
      le_csSup hbdd ⟨trees, hsz, rfl⟩
    linarith

theorem part1_steps_isBigO :
    maxStepsPart1 =O[atTop] (fun n : Nat => (n : ℝ) ^ (3 / 2 : ℝ)) := by
  refine IsBigO.of_bound (1 / 2) (Filter.eventually_atTop.mpr ⟨0, fun n _ => ?_⟩)
  rw [Real.norm_of_nonneg (maxStepsPart1_nonneg n),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  exact maxStepsPart1_le n

theorem part1_squares_isTheta :
    maxSquaresPart1 =Θ[atTop] (fun n : Nat => (n : ℝ) ^ (3 / 2 : ℝ)) := by
  have hbdd : ∀ n, BddAbove { (solvePart1 trees : ℝ) |
      (trees : List (Nat × Nat)) (_ : (Std.HashSet.ofList trees).size = n) } := by
    intro n
    refine ⟨(n * Nat.sqrt n : Nat), ?_⟩
    rintro x ⟨trees, hsz, rfl⟩
    have h1 := solvePart1_le_two_stepsPart1 trees
    have h2 : 2 * stepsPart1 trees ≤ n * Nat.sqrt n := by simpa [hsz] using part1_steps_upper trees
    exact_mod_cast (by omega : solvePart1 trees ≤ n * Nat.sqrt n)
  constructor
  · refine IsBigO.of_bound 1 (Filter.eventually_atTop.mpr ⟨0, fun n _ => ?_⟩)
    rw [Real.norm_of_nonneg (maxSquaresPart1_nonneg n),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _), one_mul]
    have h1 := maxSquaresPart1_le_two_maxStepsPart1 n
    have h2 := maxStepsPart1_le n
    linarith
  · refine IsBigO.of_bound 96 (Filter.eventually_atTop.mpr ⟨4, fun n hn => ?_⟩)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _),
      Real.norm_of_nonneg (maxSquaresPart1_nonneg n)]
    set k := Nat.sqrt n
    have hk2 : 2 ≤ k := by rw [Nat.le_sqrt]; omega
    have hgrid := (part1_grid_lower k).2
    have hmono : solvePart1 (grid k) ≤ solvePart1 (paddedGrid n) :=
      solvePart1_mono (fun p hp => mem_paddedGrid_of_mem_grid n hp)
    have h12 : k ^ 3 ≤ 12 * solvePart1 (paddedGrid n) := by
      have hk_ge : k ^ 3 ≤ 2 * ((k - 1) * k * (2 * k - 1)) := by
        have hkm1 : k ≤ 2 * (k - 1) := by omega
        have h2km1 : k ≤ 2 * k - 1 := by omega
        have hprod : k * k ≤ 2 * (k - 1) * (2 * k - 1) := Nat.mul_le_mul hkm1 h2km1
        have hprod2 := Nat.mul_le_mul_right k hprod
        calc k ^ 3 = k * k * k := by ring
          _ ≤ 2 * (k - 1) * (2 * k - 1) * k := hprod2
          _ = 2 * ((k - 1) * k * (2 * k - 1)) := by ring
      omega
    have hsup : (solvePart1 (paddedGrid n) : ℝ) ≤ maxSquaresPart1 n :=
      le_csSup (hbdd n) ⟨paddedGrid n, paddedGrid_size n, rfl⟩
    have h12R : ((k : ℝ)) ^ 3 ≤ 12 * (solvePart1 (paddedGrid n) : ℝ) := by exact_mod_cast h12
    have hsqrt : Real.sqrt n / 2 ≤ (k : ℝ) := real_sqrt_div_two_le_nat_sqrt hn
    have h3 : (Real.sqrt n / 2) ^ 3 ≤ ((k : ℝ)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hsqrt 3
    have hsq : (Real.sqrt n) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
    have hcube : (Real.sqrt n / 2) ^ 3 = (1 / 8 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) := by
      rw [rpow_three_halves]
      have : (Real.sqrt n) ^ 3 = (Real.sqrt n) ^ 2 * Real.sqrt n := by ring
      calc (Real.sqrt n / 2) ^ 3 = (1 / 8 : ℝ) * (Real.sqrt n) ^ 3 := by ring
        _ = (1 / 8 : ℝ) * ((Real.sqrt n) ^ 2 * Real.sqrt n) := by rw [this]
        _ = (1 / 8 : ℝ) * ((n : ℝ) * Real.sqrt n) := by rw [hsq]
    linarith

theorem part1_steps_isTheta :
    maxStepsPart1 =Θ[atTop] (fun n : Nat => (n : ℝ) ^ (3 / 2 : ℝ)) := by
  refine ⟨part1_steps_isBigO, ?_⟩
  have hsq : maxSquaresPart1 =O[atTop] maxStepsPart1 := by
    refine IsBigO.of_bound 2 (Filter.eventually_atTop.mpr ⟨0, fun n _ => ?_⟩)
    rw [Real.norm_of_nonneg (maxSquaresPart1_nonneg n),
      Real.norm_of_nonneg (maxStepsPart1_nonneg n)]
    exact maxSquaresPart1_le_two_maxStepsPart1 n
  exact part1_squares_isTheta.2.trans hsq

theorem part1_optimal : maxStepsPart1 =Θ[atTop] maxSquaresPart1 :=
  part1_steps_isTheta.trans part1_squares_isTheta.symm

private theorem maxStepsPart2_nonneg (n : Nat) : 0 ≤ maxStepsPart2 n := by
  unfold maxStepsPart2
  apply Real.sSup_nonneg
  rintro x ⟨trees, _, rfl⟩
  exact Nat.cast_nonneg _

private theorem maxStepsPart2_le (n : Nat) :
    maxStepsPart2 n ≤ (1 / 2 : ℝ) * (n : ℝ) ^ 2 := by
  unfold maxStepsPart2
  apply csSup_le
  · exact ⟨(stepsPart2 (paddedGrid n) : ℝ), paddedGrid n, paddedGrid_size n, rfl⟩
  · rintro x ⟨trees, hsz, rfl⟩
    have hnat : 2 * stepsPart2 trees ≤ n * n := by
      have h := part2_steps_upper trees
      rw [hsz] at h
      have h1 : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
      omega
    have hR : 2 * (stepsPart2 trees : ℝ) ≤ (n : ℝ) * (n : ℝ) := by exact_mod_cast hnat
    linarith [sq (n : ℝ)]

private theorem maxSquaresPart2_nonneg (n : Nat) : 0 ≤ maxSquaresPart2 n := by
  unfold maxSquaresPart2
  apply Real.sSup_nonneg
  rintro x ⟨trees, _, rfl⟩
  exact Nat.cast_nonneg _

private theorem maxSquaresPart2_le_maxStepsPart2 (n : Nat) :
    maxSquaresPart2 n ≤ maxStepsPart2 n := by
  have hbdd : BddAbove { (stepsPart2 trees : ℝ) |
      (trees : List (Nat × Nat)) (_ : (Std.HashSet.ofList trees).size = n) } := by
    refine ⟨(n * (n - 1) / 2 : Nat), ?_⟩
    rintro x ⟨trees, hsz, rfl⟩
    have h := part2_steps_upper trees
    rw [hsz] at h
    exact_mod_cast h
  unfold maxSquaresPart2
  apply csSup_le
  · exact ⟨(solvePart2 (paddedGrid n) : ℝ), paddedGrid n, paddedGrid_size n, rfl⟩
  · rintro x ⟨trees, hsz, rfl⟩
    have h1 : (solvePart2 trees : ℝ) ≤ (stepsPart2 trees : ℝ) := by
      exact_mod_cast solvePart2_le_stepsPart2 trees
    have h2 : (stepsPart2 trees : ℝ) ≤ maxStepsPart2 n :=
      le_csSup hbdd ⟨trees, hsz, rfl⟩
    linarith

theorem part2_steps_isBigO :
    maxStepsPart2 =O[atTop] (fun n : Nat => (n : ℝ) ^ 2) := by
  refine IsBigO.of_bound (1 / 2) (Filter.eventually_atTop.mpr ⟨0, fun n _ => ?_⟩)
  rw [Real.norm_of_nonneg (maxStepsPart2_nonneg n),
    Real.norm_of_nonneg (sq_nonneg (n : ℝ))]
  exact maxStepsPart2_le n

theorem part2_squares_isTheta :
    maxSquaresPart2 =Θ[atTop] (fun n : Nat => (n : ℝ) ^ 2) := by
  have hbdd : ∀ n, BddAbove { (solvePart2 trees : ℝ) |
      (trees : List (Nat × Nat)) (_ : (Std.HashSet.ofList trees).size = n) } := by
    intro n
    refine ⟨(n * n : Nat), ?_⟩
    rintro x ⟨trees, hsz, rfl⟩
    have h1 := solvePart2_le_stepsPart2 trees
    have h2 := part2_steps_upper trees
    rw [hsz] at h2
    have h3 : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
    exact_mod_cast (by omega : solvePart2 trees ≤ n * n)
  constructor
  · refine IsBigO.of_bound (1 / 2) (Filter.eventually_atTop.mpr ⟨0, fun n _ => ?_⟩)
    rw [Real.norm_of_nonneg (maxSquaresPart2_nonneg n),
      Real.norm_of_nonneg (sq_nonneg (n : ℝ))]
    exact (maxSquaresPart2_le_maxStepsPart2 n).trans (maxStepsPart2_le n)
  · refine IsBigO.of_bound 384 (Filter.eventually_atTop.mpr ⟨4, fun n hn => ?_⟩)
    rw [Real.norm_of_nonneg (sq_nonneg (n : ℝ)),
      Real.norm_of_nonneg (maxSquaresPart2_nonneg n)]
    set k := Nat.sqrt n
    have hk2 : 2 ≤ k := by rw [Nat.le_sqrt]; omega
    have hlt : n < (k + 1) * (k + 1) := Nat.lt_succ_sqrt n
    have hn_le : n ≤ 4 * (k * k) := by nlinarith
    have hgrid := (part2_grid_lower k).2
    have hmono : solvePart2 (grid k) ≤ solvePart2 (paddedGrid n) :=
      solvePart2_mono (fun p hp => mem_paddedGrid_of_mem_grid n hp)
    have h24 : (k * k) * (k * k) ≤ 24 * solvePart2 (paddedGrid n) := by
      have hk4 : 4 ≤ k * k := by nlinarith
      have hsub : k * k ≤ 2 * (k * k - 1) := by omega
      have hmul : (k * k) * (k * k) ≤ (k * k) * (2 * (k * k - 1)) := Nat.mul_le_mul_left (k * k) hsub
      have hmul2 : (k * k) * (2 * (k * k - 1)) = 2 * ((k * k) * (k * k - 1)) := by ring
      omega
    have h384 : n * n ≤ 384 * solvePart2 (paddedGrid n) := by
      have hnn : n * n ≤ (4 * (k * k)) * (4 * (k * k)) := Nat.mul_le_mul hn_le hn_le
      nlinarith
    have hsup : (solvePart2 (paddedGrid n) : ℝ) ≤ maxSquaresPart2 n :=
      le_csSup (hbdd n) ⟨paddedGrid n, paddedGrid_size n, rfl⟩
    have h384R : (n : ℝ) * (n : ℝ) ≤ 384 * (solvePart2 (paddedGrid n) : ℝ) := by exact_mod_cast h384
    linarith [sq (n : ℝ)]

theorem part2_steps_isTheta :
    maxStepsPart2 =Θ[atTop] (fun n : Nat => (n : ℝ) ^ 2) := by
  refine ⟨part2_steps_isBigO, ?_⟩
  have hsq : maxSquaresPart2 =O[atTop] maxStepsPart2 := by
    refine IsBigO.of_bound 1 (Filter.eventually_atTop.mpr ⟨0, fun n _ => ?_⟩)
    rw [Real.norm_of_nonneg (maxSquaresPart2_nonneg n),
      Real.norm_of_nonneg (maxStepsPart2_nonneg n), one_mul]
    exact maxSquaresPart2_le_maxStepsPart2 n
  exact part2_squares_isTheta.2.trans hsq

theorem part2_optimal : maxStepsPart2 =Θ[atTop] maxSquaresPart2 :=
  part2_steps_isTheta.trans part2_squares_isTheta.symm

/-! ### Top-Level Correctness & Optimality Bundle -/

theorem correctness : Correctness where
  part1_correct := Gen.part1_correct
  part2_correct := Gen.part2_correct
  part1_sample := Gen.part1_sample
  part2_sample := Gen.part2_sample
  part1_steps_upper := Gen.part1_steps_upper
  part1_grid_lower := Gen.part1_grid_lower
  part1_steps_isBigO := Gen.part1_steps_isBigO
  part1_steps_isTheta := Gen.part1_steps_isTheta
  part1_squares_isTheta := Gen.part1_squares_isTheta
  part1_optimal := Gen.part1_optimal
  part2_steps_upper := Gen.part2_steps_upper
  part2_grid_lower := Gen.part2_grid_lower
  part2_steps_isBigO := Gen.part2_steps_isBigO
  part2_steps_isTheta := Gen.part2_steps_isTheta
  part2_squares_isTheta := Gen.part2_squares_isTheta
  part2_optimal := Gen.part2_optimal

end AdventOfCode2026.Day03.Gen
