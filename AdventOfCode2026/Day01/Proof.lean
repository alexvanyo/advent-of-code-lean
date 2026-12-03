import Mathlib.Tactic
import Std.Data.String.ToNat
import Init.Data.String.Lemmas.Pattern.TakeDrop.Pred
import AdventOfCode2026.Day01.Solution

/-!
# Day 01 — Machine-Checked Proofs

Generated / filled in to prove `Correctness` from `Solution.lean` without `sorry`,
`native_decide`, or custom axioms.
-/

namespace AdventOfCode2026.Day01

/-! ### Part 1 Correctness Proof -/

private theorem findSomeRev?_zip_map (l : List Nat) (f : Nat → Nat) (k : Nat) :
    (l.zip (l.map f)).findSomeRev? (fun p => if (p.1 == k) = true then some p.2 else none) =
      if k ∈ l then some (f k) else none := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.findSomeRev?_eq_findSome?_reverse] at ih ⊢
    simp only [List.map_cons, List.zip_cons_cons, List.reverse_cons, List.findSome?_append,
      List.findSome?_cons, List.findSome?_nil, ih, List.mem_cons]
    by_cases hxs : k ∈ xs
    · simp [hxs]
    · by_cases hxk : k = x
      · subst hxk
        simp [hxs]
      · simp [hxs, hxk, Ne.symm hxk]

private theorem getElem?_ofList_zip_map (xs : List Nat) (f : Nat → Nat) (k : Nat) :
    (Std.HashMap.ofList (xs.zip (xs.map f)))[k]? = if k ∈ xs then some (f k) else none := by
  cases xs with
  | nil =>
    simp [Std.HashMap.ofList_nil]
  | cons x tl =>
    simp only [List.map_cons, List.zip_cons_cons, Std.HashMap.ofList_cons,
      Std.HashMap.getElem?_insertMany_list, findSomeRev?_zip_map, Std.HashMap.getElem?_insert,
      Std.HashMap.getElem?_empty, List.mem_cons]
    by_cases htl : k ∈ tl
    · simp [htl]
    · by_cases hkx : k = x
      · subst hkx
        simp [htl]
      · simp [htl, hkx, Ne.symm hkx]

theorem part1_correct : ∀ xs : List Nat, hasAtLeastThreeDistinct xs → specPart1 xs (solvePart1 xs) := by
  intro xs hthree
  unfold solvePart1
  dsimp only
  set map : Std.HashMap Nat Nat := Std.HashMap.ofList (xs.zip (xs.map xs.count))
  set sortedEntries := map.iter.toList.mergeSort (fun ⟨_, count1⟩ ⟨_, count2⟩ => count1 ≤ count2)
  set revEntries := sortedEntries.reverse

  have hiter : map.iter.toList = map.toList := Std.HashMap.toList_iter
  have hperm_sorted : sortedEntries.Perm map.toList := by
    rw [← hiter]
    exact List.mergeSort_perm _ _
  have hperm : revEntries.Perm map.toList :=
    (List.reverse_perm sortedEntries).trans hperm_sorted

  have hmem : ∀ (k c : Nat), (k, c) ∈ revEntries ↔ k ∈ xs ∧ c = xs.count k := by
    intro k c
    rw [hperm.mem_iff, Std.HashMap.mem_toList_iff_getElem?_eq_some, getElem?_ofList_zip_map]
    by_cases hk : k ∈ xs
    · simp [hk, eq_comm]
    · simp [hk]

  have hnodup_map : (map.toList.map Prod.fst).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact Std.HashMap.distinct_keys_toList.imp (fun {a b} h hab => by simp [hab] at h)

  have hnodup : (revEntries.map Prod.fst).Nodup :=
    (hperm.map Prod.fst).nodup_iff.mpr hnodup_map

  have hpair_sorted : sortedEntries.Pairwise (fun a b => a.2 ≤ b.2) := by
    have h := List.pairwise_mergeSort
      (le := fun (a b : Nat × Nat) => decide (a.2 ≤ b.2))
      (l := map.iter.toList)
      (trans := fun a b c hab hbc => by
        simp only [decide_eq_true_eq] at hab hbc ⊢
        exact Nat.le_trans hab hbc)
      (total := fun a b => by
        simpa [decide_eq_true_eq] using Nat.le_total a.2 b.2)
    exact h.imp (fun hab => by simpa [decide_eq_true_eq] using hab)

  have hpair : revEntries.Pairwise (fun a b => b.2 ≤ a.2) := by
    simpa [revEntries, List.pairwise_reverse] using hpair_sorted

  rcases hthree with ⟨a, b, c, ha, hb, hc, hab, hbc, hac⟩
  have hma : (a, xs.count a) ∈ revEntries := (hmem a (xs.count a)).mpr ⟨ha, rfl⟩
  have hmb : (b, xs.count b) ∈ revEntries := (hmem b (xs.count b)).mpr ⟨hb, rfl⟩
  have hmc : (c, xs.count c) ∈ revEntries := (hmem c (xs.count c)).mpr ⟨hc, rfl⟩

  -- Destructure `revEntries`; fewer than 3 entries contradicts having 3 distinct elements.
  match hrev : revEntries with
  | [] =>
    rw [hrev] at hma
    exact False.elim (List.not_mem_nil hma)
  | [(k1, c1)] =>
    rw [hrev] at hma hmb
    simp only [List.mem_singleton, Prod.mk.injEq] at hma hmb
    omega
  | [(k1, c1), (k2, c2)] =>
    rw [hrev] at hma hmb hmc
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hma hmb hmc
    omega
  | (k1, c1) :: (k2, c2) :: (k3, c3) :: rest =>
    rw [hrev] at hmem hnodup hpair
    have hk1 : k1 ∈ xs ∧ c1 = xs.count k1 := (hmem k1 c1).mp (by simp)
    have hk2 : k2 ∈ xs ∧ c2 = xs.count k2 := (hmem k2 c2).mp (by simp)
    have hk3 : k3 ∈ xs ∧ c3 = xs.count k3 := (hmem k3 c3).mp (by simp)

    simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hnodup
    obtain ⟨⟨hk12, hk13, _⟩, ⟨hk23, _⟩, _⟩ := hnodup

    simp only [List.pairwise_cons] at hpair
    obtain ⟨hpair1, hpair2, hpair3, _⟩ := hpair

    refine ⟨k1, k2, k3, ?_, ?_, ?_, ?_⟩
    · refine ⟨hk1.1, by simp, ?_⟩
      intro y hy _
      have hmy : (y, xs.count y) ∈ (k1, c1) :: (k2, c2) :: (k3, c3) :: rest :=
        (hmem y (xs.count y)).mpr ⟨hy, rfl⟩
      rcases List.mem_cons.mp hmy with heq | htail
      · cases heq; exact le_rfl
      · simpa [hk1.2] using hpair1 (y, xs.count y) htail
    · refine ⟨hk2.1, by simp [Ne.symm hk12], ?_⟩
      intro y hy hne1
      have hny1 : y ≠ k1 := by simpa using hne1
      have hmy : (y, xs.count y) ∈ (k1, c1) :: (k2, c2) :: (k3, c3) :: rest :=
        (hmem y (xs.count y)).mpr ⟨hy, rfl⟩
      rcases List.mem_cons.mp hmy with heq | htail
      · cases heq; exact False.elim (hny1 rfl)
      · rcases List.mem_cons.mp htail with heq2 | htail2
        · cases heq2; exact le_rfl
        · simpa [hk2.2] using hpair2 (y, xs.count y) htail2
    · refine ⟨hk3.1, by simp [Ne.symm hk13, Ne.symm hk23], ?_⟩
      intro y hy hne12
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hne12
      obtain ⟨hny1, hny2⟩ := hne12
      have hmy : (y, xs.count y) ∈ (k1, c1) :: (k2, c2) :: (k3, c3) :: rest :=
        (hmem y (xs.count y)).mpr ⟨hy, rfl⟩
      rcases List.mem_cons.mp hmy with heq | htail
      · cases heq; exact False.elim (hny1 rfl)
      · rcases List.mem_cons.mp htail with heq2 | htail2
        · cases heq2; exact False.elim (hny2 rfl)
        · rcases List.mem_cons.mp htail2 with heq3 | htail3
          · cases heq3; exact le_rfl
          · simpa [hk3.2] using hpair3 (y, xs.count y) htail3
    · simp only [List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil, one_mul]

/-! ### Part 1 Sample Input Proof -/

private theorem list_dropWhile_eq_of_append {α : Type} (p : α → Bool) {a b w d : List α}
    (happ : a ++ b = w ++ d)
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

private theorem toList_eq_of_append_eq {t u w d : String} (h : t ++ u = w ++ d) :
    t.toList ++ u.toList = w.toList ++ d.toList := by
  have := congrArg String.toList h
  simpa only [String.toList_append] using this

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
    exact String.toList_injective
      (list_dropWhile_eq_of_append Char.isWhitespace (toList_eq_of_append_eq hsplit) ha hw hb hd_head)
  change ((s.toSlice.dropWhile Char.isWhitespace).dropEndWhile Char.isWhitespace).copy = d
  rw [← String.Slice.dropEndWhile_copy, hdrop, String.dropEndWhile_eq_dropEndWhile_toSlice]
  have hend : d.toSlice.endsWith Char.isWhitespace = false := by
    rw [String.Slice.endsWith_bool_eq_getLast?, String.copy_toSlice]
    exact hd_end
  rw [String.Slice.dropEndWhile_eq_self hend, String.copy_toSlice]

private theorem toNat?_of_digits (s : String) (n : Nat)
    (hne : s ≠ "")
    (hdig : ∀ c ∈ s.toList, c.isDigit = true)
    (hval : Nat.ofDigitChars 10 (s.toList.filter (fun x => x != '_')) 0 = n) :
    s.toNat? = some n := by
  rw [String.toNat?_eq_some_ofDigitChars (String.isNat_of_isDigit hne hdig), hval]

private theorem trim_toNat?_eq (s w d : String) (n : Nat)
    (hs : s = w ++ d)
    (hw : w.toList.all Char.isWhitespace = true)
    (hd_head : Option.any Char.isWhitespace d.toList.head? = false)
    (hd_end : Option.any Char.isWhitespace d.toList.getLast? = false)
    (hne : d ≠ "")
    (hdig : ∀ c ∈ d.toList, c.isDigit = true)
    (hval : Nat.ofDigitChars 10 (d.toList.filter (fun x => x != '_')) 0 = n) :
    s.trimAscii.toString.toNat? = some n := by
  rw [trimAscii_toString_eq s w d hs hw hd_head hd_end]
  exact toNat?_of_digits d n hne hdig hval

private def sampleList : List Nat :=
  [57, 57, 55, 57, 76, 78, 57, 45, 43, 78, 43, 76, 43, 78, 57, 45, 57, 76, 43, 43, 76]

/-- Bounded multi-step evaluator for `String.splitOnAux` that either finishes or yields the next state. -/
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
        · simp only [h3, ↓reduceIte]
          exact ih
        · simp only [h3]
          exact ih
      · simp only [h2]
        exact ih

private theorem splitOnAux_step_inr {fuel s sep b i j r out}
    (h : stepSplitOnAux fuel s sep b i j r = Sum.inr out) :
    String.splitOnAux s sep b i j r = out := by
  have hm := splitOnAux_eq_of_step (fuel := fuel) (s := s) (sep := sep) (b := b) (i := i) (j := j) (r := r)
  rw [h] at hm
  exact hm

set_option maxRecDepth 4000 in
private theorem splitOn_sampleInput :
    sampleInput.splitOn "\n" =
      ["57", "   57", "   55", "   57", "   76", "   78", "   57", "   45",
       "   43", "   78", "   43", "   76", "   43", "   78", "   57", "   45",
       "   57", "   76", "   43", "   43", "   76"] := by
  unfold sampleInput String.splitOn
  simp only [show ("\n" == "") = false by decide, Bool.false_eq_true, ↓reduceIte]
  exact splitOnAux_step_inr (fuel := 130) (by decide)

private theorem parse_sampleInput : parse sampleInput = sampleList := by
  unfold parse sampleList
  rw [splitOn_sampleInput]
  have h57_0 : ("57").trimAscii.toString.toNat? = some 57 :=
    trim_toNat?_eq "57" "" "57" 57 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h57 : ("   57").trimAscii.toString.toNat? = some 57 :=
    trim_toNat?_eq "   57" "   " "57" 57 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h55 : ("   55").trimAscii.toString.toNat? = some 55 :=
    trim_toNat?_eq "   55" "   " "55" 55 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h76 : ("   76").trimAscii.toString.toNat? = some 76 :=
    trim_toNat?_eq "   76" "   " "76" 76 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h78 : ("   78").trimAscii.toString.toNat? = some 78 :=
    trim_toNat?_eq "   78" "   " "78" 78 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h45 : ("   45").trimAscii.toString.toNat? = some 45 :=
    trim_toNat?_eq "   45" "   " "45" 45 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h43 : ("   43").trimAscii.toString.toNat? = some 43 :=
    trim_toNat?_eq "   43" "   " "43" 43 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  simp only [List.filterMap_cons, List.filterMap_nil, h57_0, h57, h55, h76, h78, h45, h43]

theorem part1_sample : solvePart1 (parse sampleInput) = 186276 := by
  rw [parse_sampleInput]
  have hthree : hasAtLeastThreeDistinct sampleList :=
    ⟨57, 43, 76, by decide, by decide, by decide, by decide, by decide, by decide⟩
  obtain ⟨first, second, third, h1, h2, h3, hres⟩ := part1_correct sampleList hthree
  have hfirst : first = 57 := by
    have hle := h1.2.2 57 (by decide) (by simp)
    have hmem := h1.1
    simp only [sampleList, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | rfl | (exfalso; revert hle; decide)
  subst hfirst
  have hsecond : second = 43 := by
    have hle := h2.2.2 43 (by decide) (by decide)
    have hmem := h2.1
    have hne := h2.2.1
    simp only [sampleList, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | rfl | (exfalso; revert hne; decide) | (exfalso; revert hle; decide)
  subst hsecond
  have hthird : third = 76 := by
    have hle := h3.2.2 76 (by decide) (by decide)
    have hmem := h3.1
    have hne := h3.2.1
    simp only [sampleList, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | rfl | (exfalso; revert hne; decide) | (exfalso; revert hle; decide)
  subst hthird
  simpa using hres

theorem part2_correct : ∀ xs : List Nat, hasAtLeastThreeDistinct xs → specPart2 xs (solvePart2 xs) := by
  intro xs hthree
  unfold solvePart2
  dsimp only
  set map : Std.HashMap Nat Nat := Std.HashMap.ofList (xs.zip (xs.map xs.count))
  set sortedEntries := map.iter.toList.mergeSort (fun ⟨_, count1⟩ ⟨_, count2⟩ => count1 ≤ count2)

  have hiter : map.iter.toList = map.toList := Std.HashMap.toList_iter
  have hperm : sortedEntries.Perm map.toList := by
    rw [← hiter]
    exact List.mergeSort_perm _ _

  have hmem : ∀ (k c : Nat), (k, c) ∈ sortedEntries ↔ k ∈ xs ∧ c = xs.count k := by
    intro k c
    rw [hperm.mem_iff, Std.HashMap.mem_toList_iff_getElem?_eq_some, getElem?_ofList_zip_map]
    by_cases hk : k ∈ xs
    · simp [hk, eq_comm]
    · simp [hk]

  have hnodup_map : (map.toList.map Prod.fst).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact Std.HashMap.distinct_keys_toList.imp (fun {a b} h hab => by simp [hab] at h)

  have hnodup : (sortedEntries.map Prod.fst).Nodup :=
    (hperm.map Prod.fst).nodup_iff.mpr hnodup_map

  have hpair : sortedEntries.Pairwise (fun a b => a.2 ≤ b.2) := by
    have h := List.pairwise_mergeSort
      (le := fun (a b : Nat × Nat) => decide (a.2 ≤ b.2))
      (l := map.iter.toList)
      (trans := fun a b c hab hbc => by
        simp only [decide_eq_true_eq] at hab hbc ⊢
        exact Nat.le_trans hab hbc)
      (total := fun a b => by
        simpa [decide_eq_true_eq] using Nat.le_total a.2 b.2)
    exact h.imp (fun hab => by simpa [decide_eq_true_eq] using hab)

  rcases hthree with ⟨a, b, c, ha, hb, hc, hab, hbc, hac⟩
  have hma : (a, xs.count a) ∈ sortedEntries := (hmem a (xs.count a)).mpr ⟨ha, rfl⟩
  have hmb : (b, xs.count b) ∈ sortedEntries := (hmem b (xs.count b)).mpr ⟨hb, rfl⟩
  have hmc : (c, xs.count c) ∈ sortedEntries := (hmem c (xs.count c)).mpr ⟨hc, rfl⟩

  match hsorted : sortedEntries with
  | [] =>
    rw [hsorted] at hma
    exact False.elim (List.not_mem_nil hma)
  | [(k1, c1)] =>
    rw [hsorted] at hma hmb
    simp only [List.mem_singleton, Prod.mk.injEq] at hma hmb
    omega
  | [(k1, c1), (k2, c2)] =>
    rw [hsorted] at hma hmb hmc
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hma hmb hmc
    omega
  | (k1, c1) :: (k2, c2) :: (k3, c3) :: rest =>
    rw [hsorted] at hmem hnodup hpair
    have hk1 : k1 ∈ xs ∧ c1 = xs.count k1 := (hmem k1 c1).mp (by simp)
    have hk2 : k2 ∈ xs ∧ c2 = xs.count k2 := (hmem k2 c2).mp (by simp)
    have hk3 : k3 ∈ xs ∧ c3 = xs.count k3 := (hmem k3 c3).mp (by simp)

    simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hnodup
    obtain ⟨⟨hk12, hk13, _⟩, ⟨hk23, _⟩, _⟩ := hnodup

    simp only [List.pairwise_cons] at hpair
    obtain ⟨hpair1, hpair2, hpair3, _⟩ := hpair

    refine ⟨k1, k2, k3, ?_, ?_, ?_, ?_⟩
    · refine ⟨hk1.1, by simp, ?_⟩
      intro y hy _
      have hmy : (y, xs.count y) ∈ (k1, c1) :: (k2, c2) :: (k3, c3) :: rest :=
        (hmem y (xs.count y)).mpr ⟨hy, rfl⟩
      rcases List.mem_cons.mp hmy with heq | htail
      · cases heq; exact le_rfl
      · simpa [hk1.2] using hpair1 (y, xs.count y) htail
    · refine ⟨hk2.1, by simp [Ne.symm hk12], ?_⟩
      intro y hy hne1
      have hny1 : y ≠ k1 := by simpa using hne1
      have hmy : (y, xs.count y) ∈ (k1, c1) :: (k2, c2) :: (k3, c3) :: rest :=
        (hmem y (xs.count y)).mpr ⟨hy, rfl⟩
      rcases List.mem_cons.mp hmy with heq | htail
      · cases heq; exact False.elim (hny1 rfl)
      · rcases List.mem_cons.mp htail with heq2 | htail2
        · cases heq2; exact le_rfl
        · simpa [hk2.2] using hpair2 (y, xs.count y) htail2
    · refine ⟨hk3.1, by simp [Ne.symm hk13, Ne.symm hk23], ?_⟩
      intro y hy hne12
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hne12
      obtain ⟨hny1, hny2⟩ := hne12
      have hmy : (y, xs.count y) ∈ (k1, c1) :: (k2, c2) :: (k3, c3) :: rest :=
        (hmem y (xs.count y)).mpr ⟨hy, rfl⟩
      rcases List.mem_cons.mp hmy with heq | htail
      · cases heq; exact False.elim (hny1 rfl)
      · rcases List.mem_cons.mp htail with heq2 | htail2
        · cases heq2; exact False.elim (hny2 rfl)
        · rcases List.mem_cons.mp htail2 with heq3 | htail3
          · cases heq3; exact le_rfl
          · simpa [hk3.2] using hpair3 (y, xs.count y) htail3
    · simp only [List.take_succ_cons, List.take_zero, List.foldl_cons, List.foldl_nil, one_mul]

theorem part2_sample : solvePart2 (parse sampleInput) = 193050 := by
  rw [parse_sampleInput]
  have hthree : hasAtLeastThreeDistinct sampleList :=
    ⟨55, 45, 78, by decide, by decide, by decide, by decide, by decide, by decide⟩
  obtain ⟨first, second, third, h1, h2, h3, hres⟩ := part2_correct sampleList hthree
  have hfirst : first = 55 := by
    have hge := h1.2.2 55 (by decide) (by simp)
    have hmem := h1.1
    simp only [sampleList, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | rfl | (exfalso; revert hge; decide)
  subst hfirst
  have hsecond : second = 45 := by
    have hge := h2.2.2 45 (by decide) (by decide)
    have hmem := h2.1
    have hne := h2.2.1
    simp only [sampleList, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | rfl | (exfalso; revert hne; decide) | (exfalso; revert hge; decide)
  subst hsecond
  have hthird : third = 78 := by
    have hge := h3.2.2 78 (by decide) (by decide)
    have hmem := h3.1
    have hne := h3.2.1
    simp only [sampleList, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | rfl | (exfalso; revert hne; decide) | (exfalso; revert hge; decide)
  subst hthird
  simpa using hres

theorem correctness : Correctness where
  part1_correct := Day01.part1_correct
  part2_correct := Day01.part2_correct
  part1_sample := Day01.part1_sample
  part2_sample := Day01.part2_sample

end AdventOfCode2026.Day01
