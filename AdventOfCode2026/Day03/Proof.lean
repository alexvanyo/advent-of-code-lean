import Mathlib.Tactic
import Init.Data.Range.Lemmas
import Init.Data.String.Lemmas.Pattern.TakeDrop.Pred
import AdventOfCode2026.Day03.Solution

/-!
# Day 03 — Machine-Checked Proofs

Generated / filled in to prove `Correctness` from `Solution.lean` without `sorry`,
`native_decide`, or custom axioms.
-/

namespace AdventOfCode2026.Day03

/-! ### Part 1 Correctness Proof -/

private theorem forIn_yield_add {α : Type} (l : List α) (f : α → Nat) (init : Nat) :
    (forIn l init (fun a s => (pure (ForInStep.yield (s + f a)) : Id _))).run =
      init + (l.map f).sum := by
  induction l generalizing init with
  | nil =>
    simp [forIn]
  | cons a l ih =>
    simp only [List.forIn_cons, List.map_cons, List.sum_cons]
    have h := ih (init + f a)
    dsimp only [bind, pure, Id.run] at h ⊢
    rw [h]
    omega

private theorem forIn_range_count (start stop : Nat) (p : Nat → Prop) [DecidablePred p] (init : Nat) :
    (forIn [start:stop] init (fun i s =>
      if p i then (pure (ForInStep.yield (s + 1)) : Id _)
      else (pure (ForInStep.yield s) : Id _))).run =
      init + ((List.range' start (stop - start) 1).filter (fun i => decide (p i))).length := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hstep : [start:stop].step = 1 := rfl
  have hstart : [start:stop].start = start := rfl
  have hsize : [start:stop].size = stop - start := by
    simp [Std.Legacy.Range.size]
  rw [hstart, hsize, hstep]
  have hfun : (fun i s =>
      if p i then (pure (ForInStep.yield (s + 1)) : Id _)
      else (pure (ForInStep.yield s) : Id _)) =
      (fun i s => (pure (ForInStep.yield (s + if p i then 1 else 0)) : Id _)) := by
    funext i s
    split_ifs <;> simp
  rw [hfun, forIn_yield_add]
  congr 1
  generalize List.range' start (stop - start) 1 = l
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    by_cases hx : p x
    · simp [hx, ih]; omega
    · simp [hx, ih]

private theorem mem_hashSet_ofList_iff (trees : List (Nat × Nat)) (p : Nat × Nat) :
    p ∈ Std.HashSet.ofList trees ↔ p ∈ trees := by
  rw [Std.HashSet.mem_ofList, List.contains_iff_mem]

private theorem nodup_hashSet_toList (s : Std.HashSet (Nat × Nat)) :
    s.toList.Nodup := by
  rw [List.Nodup]
  exact Std.HashSet.distinct_toList.imp (fun {a b} h hab => by simp [hab] at h)

theorem part1_correct : ∀ trees : List (Nat × Nat), specPart1 trees (solvePart1 trees) := by
  intro trees
  unfold specPart1 solvePart1
  by_cases hemp : trees.isEmpty = true
  · have hnil : trees = [] := List.isEmpty_iff.mp hemp
    subst hnil
    simp only [List.isEmpty_nil, ↓reduceDIte]
    have hset : { p : (Nat × Nat) × (Nat × Nat) |
        p.2.1 > p.1.1 ∧ p.2.2 > p.1.2 ∧ p.2.1 - p.1.1 = p.2.2 - p.1.2 ∧
        p.1 ∈ ([] : List (Nat × Nat)) ∧ p.2 ∈ ([] : List (Nat × Nat)) ∧
        (p.1.1, p.2.2) ∈ ([] : List (Nat × Nat)) ∧ (p.2.1, p.1.2) ∈ ([] : List (Nat × Nat)) } = ∅ := by
      ext ⟨⟨x1, y1⟩, ⟨x2, y2⟩⟩
      simp
    simp
  · have hne : trees ≠ [] := by
      intro h
      subst h
      exact hemp rfl
    simp only [hemp]
    set treesSet := Std.HashSet.ofList trees
    set maxX := (trees.map Prod.fst).max (by simpa using hne)
    -- Rewrite the outer `forIn treesSet` to `forIn treesSet.toList`, and simplify inner loop.
    have houter :
        (do
          let __s ←
            forIn treesSet 0 fun x __s =>
              have count := __s
              match x with
              | (x, y) => do
                let __s ←
                  forIn [1:maxX + 1 - x] count fun i __s =>
                    have count := __s
                    if (x + i, y) ∈ treesSet ∧ (x, y + i) ∈ treesSet ∧ (x + i, y + i) ∈ treesSet then
                      have count := count + 1
                      pure (ForInStep.yield count)
                    else pure (ForInStep.yield count)
                have count : Nat := __s
                pure (ForInStep.yield count)
          have count : Nat := __s
          pure count : Id Nat).run =
        (treesSet.toList.map fun (x, y) =>
          ((List.range' 1 (maxX + 1 - x - 1) 1).filter (fun i =>
            decide ((x + i, y) ∈ treesSet ∧ (x, y + i) ∈ treesSet ∧ (x + i, y + i) ∈ treesSet))).length).sum := by
      rw [Std.HashSet.forIn_eq_forIn_toList]
      have hbody :
          (fun (p : Nat × Nat) (s : Nat) =>
            match p with
            | (x, y) =>
              (do
                let __s ←
                  forIn [1:maxX + 1 - x] s fun i __s =>
                    if (x + i, y) ∈ treesSet ∧ (x, y + i) ∈ treesSet ∧ (x + i, y + i) ∈ treesSet then
                      pure (ForInStep.yield (__s + 1))
                    else pure (ForInStep.yield __s)
                pure (ForInStep.yield __s) : Id _)) =
          (fun (p : Nat × Nat) (s : Nat) =>
            (pure (ForInStep.yield (s +
              ((List.range' 1 (maxX + 1 - p.1 - 1) 1).filter (fun i =>
                decide ((p.1 + i, p.2) ∈ treesSet ∧ (p.1, p.2 + i) ∈ treesSet ∧ (p.1 + i, p.2 + i) ∈ treesSet))).length)) : Id _)) := by
        funext ⟨x, y⟩ s
        have hinner := forIn_range_count 1 (maxX + 1 - x)
          (fun i => (x + i, y) ∈ treesSet ∧ (x, y + i) ∈ treesSet ∧ (x + i, y + i) ∈ treesSet) s
        change (pure (ForInStep.yield (forIn [1:maxX + 1 - x] s (fun i __s =>
          if (x + i, y) ∈ treesSet ∧ (x, y + i) ∈ treesSet ∧ (x + i, y + i) ∈ treesSet then
            (pure (ForInStep.yield (__s + 1)) : Id _)
          else (pure (ForInStep.yield __s) : Id _))).run) : Id _) = _
        rw [hinner]
      change (forIn treesSet.toList 0 (fun (p : Nat × Nat) (s : Nat) =>
        match p with
        | (x, y) =>
          (do
            let __s ←
              forIn [1:maxX + 1 - x] s fun i __s =>
                if (x + i, y) ∈ treesSet ∧ (x, y + i) ∈ treesSet ∧ (x + i, y + i) ∈ treesSet then
                  pure (ForInStep.yield (__s + 1))
                else pure (ForInStep.yield __s)
            pure (ForInStep.yield __s) : Id _))).run = _
      rw [hbody, forIn_yield_add, zero_add]
    change { ((x1, y1), (x2, y2)) : (Nat × Nat) × (Nat × Nat) |
        x2 > x1 ∧ y2 > y1 ∧ x2 - x1 = y2 - y1 ∧
        (x1, y1) ∈ trees ∧ (x2, y2) ∈ trees ∧ (x1, y2) ∈ trees ∧ (x2, y1) ∈ trees }.ncard = _
    refine Eq.trans ?_ houter.symm
    -- Build the exact list of squares corresponding to the nested loop.
    let sqList : List ((Nat × Nat) × (Nat × Nat)) :=
      treesSet.toList.flatMap fun (x, y) =>
        ((List.range' 1 (maxX + 1 - x - 1) 1).filter (fun i =>
          decide ((x + i, y) ∈ treesSet ∧ (x, y + i) ∈ treesSet ∧ (x + i, y + i) ∈ treesSet))).map
          (fun i => ((x, y), (x + i, y + i)))
    have hlen : sqList.length =
        (treesSet.toList.map fun (x, y) =>
          ((List.range' 1 (maxX + 1 - x - 1) 1).filter (fun i =>
            decide ((x + i, y) ∈ treesSet ∧ (x, y + i) ∈ treesSet ∧ (x + i, y + i) ∈ treesSet))).length).sum := by
      simp [sqList, List.length_flatMap]
    rw [← hlen]
    -- Prove `sqList` has no duplicates.
    have hnodup : sqList.Nodup := by
      rw [List.nodup_flatMap]
      refine ⟨?_, ?_⟩
      · intro ⟨x, y⟩ _
        apply List.Nodup.map
        · intro i j hij
          simp only [Prod.mk.injEq] at hij
          omega
        · exact (List.nodup_range' (s := 1) (n := maxX + 1 - x - 1) (step := 1)).filter _
      · exact (nodup_hashSet_toList treesSet).imp fun {p q} hpq => by
          intro r hrp hrq
          simp only [List.mem_map] at hrp hrq
          obtain ⟨_, _, rfl⟩ := hrp
          obtain ⟨_, _, hEq⟩ := hrq
          exact hpq (Prod.mk.inj hEq).1.symm
    -- Show membership in `sqList` matches the specification set.
    have hmaxX : ∀ p ∈ trees, p.1 ≤ maxX := by
      intro p hp
      have hmem : p.1 ∈ trees.map Prod.fst := List.mem_map_of_mem hp
      exact List.le_max_of_mem hmem
    have hmemSet : ∀ p : Nat × Nat, p ∈ treesSet ↔ p ∈ trees :=
      mem_hashSet_ofList_iff trees
    have hset_eq :
        { ((x1, y1), (x2, y2)) : (Nat × Nat) × (Nat × Nat) |
          x2 > x1 ∧ y2 > y1 ∧ x2 - x1 = y2 - y1 ∧
          (x1, y1) ∈ trees ∧ (x2, y2) ∈ trees ∧ (x1, y2) ∈ trees ∧ (x2, y1) ∈ trees } =
        (sqList.toFinset : Set ((Nat × Nat) × (Nat × Nat))) := by
      ext ⟨⟨x1, y1⟩, ⟨x2, y2⟩⟩
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset, sqList, List.mem_flatMap,
        List.mem_map, List.mem_filter, List.mem_range', decide_eq_true_eq,
        Std.HashSet.mem_toList, hmemSet]
      constructor
      · rintro ⟨hx, hy, hdiff, h11, h22, h12, h21⟩
        refine ⟨(x1, y1), h11, x2 - x1, ⟨?_, ?_⟩, ?_⟩
        · refine ⟨x2 - x1 - 1, ?_, ?_⟩
          · have := hmaxX (x2, y2) h22
            dsimp only at this
            omega
          · omega
        · have hx' : x1 + (x2 - x1) = x2 := by omega
          have hy' : y1 + (x2 - x1) = y2 := by omega
          rw [hx', hy']
          exact ⟨h21, h12, h22⟩
        · have hx' : x1 + (x2 - x1) = x2 := by omega
          have hy' : y1 + (x2 - x1) = y2 := by omega
          rw [hx', hy']
      · rintro ⟨⟨x, y⟩, hxy, i, ⟨⟨k, hk, rfl⟩, h21, h12, h22⟩, hEq⟩
        simp only [Prod.mk.injEq] at hEq
        obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := hEq
        refine ⟨by omega, by omega, by omega, hxy, h22, h12, h21⟩
    rw [hset_eq, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnodup]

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

private def sampleTrees1 : List (Nat × Nat) :=
  [(0, 0), (2, 0), (4, 0), (0, 2), (2, 2), (4, 2), (0, 4), (2, 4), (4, 4)]

set_option maxRecDepth 2000 in
private theorem splitOn_sampleInputPart1 :
    sampleInputPart1.splitOn "\n" =
      ["#.#.#", "   .....", "   #.#.#", "   .....", "   #.#.#"] := by
  unfold sampleInputPart1 String.splitOn
  simp only [show ("\n" == "") = false by decide, Bool.false_eq_true, ↓reduceIte]
  exact splitOnAux_step_inr (fuel := 60) (by decide)

private theorem parse_sampleInputPart1 : parse sampleInputPart1 = sampleTrees1 := by
  unfold parse sampleTrees1
  rw [splitOn_sampleInputPart1]
  have h1 : ("#.#.#").trimAscii.toString = "#.#.#" :=
    trimAscii_toString_eq "#.#.#" "" "#.#.#" (by decide) (by decide) (by decide) (by decide)
  have h2 : ("   .....").trimAscii.toString = "....." :=
    trimAscii_toString_eq "   ....." "   " "....." (by decide) (by decide) (by decide) (by decide)
  have h3 : ("   #.#.#").trimAscii.toString = "#.#.#" :=
    trimAscii_toString_eq "   #.#.#" "   " "#.#.#" (by decide) (by decide) (by decide) (by decide)
  simp only [List.zipIdx, List.flatMap_cons, List.flatMap_nil, h1, h2, h3]
  decide

theorem part1_sample : solvePart1 (parse sampleInputPart1) = 5 := by
  rw [parse_sampleInputPart1]
  have hspec := part1_correct sampleTrees1
  unfold specPart1 at hspec
  rw [← hspec]
  let expected : Finset ((Nat × Nat) × (Nat × Nat)) :=
    {((0, 0), (2, 2)), ((2, 0), (4, 2)), ((0, 2), (2, 4)), ((2, 2), (4, 4)), ((0, 0), (4, 4))}
  have hset :
      { ((x1, y1), (x2, y2)) : (Nat × Nat) × (Nat × Nat) |
        x2 > x1 ∧ y2 > y1 ∧ x2 - x1 = y2 - y1 ∧
        (x1, y1) ∈ sampleTrees1 ∧ (x2, y2) ∈ sampleTrees1 ∧
        (x1, y2) ∈ sampleTrees1 ∧ (x2, y1) ∈ sampleTrees1 } = (expected : Set _) := by
    ext ⟨⟨x1, y1⟩, ⟨x2, y2⟩⟩
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, expected, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq, sampleTrees1, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨hx, hy, hdiff, h11, h22, -, -⟩
      rcases h11 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases h22 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        omega
    · rintro (⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ | ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ | ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ |
        ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ | ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩) <;>
        simp
  rw [hset, Set.ncard_coe_finset]
  decide

/-! ### Part 2 Correctness Proof -/

private def makeSquareFinset (x y i j : Nat) : Finset (Nat × Nat) :=
  {(x, y), (x + i, y + j), (x + i - j, y + j + i), (x - j, y + i)}

private theorem makeSquareFinset_min_corner {x y i j a b : Nat} (hi : 1 ≤ i)
    (hmem : (a, b) ∈ makeSquareFinset x y i j) :
    y < b ∨ (b = y ∧ x ≤ a) := by
  simp only [makeSquareFinset, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

private theorem makeSquareFinset_max_x_corner {x y i j a b : Nat} (hi : 1 ≤ i) (hj : j ≤ x)
    (hmem : (a, b) ∈ makeSquareFinset x y i j) :
    a < x + i ∨ (a = x + i ∧ y + j ≤ b) := by
  simp only [makeSquareFinset, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

private theorem makeSquareFinset_inj {x1 y1 i1 j1 x2 y2 i2 j2 : Nat}
    (hi1 : 1 ≤ i1) (hj1 : j1 ≤ x1) (hi2 : 1 ≤ i2) (hj2 : j2 ≤ x2)
    (heq : makeSquareFinset x1 y1 i1 j1 = makeSquareFinset x2 y2 i2 j2) :
    x1 = x2 ∧ y1 = y2 ∧ i1 = i2 ∧ j1 = j2 := by
  have h1in2 : (x1, y1) ∈ makeSquareFinset x2 y2 i2 j2 := by
    rw [← heq]; simp [makeSquareFinset]
  have h2in1 : (x2, y2) ∈ makeSquareFinset x1 y1 i1 j1 := by
    rw [heq]; simp [makeSquareFinset]
  have hmin12 := makeSquareFinset_min_corner hi2 h1in2
  have hmin21 := makeSquareFinset_min_corner hi1 h2in1
  have hx : x1 = x2 := by omega
  have hy : y1 = y2 := by omega
  subst hx hy
  have hp2in2 : (x1 + i1, y1 + j1) ∈ makeSquareFinset x1 y1 i2 j2 := by
    rw [← heq]; simp [makeSquareFinset]
  have hp2in1 : (x1 + i2, y1 + j2) ∈ makeSquareFinset x1 y1 i1 j1 := by
    rw [heq]; simp [makeSquareFinset]
  have hmax12 := makeSquareFinset_max_x_corner hi2 hj2 hp2in2
  have hmax21 := makeSquareFinset_max_x_corner hi1 hj1 hp2in1
  refine ⟨rfl, rfl, by omega, by omega⟩

private theorem makeSquareFinset_isSquare {trees : List (Nat × Nat)} {x y i j : Nat}
    (hi : 1 ≤ i) (hj : j ≤ x)
    (h1 : (x, y) ∈ trees) (h2 : (x + i, y + j) ∈ trees)
    (h3 : (x + i - j, y + j + i) ∈ trees) (h4 : (x - j, y + i) ∈ trees) :
    ∃ p1 p2 p3 p4 : Nat × Nat, ∃ lenSq : Int,
      lenSq ≥ 1 ∧
      makeSquareFinset x y i j = {p1, p2, p3, p4} ∧
      distSq p1 p2 = lenSq ∧
      distSq p2 p3 = lenSq ∧
      distSq p3 p4 = lenSq ∧
      distSq p4 p1 = lenSq ∧
      distSq p1 p3 = 2 * lenSq ∧
      distSq p2 p4 = 2 * lenSq ∧
      p1 ∈ trees ∧ p2 ∈ trees ∧ p3 ∈ trees ∧ p4 ∈ trees := by
  refine ⟨(x, y), (x + i, y + j), (x + i - j, y + j + i), (x - j, y + i),
    (i : Int) ^ 2 + (j : Int) ^ 2, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, h1, h2, h3, h4⟩
  · have hi' : (1 : Int) ≤ (i : Int) := by exact_mod_cast hi
    nlinarith
  all_goals
    unfold distSq
    have hjx : ((x - j : Nat) : Int) = (x : Int) - (j : Int) := by omega
    have hjxi : ((x + i - j : Nat) : Int) = (x : Int) + (i : Int) - (j : Int) := by omega
    push_cast
    try simp only [hjx, hjxi]
    ring

/-- Classification of 4 integer points satisfying the 6 squared-distance equations of a square. -/
private theorem int_square_vectors
    {x1 y1 x2 y2 x3 y3 x4 y4 lenSq : Int}
    (_hlen : lenSq ≥ 1)
    (h12 : (x1 - x2) ^ 2 + (y1 - y2) ^ 2 = lenSq)
    (h23 : (x2 - x3) ^ 2 + (y2 - y3) ^ 2 = lenSq)
    (h34 : (x3 - x4) ^ 2 + (y3 - y4) ^ 2 = lenSq)
    (h41 : (x4 - x1) ^ 2 + (y4 - y1) ^ 2 = lenSq)
    (h13 : (x1 - x3) ^ 2 + (y1 - y3) ^ 2 = 2 * lenSq)
    (h24 : (x2 - x4) ^ 2 + (y2 - y4) ^ 2 = 2 * lenSq) :
    (x3 - x1 = (x2 - x1) + (x4 - x1) ∧ y3 - y1 = (y2 - y1) + (y4 - y1)) ∧
    ((x4 - x1 = -(y2 - y1) ∧ y4 - y1 = x2 - x1) ∨
     (x4 - x1 = y2 - y1 ∧ y4 - y1 = -(x2 - x1))) := by
  set ux := x2 - x1
  set uy := y2 - y1
  set vx := x4 - x1
  set vy := y4 - y1
  set wx := x3 - x1
  set wy := y3 - y1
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
    have hsq : (wx - ux - vx) ^ 2 = 0 := by linarith [sq_nonneg (wx - ux - vx), sq_nonneg (wy - uy - vy)]
    have h0 : wx - ux - vx = 0 := sq_eq_zero_iff.mp hsq
    linarith
  have hwy : wy = uy + vy := by
    have hsq : (wy - uy - vy) ^ 2 = 0 := by linarith [sq_nonneg (wx - ux - vx), sq_nonneg (wy - uy - vy)]
    have h0 : wy - uy - vy = 0 := sq_eq_zero_iff.mp hsq
    linarith
  have hdot : ux * vx + uy * vy = 0 := by
    have hid : 2 * (ux * vx + uy * vy) =
        (ux ^ 2 + uy ^ 2) + (vx ^ 2 + vy ^ 2) - ((ux - vx) ^ 2 + (uy - vy) ^ 2) := by ring
    linarith
  have hdet2 : (ux * vy - uy * vx) ^ 2 = lenSq ^ 2 := by
    have hid : (ux * vy - uy * vx) ^ 2 + (ux * vx + uy * vy) ^ 2 =
        (ux ^ 2 + uy ^ 2) * (vx ^ 2 + vy ^ 2) := by ring
    rw [hdot, hu2, hv2] at hid
    linarith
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

/-- Any positively oriented lattice square `{(x0, y0), (x0+a, y0+b), (x0+a-b, y0+a+b), (x0-b, y0+a)}`
    in `ℕ²` has a canonical representation `makeSquareFinset x y i j` with `1 ≤ i` and `j ≤ x`. -/
private theorem canonical_of_oriented_square
    {p1 p2 p3 p4 : Nat × Nat} {a b : Int}
    (hne : a ≠ 0 ∨ b ≠ 0)
    (hp2x : (p2.1 : Int) = p1.1 + a) (hp2y : (p2.2 : Int) = p1.2 + b)
    (hp3x : (p3.1 : Int) = p1.1 + a - b) (hp3y : (p3.2 : Int) = p1.2 + a + b)
    (hp4x : (p4.1 : Int) = p1.1 - b) (hp4y : (p4.2 : Int) = p1.2 + a) :
    ∃ x y i j : Nat,
      1 ≤ i ∧ j ≤ x ∧
      makeSquareFinset x y i j = {p1, p2, p3, p4} := by
  by_cases ha : 1 ≤ a
  · by_cases hb : 0 ≤ b
    · -- Quadrant 1: `a ≥ 1, b ≥ 0`, bottom corner is `p1`, `(i, j) = (a, b)`.
      refine ⟨p1.1, p1.2, a.toNat, b.toNat, by omega, by omega, ?_⟩
      unfold makeSquareFinset
      have heq2 : (p1.1 + a.toNat, p1.2 + b.toNat) = p2 := by ext <;> omega
      have heq3 : (p1.1 + a.toNat - b.toNat, p1.2 + b.toNat + a.toNat) = p3 := by ext <;> omega
      have heq4 : (p1.1 - b.toNat, p1.2 + a.toNat) = p4 := by ext <;> omega
      rw [heq2, heq3, heq4]
    · -- Quadrant 4: `a ≥ 1, b ≤ -1`, bottom corner is `p2`, `(i, j) = (-b, a)`.
      refine ⟨p2.1, p2.2, (-b).toNat, a.toNat, by omega, by omega, ?_⟩
      unfold makeSquareFinset
      have heq3 : (p2.1 + (-b).toNat, p2.2 + a.toNat) = p3 := by ext <;> omega
      have heq4 : (p2.1 + (-b).toNat - a.toNat, p2.2 + a.toNat + (-b).toNat) = p4 := by ext <;> omega
      have heq1 : (p2.1 - a.toNat, p2.2 + (-b).toNat) = p1 := by ext <;> omega
      rw [heq3, heq4, heq1]
      ext q; simp; tauto
  · by_cases hb : 1 ≤ b
    · -- Quadrant 2: `a ≤ 0, b ≥ 1`, bottom corner is `p4`, `(i, j) = (b, -a)`.
      refine ⟨p4.1, p4.2, b.toNat, (-a).toNat, by omega, by omega, ?_⟩
      unfold makeSquareFinset
      have heq1 : (p4.1 + b.toNat, p4.2 + (-a).toNat) = p1 := by ext <;> omega
      have heq2 : (p4.1 + b.toNat - (-a).toNat, p4.2 + (-a).toNat + b.toNat) = p2 := by ext <;> omega
      have heq3 : (p4.1 - (-a).toNat, p4.2 + b.toNat) = p3 := by ext <;> omega
      rw [heq1, heq2, heq3]
      ext q; simp; tauto
    · by_cases ha0 : a ≤ -1
      · -- Quadrant 3: `a ≤ -1, b ≤ 0`, bottom corner is `p3`, `(i, j) = (-a, -b)`.
        refine ⟨p3.1, p3.2, (-a).toNat, (-b).toNat, by omega, by omega, ?_⟩
        unfold makeSquareFinset
        have heq4 : (p3.1 + (-a).toNat, p3.2 + (-b).toNat) = p4 := by ext <;> omega
        have heq1 : (p3.1 + (-a).toNat - (-b).toNat, p3.2 + (-b).toNat + (-a).toNat) = p1 := by ext <;> omega
        have heq2 : (p3.1 - (-b).toNat, p3.2 + (-a).toNat) = p2 := by ext <;> omega
        rw [heq4, heq1, heq2]
        ext q; simp; tauto
      · -- Remaining case: `a = 0, b ≤ -1` (Quadrant 4 axis-aligned), bottom corner is `p2`, `(i, j) = (-b, 0)`.
        have ha_eq : a = 0 := by omega
        have hb_neg : b ≤ -1 := by omega
        refine ⟨p2.1, p2.2, (-b).toNat, 0, by omega, by omega, ?_⟩
        unfold makeSquareFinset
        have heq3 : (p2.1 + (-b).toNat, p2.2 + 0) = p3 := by ext <;> omega
        have heq4 : (p2.1 + (-b).toNat - 0, p2.2 + 0 + (-b).toNat) = p4 := by ext <;> omega
        have heq1 : (p2.1 - 0, p2.2 + (-b).toNat) = p1 := by ext <;> omega
        rw [heq3, heq4, heq1]
        ext q; simp; tauto

private theorem exists_canonical_of_isSquare
    {p1 p2 p3 p4 : Nat × Nat} {lenSq : Int}
    (hlen : lenSq ≥ 1)
    (h12 : distSq p1 p2 = lenSq) (h23 : distSq p2 p3 = lenSq)
    (h34 : distSq p3 p4 = lenSq) (h41 : distSq p4 p1 = lenSq)
    (h13 : distSq p1 p3 = 2 * lenSq) (h24 : distSq p2 p4 = 2 * lenSq) :
    ∃ x y i j : Nat,
      1 ≤ i ∧ j ≤ x ∧
      makeSquareFinset x y i j = {p1, p2, p3, p4} := by
  obtain ⟨⟨hwx, hwy⟩, hrot⟩ := int_square_vectors hlen h12 h23 h34 h41 h13 h24
  rcases hrot with ⟨hvx, hvy⟩ | ⟨hvx, hvy⟩
  · have hne : (p2.1 : Int) - p1.1 ≠ 0 ∨ (p2.2 : Int) - p1.2 ≠ 0 := by
      by_contra h
      push Not at h
      unfold distSq at h12
      nlinarith
    exact canonical_of_oriented_square hne (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · -- Negatively oriented: swap `p2` and `p4` to make it positively oriented.
    have hne : (p4.1 : Int) - p1.1 ≠ 0 ∨ (p4.2 : Int) - p1.2 ≠ 0 := by
      by_contra h
      push Not at h
      unfold distSq at h41
      nlinarith
    obtain ⟨x, y, i, j, hi, hj, heq⟩ :=
      canonical_of_oriented_square (p1 := p1) (p2 := p4) (p3 := p3) (p4 := p2)
        (a := (p4.1 : Int) - p1.1) (b := (p4.2 : Int) - p1.2)
        hne (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    refine ⟨x, y, i, j, hi, hj, ?_⟩
    rw [heq]
    ext q; simp; tauto

private def pureSqList2 (trees : List (Nat × Nat)) (maxX maxY : Nat) : List (Finset (Nat × Nat)) :=
  trees.flatMap fun (x, y) =>
    (List.range' 1 (maxX + 1 - x - 1) 1).flatMap fun i =>
      ((List.range' 0 (maxY + 1 - y) 1).filter (fun j =>
        decide (j ≤ x ∧ (x + i, y + j) ∈ trees ∧ (x - j, y + i) ∈ trees ∧
          (x + i - j, y + j + i) ∈ trees))).map (fun j => makeSquareFinset x y i j)

private theorem forIn_range_add (start stop : Nat) (f : Nat → Nat) (init : Nat) :
    (forIn [start:stop] init (fun i s => (pure (ForInStep.yield (s + f i)) : Id _))).run =
      init + ((List.range' start (stop - start) 1).map f).sum := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hstep : [start:stop].step = 1 := rfl
  have hstart : [start:stop].start = start := rfl
  have hsize : [start:stop].size = stop - start := by simp [Std.Legacy.Range.size]
  rw [hstart, hsize, hstep, forIn_yield_add]

theorem part2_correct : ∀ trees : List (Nat × Nat), specPart2 trees (solvePart2 trees) := by
  intro trees
  unfold specPart2 solvePart2
  by_cases hemp : trees.isEmpty = true
  · have hnil : trees = [] := List.isEmpty_iff.mp hemp
    subst hnil
    simp only [List.isEmpty_nil, ↓reduceDIte]
    have hset : { s : Finset (Nat × Nat) |
        ∃ p1 p2 p3 p4 : Nat × Nat, ∃ lenSq : Int,
          lenSq ≥ 1 ∧ s = {p1, p2, p3, p4} ∧
          distSq p1 p2 = lenSq ∧ distSq p2 p3 = lenSq ∧
          distSq p3 p4 = lenSq ∧ distSq p4 p1 = lenSq ∧
          distSq p1 p3 = 2 * lenSq ∧ distSq p2 p4 = 2 * lenSq ∧
          p1 ∈ ([] : List (Nat × Nat)) ∧ p2 ∈ ([] : List (Nat × Nat)) ∧
          p3 ∈ ([] : List (Nat × Nat)) ∧ p4 ∈ ([] : List (Nat × Nat)) } = ∅ := by
      ext s; simp
    simp
  · have hne : trees ≠ [] := by
      intro h; subst h; exact hemp rfl
    simp only [hemp]
    set treesSet := Std.HashSet.ofList trees
    set maxX := (trees.map Prod.fst).max (by simpa using hne)
    set maxY := (trees.map Prod.snd).max (by simpa using hne)
    have houter :
        (do
          let __s ←
            forIn treesSet 0 fun x __s =>
              have count := __s
              match x with
              | (x, y) => do
                let __s ←
                  forIn [1:maxX + 1 - x] count fun i __s =>
                    have count := __s
                    do
                      let __s ←
                        forIn [0:maxY + 1 - y] count fun j __s =>
                          have count := __s
                          if j ≤ x ∧ (x + i, y + j) ∈ treesSet ∧ (x - j, y + i) ∈ treesSet ∧
                              (x + i - j, y + j + i) ∈ treesSet then
                            have count := count + 1
                            pure (ForInStep.yield count)
                          else pure (ForInStep.yield count)
                      have count : Nat := __s
                      pure (ForInStep.yield count)
                have count : Nat := __s
                pure (ForInStep.yield count)
          have count : Nat := __s
          pure count : Id Nat).run =
        (treesSet.toList.map fun (x, y) =>
          ((List.range' 1 (maxX + 1 - x - 1) 1).map fun i =>
            ((List.range' 0 (maxY + 1 - y) 1).filter (fun j =>
              decide (j ≤ x ∧ (x + i, y + j) ∈ treesSet ∧ (x - j, y + i) ∈ treesSet ∧
                (x + i - j, y + j + i) ∈ treesSet))).length).sum).sum := by
      rw [Std.HashSet.forIn_eq_forIn_toList]
      have hbody :
          (fun (p : Nat × Nat) (s : Nat) =>
            match p with
            | (x, y) =>
              (do
                let __s ←
                  forIn [1:maxX + 1 - x] s fun i __s => do
                    let __s ←
                      forIn [0:maxY + 1 - y] __s fun j __s =>
                        if j ≤ x ∧ (x + i, y + j) ∈ treesSet ∧ (x - j, y + i) ∈ treesSet ∧
                            (x + i - j, y + j + i) ∈ treesSet then
                          pure (ForInStep.yield (__s + 1))
                        else pure (ForInStep.yield __s)
                    pure (ForInStep.yield __s)
                pure (ForInStep.yield __s) : Id _)) =
          (fun (p : Nat × Nat) (s : Nat) =>
            (pure (ForInStep.yield (s +
              ((List.range' 1 (maxX + 1 - p.1 - 1) 1).map fun i =>
                ((List.range' 0 (maxY + 1 - p.2) 1).filter (fun j =>
                  decide (j ≤ p.1 ∧ (p.1 + i, p.2 + j) ∈ treesSet ∧ (p.1 - j, p.2 + i) ∈ treesSet ∧
                    (p.1 + i - j, p.2 + j + i) ∈ treesSet))).length).sum)) : Id _)) := by
        funext ⟨x, y⟩ s
        have hmid_body :
            (fun (i : Nat) (__s : Nat) =>
              (do
                let __s ←
                  forIn [0:maxY + 1 - y] __s fun j __s =>
                    if j ≤ x ∧ (x + i, y + j) ∈ treesSet ∧ (x - j, y + i) ∈ treesSet ∧
                        (x + i - j, y + j + i) ∈ treesSet then
                      pure (ForInStep.yield (__s + 1))
                    else pure (ForInStep.yield __s)
                pure (ForInStep.yield __s) : Id _)) =
            (fun (i : Nat) (__s : Nat) =>
              (pure (ForInStep.yield (__s +
                ((List.range' 0 (maxY + 1 - y) 1).filter (fun j =>
                  decide (j ≤ x ∧ (x + i, y + j) ∈ treesSet ∧ (x - j, y + i) ∈ treesSet ∧
                    (x + i - j, y + j + i) ∈ treesSet))).length)) : Id _)) := by
          funext i __s
          have hinner := forIn_range_count 0 (maxY + 1 - y)
            (fun j => j ≤ x ∧ (x + i, y + j) ∈ treesSet ∧ (x - j, y + i) ∈ treesSet ∧
              (x + i - j, y + j + i) ∈ treesSet) __s
          simp only [Nat.sub_zero] at hinner
          change (pure (ForInStep.yield (forIn [0:maxY + 1 - y] __s (fun j __s =>
            if j ≤ x ∧ (x + i, y + j) ∈ treesSet ∧ (x - j, y + i) ∈ treesSet ∧
                (x + i - j, y + j + i) ∈ treesSet then
              (pure (ForInStep.yield (__s + 1)) : Id _)
            else (pure (ForInStep.yield __s) : Id _))).run) : Id _) = _
          rw [hinner]
        have hmid := forIn_range_add 1 (maxX + 1 - x)
          (fun i => ((List.range' 0 (maxY + 1 - y) 1).filter (fun j =>
            decide (j ≤ x ∧ (x + i, y + j) ∈ treesSet ∧ (x - j, y + i) ∈ treesSet ∧
              (x + i - j, y + j + i) ∈ treesSet))).length) s
        change (pure (ForInStep.yield (Id.run (forIn [1:maxX + 1 - x] s _))) : Id _) = _
        rw [hmid_body, hmid]
      change Id.run (forIn treesSet.toList 0 _) = _
      rw [hbody, forIn_yield_add, zero_add]
    refine Eq.trans ?_ houter.symm
    let sqList2 : List (Finset (Nat × Nat)) :=
      treesSet.toList.flatMap fun (x, y) =>
        (List.range' 1 (maxX + 1 - x - 1) 1).flatMap fun i =>
          ((List.range' 0 (maxY + 1 - y) 1).filter (fun j =>
            decide (j ≤ x ∧ (x + i, y + j) ∈ treesSet ∧ (x - j, y + i) ∈ treesSet ∧
              (x + i - j, y + j + i) ∈ treesSet))).map (fun j => makeSquareFinset x y i j)
    have hlen : sqList2.length =
        (treesSet.toList.map fun (x, y) =>
          ((List.range' 1 (maxX + 1 - x - 1) 1).map fun i =>
            ((List.range' 0 (maxY + 1 - y) 1).filter (fun j =>
              decide (j ≤ x ∧ (x + i, y + j) ∈ treesSet ∧ (x - j, y + i) ∈ treesSet ∧
                (x + i - j, y + j + i) ∈ treesSet))).length).sum).sum := by
      simp [sqList2, List.length_flatMap]
    rw [← hlen]
    have hnodup : sqList2.Nodup := by
      rw [List.nodup_flatMap]
      refine ⟨?_, ?_⟩
      · intro ⟨x, y⟩ _
        rw [List.nodup_flatMap]
        refine ⟨?_, ?_⟩
        · intro i hi
          simp only [List.mem_range'] at hi
          obtain ⟨ki, _, rfl⟩ := hi
          apply List.Nodup.map_on
          · intro j1 hj1 j2 hj2 heq
            simp only [List.mem_filter, decide_eq_true_eq] at hj1 hj2
            exact (makeSquareFinset_inj (by omega) hj1.2.1 (by omega) hj2.2.1 heq).2.2.2
          · exact (List.nodup_range' (s := 0) (n := maxY + 1 - y) (step := 1)).filter _
        · exact (List.nodup_range' (s := 1) (n := maxX + 1 - x - 1) (step := 1)).imp_of_mem
            (fun {i1 i2} hi1 hi2 hne => by
              simp only [List.mem_range'] at hi1 hi2
              obtain ⟨k1, _, rfl⟩ := hi1
              obtain ⟨k2, _, rfl⟩ := hi2
              intro s hs1 hs2
              simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hs1 hs2
              obtain ⟨j1, ⟨_, hj1x, _⟩, rfl⟩ := hs1
              obtain ⟨j2, ⟨_, hj2x, _⟩, heq⟩ := hs2
              exact hne (makeSquareFinset_inj (by omega) hj1x (by omega) hj2x heq.symm).2.2.1)
      · exact (nodup_hashSet_toList treesSet).imp fun {p q} hpq => by
          intro s hsp hsq
          simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range',
            decide_eq_true_eq] at hsp hsq
          obtain ⟨i1, ⟨k1, _, rfl⟩, j1, ⟨_, hj1x, _⟩, rfl⟩ := hsp
          obtain ⟨i2, ⟨k2, _, rfl⟩, j2, ⟨_, hj2x, _⟩, heq⟩ := hsq
          have hinj := makeSquareFinset_inj (by omega) hj1x (by omega) hj2x heq.symm
          exact hpq (Prod.ext hinj.1 hinj.2.1)
    have hmaxX : ∀ p ∈ trees, p.1 ≤ maxX := fun p hp => List.le_max_of_mem (List.mem_map_of_mem hp)
    have hmaxY : ∀ p ∈ trees, p.2 ≤ maxY := fun p hp => List.le_max_of_mem (List.mem_map_of_mem hp)
    have hmemSet : ∀ p : Nat × Nat, p ∈ treesSet ↔ p ∈ trees := mem_hashSet_ofList_iff trees
    have hset_eq :
        { s : Finset (Nat × Nat) |
          ∃ p1 p2 p3 p4 : Nat × Nat, ∃ lenSq : Int,
            lenSq ≥ 1 ∧ s = {p1, p2, p3, p4} ∧
            distSq p1 p2 = lenSq ∧ distSq p2 p3 = lenSq ∧
            distSq p3 p4 = lenSq ∧ distSq p4 p1 = lenSq ∧
            distSq p1 p3 = 2 * lenSq ∧ distSq p2 p4 = 2 * lenSq ∧
            p1 ∈ trees ∧ p2 ∈ trees ∧ p3 ∈ trees ∧ p4 ∈ trees } =
        (sqList2.toFinset : Set (Finset (Nat × Nat))) := by
      ext s
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset, sqList2, List.mem_flatMap,
        List.mem_map, List.mem_filter, List.mem_range', decide_eq_true_eq,
        Std.HashSet.mem_toList, hmemSet]
      constructor
      · rintro ⟨p1, p2, p3, p4, lenSq, hlen, rfl, h12, h23, h34, h41, h13, h24, hp1, hp2, hp3, hp4⟩
        obtain ⟨x, y, i, j, hi, hj, hsq⟩ :=
          exists_canonical_of_isSquare hlen h12 h23 h34 h41 h13 h24
        have hmem_corner : ∀ q ∈ makeSquareFinset x y i j, q ∈ trees := by
          intro q hq
          rw [hsq] at hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl | rfl <;> assumption
        have hxy : (x, y) ∈ trees := hmem_corner (x, y) (by simp [makeSquareFinset])
        have h2 : (x + i, y + j) ∈ trees := hmem_corner (x + i, y + j) (by simp [makeSquareFinset])
        have h3 : (x + i - j, y + j + i) ∈ trees := hmem_corner (x + i - j, y + j + i) (by simp [makeSquareFinset])
        have h4 : (x - j, y + i) ∈ trees := hmem_corner (x - j, y + i) (by simp [makeSquareFinset])
        have hxi_le : x + i ≤ maxX := hmaxX (x + i, y + j) h2
        have hyj_le : y + j ≤ maxY := hmaxY (x + i, y + j) h2
        refine ⟨(x, y), hxy, i, ⟨i - 1, by omega, by omega⟩, j,
          ⟨⟨j, by omega, by omega⟩, hj, h2, h4, h3⟩, hsq⟩
      · rintro ⟨⟨x, y⟩, hxy, i, ⟨ki, _, rfl⟩, j, ⟨_, hjx, h2, h4, h3⟩, rfl⟩
        exact makeSquareFinset_isSquare (by omega) hjx hxy h2 h3 h4
    rw [hset_eq, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnodup]

/-! ### Part 2 Sample Input Proof -/

private def sampleTrees2 : List (Nat × Nat) :=
  [(0, 0), (2, 0), (3, 0), (4, 0),
   (1, 1), (2, 1), (4, 1),
   (0, 2), (1, 2), (3, 2), (4, 2),
   (1, 3), (3, 3),
   (1, 4), (2, 4), (4, 4)]

set_option maxRecDepth 2000 in
private theorem splitOn_sampleInputPart2 :
    sampleInputPart2.splitOn "\n" =
      ["#.###", "   .##.#", "   ##.##", "   .#.#.", "   .##.#"] := by
  unfold sampleInputPart2 String.splitOn
  simp only [show ("\n" == "") = false by decide, Bool.false_eq_true, ↓reduceIte]
  exact splitOnAux_step_inr (fuel := 60) (by decide)

private theorem parse_sampleInputPart2 : parse sampleInputPart2 = sampleTrees2 := by
  unfold parse sampleTrees2
  rw [splitOn_sampleInputPart2]
  have h1 : ("#.###").trimAscii.toString = "#.###" :=
    trimAscii_toString_eq "#.###" "" "#.###" (by decide) (by decide) (by decide) (by decide)
  have h2 : ("   .##.#").trimAscii.toString = ".##.#" :=
    trimAscii_toString_eq "   .##.#" "   " ".##.#" (by decide) (by decide) (by decide) (by decide)
  have h3 : ("   ##.##").trimAscii.toString = "##.##" :=
    trimAscii_toString_eq "   ##.##" "   " "##.##" (by decide) (by decide) (by decide) (by decide)
  have h4 : ("   .#.#.").trimAscii.toString = ".#.#." :=
    trimAscii_toString_eq "   .#.#." "   " ".#.#." (by decide) (by decide) (by decide) (by decide)
  simp only [List.zipIdx, List.flatMap_cons, List.flatMap_nil, h1, h2, h3, h4]
  decide

private theorem specPart2_eq_pureSqList2_card {trees : List (Nat × Nat)} {maxX maxY : Nat}
    (hmaxX : ∀ p ∈ trees, p.1 ≤ maxX) (hmaxY : ∀ p ∈ trees, p.2 ≤ maxY)
    (hnodup_trees : trees.Nodup) :
    { s : Finset (Nat × Nat) |
      ∃ p1 p2 p3 p4 : Nat × Nat, ∃ lenSq : Int,
        lenSq ≥ 1 ∧ s = {p1, p2, p3, p4} ∧
        distSq p1 p2 = lenSq ∧ distSq p2 p3 = lenSq ∧
        distSq p3 p4 = lenSq ∧ distSq p4 p1 = lenSq ∧
        distSq p1 p3 = 2 * lenSq ∧ distSq p2 p4 = 2 * lenSq ∧
        p1 ∈ trees ∧ p2 ∈ trees ∧ p3 ∈ trees ∧ p4 ∈ trees }.ncard =
      (pureSqList2 trees maxX maxY).length := by
  have hnodup : (pureSqList2 trees maxX maxY).Nodup := by
    rw [pureSqList2, List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro ⟨x, y⟩ _
      rw [List.nodup_flatMap]
      refine ⟨?_, ?_⟩
      · intro i hi
        simp only [List.mem_range'] at hi
        obtain ⟨ki, _, rfl⟩ := hi
        apply List.Nodup.map_on
        · intro j1 hj1 j2 hj2 heq
          simp only [List.mem_filter, decide_eq_true_eq] at hj1 hj2
          exact (makeSquareFinset_inj (by omega) hj1.2.1 (by omega) hj2.2.1 heq).2.2.2
        · exact (List.nodup_range' (s := 0) (n := maxY + 1 - y) (step := 1)).filter _
      · exact (List.nodup_range' (s := 1) (n := maxX + 1 - x - 1) (step := 1)).imp_of_mem
          (fun {i1 i2} hi1 hi2 hne => by
            simp only [List.mem_range'] at hi1 hi2
            obtain ⟨k1, _, rfl⟩ := hi1
            obtain ⟨k2, _, rfl⟩ := hi2
            intro s hs1 hs2
            simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hs1 hs2
            obtain ⟨j1, ⟨_, hj1x, _⟩, rfl⟩ := hs1
            obtain ⟨j2, ⟨_, hj2x, _⟩, heq⟩ := hs2
            exact hne (makeSquareFinset_inj (by omega) hj1x (by omega) hj2x heq.symm).2.2.1)
    · exact hnodup_trees.imp fun {p q} hpq => by
        intro s hsp hsq
        simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range',
          decide_eq_true_eq] at hsp hsq
        obtain ⟨i1, ⟨k1, _, rfl⟩, j1, ⟨_, hj1x, _⟩, rfl⟩ := hsp
        obtain ⟨i2, ⟨k2, _, rfl⟩, j2, ⟨_, hj2x, _⟩, heq⟩ := hsq
        have hinj := makeSquareFinset_inj (by omega) hj1x (by omega) hj2x heq.symm
        exact hpq (Prod.ext hinj.1 hinj.2.1)
  have hset_eq :
      { s : Finset (Nat × Nat) |
        ∃ p1 p2 p3 p4 : Nat × Nat, ∃ lenSq : Int,
          lenSq ≥ 1 ∧ s = {p1, p2, p3, p4} ∧
          distSq p1 p2 = lenSq ∧ distSq p2 p3 = lenSq ∧
          distSq p3 p4 = lenSq ∧ distSq p4 p1 = lenSq ∧
          distSq p1 p3 = 2 * lenSq ∧ distSq p2 p4 = 2 * lenSq ∧
          p1 ∈ trees ∧ p2 ∈ trees ∧ p3 ∈ trees ∧ p4 ∈ trees } =
      ((pureSqList2 trees maxX maxY).toFinset : Set (Finset (Nat × Nat))) := by
    ext s
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset, pureSqList2, List.mem_flatMap,
      List.mem_map, List.mem_filter, List.mem_range', decide_eq_true_eq]
    constructor
    · rintro ⟨p1, p2, p3, p4, lenSq, hlen, rfl, h12, h23, h34, h41, h13, h24, hp1, hp2, hp3, hp4⟩
      obtain ⟨x, y, i, j, hi, hj, hsq⟩ :=
        exists_canonical_of_isSquare hlen h12 h23 h34 h41 h13 h24
      have hmem_corner : ∀ q ∈ makeSquareFinset x y i j, q ∈ trees := by
        intro q hq
        rw [hsq] at hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl <;> assumption
      have hxy : (x, y) ∈ trees := hmem_corner (x, y) (by simp [makeSquareFinset])
      have h2 : (x + i, y + j) ∈ trees := hmem_corner (x + i, y + j) (by simp [makeSquareFinset])
      have h3 : (x + i - j, y + j + i) ∈ trees := hmem_corner (x + i - j, y + j + i) (by simp [makeSquareFinset])
      have h4 : (x - j, y + i) ∈ trees := hmem_corner (x - j, y + i) (by simp [makeSquareFinset])
      have hxi_le : x + i ≤ maxX := hmaxX (x + i, y + j) h2
      have hyj_le : y + j ≤ maxY := hmaxY (x + i, y + j) h2
      refine ⟨(x, y), hxy, i, ⟨i - 1, by omega, by omega⟩, j,
        ⟨⟨j, by omega, by omega⟩, hj, h2, h4, h3⟩, hsq⟩
    · rintro ⟨⟨x, y⟩, hxy, i, ⟨ki, _, rfl⟩, j, ⟨_, hjx, h2, h4, h3⟩, rfl⟩
      exact makeSquareFinset_isSquare (by omega) hjx hxy h2 h3 h4
  rw [hset_eq, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnodup]

theorem part2_sample : solvePart2 (parse sampleInputPart2) = 5 := by
  rw [parse_sampleInputPart2]
  have hspec := part2_correct sampleTrees2
  unfold specPart2 at hspec
  rw [← hspec]
  rw [specPart2_eq_pureSqList2_card (maxX := 4) (maxY := 4) (by decide) (by decide) (by decide)]
  decide

theorem correctness : Correctness where
  part1_correct := Day03.part1_correct
  part2_correct := Day03.part2_correct
  part1_sample := Day03.part1_sample
  part2_sample := Day03.part2_sample

end AdventOfCode2026.Day03
