import Mathlib.Tactic
import Std.Data.String.ToNat
import Init.Data.String.Lemmas
import AdventOfCode2026.Day08.Solution

/-!
# Day 08 — Machine-Checked Proofs

Proves `Correctness` from `AdventOfCode2026/Day08/Solution.lean` without `sorry`,
`native_decide`, or custom axioms.
-/

namespace AdventOfCode2026.Day08

/-! ## Section 1: `getCharImpl` Expansion Step Invariant -/

private def expandStep (st : List Char × Nat) : List Char × Nat :=
  (st.1 ++ ((st.1.drop st.2).take (st.2 + 1)).reverse, st.2 + 1)

private lemma expandStep_grow (st : List Char × Nat) (h : st.2 < st.1.length) :
    st.1.length < (expandStep st).1.length ∧ (expandStep st).2 < (expandStep st).1.length := by
  unfold expandStep
  simp only [List.length_append, List.length_reverse, List.length_take, List.length_drop]
  omega

private lemma getCharImpl_expandStep (st : List Char × Nat) (index : Nat)
    (h : st.2 < st.1.length) :
    getCharImpl st.1 st.2 index h =
      getCharImpl (expandStep st).1 (expandStep st).2 index (expandStep_grow st h).2 := by
  have hgrow := expandStep_grow st h
  by_cases hi : index < st.1.length
  · have hi' : index < (expandStep st).1.length := Nat.lt_trans hi hgrow.1
    conv_lhs => rw [getCharImpl.eq_def]
    conv_rhs => rw [getCharImpl.eq_def]
    simp only [hi, hi', ↓reduceDIte]
    exact (List.getElem_append_left hi).symm
  · conv_lhs => rw [getCharImpl.eq_def]
    simp only [hi, ↓reduceDIte]
    rfl

private lemma getCharImpl_iterate (initSeed : List Char) (h0 : 0 < initSeed.length) :
    ∀ (k : Nat),
      ∃ (hk : (Nat.iterate expandStep k (initSeed, 0)).2 < (Nat.iterate expandStep k (initSeed, 0)).1.length),
        ∀ index, getCharImpl initSeed 0 index h0 =
          getCharImpl (Nat.iterate expandStep k (initSeed, 0)).1
            (Nat.iterate expandStep k (initSeed, 0)).2 index hk := by
  intro k
  induction k with
  | zero => exact ⟨h0, fun _ => rfl⟩
  | succ k ih =>
    obtain ⟨hk, heq⟩ := ih
    rw [Function.iterate_succ']
    exact ⟨(expandStep_grow _ hk).2, fun index => (heq index).trans (getCharImpl_expandStep _ index hk)⟩

/-! ## Section 2: Bounded `for` Loop Invariant for `solvePart1` and `solvePart2` -/

private lemma forIn_list_expand_spec (target : Nat) (initSeed : List Char) (h0 : 0 < initSeed.length) :
    ∀ (l : List Nat) (st : List Char × Nat) (hlt : st.2 < st.1.length),
      (∀ index, getCharImpl initSeed 0 index h0 = getCharImpl st.1 st.2 index hlt) →
      target ≤ st.1.length + l.length →
      let res : List Char × Nat :=
        forIn (m := Id) l st (fun _ s =>
          if target > s.1.length then
            pure (ForInStep.yield (expandStep s))
          else
            pure (ForInStep.done s))
      ∃ (hres : res.2 < res.1.length),
        target ≤ res.1.length ∧
        (∀ index, getCharImpl initSeed 0 index h0 = getCharImpl res.1 res.2 index hres) := by
  intro l
  induction l with
  | nil =>
    intro st hlt heq hlen
    simp only [List.forIn_nil, pure]
    exact ⟨hlt, by simpa using hlen, heq⟩
  | cons _ rest ih =>
    intro st hlt heq hlen
    simp only [List.forIn_cons, List.length_cons] at hlen ⊢
    by_cases hgt : target > st.1.length
    · simp only [hgt, ↓reduceIte, pure, bind]
      have hgrow := expandStep_grow st hlt
      apply ih (expandStep st) hgrow.2
      · intro index
        rw [heq index]
        exact getCharImpl_expandStep st index hlt
      · omega
    · simp only [hgt, ↓reduceIte, pure, bind]
      exact ⟨hlt, by omega, heq⟩

private lemma solve_with_start_correct (prob : Problem) (actualStart : Nat) :
    let target := actualStart + prob.length
    let result := Id.run do
      let mut currSeed := prob.seed.toList
      let mut round := 0
      for _ in [:target] do
        if target > currSeed.length then
          currSeed := currSeed ++ ((currSeed.drop round).take (round + 1)).reverse
          round := round + 1
        else
          break
      return String.ofList ((currSeed.drop (actualStart - 1)).take prob.length)
    result.length = prob.length ∧
    result.toList.zipIdx.all (fun ⟨c, idx⟩ => getChar prob.seed (actualStart - 1 + idx) = c) := by
  have hseed_pos : 0 < prob.seed.toList.length := by
    have : prob.seed.toList.length = prob.seed.length := String.length_toList
    have := prob.validSeed
    omega
  let target := actualStart + prob.length
  have hsolve_eq :
      (Id.run do
        let mut currSeed := prob.seed.toList
        let mut round := 0
        for _ in [:target] do
          if target > currSeed.length then
            currSeed := currSeed ++ ((currSeed.drop round).take (round + 1)).reverse
            round := round + 1
          else
            break
        return String.ofList ((currSeed.drop (actualStart - 1)).take prob.length)) =
      String.ofList (((forIn (m := Id) (List.range' 0 target) (prob.seed.toList, 0) (fun _ s =>
        if target > s.1.length then
          pure (ForInStep.yield (expandStep s))
        else
          pure (ForInStep.done s))).1.drop (actualStart - 1)).take prob.length) := by
    dsimp only [Id.run, pure, bind]
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    have hsize : ([:target] : Std.Legacy.Range).size = target := by simp [Std.Legacy.Range.size]
    simp only [hsize, target, expandStep]
  dsimp only
  rw [hsolve_eq]
  have hloop := forIn_list_expand_spec target prob.seed.toList hseed_pos
    (List.range' 0 target) (prob.seed.toList, 0) hseed_pos (fun _ => rfl) (by simp)
  set res : List Char × Nat :=
    forIn (m := Id) (List.range' 0 target) (prob.seed.toList, 0) (fun _ s =>
      if target > s.1.length then
        pure (ForInStep.yield (expandStep s))
      else
        pure (ForInStep.done s))
  obtain ⟨hres_lt, hres_len, hres_eq⟩ := hloop
  set outList := (res.1.drop (actualStart - 1)).take prob.length
  have hout_len : outList.length = prob.length := by
    simp only [outList, List.length_take, List.length_drop]
    omega
  constructor
  · rw [String.length_ofList, hout_len]
  · rw [String.toList_ofList, List.all_eq_true]
    intro p hp
    rcases p with ⟨c, idx⟩
    simp only [decide_eq_true_eq]
    have hmem := List.mem_zipIdx hp
    have hidx_lt : idx < outList.length := by omega
    have hc_eq : outList[idx]'hidx_lt = c := by
      have h2 : idx < outList.length ∧ c = outList[idx]'hidx_lt := by simpa using hmem.2
      exact h2.2.symm
    have hpos_lt : actualStart - 1 + idx < res.1.length := by omega
    have hchar_eq : res.1[actualStart - 1 + idx]'hpos_lt = c := by
      rw [← hc_eq]
      simp only [outList, List.getElem_take, List.getElem_drop]
    unfold getChar
    simp only [hseed_pos, ↓reduceDIte]
    rw [hres_eq (actualStart - 1 + idx)]
    rw [getCharImpl.eq_def]
    simp only [hpos_lt, ↓reduceDIte]
    exact hchar_eq

private lemma part1_correct_proof (prob : Problem) : specPart1 prob (solvePart1 prob) :=
  solve_with_start_correct prob prob.start

/-! ## Section 3: Exact Backward Recurrence for `getChar` -/

private lemma expandIter_shape (cs : List Char) (hL0 : 2 ≤ cs.length) :
    ∀ (r : Nat),
      (Nat.iterate expandStep r (cs, 0)).2 = r ∧
      (Nat.iterate expandStep r (cs, 0)).1.length = cs.length + r * (r + 1) / 2 := by
  intro r
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ']
    dsimp only [Function.comp_apply, expandStep]
    rw [ih.1, List.length_append, List.length_reverse, List.length_take, List.length_drop, ih.2]
    have h2r : 2 * r + 1 ≤ cs.length + r * (r + 1) / 2 := by
      have heven : 2 * (r * (r + 1) / 2) = r * (r + 1) := by
        have hdvd : 2 ∣ r * (r + 1) := Nat.even_mul_succ_self r |>.two_dvd
        exact Nat.mul_div_cancel' hdvd
      have hquad : 4 * r + 2 ≤ 2 * cs.length + r * (r + 1) := by
        rcases r with _ | _ | _ | r'
        · omega
        · omega
        · omega
        · have : 0 ≤ r' * r' := Nat.zero_le _
          nlinarith
      omega
    have hmin : min (r + 1) (cs.length + r * (r + 1) / 2 - r) = r + 1 := by omega
    rw [hmin]
    have htri : r * (r + 1) / 2 + (r + 1) = (r + 1) * (r + 1 + 1) / 2 := by
      have h1 : 2 * (r * (r + 1) / 2) = r * (r + 1) :=
        Nat.mul_div_cancel' (Nat.even_mul_succ_self r |>.two_dvd)
      have h2 : 2 * ((r + 1) * (r + 1 + 1) / 2) = (r + 1) * (r + 1 + 1) :=
        Nat.mul_div_cancel' (Nat.even_mul_succ_self (r + 1) |>.two_dvd)
      have h3 : (r + 1) * (r + 1 + 1) = r * (r + 1) + 2 * (r + 1) := by ring
      omega
    exact ⟨rfl, by omega⟩

private lemma getChar_recurrence (seed : String) (hL0 : 2 ≤ seed.toList.length)
    (r j idx : Nat) (hj : j ≤ r) (hidx : idx = seed.toList.length + r * (r + 1) / 2 + j) :
    getChar seed idx = getChar seed (2 * r - j) := by
  have h0 : 0 < seed.toList.length := by omega
  unfold getChar
  simp only [h0, ↓reduceDIte]
  obtain ⟨hr, heq_r⟩ := getCharImpl_iterate seed.toList h0 r
  obtain ⟨hr1, heq_r1⟩ := getCharImpl_iterate seed.toList h0 (r + 1)
  have hsh := expandIter_shape seed.toList hL0 r
  let s := Nat.iterate expandStep r (seed.toList, 0)
  have hs_len : s.1.length = seed.toList.length + r * (r + 1) / 2 := hsh.2
  have h2r : 2 * r + 1 ≤ s.1.length := by
    rw [hs_len]
    have heven : 2 * (r * (r + 1) / 2) = r * (r + 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_succ_self r |>.two_dvd)
    have hquad : 4 * r + 2 ≤ 2 * seed.toList.length + r * (r + 1) := by
      rcases r with _ | _ | _ | r'
      · omega
      · omega
      · omega
      · have : 0 ≤ r' * r' := Nat.zero_le _
        nlinarith
    omega
  have hlt_rhs : 2 * r - j < (Nat.iterate expandStep r (seed.toList, 0)).1.length := by
    change 2 * r - j < s.1.length
    omega
  have hs1_eq : Nat.iterate expandStep (r + 1) (seed.toList, 0) = expandStep s := by
    rw [Function.iterate_succ']; rfl
  have hslice_len : ((s.1.drop r).take (r + 1)).reverse.length = r + 1 := by
    simp only [List.length_reverse, List.length_take, List.length_drop]
    omega
  have hidx_eq : idx = s.1.length + j := by rw [hs_len]; exact hidx
  have hs1_fst : (Nat.iterate expandStep (r + 1) (seed.toList, 0)).1 =
      s.1 ++ ((s.1.drop r).take (r + 1)).reverse := by
    rw [hs1_eq]; unfold expandStep; rw [hsh.1]
  have hlt_lhs : idx < (Nat.iterate expandStep (r + 1) (seed.toList, 0)).1.length := by
    rw [hs1_fst, List.length_append, hslice_len]; omega
  rw [heq_r1 idx, heq_r (2 * r - j)]
  conv_lhs => rw [getCharImpl.eq_def]
  conv_rhs => rw [getCharImpl.eq_def]
  simp only [hlt_lhs, hlt_rhs, ↓reduceDIte]
  have hlt_app : s.1.length + j < (s.1 ++ ((s.1.drop r).take (r + 1)).reverse).length := by
    rw [List.length_append, hslice_len]; omega
  have hget_lhs : (Nat.iterate expandStep (r + 1) (seed.toList, 0)).1[idx]'hlt_lhs =
      (s.1 ++ ((s.1.drop r).take (r + 1)).reverse)[s.1.length + j]'hlt_app := by
    congr 1
  rw [hget_lhs, List.getElem_append_right (by omega)]
  have hget_rev : ((s.1.drop r).take (r + 1)).reverse[s.1.length + j - s.1.length]'(by
      rw [hslice_len]; omega) =
      ((s.1.drop r).take (r + 1)).reverse[j]'(by rw [hslice_len]; omega) := by
    congr 1; omega
  rw [hget_rev, List.getElem_reverse]
  have htake_len : ((s.1.drop r).take (r + 1)).length = r + 1 := by
    simp only [List.length_take, List.length_drop]; omega
  simp only [List.getElem_take, List.getElem_drop]
  congr 1
  rw [htake_len]
  omega

private lemma getChar_base (seed : String) (i : Nat) (hi : i < seed.toList.length) :
    getChar seed i = seed.toList[i]'hi := by
  have h0 : 0 < seed.toList.length := by omega
  unfold getChar
  simp only [h0, ↓reduceDIte]
  rw [getCharImpl.eq_def]
  simp only [hi, ↓reduceDIte]

private lemma two_mul_add_one_le (r : Nat) : 2 * r + 1 ≤ 2 + r * (r + 1) / 2 := by
  match r with
  | 0 | 1 | 2 => simp
  | r' + 3 =>
    have : 4 * (r' + 3) ≤ (r' + 3) * (r' + 3 + 1) := by
      rw [Nat.mul_comm (r' + 3)]
      exact Nat.mul_le_mul_right (r' + 3) (by omega)
    omega

lemma getCharFast_eq_getChar (seed : String) (hSeed : seed.length ≥ 2) (index : Nat) :
    getCharFast seed hSeed index = getChar seed index := by
  have hL0 : 2 ≤ seed.toList.length := by
    have : seed.toList.length = seed.length := String.length_toList
    omega
  induction index using Nat.strong_induction_on with
  | _ index ih =>
    rw [getCharFast.eq_def]
    by_cases hlt : index < seed.toList.length
    · simp only [hlt, ↓reduceDIte]
      exact (getChar_base seed index hlt).symm
    · simp only [hlt, ↓reduceDIte]
      set d := index - seed.toList.length
      set t := Nat.sqrt (2 * d)
      set r := if t * (t + 1) ≤ 2 * d then t else t - 1
      set j := d - r * (r + 1) / 2
      have hlo : r * (r + 1) ≤ 2 * d := by
        dsimp only [r]
        split_ifs with hle
        · exact hle
        · have hsq : t * t ≤ 2 * d := Nat.sqrt_le (2 * d)
          cases ht : t with
          | zero => simp
          | succ k =>
            rw [ht] at hsq
            simp only [Nat.add_sub_cancel]
            exact Nat.le_trans (Nat.mul_le_mul_right (k + 1) (Nat.le_succ k)) hsq
      have hhi : 2 * d < (r + 1) * (r + 2) := by
        dsimp only [r]
        split_ifs with hle
        · have hsq : 2 * d < (t + 1) * (t + 1) := Nat.lt_succ_sqrt (2 * d)
          have : (t + 1) * (t + 1) ≤ (t + 1) * (t + 2) :=
            Nat.mul_le_mul_left (t + 1) (Nat.le_succ (t + 1))
          omega
        · cases ht : t with
          | zero => simp [ht] at hle
          | succ k =>
            rw [ht] at hle
            simp only [Nat.add_sub_cancel]
            exact Nat.lt_of_not_ge hle
      have heven1 : 2 * (r * (r + 1) / 2) = r * (r + 1) :=
        Nat.mul_div_cancel' (Nat.even_mul_succ_self r |>.two_dvd)
      have heven2 : 2 * ((r + 1) * (r + 2) / 2) = (r + 1) * (r + 2) :=
        Nat.mul_div_cancel' (Nat.even_mul_succ_self (r + 1) |>.two_dvd)
      have htri_diff : (r + 1) * (r + 2) = r * (r + 1) + 2 * (r + 1) := by ring
      have hj : j ≤ r := by omega
      have hidx : index = seed.toList.length + r * (r + 1) / 2 + j := by omega
      have h2r : 2 * r + 1 ≤ 2 + r * (r + 1) / 2 := two_mul_add_one_le r
      have hsmaller : 2 * r - j < index := by omega
      change getCharFast seed hSeed (2 * r - j) = getChar seed index
      rw [ih (2 * r - j) hsmaller]
      exact (getChar_recurrence seed hL0 r j index hj hidx).symm

private lemma part2_correct_proof (prob : Problem) : specPart2 prob (solvePart2 prob) := by
  unfold specPart2 solvePart2
  dsimp only
  generalize prob.start + 100000000000000 - 1 = actualStart
  constructor
  · simp [String.length_ofList, List.length_ofFn]
  · rw [String.toList_ofList, List.all_eq_true]
    intro p hp
    rcases p with ⟨c, idx⟩
    simp only [decide_eq_true_eq]
    have hmem := List.mem_zipIdx hp
    simp only [List.length_ofFn, Nat.zero_add, Nat.sub_zero] at hmem
    have hc_eq : c = getCharFast prob.seed prob.validSeed (actualStart + idx) := by
      simpa [List.getElem_ofFn] using hmem.2.2
    rw [hc_eq, getCharFast_eq_getChar]

/-! ## Section 4: Sample Proofs -/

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

private theorem toNat?_of_digits (s : String) (n : Nat)
    (hne : s ≠ "")
    (hdig : ∀ c ∈ s.toList, c.isDigit = true)
    (hval : Nat.ofDigitChars 10 (s.toList.filter (fun x => x != '_')) 0 = n) :
    s.toNat? = some n := by
  rw [String.toNat?_eq_some_ofDigitChars (String.isNat_of_isDigit hne hdig), hval]

set_option maxRecDepth 8000 in
private lemma parse_sampleInputPart1 :
    parse sampleInputPart1 = {
      seed := "abcde"
      start := 60
      length := 8
      validSeed := by decide
      nonEmptyLength := by decide
    } := by
  unfold parse
  have hlines : sampleInputPart1.splitOn "\n" = [
      "Seed: abcde",
      "  Password start: 60",
      "  Password length: 8"
    ] := by
    unfold sampleInputPart1
    exact splitOn_eq_of_step (fuel := 80) (by decide) (by decide)
  rw [hlines]
  have ht1 : ("Seed: abcde").trimAscii.toString = "Seed: abcde" :=
    trimAscii_toString_eq _ "" _ (by decide) (by decide) (by decide) (by decide)
  have ht2 : ("  Password start: 60").trimAscii.toString = "Password start: 60" :=
    trimAscii_toString_eq _ "  " _ (by decide) (by decide) (by decide) (by decide)
  have ht3 : ("  Password length: 8").trimAscii.toString = "Password length: 8" :=
    trimAscii_toString_eq _ "  " _ (by decide) (by decide) (by decide) (by decide)
  have hs1 : ("Seed: abcde").splitOn ": " = ["Seed", "abcde"] :=
    splitOn_eq_of_step (fuel := 20) (by decide) (by decide)
  have hs2 : ("Password start: 60").splitOn ": " = ["Password start", "60"] :=
    splitOn_eq_of_step (fuel := 30) (by decide) (by decide)
  have hs3 : ("Password length: 8").splitOn ": " = ["Password length", "8"] :=
    splitOn_eq_of_step (fuel := 30) (by decide) (by decide)
  have hn60 : ("60").toNat? = some 60 := toNat?_of_digits "60" 60 (by decide) (by decide) (by decide)
  have hn8 : ("8").toNat? = some 8 := toNat?_of_digits "8" 8 (by decide) (by decide) (by decide)
  simp only [List.filterMap_cons, List.filterMap_nil, ht1, ht2, ht3,
    show ("Seed: abcde").isEmpty = false by decide,
    show ("Password start: 60").isEmpty = false by decide,
    show ("Password length: 8").isEmpty = false by decide,
    Bool.false_eq_true, ↓reduceIte, List.findSome?_cons, List.findSome?_nil,
    hs1, hs2, hs3]
  have hlen5 : 2 ≤ ("abcde").length := by decide
  simp [hn60, hn8, hlen5]

private lemma part1_sample_proof : solvePart1 (parse sampleInputPart1) = "dceacbed" := by
  rw [parse_sampleInputPart1]
  let prob : Problem := {
    seed := "abcde"
    start := 60
    length := 8
    validSeed := by decide
    nonEmptyLength := by decide
  }
  have hspec := part1_correct_proof prob
  obtain ⟨hlen, hall⟩ := hspec
  rw [List.all_eq_true] at hall
  have hlist_len : (solvePart1 prob).toList.length = 8 := by
    simpa [String.length_toList] using hlen
  have hchar : ∀ idx (h : idx < 8), (solvePart1 prob).toList[idx]'(hlist_len ▸ h) = getChar "abcde" (59 + idx) := by
    intro idx h
    have hmem : ((solvePart1 prob).toList[idx]'(hlist_len ▸ h), idx) ∈ (solvePart1 prob).toList.zipIdx := by
      rw [List.mem_iff_getElem]
      refine ⟨idx, by simp [hlist_len, h], by simp⟩
    have hok := hall _ hmem
    simp only [decide_eq_true_eq] at hok
    exact hok.symm
  have hgc : ∀ (idx : Nat), idx < 8 →
      getChar "abcde" (59 + idx) = ("dceacbed").toList.getD idx ' ' := by
    intro idx hidx
    have h0 : 0 < ("abcde").toList.length := by decide
    have hgc_eq : getChar "abcde" (59 + idx) = getCharImpl ("abcde").toList 0 (59 + idx) h0 := by
      unfold getChar; simp
    rw [hgc_eq]
    obtain ⟨h11, heq11⟩ := getCharImpl_iterate ("abcde").toList h0 11
    rw [heq11 (59 + idx), getCharImpl.eq_def]
    have hlen11 : 59 + idx < (Nat.iterate expandStep 11 (("abcde").toList, 0)).1.length := by
      have : (Nat.iterate expandStep 11 (("abcde").toList, 0)).1.length = 71 := by decide
      omega
    simp only [hlen11, ↓reduceDIte]
    interval_cases idx <;> rfl
  apply String.toList_injective
  apply List.ext_getElem
  · rw [hlist_len]; decide
  · intro i hi1 _
    have hi8 : i < 8 := hlist_len ▸ hi1
    rw [hchar i hi8, hgc i hi8]
    interval_cases i <;> rfl

private lemma step_abcde (r j idx nextIdx : Nat) (hj : j ≤ r)
    (hidx : idx = 5 + r * (r + 1) / 2 + j) (hnext : nextIdx = 2 * r - j) :
    getChar "abcde" idx = getChar "abcde" nextIdx := by
  rw [hnext]
  exact getChar_recurrence "abcde" (by decide) r j idx hj
    (by simpa [show ("abcde").toList.length = 5 by decide] using hidx)

private lemma eq_of_specPart2_sample (prob : Problem)
    (hseed : prob.seed = "abcde") (hstart : prob.start = 60) (hlen_p : prob.length = 8)
    (res : String) (hspec : specPart2 prob res) : res = "edebcaac" := by
  obtain ⟨hlen, hall⟩ := hspec
  rw [hlen_p] at hlen
  rw [hseed, hstart, List.all_eq_true] at hall
  have hlist_len : res.toList.length = 8 := by
    simpa [String.length_toList] using hlen
  have hchar : ∀ idx (h : idx < 8),
      res.toList[idx]'(hlist_len ▸ h) = getChar "abcde" (100000000000059 + idx) := by
    intro idx h
    have hmem : (res.toList[idx]'(hlist_len ▸ h), idx) ∈ res.toList.zipIdx := by
      rw [List.mem_iff_getElem]
      refine ⟨idx, by simp [hlist_len, h], by simp⟩
    have hok := hall _ hmem
    simp only [decide_eq_true_eq] at hok
    exact hok.symm
  have h0 : getChar "abcde" 100000000000059 = 'e' :=
    (step_abcde 14142135 1749874 100000000000059 26534396 (by omega) (by norm_num) (by norm_num)).trans <|
    (step_abcde 7284 2421 26534396 12147 (by omega) (by norm_num) (by norm_num)).trans <|
    (step_abcde 155 52 12147 258 (by omega) (by norm_num) (by norm_num)).trans <|
    (step_abcde 22 0 258 44 (by omega) (by norm_num) (by norm_num)).trans <|
    (step_abcde 8 3 44 13 (by omega) (by norm_num) (by norm_num)).trans <|
    (step_abcde 3 2 13 4 (by omega) (by norm_num) (by norm_num)).trans <|
    (getChar_base "abcde" 4 (by decide))
  have h1 : getChar "abcde" 100000000000060 = 'd' :=
    (step_abcde 14142135 1749875 100000000000060 26534395 (by omega) (by norm_num) (by norm_num)).trans <|
    (step_abcde 7284 2420 26534395 12148 (by omega) (by norm_num) (by norm_num)).trans <|
    (step_abcde 155 53 12148 257 (by omega) (by norm_num) (by norm_num)).trans <|
    (step_abcde 21 21 257 21 (by omega) (by norm_num) (by norm_num)).trans <|
    (step_abcde 5 1 21 9 (by omega) (by norm_num) (by norm_num)).trans <|
    (step_abcde 2 1 9 3 (by omega) (by norm_num) (by norm_num)).trans <|
    (getChar_base "abcde" 3 (by decide))
  have h2 : getChar "abcde" 100000000000061 = 'e' :=
    (step_abcde 14142135 1749876 100000000000061 26534394 (by omega) (by norm_num) (by norm_num)).trans <|
    (step_abcde 7284 2419 26534394 12149 (by omega) (by norm_num) (by norm_num)).trans <|
    (step_abcde 155 54 12149 256 (by omega) (by norm_num) (by norm_num)).trans <|
    (step_abcde 21 20 256 22 (by omega) (by norm_num) (by norm_num)).trans <|
    (step_abcde 5 2 22 8 (by omega) (by norm_num) (by norm_num)).trans <|
    (step_abcde 2 0 8 4 (by omega) (by norm_num) (by norm_num)).trans <|
    (getChar_base "abcde" 4 (by decide))
  have h3 : getChar "abcde" 100000000000062 = 'b' :=
    (step_abcde 14142135 1749877 100000000000062 26534393 (by omega) (by norm_num) (by norm_num)).trans <|
    (step_abcde 7284 2418 26534393 12150 (by omega) (by norm_num) (by norm_num)).trans <|
    (step_abcde 155 55 12150 255 (by omega) (by norm_num) (by norm_num)).trans <|
    (step_abcde 21 19 255 23 (by omega) (by norm_num) (by norm_num)).trans <|
    (step_abcde 5 3 23 7 (by omega) (by norm_num) (by norm_num)).trans <|
    (step_abcde 1 1 7 1 (by omega) (by norm_num) (by norm_num)).trans <|
    (getChar_base "abcde" 1 (by decide))
  have h4 : getChar "abcde" 100000000000063 = 'c' :=
    (step_abcde 14142135 1749878 100000000000063 26534392 (by omega) (by norm_num) (by norm_num)).trans <|
    (step_abcde 7284 2417 26534392 12151 (by omega) (by norm_num) (by norm_num)).trans <|
    (step_abcde 155 56 12151 254 (by omega) (by norm_num) (by norm_num)).trans <|
    (step_abcde 21 18 254 24 (by omega) (by norm_num) (by norm_num)).trans <|
    (step_abcde 5 4 24 6 (by omega) (by norm_num) (by norm_num)).trans <|
    (step_abcde 1 0 6 2 (by omega) (by norm_num) (by norm_num)).trans <|
    (getChar_base "abcde" 2 (by decide))
  have h5 : getChar "abcde" 100000000000064 = 'a' :=
    (step_abcde 14142135 1749879 100000000000064 26534391 (by omega) (by norm_num) (by norm_num)).trans <|
    (step_abcde 7284 2416 26534391 12152 (by omega) (by norm_num) (by norm_num)).trans <|
    (step_abcde 155 57 12152 253 (by omega) (by norm_num) (by norm_num)).trans <|
    (step_abcde 21 17 253 25 (by omega) (by norm_num) (by norm_num)).trans <|
    (step_abcde 5 5 25 5 (by omega) (by norm_num) (by norm_num)).trans <|
    (step_abcde 0 0 5 0 (by omega) (by norm_num) (by norm_num)).trans <|
    (getChar_base "abcde" 0 (by decide))
  have h6 : getChar "abcde" 100000000000065 = 'a' :=
    (step_abcde 14142135 1749880 100000000000065 26534390 (by omega) (by norm_num) (by norm_num)).trans <|
    (step_abcde 7284 2415 26534390 12153 (by omega) (by norm_num) (by norm_num)).trans <|
    (step_abcde 155 58 12153 252 (by omega) (by norm_num) (by norm_num)).trans <|
    (step_abcde 21 16 252 26 (by omega) (by norm_num) (by norm_num)).trans <|
    (step_abcde 6 0 26 12 (by omega) (by norm_num) (by norm_num)).trans <|
    (step_abcde 3 1 12 5 (by omega) (by norm_num) (by norm_num)).trans <|
    (step_abcde 0 0 5 0 (by omega) (by norm_num) (by norm_num)).trans <|
    (getChar_base "abcde" 0 (by decide))
  have h7 : getChar "abcde" 100000000000066 = 'c' :=
    (step_abcde 14142135 1749881 100000000000066 26534389 (by omega) (by norm_num) (by norm_num)).trans <|
    (step_abcde 7284 2414 26534389 12154 (by omega) (by norm_num) (by norm_num)).trans <|
    (step_abcde 155 59 12154 251 (by omega) (by norm_num) (by norm_num)).trans <|
    (step_abcde 21 15 251 27 (by omega) (by norm_num) (by norm_num)).trans <|
    (step_abcde 6 1 27 11 (by omega) (by norm_num) (by norm_num)).trans <|
    (step_abcde 3 0 11 6 (by omega) (by norm_num) (by norm_num)).trans <|
    (step_abcde 1 0 6 2 (by omega) (by norm_num) (by norm_num)).trans <|
    (getChar_base "abcde" 2 (by decide))
  apply String.toList_injective
  apply List.ext_getElem
  · rw [hlist_len]; decide
  · intro i hi1 _
    have hi8 : i < 8 := hlist_len ▸ hi1
    rw [hchar i hi8]
    interval_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
    · exact h7

private lemma part2_sample_proof : solvePart2 (parse sampleInputPart2) = "edebcaac" := by
  have hparse : parse sampleInputPart2 = {
      seed := "abcde"
      start := 60
      length := 8
      validSeed := by decide
      nonEmptyLength := by decide
    } := parse_sampleInputPart1
  exact eq_of_specPart2_sample (parse sampleInputPart2)
    (congrArg Problem.seed hparse)
    (congrArg Problem.start hparse)
    (congrArg Problem.length hparse)
    (solvePart2 (parse sampleInputPart2))
    (part2_correct_proof (parse sampleInputPart2))

theorem correctness : Correctness where
  part1_correct := part1_correct_proof
  part2_correct := part2_correct_proof
  part1_sample := part1_sample_proof
  part2_sample := part2_sample_proof

end AdventOfCode2026.Day08
