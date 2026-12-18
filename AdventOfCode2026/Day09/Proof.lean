import Mathlib.Tactic
import Init.Data.String.Lemmas
import AdventOfCode2026.Day09.Solution

/-!
# Day 09 — Machine-Checked Proofs

Proves `AdventOfCode2026.Day09.Correctness`:
- Section 1: Generic loop helpers, `printingCost` sum equivalence, and `part1Partial_correct`.
- Section 2: Sample input parsing, local fixed-point uniqueness, and `part1Partial_sample`.
- Section 3: General Edmonds' Blossom soundness & completeness (`edmondsAugment`, Tutte–Berge).
- Section 4: Gadget graph bijection, `part1_correct`, and `part1_sample`.
- Section 5: Part 2 BFS verifier, edge-level propagation + subtour invariants, `part2_correct`, and `part2_sample`.
-/

namespace AdventOfCode2026.Day09

/-! ## Section 1: Loop Helpers, `printingCost`, and `part1Partial_correct` -/

private lemma forIn_list_inv {α β : Type} (I : β → Prop) (l : List α) (init : β)
    (f : α → β → Id (ForInStep β))
    (hinit : I init)
    (hstep : ∀ a ∈ l, ∀ s, I s →
      match f a s with | .yield s' => I s' | .done s' => I s') :
    I (forIn (m := Id) l init f) := by
  induction l generalizing init with
  | nil => exact hinit
  | cons a tl ih =>
    simp only [List.forIn_cons, bind]
    have h1 := hstep a (List.mem_cons_self ..) init hinit
    cases hf : f a init with
    | done s' =>
      rw [hf] at h1
      exact h1
    | yield s' =>
      rw [hf] at h1
      exact ih s' h1 (fun b hb => hstep b (List.mem_cons_of_mem a hb))

private lemma forIn_list_inv_done {α β : Type} (I : β → Prop) (D : β → Prop)
    (l : List α) (init : β) (f : α → β → Id (ForInStep β))
    (hinit : I init)
    (hstep : ∀ a ∈ l, ∀ s, I s →
      match f a s with | .yield s' => I s' | .done s' => I s' ∧ D s') :
    I (forIn (m := Id) l init f) :=
  forIn_list_inv I l init f hinit (fun a ha s hs => by
    have h := hstep a ha s hs
    cases hf : f a s with
    | yield s' => rw [hf] at h; exact h
    | done s' => rw [hf] at h; exact h.1)

private def cellWeight (c : TraceCell) : Nat :=
  match c with
  | .obstruction => 0
  | .damaged => 0
  | .vertical => 2
  | .horizontal => 3
  | .down_and_right => 5
  | .down_and_left => 7
  | .up_and_right => 11
  | .up_and_left => 13

private lemma forIn_range'_sum (n : Nat) (f : Nat → Nat) (init : Nat) :
    forIn (m := Id) (List.range' 0 n) init (fun i acc => pure (ForInStep.yield (acc + f i))) =
      init + ∑ i : Fin n, f i.val := by
  have hgen : ∀ (start len acc : Nat),
      forIn (m := Id) (List.range' start len) acc (fun i a => pure (ForInStep.yield (a + f i))) =
        acc + ∑ i : Fin len, f (start + i.val) := by
    intro start len
    induction len generalizing start with
    | zero => intro acc; simp [List.range', pure]
    | succ len ih =>
      intro acc
      rw [List.range'_succ, List.forIn_cons]
      change forIn (m := Id) (List.range' (start + 1) len) (acc + f start)
        (fun i a => pure (ForInStep.yield (a + f i))) = _
      rw [ih (start + 1) (acc + f start)]
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.add_zero, Fin.val_succ]
      have hshift : ∀ i : Fin len, start + 1 + i.val = start + (i.val + 1) := fun i => by omega
      simp_rw [hshift]
      exact Nat.add_assoc acc (f start) _
  simpa using hgen 0 n init

private lemma printingCost_eq_nested_forIn (R C : Nat) [NeZero R] [NeZero C]
    (sol : Matrix (Fin R) (Fin C) TraceCell) :
    forIn (m := Id) (List.range' 0 R) 0 (fun y acc =>
      pure (ForInStep.yield
        (forIn (m := Id) (List.range' 0 C) acc (fun x acc2 =>
          pure (ForInStep.yield (acc2 +
            if hy : y < R then
              if hx : x < C then (1 + y + 1000 * x) * cellWeight (sol ⟨y, hy⟩ ⟨x, hx⟩)
              else 0
            else 0)))))) =
    printingCost R C sol := by
  have hinner : ∀ y (acc : Nat),
      forIn (m := Id) (List.range' 0 C) acc (fun x acc2 =>
        pure (ForInStep.yield (acc2 +
          if hy : y < R then
            if hx : x < C then (1 + y + 1000 * x) * cellWeight (sol ⟨y, hy⟩ ⟨x, hx⟩)
            else 0
          else 0))) =
      acc + ∑ x : Fin C,
        if hy : y < R then (1 + y + 1000 * x.val) * cellWeight (sol ⟨y, hy⟩ x) else 0 := by
    intro y acc
    rw [forIn_range'_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    simp [x.isLt]
  simp_rw [hinner]
  have houter : forIn (m := Id) (List.range' 0 R) (0 : Nat) (fun y acc =>
      pure (ForInStep.yield (acc + ∑ x : Fin C, if hy : y < R then (1 + y + 1000 * x.val) * cellWeight (sol ⟨y, hy⟩ x) else 0))) =
      (0 : Nat) + ∑ y : Fin R, ∑ x : Fin C, if hy : y.val < R then (1 + y.val + 1000 * x.val) * cellWeight (sol ⟨y.val, hy⟩ x) else 0 :=
    forIn_range'_sum R
      (fun y => ∑ x : Fin C, if hy : y < R then (1 + y + 1000 * x.val) * cellWeight (sol ⟨y, hy⟩ x) else 0) 0
  refine houter.trans ?_
  change (0 : Nat) + _ = _
  rw [Nat.zero_add]
  unfold printingCost
  rw [Finset.sum_product]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  simp only [Fin.is_lt, ↓reduceDIte]
  rfl

private def arrToMat (R C : Nat) (arr : Array TraceCell) : Matrix (Fin R) (Fin C) TraceCell :=
  fun y x => arr[y.val * C + x.val]!

private lemma checkNbr_eq_compat (R C : Nat) [NeZero R] [NeZero C]
    (arr : Array TraceCell) (hsize : arr.size = R * C)
    (y : Fin R) (x : Fin C) (c : TraceCell) (hc : c ∈ allPipes) :
    let checkNbr (want : Bool) (ny nx : Int) (opp : Direction) : Bool :=
      if ny < 0 || ny ≥ R || nx < 0 || nx ≥ C then !want
      else
        let nc := arr[ny.toNat * C + nx.toNat]!
        match cellEdgeReq nc opp with
        | .free => true
        | .on => want
        | .off => !want
    (checkNbr (cellEdgeReq c .up == .on) ((y.val : Int) - 1) x.val .down &&
     checkNbr (cellEdgeReq c .down == .on) ((y.val : Int) + 1) x.val .up &&
     checkNbr (cellEdgeReq c .left == .on) y.val ((x.val : Int) - 1) .right &&
     checkNbr (cellEdgeReq c .right == .on) y.val ((x.val : Int) + 1) .left) =
    isLocallyCompatible R C (arrToMat R C arr) y x c := by
  have hc_ne : c ≠ .obstruction ∧ c ≠ .damaged := by
    simp only [allPipes, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  unfold isLocallyCompatible
  cases c with
  | obstruction => exact absurd rfl hc_ne.1
  | damaged => exact absurd rfl hc_ne.2
  | vertical | horizontal | down_and_right | down_and_left | up_and_right | up_and_left =>
    dsimp only [arrToMat]
    have hy := y.isLt
    have hx := x.isLt
    have hdir : ∀ (want : Bool) (opp : Direction) (ny nx : Int)
        (hcond_b : Bool) (hpy : ny ≥ 0 ∧ ny < R ∧ nx ≥ 0 ∧ nx < C → Prop),
        True := fun _ _ _ _ _ _ => trivial
    congr 1; congr 1; congr 1
    · -- Up
      by_cases h : y.val > 0
      · have hcond : (decide ((y.val : Int) - 1 < 0) || decide ((y.val : Int) - 1 ≥ R) ||
                      decide ((x.val : Int) < 0) || decide ((x.val : Int) ≥ C)) = false := by
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
        rw [dif_pos h, hcond]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hto : ((y.val : Int) - 1).toNat = y.val - 1 := by omega
        simp only [hto, Int.toNat_natCast]; rfl
      · have hcond : (decide ((y.val : Int) - 1 < 0) || decide ((y.val : Int) - 1 ≥ R) ||
                      decide ((x.val : Int) < 0) || decide ((x.val : Int) ≥ C)) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
        rw [dif_neg h, hcond]; simp only [↓reduceIte]
    · -- Down
      by_cases h : y.val + 1 < R
      · have hcond : (decide ((y.val : Int) + 1 < 0) || decide ((y.val : Int) + 1 ≥ R) ||
                      decide ((x.val : Int) < 0) || decide ((x.val : Int) ≥ C)) = false := by
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
        rw [dif_pos h, hcond]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hto : ((y.val : Int) + 1).toNat = y.val + 1 := by omega
        simp only [hto, Int.toNat_natCast]; rfl
      · have hcond : (decide ((y.val : Int) + 1 < 0) || decide ((y.val : Int) + 1 ≥ R) ||
                      decide ((x.val : Int) < 0) || decide ((x.val : Int) ≥ C)) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
        rw [dif_neg h, hcond]; simp only [↓reduceIte]
    · -- Left
      by_cases h : x.val > 0
      · have hcond : (decide ((y.val : Int) < 0) || decide ((y.val : Int) ≥ R) ||
                      decide ((x.val : Int) - 1 < 0) || decide ((x.val : Int) - 1 ≥ C)) = false := by
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
        rw [dif_pos h, hcond]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hto : ((x.val : Int) - 1).toNat = x.val - 1 := by omega
        simp only [hto, Int.toNat_natCast]; rfl
      · have hcond : (decide ((y.val : Int) < 0) || decide ((y.val : Int) ≥ R) ||
                      decide ((x.val : Int) - 1 < 0) || decide ((x.val : Int) - 1 ≥ C)) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
        rw [dif_neg h, hcond]; simp only [↓reduceIte]
    · -- Right
      by_cases h : x.val + 1 < C
      · have hcond : (decide ((y.val : Int) < 0) || decide ((y.val : Int) ≥ R) ||
                      decide ((x.val : Int) + 1 < 0) || decide ((x.val : Int) + 1 ≥ C)) = false := by
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
        rw [dif_pos h, hcond]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hto : ((x.val : Int) + 1).toNat = x.val + 1 := by omega
        simp only [hto, Int.toNat_natCast]; rfl
      · have hcond : (decide ((y.val : Int) < 0) || decide ((y.val : Int) ≥ R) ||
                      decide ((x.val : Int) + 1 < 0) || decide ((x.val : Int) + 1 ≥ C)) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
        rw [dif_neg h, hcond]; simp only [↓reduceIte]

private lemma foldl_unique_aux {α : Type} (p : α → Bool) (l : List α)
    (found : Option α) (cnt : Nat) :
    let res := l.foldl (fun (acc : Option α × Nat) a => if p a then (some a, acc.2 + 1) else acc) (found, cnt)
    res.2 = cnt + (l.filter p).length ∧
    (∀ x, l.filter p = [x] → res.1 = some x) ∧
    (l.filter p = [] → res.1 = found) := by
  induction l generalizing found cnt with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldl_cons, List.filter_cons]
    by_cases hpa : p a = true
    · simp only [hpa, ↓reduceIte]
      obtain ⟨h1, h2, h3⟩ := ih (some a) (cnt + 1)
      refine ⟨by simp [h1]; omega, ?_, ?_⟩
      · intro x hx
        have hnil : tl.filter p = [] := by
          cases htl : tl.filter p with
          | nil => rfl
          | cons b bs => rw [htl] at hx; injection hx with _ h2'
        have hax : a = x := by rw [hnil] at hx; injection hx
        rw [h3 hnil, hax]
      · intro h; cases h
    · have hpf : p a = false := Bool.eq_false_iff.mpr hpa
      simp only [hpf, Bool.false_eq_true, ↓reduceIte]
      exact ih found cnt

private lemma forIn_list_eq_foldl {α β : Type} (l : List α) (init : β) (f : α → β → β) :
    forIn (m := Id) l init (fun a s => pure (ForInStep.yield (f a s))) =
      l.foldl (fun s a => f a s) init := by
  induction l generalizing init with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.forIn_cons, List.foldl_cons, bind, pure]
    exact ih (f a init)

private lemma unique_pipe_check (p : TraceCell → Bool)
    (hnd : p .obstruction = false ∧ p .damaged = false) :
    let res := Id.run do
      let mut found : Option TraceCell := none
      let mut count : Nat := 0
      for c in allPipes do
        if p c then
          found := some c
          count := count + 1
      if count == 1 then found else none
    ∀ c : TraceCell, res = some c ↔ (p c = true ∧ ∀ c', p c' = true → c' = c) := by
  intro res c
  have hstep_eq : (fun (a : TraceCell) (s : Option TraceCell × Nat) =>
      (if p a = true then pure (f := Id) (ForInStep.yield (some a, s.2 + 1))
       else pure (ForInStep.yield (s.1, s.2)))) =
      (fun (a : TraceCell) (s : Option TraceCell × Nat) =>
      pure (f := Id) (ForInStep.yield (if p a then (some a, s.2 + 1) else s))) := by
    funext a s; split_ifs <;> rfl
  have hres : res =
      let r := allPipes.foldl (fun (acc : Option TraceCell × Nat) a =>
        if p a then (some a, acc.2 + 1) else acc) (none, 0)
      if r.2 == 1 then r.1 else none := by
    dsimp only [res, Id.run, bind]
    rw [hstep_eq, forIn_list_eq_foldl]
  rw [hres]
  dsimp only
  obtain ⟨hcnt, hsing, _⟩ := foldl_unique_aux p allPipes none 0
  simp only [Nat.zero_add] at hcnt
  have hmem_all : ∀ x : TraceCell, p x = true → x ∈ allPipes := by
    intro x hx
    cases x <;> simp_all [allPipes]
  have hnodup : allPipes.Nodup := by decide
  constructor
  · intro h
    by_cases h1 : (allPipes.filter p).length = 1
    · rw [hcnt, h1] at h
      simp only [beq_self_eq_true, ↓reduceIte] at h
      obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp h1
      rw [hsing x hx] at h
      injection h with hxc
      subst hxc
      have hxmem : x ∈ allPipes.filter p := by rw [hx]; simp
      rw [List.mem_filter] at hxmem
      refine ⟨hxmem.2, fun c' hc' => ?_⟩
      have hc'mem : c' ∈ allPipes.filter p := List.mem_filter.mpr ⟨hmem_all c' hc', hc'⟩
      rw [hx, List.mem_singleton] at hc'mem
      exact hc'mem
    · have hne : ((allPipes.filter p).length == 1) = false := beq_false_of_ne h1
      rw [hcnt, hne] at h
      simp at h
  · rintro ⟨hpc, huniq⟩
    have hfilt : allPipes.filter p = [c] := by
      have hmem : c ∈ allPipes.filter p := List.mem_filter.mpr ⟨hmem_all c hpc, hpc⟩
      have hsub : ∀ x ∈ allPipes.filter p, x = c := fun x hx =>
        huniq x (List.mem_filter.mp hx).2
      have hndf : (allPipes.filter p).Nodup := hnodup.filter p
      cases hf : allPipes.filter p with
      | nil => rw [hf] at hmem; simp at hmem
      | cons a tl =>
        have ha : a = c := hsub a (by rw [hf]; simp)
        subst ha
        cases tl with
        | nil => rfl
        | cons b bs =>
          have hb : b = a := hsub b (by rw [hf]; simp)
          rw [hf, List.nodup_cons] at hndf
          exact absurd (hb ▸ List.mem_cons_self ..) hndf.1
    rw [hcnt, hfilt]
    simp only [List.length_singleton, beq_self_eq_true, ↓reduceIte]
    exact hsing c hfilt

private lemma array_getElem!_set! {α : Type} [Inhabited α] (arr : Array α) (i j : Nat) (v : α)
    (hi : i < arr.size) (hj : j < arr.size) :
    (arr.set! i v)[j]! = if i = j then v else arr[j]! := by
  have hsize : (arr.set! i v).size = arr.size := by simp [Array.set!_eq_setIfInBounds]
  have hj' : j < (arr.set! i v).size := by omega
  rw [getElem!_pos (arr.set! i v) j hj', getElem!_pos arr j hj]
  simp only [Array.set!_eq_setIfInBounds, Array.setIfInBounds, hi, ↓reduceDIte, Array.getElem_set]

private lemma isLocallyCompatible_eq_of_nbrs {R C : Nat} [NeZero R] [NeZero C]
    {s1 s2 : Matrix (Fin R) (Fin C) TraceCell} (y : Fin R) (x : Fin C)
    (hu : ∀ h : y.val > 0, s1 ⟨y.val - 1, by omega⟩ x = s2 ⟨y.val - 1, by omega⟩ x)
    (hd : ∀ h : y.val + 1 < R, s1 ⟨y.val + 1, h⟩ x = s2 ⟨y.val + 1, h⟩ x)
    (hl : ∀ h : x.val > 0, s1 y ⟨x.val - 1, by omega⟩ = s2 y ⟨x.val - 1, by omega⟩)
    (hr : ∀ h : x.val + 1 < C, s1 y ⟨x.val + 1, h⟩ = s2 y ⟨x.val + 1, h⟩) :
    ∀ c, isLocallyCompatible R C s1 y x c = isLocallyCompatible R C s2 y x c := by
  intro c
  unfold isLocallyCompatible
  cases c <;> try rfl
  all_goals
    dsimp only
    congr 1; congr 1; congr 1
    · split_ifs with h <;> [rw [hu h]; rfl]
    · split_ifs with h <;> [rw [hd h]; rfl]
    · split_ifs with h <;> [rw [hl h]; rfl]
    · split_ifs with h <;> [rw [hr h]; rfl]

private lemma arr_set_toMat {R C : Nat} [NeZero C] (arr : Array TraceCell) (hsize : arr.size = R * C)
    (y : Fin R) (x : Fin C) (c : TraceCell) :
    arrToMat R C (arr.set! (y.val * C + x.val) c) =
      fun y' x' => if y' = y ∧ x' = x then c else arrToMat R C arr y' x' := by
  funext y' x'
  unfold arrToMat
  have hlt1 : y.val * C + x.val < arr.size := by
    rw [hsize]
    have : y.val * C + C ≤ R * C := by
      have := Nat.mul_le_mul_right C (Nat.succ_le_of_lt y.isLt)
      simpa [Nat.succ_mul] using this
    omega
  have hlt2 : y'.val * C + x'.val < arr.size := by
    rw [hsize]
    have : y'.val * C + C ≤ R * C := by
      have := Nat.mul_le_mul_right C (Nat.succ_le_of_lt y'.isLt)
      simpa [Nat.succ_mul] using this
    omega
  rw [array_getElem!_set! arr _ _ c hlt1 hlt2]
  split_ifs with heq1 heq2 heq2
  · rfl
  · exfalso; apply heq2
    have hdiv : (y.val * C + x.val) / C = y.val := by
      rw [Nat.mul_comm, Nat.mul_add_div (Nat.pos_of_ne_zero (NeZero.ne C)),
          Nat.div_eq_of_lt x.isLt, Nat.add_zero]
    have hdiv' : (y'.val * C + x'.val) / C = y'.val := by
      rw [Nat.mul_comm, Nat.mul_add_div (Nat.pos_of_ne_zero (NeZero.ne C)),
          Nat.div_eq_of_lt x'.isLt, Nat.add_zero]
    have hy : y' = y := Fin.ext (by rw [← hdiv', ← hdiv, heq1])
    have hx : x' = x := Fin.ext (by
      have hy' : y'.val = y.val := congrArg Fin.val hy
      rw [hy'] at heq1
      omega)
    exact ⟨hy, hx⟩
  · exfalso; apply heq1
    rw [heq2.1, heq2.2]
  · rfl

private def nonDamagedCount (n : Nat) (arr : Array TraceCell) : Nat :=
  ((List.range n).filter (fun i => arr[i]! != .damaged)).length

private lemma nonDamagedCount_le (n : Nat) (arr : Array TraceCell) :
    nonDamagedCount n arr ≤ n := by
  unfold nonDamagedCount
  calc ((List.range n).filter _).length ≤ (List.range n).length := List.length_filter_le ..
    _ = n := List.length_range

private lemma nonDamagedCount_set_damaged {n : Nat} (arr : Array TraceCell)
    (hsize : arr.size = n) (idx : Nat) (hidx : idx < n) (c : TraceCell)
    (hold : arr[idx]! = .damaged) (hnew : c ≠ .damaged) :
    nonDamagedCount n (arr.set! idx c) = nonDamagedCount n arr + 1 := by
  unfold nonDamagedCount
  have hlt : idx < arr.size := by omega
  have hfilter : ∀ l : List Nat, l.Nodup → (∀ j ∈ l, j < n) →
      (l.filter (fun i => (arr.set! idx c)[i]! != .damaged)).length =
      (l.filter (fun i => arr[i]! != .damaged)).length + (if idx ∈ l then 1 else 0) := by
    intro l hnd hmem
    induction l with
    | nil => simp
    | cons a tl ih =>
      rw [List.nodup_cons] at hnd
      have ha : a < n := hmem a (List.mem_cons_self ..)
      have ha' : a < arr.size := by omega
      have htl := ih hnd.2 (fun j hj => hmem j (List.mem_cons_of_mem a hj))
      simp only [List.filter_cons, List.mem_cons]
      rw [array_getElem!_set! arr idx a c hlt ha']
      by_cases hea : idx = a
      · subst hea
        have hnot : idx ∉ tl := hnd.1
        simp only [↓reduceIte, hnot, or_false]
        rw [hold]
        have hne : (c != .damaged) = true := bne_iff_ne.mpr hnew
        simp only [hne, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        simpa [hnot] using htl
      · simp only [hea, ↓reduceIte, false_or]
        have hne : idx ≠ a := hea
        by_cases hda : (arr[a]! != .damaged) = true
        · simp only [hda, ↓reduceIte, List.length_cons, htl]
          omega
        · simp only [hda, Bool.false_eq_true, ↓reduceIte, htl]
  have h := hfilter (List.range n) List.nodup_range (fun j hj => List.mem_range.mp hj)
  have hmem : idx ∈ List.range n := List.mem_range.mpr hidx
  simpa [hmem] using h

private structure PartialInv (grid : Grid) (cells : Array TraceCell)
    (q : Array Nat) (inQ : Array Bool) (qh : Nat) : Prop where
  hcells_size : cells.size = grid.rows * grid.cols
  hinQ_size : inQ.size = grid.rows * grid.cols
  hqh_le : qh ≤ q.size
  hq_lt : ∀ k < q.size, q[k]! < grid.rows * grid.cols
  hreach : localReachable grid.rows grid.cols grid.cells (arrToMat grid.rows grid.cols cells)
  hq_bound : q.size ≤ grid.rows * grid.cols + 4 * nonDamagedCount (grid.rows * grid.cols) cells
  hinQ_mem : ∀ i < grid.rows * grid.cols, inQ[i]! = true →
    ∃ k, qh ≤ k ∧ k < q.size ∧ q[k]! = i
  hded_mem : ∀ (y : Fin grid.rows) (x : Fin grid.cols) (c : TraceCell),
    isLocallyDeducible grid.rows grid.cols (arrToMat grid.rows grid.cols cells) y x c →
    ∃ k, qh ≤ k ∧ k < q.size ∧ q[k]! = y.val * grid.cols + x.val

private lemma array_getElem!_push {α : Type} [Inhabited α] (arr : Array α) (v : α) (k : Nat)
    (hk : k < arr.size + 1) :
    (arr.push v)[k]! = if k < arr.size then arr[k]! else v := by
  have hsize : (arr.push v).size = arr.size + 1 := Array.size_push ..
  have hk' : k < (arr.push v).size := by omega
  rw [getElem!_pos (arr.push v) k hk']
  by_cases hlt : k < arr.size
  · rw [if_pos hlt, Array.getElem_push_lt hlt, getElem!_pos arr k hlt]
  · rw [if_neg hlt]
    have heq : k = arr.size := by omega
    subst heq
    rw [Array.getElem_push_eq]

private lemma push_nbr_step {numCells : Nat} (cells : Array TraceCell)
    (q : Array Nat) (inQ : Array Bool) (qh ni : Nat)
    (hni : ni < numCells)
    (hinQ_size : inQ.size = numCells)
    (hqh_le : qh ≤ q.size)
    (hq_lt : ∀ k < q.size, q[k]! < numCells)
    (hinQ_mem : ∀ i < numCells, inQ[i]! = true → ∃ k, qh ≤ k ∧ k < q.size ∧ q[k]! = i) :
    let res : Array Nat × Array Bool :=
      if cells[ni]! == .damaged && !inQ[ni]! then (q.push ni, inQ.set! ni true) else (q, inQ)
    res.2.size = numCells ∧
    qh ≤ res.1.size ∧
    res.1.size ≤ q.size + 1 ∧
    (∀ k < res.1.size, res.1[k]! < numCells) ∧
    (∀ k < q.size, res.1[k]! = q[k]!) ∧
    (∀ i < numCells, res.2[i]! = true → ∃ k, qh ≤ k ∧ k < res.1.size ∧ res.1[k]! = i) ∧
    (cells[ni]! = .damaged → ∃ k, qh ≤ k ∧ k < res.1.size ∧ res.1[k]! = ni) := by
  dsimp only
  split_ifs with hcond
  · simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hcond
    refine ⟨by simp [Array.set!_eq_setIfInBounds, hinQ_size],
            by simp; omega, by simp, ?_, ?_, ?_, ?_⟩
    · intro k hk
      rw [Array.size_push] at hk
      rw [array_getElem!_push q ni k hk]
      split_ifs with hlt
      · exact hq_lt k hlt
      · exact hni
    · intro k hk
      rw [array_getElem!_push q ni k (by omega), if_pos hk]
    · intro i hi htrue
      rw [array_getElem!_set! inQ ni i true (by omega) (by omega)] at htrue
      by_cases heq : ni = i
      · subst heq
        refine ⟨q.size, hqh_le, by simp, ?_⟩
        rw [array_getElem!_push q ni q.size (by omega)]
        simp
      · rw [if_neg heq] at htrue
        obtain ⟨k, hk1, hk2, hk3⟩ := hinQ_mem i hi htrue
        refine ⟨k, hk1, by simp; omega, ?_⟩
        rw [array_getElem!_push q ni k (by omega), if_pos hk2, hk3]
    · intro _
      refine ⟨q.size, hqh_le, by simp, ?_⟩
      rw [array_getElem!_push q ni q.size (by omega)]
      simp
  · refine ⟨hinQ_size, hqh_le, Nat.le_succ _, hq_lt, fun _ _ => rfl, hinQ_mem, ?_⟩
    intro hdam
    have hin : inQ[ni]! = true := by
      by_contra hf
      have hff : inQ[ni]! = false := Bool.eq_false_iff.mpr hf
      apply hcond
      simp [hdam, hff]
    exact hinQ_mem ni hni hin

private lemma forIn_range'_done_or_step {β : Type} (I : Nat → β → Prop) (D : β → Prop)
    (n : Nat) (init : β) (f : Nat → β → Id (ForInStep β))
    (hinit : I 0 init)
    (hstep : ∀ k < n, ∀ s, I k s →
      match f k s with
      | .yield s' => I (k + 1) s'
      | .done s' => I k s' ∧ D s') :
    (∃ k ≤ n, I k (forIn (m := Id) (List.range' 0 n) init f) ∧
      (k < n → D (forIn (m := Id) (List.range' 0 n) init f))) := by
  have hgen : ∀ (start len : Nat) (s : β), I start s →
      (∀ k, start ≤ k → k < start + len → ∀ t, I k t →
        match f k t with
        | .yield t' => I (k + 1) t'
        | .done t' => I k t' ∧ D t') →
      ∃ k, start ≤ k ∧ k ≤ start + len ∧
        I k (forIn (m := Id) (List.range' start len) s f) ∧
        (k < start + len → D (forIn (m := Id) (List.range' start len) s f)) := by
    intro start len
    induction len generalizing start with
    | zero =>
      intro s hs _
      exact ⟨start, le_rfl, by omega, hs, fun h => by omega⟩
    | succ len ih =>
      intro s hs hst
      rw [List.range'_succ]
      simp only [List.forIn_cons, bind]
      have h1 := hst start le_rfl (by omega) s hs
      cases hf : f start s with
      | done s' =>
        rw [hf] at h1
        exact ⟨start, le_rfl, by omega, h1.1, fun _ => h1.2⟩
      | yield s' =>
        rw [hf] at h1
        obtain ⟨k, hk1, hk2, hIk, hDk⟩ := ih (start + 1) s' h1 (fun j hj1 hj2 =>
          hst j (by omega) (by omega))
        exact ⟨k, by omega, by omega, hIk, fun hlt => hDk (by omega)⟩
  obtain ⟨k, _, hk2, hIk, hDk⟩ := hgen 0 n init hinit (fun j _ hj => hstep j (by omega))
  exact ⟨k, by omega, hIk, fun hlt => hDk (by omega)⟩

private lemma forIn_range'_inv_or_done {β : Type} (I : Nat → β → Prop) (D : β → Prop)
    (n : Nat) (init : β) (f : Nat → β → Id (ForInStep β))
    (hinit : I 0 init)
    (hstep : ∀ k < n, ∀ s, I k s →
      match f k s with
      | .yield s' => I (k + 1) s'
      | .done s' => D s') :
    I n (forIn (m := Id) (List.range' 0 n) init f) ∨
      D (forIn (m := Id) (List.range' 0 n) init f) := by
  have hgen : ∀ (start len : Nat) (s : β), I start s →
      (∀ k, start ≤ k → k < start + len → ∀ t, I k t →
        match f k t with
        | .yield t' => I (k + 1) t'
        | .done t' => D t') →
      I (start + len) (forIn (m := Id) (List.range' start len) s f) ∨
        D (forIn (m := Id) (List.range' start len) s f) := by
    intro start len
    induction len generalizing start with
    | zero =>
      intro s hs _
      exact Or.inl (by simpa [pure] using hs)
    | succ len ih =>
      intro s hs hst
      rw [List.range'_succ]
      simp only [List.forIn_cons, bind]
      have h1 := hst start le_rfl (by omega) s hs
      cases hf : f start s with
      | done s' =>
        rw [hf] at h1
        exact Or.inr h1
      | yield s' =>
        rw [hf] at h1
        have h2 := ih (start + 1) s' h1 (fun j hj1 hj2 => hst j (by omega) (by omega))
        simpa [Nat.add_assoc, Nat.add_comm 1 len] using h2
  simpa using hgen 0 n init hinit (fun j _ hj => hstep j (by omega))

private def pushNbrStep (cells : Array TraceCell) (cond : Prop) [Decidable cond] (ni : Nat)
    (p : Array Nat × Array Bool) : Array Nat × Array Bool :=
  if cond then
    if (cells[ni]! == TraceCell.damaged && !p.2[ni]!) = true then
      (p.1.push ni, p.2.set! ni true)
    else p
  else p

private lemma pushNbrStep_eq_ite {α : Type} (cells : Array TraceCell) (cond : Prop) [Decidable cond]
    (ni : Nat) (q : Array Nat) (inQ : Array Bool) (k : Array Nat × Array Bool → α) :
    (if cond then
      if (cells[ni]! == TraceCell.damaged && !inQ[ni]!) = true then
        k (q.push ni, inQ.set! ni true)
      else k (q, inQ)
    else k (q, inQ)) = k (pushNbrStep cells cond ni (q, inQ)) := by
  unfold pushNbrStep
  by_cases h1 : cond
  · simp only [h1, ↓reduceIte]
    by_cases h2 : (cells[ni]! == TraceCell.damaged && !inQ[ni]!) = true
    · simp only [h2, ↓reduceIte]
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
  · simp only [h1, ↓reduceIte]

private lemma part1Partial_correct_proof (grid : Grid) :
    specPart1Partial grid (solvePart1Partial grid) := by
  unfold solvePart1Partial specPart1Partial
  let R := grid.rows
  let C := grid.cols
  let numCells := R * C
  have hRpos : 0 < R := Nat.pos_of_ne_zero (NeZero.ne R)
  have hCpos : 0 < C := Nat.pos_of_ne_zero (NeZero.ne C)
  let initCells : Array TraceCell := Array.ofFn (n := numCells) fun i =>
    let y := i.val / C
    let x := i.val % C
    if hy : y < R then
      if hx : x < C then grid.cells ⟨y, hy⟩ ⟨x, hx⟩ else .damaged
    else .damaged
  have hinit_size : initCells.size = numCells := Array.size_ofFn
  have hinit_mat : arrToMat R C initCells = grid.cells := by
    funext y x
    unfold arrToMat
    have hlt : y.val * C + x.val < numCells := by
      have : y.val * C + C ≤ R * C := by
        have := Nat.mul_le_mul_right C (Nat.succ_le_of_lt y.isLt)
        simpa [Nat.succ_mul] using this
      omega
    have hlt' : y.val * C + x.val < initCells.size := by omega
    simp only [Array.getElem!_eq_getD, Array.getD, hlt', ↓reduceDIte, initCells]
    have hdiv : (y.val * C + x.val) / C = y.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hCpos, Nat.div_eq_of_lt x.isLt, Nat.add_zero]
    have hmod : (y.val * C + x.val) % C = x.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt x.isLt]
    simp [hdiv, hmod, y.isLt, x.isLt]

  let checkCell (arr : Array TraceCell) (y x : Nat) : Option TraceCell := Id.run do
    let checkNbr (want : Bool) (ny nx : Int) (opp : Direction) : Bool :=
      if ny < 0 || ny ≥ R || nx < 0 || nx ≥ C then !want
      else
        let nc := arr[ny.toNat * C + nx.toNat]!
        match cellEdgeReq nc opp with
        | .free => true
        | .on => want
        | .off => !want
    let mut found : Option TraceCell := none
    let mut count : Nat := 0
    for c in allPipes do
      let ok :=
        checkNbr (cellEdgeReq c .up == .on) ((y : Int) - 1) x .down &&
        checkNbr (cellEdgeReq c .down == .on) ((y : Int) + 1) x .up &&
        checkNbr (cellEdgeReq c .left == .on) y ((x : Int) - 1) .right &&
        checkNbr (cellEdgeReq c .right == .on) y ((x : Int) + 1) .left
      if ok then
        found := some c
        count := count + 1
    if count == 1 then found else none

  have hcheck_iff : ∀ (arr : Array TraceCell) (_ : arr.size = numCells)
      (y : Fin R) (x : Fin C) (_ : arrToMat R C arr y x = .damaged) (c : TraceCell),
      checkCell arr y.val x.val = some c ↔ isLocallyDeducible R C (arrToMat R C arr) y x c := by
    intro arr hsize y x hdam c
    have hnd : isLocallyCompatible R C (arrToMat R C arr) y x .obstruction = false ∧
               isLocallyCompatible R C (arrToMat R C arr) y x .damaged = false := by
      constructor <;> rfl
    have huniq := unique_pipe_check (isLocallyCompatible R C (arrToMat R C arr) y x) hnd c
    have heq_p : checkCell arr y.val x.val =
        (Id.run do
          let mut found : Option TraceCell := none
          let mut count : Nat := 0
          for pc in allPipes do
            if isLocallyCompatible R C (arrToMat R C arr) y x pc then
              found := some pc
              count := count + 1
          if count == 1 then found else none) := by
      have hfor : ∀ l : List TraceCell,
          ∀ (f g : TraceCell → Option TraceCell × Nat → Id (ForInStep (Option TraceCell × Nat))),
          (∀ pc ∈ l, ∀ s, f pc s = g pc s) →
          ∀ st, forIn (m := Id) l st f = forIn (m := Id) l st g := by
        intro l f g hfg
        induction l with
        | nil => intro st; rfl
        | cons a tl ih =>
          intro st
          simp only [List.forIn_cons, bind]
          rw [hfg a (List.mem_cons_self ..) st]
          cases g a st with
          | done s' => rfl
          | yield s' => exact ih (fun pc hpc => hfg pc (List.mem_cons_of_mem a hpc)) s'
      dsimp only [checkCell, Id.run, bind, pure]
      apply congrArg (fun p : Option TraceCell × Nat => if (p.2 == 1) = true then p.1 else none)
      apply hfor allPipes _ _ _ (none, 0)
      intro pc hpc s
      have ha := checkNbr_eq_compat R C arr hsize y x pc hpc
      rw [ha]
    rw [heq_p, huniq]
    unfold isLocallyDeducible
    simp [hdam]

  -- Rewrite the `for _ in [:...]` loops into `forIn (List.range' ...)` without inlining `bind`.
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
             Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]

  -- Step 1: Queue initialization loop invariant.
  set initQRes : Array Nat × Array Bool :=
    forIn (m := Id) (List.range' 0 numCells) (#[], Array.replicate numCells false) (fun i s =>
      if (initCells[i]! == .damaged) = true then
        pure (ForInStep.yield (s.1.push i, s.2.set! i true))
      else
        pure (ForInStep.yield s))

  have hinitQ : initQRes.2.size = numCells ∧
      initQRes.1.size ≤ numCells ∧
      (∀ k < initQRes.1.size, initQRes.1[k]! < numCells) ∧
      (∀ i < numCells, initQRes.2[i]! = true → ∃ k, 0 ≤ k ∧ k < initQRes.1.size ∧ initQRes.1[k]! = i) ∧
      (∀ i < numCells, initCells[i]! = .damaged → ∃ k, 0 ≤ k ∧ k < initQRes.1.size ∧ initQRes.1[k]! = i) := by
    let I (k : Nat) (s : Array Nat × Array Bool) : Prop :=
      s.2.size = numCells ∧
      s.1.size ≤ k ∧
      (∀ j < s.1.size, s.1[j]! < numCells) ∧
      (∀ i < numCells, s.2[i]! = true → ∃ j, 0 ≤ j ∧ j < s.1.size ∧ s.1[j]! = i) ∧
      (∀ i < k, initCells[i]! = .damaged → ∃ j, 0 ≤ j ∧ j < s.1.size ∧ s.1[j]! = i)
    have hres := forIn_range'_done_or_step I (fun _ => False) numCells
      (#[], Array.replicate numCells false)
      (fun i s =>
        if (initCells[i]! == .damaged) = true then
          pure (ForInStep.yield (s.1.push i, s.2.set! i true))
        else
          pure (ForInStep.yield s))
      ⟨by simp, by simp, fun j hj => by simp at hj,
       fun i hi h => by
         have : (Array.replicate numCells false)[i]! = false := by simp [hi]
         rw [this] at h; exact absurd h (by decide),
       fun i hi => by omega⟩
      (fun k hk s hs => by
        obtain ⟨hs2, hs1, hlt, hin, hdam⟩ := hs
        split_ifs with hc
        · simp only [beq_iff_eq] at hc
          refine ⟨by simp [Array.set!_eq_setIfInBounds, hs2], by simp; omega, ?_, ?_, ?_⟩
          · intro j hj
            rw [Array.size_push] at hj
            rw [array_getElem!_push s.1 k j hj]
            split_ifs with hj'
            · exact hlt j hj'
            · exact hk
          · intro i hi htrue
            rw [array_getElem!_set! s.2 k i true (by omega) (by omega)] at htrue
            by_cases heq : k = i
            · subst heq
              refine ⟨s.1.size, Nat.zero_le _, by simp, ?_⟩
              rw [array_getElem!_push s.1 k s.1.size (by omega)]; simp
            · rw [if_neg heq] at htrue
              obtain ⟨j, hj1, hj2, hj3⟩ := hin i hi htrue
              refine ⟨j, hj1, by simp; omega, ?_⟩
              rw [array_getElem!_push s.1 k j (by omega), if_pos hj2, hj3]
          · intro i hi hdi
            by_cases heq : i = k
            · subst heq
              refine ⟨s.1.size, Nat.zero_le _, by simp, ?_⟩
              rw [array_getElem!_push s.1 i s.1.size (by omega)]; simp
            · obtain ⟨j, hj1, hj2, hj3⟩ := hdam i (by omega) hdi
              refine ⟨j, hj1, by simp; omega, ?_⟩
              rw [array_getElem!_push s.1 k j (by omega), if_pos hj2, hj3]
        · refine ⟨hs2, by omega, hlt, hin, ?_⟩
          intro i hi hdi
          by_cases heq : i = k
          · subst heq; exact absurd (beq_iff_eq.mpr hdi) hc
          · exact hdam i (by omega) hdi)
    obtain ⟨k, hkle, hIk, hDk⟩ := hres
    have hkeq : k = numCells := by
      by_contra hne; exact hDk (by omega)
    subst hkeq
    exact hIk

  have hinv0 : PartialInv grid initCells initQRes.1 initQRes.2 0 :=
    { hcells_size := hinit_size
      hinQ_size := hinitQ.1
      hqh_le := Nat.zero_le _
      hq_lt := hinitQ.2.2.1
      hreach := hinit_mat ▸ localReachable.refl grid.cells
      hq_bound := Nat.le_trans hinitQ.2.1 (Nat.le_add_right _ _)
      hinQ_mem := hinitQ.2.2.2.1
      hded_mem := fun y x c hded => by
        have hlt : y.val * C + x.val < numCells := by
          have : y.val * C + C ≤ R * C := by
            have := Nat.mul_le_mul_right C (Nat.succ_le_of_lt y.isLt)
            simpa [Nat.succ_mul] using this
          omega
        exact hinitQ.2.2.2.2 (y.val * C + x.val) hlt hded.1 }

  -- Step 2: Worklist loop invariant.
  let workStep (_ : Nat) (st : Array TraceCell × Array Nat × Array Bool × Nat) :
      Id (ForInStep (Array TraceCell × Array Nat × Array Bool × Nat)) :=
    let cells := st.1
    let q := st.2.1
    let inQ := st.2.2.1
    let qh := st.2.2.2
    if hq : qh < q.size then
      let idx := q[qh]
      let qh := qh + 1
      let inQ := inQ.set! idx false
      if (cells[idx]! == .damaged) = true then
        let y := idx / C
        let x := idx % C
        match checkCell cells y x with
        | none => pure (ForInStep.yield (cells, q, inQ, qh))
        | some c =>
          let cells := cells.set! idx c
          let (q, inQ) :=
            if y > 0 then
              let ni := (y - 1) * C + x
              if (cells[ni]! == .damaged && !inQ[ni]!) = true then (q.push ni, inQ.set! ni true)
              else (q, inQ)
            else (q, inQ)
          let (q, inQ) :=
            if y + 1 < R then
              let ni := (y + 1) * C + x
              if (cells[ni]! == .damaged && !inQ[ni]!) = true then (q.push ni, inQ.set! ni true)
              else (q, inQ)
            else (q, inQ)
          let (q, inQ) :=
            if x > 0 then
              let ni := y * C + (x - 1)
              if (cells[ni]! == .damaged && !inQ[ni]!) = true then (q.push ni, inQ.set! ni true)
              else (q, inQ)
            else (q, inQ)
          let (q, inQ) :=
            if x + 1 < C then
              let ni := y * C + (x + 1)
              if (cells[ni]! == .damaged && !inQ[ni]!) = true then (q.push ni, inQ.set! ni true)
              else (q, inQ)
            else (q, inQ)
          pure (ForInStep.yield (cells, q, inQ, qh))
      else
        pure (ForInStep.yield (cells, q, inQ, qh))
    else
      pure (ForInStep.done (cells, q, inQ, qh))

  have hwork := forIn_range'_done_or_step
    (fun k st => PartialInv grid st.1 st.2.1 st.2.2.1 st.2.2.2 ∧ st.2.2.2 = k)
    (fun st => st.2.2.2 = st.2.1.size)
    (5 * numCells + 1)
    (initCells, initQRes.1, initQRes.2, 0)
    workStep
    ⟨hinv0, rfl⟩
    (fun k hk st ⟨hinv, hqh_eq⟩ => by
      rcases st with ⟨cells, q, inQ, qh⟩
      dsimp only [workStep] at hinv hqh_eq ⊢
      by_cases hq : qh < q.size
      · simp only [hq, ↓reduceDIte]
        set idx := q[qh]
        have hidx_eq : q[qh]! = idx := getElem!_pos q qh hq
        have hidx_lt : idx < numCells := hidx_eq ▸ hinv.hq_lt qh hq
        have hinQ1_size : (inQ.set! idx false).size = numCells := by
          rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]; exact hinv.hinQ_size
        have hinQ1_mem : ∀ i < numCells, (inQ.set! idx false)[i]! = true →
            ∃ j, qh + 1 ≤ j ∧ j < q.size ∧ q[j]! = i := by
          intro i hi htrue
          rw [array_getElem!_set! inQ idx i false (by rw [hinv.hinQ_size]; exact hidx_lt)
                                                  (by rw [hinv.hinQ_size]; exact hi)] at htrue
          by_cases heq : idx = i
          · rw [if_pos heq] at htrue; exact absurd htrue (by decide)
          · rw [if_neg heq] at htrue
            obtain ⟨j, hj1, hj2, hj3⟩ := hinv.hinQ_mem i hi htrue
            have hjne : j ≠ qh := by
              intro hjeq; subst hjeq; exact heq (hidx_eq.symm.trans hj3)
            exact ⟨j, by omega, hj2, hj3⟩
        by_cases hdam : (cells[idx]! == .damaged) = true
        · simp only [hdam, ↓reduceIte]
          have hdam_eq : cells[idx]! = .damaged := beq_iff_eq.mp hdam
          set y := idx / C
          set x := idx % C
          have hy_lt : y < R := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
          have hx_lt : x < C := Nat.mod_lt idx hCpos
          have hyx_eq : y * C + x = idx := by
            have := Nat.div_add_mod idx C
            rw [Nat.mul_comm] at this
            exact this
          have hdam_mat : arrToMat R C cells ⟨y, hy_lt⟩ ⟨x, hx_lt⟩ = .damaged := by
            unfold arrToMat; simp only [hyx_eq, hdam_eq]
          cases hchk : checkCell cells y x with
          | none =>
            change PartialInv grid cells q (inQ.set! idx false) (qh + 1) ∧ qh + 1 = k + 1
            refine ⟨{ hcells_size := hinv.hcells_size
                      hinQ_size := hinQ1_size
                      hqh_le := Nat.succ_le_of_lt hq
                      hq_lt := hinv.hq_lt
                      hreach := hinv.hreach
                      hq_bound := hinv.hq_bound
                      hinQ_mem := hinQ1_mem
                      hded_mem := fun y' x' c' hded' => by
                        obtain ⟨j, hj1, hj2, hj3⟩ := hinv.hded_mem y' x' c' hded'
                        have hne : y'.val * C + x'.val ≠ idx := by
                          intro heq
                          have hy' : y' = ⟨y, hy_lt⟩ := Fin.ext (by
                            have h1 : (y'.val * C + x'.val) / C = y'.val := by
                              rw [Nat.mul_comm, Nat.mul_add_div hCpos, Nat.div_eq_of_lt x'.isLt, Nat.add_zero]
                            rw [← h1, heq])
                          have hx' : x' = ⟨x, hx_lt⟩ := Fin.ext (by
                            have h1 : (y'.val * C + x'.val) % C = x'.val := by
                              rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt x'.isLt]
                            rw [← h1, heq])
                          rw [hy', hx'] at hded'
                          have hsome := (hcheck_iff cells hinv.hcells_size ⟨y, hy_lt⟩ ⟨x, hx_lt⟩ hdam_mat c').mpr hded'
                          rw [hchk] at hsome; cases hsome
                        have hjne : j ≠ qh := by
                          intro hjeq; subst hjeq; exact hne (hj3.symm.trans hidx_eq)
                        exact ⟨j, by omega, hj2, hj3⟩ }, congrArg (· + 1) hqh_eq⟩
          | some c =>
            dsimp only
            have hded_c : isLocallyDeducible R C (arrToMat R C cells) ⟨y, hy_lt⟩ ⟨x, hx_lt⟩ c :=
              (hcheck_iff cells hinv.hcells_size ⟨y, hy_lt⟩ ⟨x, hx_lt⟩ hdam_mat c).mp hchk
            have hc_ne_dam : c ≠ .damaged := by
              intro h; subst h; exact Bool.noConfusion hded_c.2.1
            set cells' := cells.set! idx c
            have hcells'_size : cells'.size = numCells := by
              simp only [cells', Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]
              exact hinv.hcells_size
            have hmat' : arrToMat R C cells' =
                fun y' x' => if y' = ⟨y, hy_lt⟩ ∧ x' = ⟨x, hx_lt⟩ then c else arrToMat R C cells y' x' := by
              change arrToMat R C (cells.set! idx c) = _
              rw [← hyx_eq]
              exact arr_set_toMat cells hinv.hcells_size ⟨y, hy_lt⟩ ⟨x, hx_lt⟩ c
            have hreach' : localReachable R C grid.cells (arrToMat R C cells') := by
              rw [hmat']
              exact localReachable.step ⟨y, hy_lt⟩ ⟨x, hx_lt⟩ c hinv.hreach hded_c
            have hnd' : nonDamagedCount numCells cells' = nonDamagedCount numCells cells + 1 :=
              nonDamagedCount_set_damaged cells hinv.hcells_size idx hidx_lt c hdam_eq hc_ne_dam
            -- Push up to 4 neighbors using `push_nbr_step`.
            set s1 : Array Nat × Array Bool :=
              if y > 0 then
                let ni := (y - 1) * C + x
                if (cells'[ni]! == .damaged && !(inQ.set! idx false)[ni]!) = true then
                  (q.push ni, (inQ.set! idx false).set! ni true)
                else (q, inQ.set! idx false)
              else (q, inQ.set! idx false)
            have hs1 : s1.2.size = numCells ∧ qh + 1 ≤ s1.1.size ∧ s1.1.size ≤ q.size + 1 ∧
                (∀ j < s1.1.size, s1.1[j]! < numCells) ∧ (∀ j < q.size, s1.1[j]! = q[j]!) ∧
                (∀ i < numCells, s1.2[i]! = true → ∃ j, qh + 1 ≤ j ∧ j < s1.1.size ∧ s1.1[j]! = i) ∧
                (∀ hy0 : y > 0, cells'[(y - 1) * C + x]! = .damaged →
                  ∃ j, qh + 1 ≤ j ∧ j < s1.1.size ∧ s1.1[j]! = (y - 1) * C + x) := by
              by_cases hy0 : y > 0
              · have hs1_eq : s1 = if (cells'[(y - 1) * C + x]! == .damaged && !(inQ.set! idx false)[(y - 1) * C + x]!) = true then
                    (q.push ((y - 1) * C + x), (inQ.set! idx false).set! ((y - 1) * C + x) true)
                  else (q, inQ.set! idx false) := by dsimp only [s1]; rw [if_pos hy0]
                rw [hs1_eq]
                have hni : (y - 1) * C + x < numCells := by
                  have : (y - 1) * C + C ≤ R * C := by
                    have := Nat.mul_le_mul_right C (by omega : (y - 1) + 1 ≤ R)
                    simpa [Nat.succ_mul] using this
                  omega
                have h := push_nbr_step cells' q (inQ.set! idx false) (qh + 1) ((y - 1) * C + x)
                  hni hinQ1_size (by omega) hinv.hq_lt hinQ1_mem
                exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, fun _ => h.2.2.2.2.2.2⟩
              · have hs1_eq : s1 = (q, inQ.set! idx false) := by dsimp only [s1]; rw [if_neg hy0]
                rw [hs1_eq]
                exact ⟨hinQ1_size, Nat.succ_le_of_lt hq, Nat.le_succ _, hinv.hq_lt, fun _ _ => rfl, hinQ1_mem,
                       fun h => absurd h hy0⟩
            set s2 : Array Nat × Array Bool :=
              if y + 1 < R then
                let ni := (y + 1) * C + x
                if (cells'[ni]! == .damaged && !s1.2[ni]!) = true then
                  (s1.1.push ni, s1.2.set! ni true)
                else (s1.1, s1.2)
              else s1
            have hs2 : s2.2.size = numCells ∧ qh + 1 ≤ s2.1.size ∧ s2.1.size ≤ s1.1.size + 1 ∧
                (∀ j < s2.1.size, s2.1[j]! < numCells) ∧ (∀ j < s1.1.size, s2.1[j]! = s1.1[j]!) ∧
                (∀ i < numCells, s2.2[i]! = true → ∃ j, qh + 1 ≤ j ∧ j < s2.1.size ∧ s2.1[j]! = i) ∧
                (∀ hyd : y + 1 < R, cells'[(y + 1) * C + x]! = .damaged →
                  ∃ j, qh + 1 ≤ j ∧ j < s2.1.size ∧ s2.1[j]! = (y + 1) * C + x) := by
              by_cases hyd : y + 1 < R
              · have hs2_eq : s2 = if (cells'[(y + 1) * C + x]! == .damaged && !s1.2[(y + 1) * C + x]!) = true then
                    (s1.1.push ((y + 1) * C + x), s1.2.set! ((y + 1) * C + x) true)
                  else (s1.1, s1.2) := by dsimp only [s2]; rw [if_pos hyd]
                rw [hs2_eq]
                have hni : (y + 1) * C + x < numCells := by
                  have : (y + 1) * C + C ≤ R * C := by
                    have := Nat.mul_le_mul_right C (by omega : (y + 1) + 1 ≤ R)
                    simpa [Nat.succ_mul] using this
                  omega
                have h := push_nbr_step cells' s1.1 s1.2 (qh + 1) ((y + 1) * C + x)
                  hni hs1.1 hs1.2.1 hs1.2.2.2.1 hs1.2.2.2.2.2.1
                exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, fun _ => h.2.2.2.2.2.2⟩
              · have hs2_eq : s2 = s1 := by dsimp only [s2]; rw [if_neg hyd]
                rw [hs2_eq]
                exact ⟨hs1.1, hs1.2.1, Nat.le_succ _, hs1.2.2.2.1, fun _ _ => rfl, hs1.2.2.2.2.2.1,
                       fun h => absurd h hyd⟩
            set s3 : Array Nat × Array Bool :=
              if x > 0 then
                let ni := y * C + (x - 1)
                if (cells'[ni]! == .damaged && !s2.2[ni]!) = true then
                  (s2.1.push ni, s2.2.set! ni true)
                else (s2.1, s2.2)
              else s2
            have hs3 : s3.2.size = numCells ∧ qh + 1 ≤ s3.1.size ∧ s3.1.size ≤ s2.1.size + 1 ∧
                (∀ j < s3.1.size, s3.1[j]! < numCells) ∧ (∀ j < s2.1.size, s3.1[j]! = s2.1[j]!) ∧
                (∀ i < numCells, s3.2[i]! = true → ∃ j, qh + 1 ≤ j ∧ j < s3.1.size ∧ s3.1[j]! = i) ∧
                (∀ hx0 : x > 0, cells'[y * C + (x - 1)]! = .damaged →
                  ∃ j, qh + 1 ≤ j ∧ j < s3.1.size ∧ s3.1[j]! = y * C + (x - 1)) := by
              by_cases hx0 : x > 0
              · have hs3_eq : s3 = if (cells'[y * C + (x - 1)]! == .damaged && !s2.2[y * C + (x - 1)]!) = true then
                    (s2.1.push (y * C + (x - 1)), s2.2.set! (y * C + (x - 1)) true)
                  else (s2.1, s2.2) := by dsimp only [s3]; rw [if_pos hx0]
                rw [hs3_eq]
                have hni : y * C + (x - 1) < numCells := by omega
                have h := push_nbr_step cells' s2.1 s2.2 (qh + 1) (y * C + (x - 1))
                  hni hs2.1 hs2.2.1 hs2.2.2.2.1 hs2.2.2.2.2.2.1
                exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, fun _ => h.2.2.2.2.2.2⟩
              · have hs3_eq : s3 = s2 := by dsimp only [s3]; rw [if_neg hx0]
                rw [hs3_eq]
                exact ⟨hs2.1, hs2.2.1, Nat.le_succ _, hs2.2.2.2.1, fun _ _ => rfl, hs2.2.2.2.2.2.1,
                       fun h => absurd h hx0⟩
            set s4 : Array Nat × Array Bool :=
              if x + 1 < C then
                let ni := y * C + (x + 1)
                if (cells'[ni]! == .damaged && !s3.2[ni]!) = true then
                  (s3.1.push ni, s3.2.set! ni true)
                else (s3.1, s3.2)
              else s3
            have hs4 : s4.2.size = numCells ∧ qh + 1 ≤ s4.1.size ∧ s4.1.size ≤ s3.1.size + 1 ∧
                (∀ j < s4.1.size, s4.1[j]! < numCells) ∧ (∀ j < s3.1.size, s4.1[j]! = s3.1[j]!) ∧
                (∀ i < numCells, s4.2[i]! = true → ∃ j, qh + 1 ≤ j ∧ j < s4.1.size ∧ s4.1[j]! = i) ∧
                (∀ hxr : x + 1 < C, cells'[y * C + (x + 1)]! = .damaged →
                  ∃ j, qh + 1 ≤ j ∧ j < s4.1.size ∧ s4.1[j]! = y * C + (x + 1)) := by
              by_cases hxr : x + 1 < C
              · have hs4_eq : s4 = if (cells'[y * C + (x + 1)]! == .damaged && !s3.2[y * C + (x + 1)]!) = true then
                    (s3.1.push (y * C + (x + 1)), s3.2.set! (y * C + (x + 1)) true)
                  else (s3.1, s3.2) := by dsimp only [s4]; rw [if_pos hxr]
                rw [hs4_eq]
                have hni : y * C + (x + 1) < numCells := by
                  have : y * C + C ≤ R * C := by
                    have := Nat.mul_le_mul_right C (Nat.succ_le_of_lt hy_lt)
                    simpa [Nat.succ_mul] using this
                  omega
                have h := push_nbr_step cells' s3.1 s3.2 (qh + 1) (y * C + (x + 1))
                  hni hs3.1 hs3.2.1 hs3.2.2.2.1 hs3.2.2.2.2.2.1
                exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, fun _ => h.2.2.2.2.2.2⟩
              · have hs4_eq : s4 = s3 := by dsimp only [s4]; rw [if_neg hxr]
                rw [hs4_eq]
                exact ⟨hs3.1, hs3.2.1, Nat.le_succ _, hs3.2.2.2.1, fun _ _ => rfl, hs3.2.2.2.2.2.1,
                       fun h => absurd h hxr⟩
            have hq_grow : q.size ≤ s1.1.size ∧ s1.1.size ≤ s2.1.size ∧
                s2.1.size ≤ s3.1.size ∧ s3.1.size ≤ s4.1.size := by
              refine ⟨?_, ?_, ?_, ?_⟩
              · dsimp only [s1]; by_cases h : y > 0 <;> simp only [h, ↓reduceIte] <;> [split_ifs <;> simp; exact le_rfl]
              · dsimp only [s2]; by_cases h : y + 1 < R <;> simp only [h, ↓reduceIte] <;> [split_ifs <;> simp; exact le_rfl]
              · dsimp only [s3]; by_cases h : x > 0 <;> simp only [h, ↓reduceIte] <;> [split_ifs <;> simp; exact le_rfl]
              · dsimp only [s4]; by_cases h : x + 1 < C <;> simp only [h, ↓reduceIte] <;> [split_ifs <;> simp; exact le_rfl]
            obtain ⟨hg1, hg2, hg3, hg4⟩ := hq_grow
            have hpres_q : ∀ j < q.size, s4.1[j]! = q[j]! := fun j hj => by
              rw [hs4.2.2.2.2.1 j (by omega), hs3.2.2.2.2.1 j (by omega),
                  hs2.2.2.2.2.1 j (by omega), hs1.2.2.2.2.1 j hj]
            change PartialInv grid cells' s4.1 s4.2 (qh + 1) ∧ qh + 1 = k + 1
            refine ⟨{ hcells_size := hcells'_size
                      hinQ_size := hs4.1
                      hqh_le := hs4.2.1
                      hq_lt := hs4.2.2.2.1
                      hreach := hreach'
                      hq_bound := by
                        have hb0 := hinv.hq_bound
                        have hb1 := hs1.2.2.1
                        have hb2 := hs2.2.2.1
                        have hb3 := hs3.2.2.1
                        have hb4 := hs4.2.2.1
                        change nonDamagedCount (grid.rows * grid.cols) cells' =
                          nonDamagedCount (grid.rows * grid.cols) cells + 1 at hnd'
                        omega
                      hinQ_mem := hs4.2.2.2.2.2.1
                      hded_mem := fun y' x' c' hded' => by
                        have hdam' : cells'[y'.val * C + x'.val]! = .damaged := hded'.1
                        have hne_self : ¬ (y'.val = y ∧ x'.val = x) := by
                          rintro ⟨hy', hx'⟩
                          have hset : cells'[idx]! = c := by
                            simp only [cells']
                            rw [array_getElem!_set! cells idx idx c
                                (by rw [hinv.hcells_size]; exact hidx_lt)
                                (by rw [hinv.hcells_size]; exact hidx_lt), if_pos rfl]
                          rw [hy', hx', hyx_eq, hset] at hdam'
                          exact hc_ne_dam hdam'
                        by_cases hup : y'.val + 1 = y ∧ x'.val = x
                        · have hy0 : y > 0 := by omega
                          have heq : y'.val * C + x'.val = (y - 1) * C + x := by
                            have : y'.val = y - 1 := by omega
                            rw [this, hup.2]
                          obtain ⟨j, hj1, hj2, hj3⟩ := hs1.2.2.2.2.2.2 hy0 (heq ▸ hdam')
                          exact ⟨j, hj1, by omega, by
                            rw [hs4.2.2.2.2.1 j (by omega), hs3.2.2.2.2.1 j (by omega),
                                hs2.2.2.2.2.1 j hj2, hj3, heq]⟩
                        · by_cases hdn : y'.val = y + 1 ∧ x'.val = x
                          · have hyd : y + 1 < R := by omega
                            have heq : y'.val * C + x'.val = (y + 1) * C + x := by
                              rw [hdn.1, hdn.2]
                            obtain ⟨j, hj1, hj2, hj3⟩ := hs2.2.2.2.2.2.2 hyd (heq ▸ hdam')
                            exact ⟨j, hj1, by omega, by
                              rw [hs4.2.2.2.2.1 j (by omega), hs3.2.2.2.2.1 j hj2, hj3, heq]⟩
                          · by_cases hlf : y'.val = y ∧ x'.val + 1 = x
                            · have hx0 : x > 0 := by omega
                              have heq : y'.val * C + x'.val = y * C + (x - 1) := by
                                have : x'.val = x - 1 := by omega
                                rw [hlf.1, this]
                              obtain ⟨j, hj1, hj2, hj3⟩ := hs3.2.2.2.2.2.2 hx0 (heq ▸ hdam')
                              exact ⟨j, hj1, by omega, by
                                rw [hs4.2.2.2.2.1 j hj2, hj3, heq]⟩
                            · by_cases hrt : y'.val = y ∧ x'.val = x + 1
                              · have hxr : x + 1 < C := by omega
                                have heq : y'.val * C + x'.val = y * C + (x + 1) := by
                                  rw [hrt.1, hrt.2]
                                obtain ⟨j, hj1, hj2, hj3⟩ := hs4.2.2.2.2.2.2 hxr (heq ▸ hdam')
                                exact ⟨j, hj1, hj2, hj3.trans heq.symm⟩
                              · -- Not adjacent to `(y, x)`: all 4 neighbors unchanged!
                                have hcompat_eq := isLocallyCompatible_eq_of_nbrs
                                  (s1 := arrToMat R C cells') (s2 := arrToMat R C cells) y' x'
                                  (fun h => by rw [hmat']; simp only; rw [if_neg]; rintro ⟨h1, h2⟩; apply hdn; exact ⟨by have := congrArg Fin.val h1; dsimp at this; omega, congrArg Fin.val h2⟩)
                                  (fun h => by rw [hmat']; simp only; rw [if_neg]; rintro ⟨h1, h2⟩; apply hup; exact ⟨by have := congrArg Fin.val h1; dsimp at this; omega, congrArg Fin.val h2⟩)
                                  (fun h => by rw [hmat']; simp only; rw [if_neg]; rintro ⟨h1, h2⟩; apply hrt; exact ⟨congrArg Fin.val h1, by have := congrArg Fin.val h2; dsimp at this; omega⟩)
                                  (fun h => by rw [hmat']; simp only; rw [if_neg]; rintro ⟨h1, h2⟩; apply hlf; exact ⟨congrArg Fin.val h1, by have := congrArg Fin.val h2; dsimp at this; omega⟩)
                                have hdam_old : arrToMat R C cells y' x' = .damaged := by
                                  have h1 := hded'.1
                                  rw [hmat'] at h1
                                  simp only at h1
                                  rw [if_neg (by rintro ⟨h1', h2'⟩; exact hne_self ⟨congrArg Fin.val h1', congrArg Fin.val h2'⟩)] at h1
                                  exact h1
                                have hded_old : isLocallyDeducible R C (arrToMat R C cells) y' x' c' :=
                                  ⟨hdam_old, (hcompat_eq c').symm.trans hded'.2.1,
                                   fun c'' hc'' => hded'.2.2 c'' ((hcompat_eq c'').trans hc'')⟩
                                obtain ⟨j, hj1, hj2, hj3⟩ := hinv.hded_mem y' x' c' hded_old
                                have hne_idx : y'.val * C + x'.val ≠ idx := by
                                  intro heq
                                  have hy' : y'.val = y := by
                                    have h1 : (y'.val * C + x'.val) / C = y'.val := by
                                      rw [Nat.mul_comm, Nat.mul_add_div hCpos, Nat.div_eq_of_lt x'.isLt, Nat.add_zero]
                                    rw [← h1, heq]
                                  have hx' : x'.val = x := by
                                    have h1 : (y'.val * C + x'.val) % C = x'.val := by
                                      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt x'.isLt]
                                    rw [← h1, heq]
                                  exact hne_self ⟨hy', hx'⟩
                                have hjne : j ≠ qh := by
                                  intro hjeq; subst hjeq; exact hne_idx (hj3.symm.trans hidx_eq)
                                exact ⟨j, by omega, by omega, (hpres_q j hj2).trans hj3⟩ }, congrArg (· + 1) hqh_eq⟩
        · -- `cells[idx]! != .damaged`
          simp only [hdam, Bool.false_eq_true, ↓reduceIte]
          change PartialInv grid cells q (inQ.set! idx false) (qh + 1) ∧ qh + 1 = k + 1
          have hnd_idx : cells[idx]! ≠ .damaged := fun h => hdam (beq_iff_eq.mpr h)
          refine ⟨{ hcells_size := hinv.hcells_size
                    hinQ_size := hinQ1_size
                    hqh_le := Nat.succ_le_of_lt hq
                    hq_lt := hinv.hq_lt
                    hreach := hinv.hreach
                    hq_bound := hinv.hq_bound
                    hinQ_mem := hinQ1_mem
                    hded_mem := fun y' x' c' hded' => by
                      obtain ⟨j, hj1, hj2, hj3⟩ := hinv.hded_mem y' x' c' hded'
                      have hne : y'.val * C + x'.val ≠ idx := by
                        intro heq
                        have h1 : cells[y'.val * C + x'.val]! = .damaged := hded'.1
                        rw [heq] at h1
                        exact hnd_idx h1
                      have hjne : j ≠ qh := by
                        intro hjeq; subst hjeq; exact hne (hj3.symm.trans hidx_eq)
                      exact ⟨j, by omega, hj2, hj3⟩ }, congrArg (· + 1) hqh_eq⟩
      · -- `¬ qh < q.size` → `done` with `qh = q.size`
        simp only [hq, ↓reduceDIte]
        change (PartialInv grid cells q inQ qh ∧ qh = k) ∧ qh = q.size
        exact ⟨⟨hinv, hqh_eq⟩, by have := hinv.hqh_le; omega⟩)

  set finalSt := forIn (m := Id) (List.range' 0 (5 * numCells + 1))
    (initCells, initQRes.1, initQRes.2, 0) workStep
  obtain ⟨k, hkle, ⟨hfin_inv, hfin_qh⟩, hfin_done⟩ := hwork
  have hklt : k < 5 * numCells + 1 := by
    have h1 : finalSt.2.2.2 ≤ finalSt.2.1.size := hfin_inv.hqh_le
    have h2 : finalSt.2.1.size ≤ numCells + 4 * nonDamagedCount numCells finalSt.1 := hfin_inv.hq_bound
    have h3 : nonDamagedCount numCells finalSt.1 ≤ numCells := nonDamagedCount_le numCells finalSt.1
    have h4 : finalSt.2.2.2 = k := hfin_qh
    omega
  have hqh_eq_size : finalSt.2.2.2 = finalSt.2.1.size := hfin_done hklt
  refine ⟨arrToMat R C finalSt.1, hfin_inv.hreach, ?_, ?_⟩
  · intro y x c hded
    obtain ⟨j, hj1, hj2, _⟩ := hfin_inv.hded_mem y x c hded
    omega
  · -- Match the final cost loop with `printingCost_eq_nested_forIn`.
    have hfor_congr : ∀ {α β : Type} (l : List α) (init : β)
        (f g : α → β → Id (ForInStep β)),
        (∀ a ∈ l, ∀ s, f a s = g a s) →
        forIn (m := Id) l init f = forIn (m := Id) l init g := by
      intro α β l init f g hfg
      induction l generalizing init with
      | nil => rfl
      | cons a tl ih =>
        simp only [List.forIn_cons, bind]
        rw [hfg a (List.mem_cons_self ..) init]
        cases g a init with
        | done s' => rfl
        | yield s' => exact ih s' (fun b hb => hfg b (List.mem_cons_of_mem a hb))
    have hcost_eq := printingCost_eq_nested_forIn R C (arrToMat R C finalSt.1)
    rw [← hcost_eq]
    simp only [Id.run_bind, Id.run_pure]
    apply hfor_congr
    intro y hy acc
    have hyR : y < R := by simpa using List.mem_range'.mp hy
    apply congrArg ForInStep.yield
    apply hfor_congr
    intro x hx acc2
    have hxC : x < C := by simpa using List.mem_range'.mp hx
    simp only [hyR, hxC, ↓reduceDIte, arrToMat]
    apply congrArg ForInStep.yield
    apply congrArg (fun z => acc2 + (1 + y + 1000 * x) * z)
    apply congrArg cellWeight
    apply congrArg (fun arr : Array TraceCell => arr[y * C + x]!)
    apply congrArg Prod.fst
    apply hfor_congr
    intro _ _ st
    dsimp only [workStep]
    by_cases hq : st.2.2.2 < st.2.1.size
    · simp only [hq, ↓reduceDIte]
      by_cases hdam : (st.1[st.2.1[st.2.2.2]]! == .damaged) = true
      · simp only [hdam, ↓reduceIte]
        set idx0 := st.2.1[st.2.2.2]
        set y0 := idx0 / C
        set x0 := idx0 % C
        set inQ0 := st.2.2.1.set! idx0 false
        cases hcc : checkCell st.1 y0 x0 with
        | none =>
          simp only [checkCell, R, C, Id.run_bind] at hcc
          erw [hcc]
        | some c =>
          simp only [checkCell, R, C, Id.run_bind] at hcc
          erw [hcc]
          change (if y0 > 0 then _ else _) = _
          set cells0 := st.1.set! idx0 c
          let k1 : Array Nat × Array Bool → Id (ForInStep (Array TraceCell × Array Nat × Array Bool × Nat)) :=
            fun p => pure (f := Id) (ForInStep.yield (cells0, p.1, p.2, st.2.2.2 + 1))
          let k2 : Array Nat × Array Bool → Id (ForInStep (Array TraceCell × Array Nat × Array Bool × Nat)) :=
            fun p => k1 (pushNbrStep cells0 (x0 + 1 < grid.cols) (y0 * grid.cols + (x0 + 1)) p)
          let k3 : Array Nat × Array Bool → Id (ForInStep (Array TraceCell × Array Nat × Array Bool × Nat)) :=
            fun p => k2 (pushNbrStep cells0 (x0 > 0) (y0 * grid.cols + (x0 - 1)) p)
          let k4 : Array Nat × Array Bool → Id (ForInStep (Array TraceCell × Array Nat × Array Bool × Nat)) :=
            fun p => k3 (pushNbrStep cells0 (y0 + 1 < grid.rows) ((y0 + 1) * grid.cols + x0) p)
          have h1 : ∀ (q : Array Nat) (inQ : Array Bool),
              (if x0 + 1 < grid.cols then
                if (cells0[y0 * grid.cols + (x0 + 1)]! == TraceCell.damaged && !inQ[y0 * grid.cols + (x0 + 1)]!) = true then
                  pure (f := Id) (ForInStep.yield (cells0, q.push (y0 * grid.cols + (x0 + 1)), inQ.set! (y0 * grid.cols + (x0 + 1)) true, st.2.2.2 + 1))
                else pure (f := Id) (ForInStep.yield (cells0, q, inQ, st.2.2.2 + 1))
              else pure (f := Id) (ForInStep.yield (cells0, q, inQ, st.2.2.2 + 1))) =
              k2 (q, inQ) :=
            fun q inQ => pushNbrStep_eq_ite cells0 (x0 + 1 < grid.cols) (y0 * grid.cols + (x0 + 1)) q inQ k1
          have h2 : ∀ (q : Array Nat) (inQ : Array Bool),
              (if x0 > 0 then
                if (cells0[y0 * grid.cols + (x0 - 1)]! == TraceCell.damaged && !inQ[y0 * grid.cols + (x0 - 1)]!) = true then
                  k2 (q.push (y0 * grid.cols + (x0 - 1)), inQ.set! (y0 * grid.cols + (x0 - 1)) true)
                else k2 (q, inQ)
              else k2 (q, inQ)) = k3 (q, inQ) :=
            fun q inQ => pushNbrStep_eq_ite cells0 (x0 > 0) (y0 * grid.cols + (x0 - 1)) q inQ k2
          have h3 : ∀ (q : Array Nat) (inQ : Array Bool),
              (if y0 + 1 < grid.rows then
                if (cells0[(y0 + 1) * grid.cols + x0]! == TraceCell.damaged && !inQ[(y0 + 1) * grid.cols + x0]!) = true then
                  k3 (q.push ((y0 + 1) * grid.cols + x0), inQ.set! ((y0 + 1) * grid.cols + x0) true)
                else k3 (q, inQ)
              else k3 (q, inQ)) = k4 (q, inQ) :=
            fun q inQ => pushNbrStep_eq_ite cells0 (y0 + 1 < grid.rows) ((y0 + 1) * grid.cols + x0) q inQ k3
          simp_rw [h1]
          simp_rw [h2]
          simp_rw [h3]
          rw [pushNbrStep_eq_ite cells0 (y0 > 0) ((y0 - 1) * grid.cols + x0) st.2.1 inQ0 k4]
          rfl
      · simp only [hdam, Bool.false_eq_true, ↓reduceIte]
    · simp only [hq, ↓reduceDIte]

/-! ## Section 2: Sample Input Parsing, Local Fixed-Point Uniqueness, and `part1Partial_sample` -/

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

private def sampleRowArr : Array (List Char) :=
  #[("..........").toList,
    (".|.F..|...").toList,
    ("..|....-..").toList,
    ("...L.F-..J").toList,
    ("L...#...-.").toList,
    (".....-...|").toList,
    ("..7#L..|..").toList,
    ("|.........").toList,
    ("..||..-.-.").toList,
    ("..........").toList]

private def sampleGrid : Grid where
  rows := 10
  cols := 10
  rowsNeZero := ⟨by decide⟩
  colsNeZero := ⟨by decide⟩
  cells := fun y x =>
    match (sampleRowArr[y.val]'y.isLt)[x.val]? with
    | some c => parseCell c
    | none => .damaged

set_option maxRecDepth 16000 in
private lemma parse_sampleInputPart1 : parse sampleInputPart1 = sampleGrid := by
  unfold parse
  have hlines : sampleInputPart1.splitOn "\n" = [
      "..........",
      "   .|.F..|...",
      "   ..|....-..",
      "   ...L.F-..J",
      "   L...#...-.",
      "   .....-...|",
      "   ..7#L..|..",
      "   |.........",
      "   ..||..-.-.",
      "   .........."
    ] := by
    unfold sampleInputPart1
    exact splitOn_eq_of_step (fuel := 180) (by decide) (by decide)
  have ht0 : ("..........").trimAscii.toString = ".........." :=
    trimAscii_toString_eq _ "" _ (by decide) (by decide) (by decide) (by decide)
  have ht1 : ("   .|.F..|...").trimAscii.toString = ".|.F..|..." :=
    trimAscii_toString_eq _ "   " _ (by decide) (by decide) (by decide) (by decide)
  have ht2 : ("   ..|....-..").trimAscii.toString = "..|....-.." :=
    trimAscii_toString_eq _ "   " _ (by decide) (by decide) (by decide) (by decide)
  have ht3 : ("   ...L.F-..J").trimAscii.toString = "...L.F-..J" :=
    trimAscii_toString_eq _ "   " _ (by decide) (by decide) (by decide) (by decide)
  have ht4 : ("   L...#...-.").trimAscii.toString = "L...#...-." :=
    trimAscii_toString_eq _ "   " _ (by decide) (by decide) (by decide) (by decide)
  have ht5 : ("   .....-...|").trimAscii.toString = ".....-...|" :=
    trimAscii_toString_eq _ "   " _ (by decide) (by decide) (by decide) (by decide)
  have ht6 : ("   ..7#L..|..").trimAscii.toString = "..7#L..|.." :=
    trimAscii_toString_eq _ "   " _ (by decide) (by decide) (by decide) (by decide)
  have ht7 : ("   |.........").trimAscii.toString = "|........." :=
    trimAscii_toString_eq _ "   " _ (by decide) (by decide) (by decide) (by decide)
  have ht8 : ("   ..||..-.-.").trimAscii.toString = "..||..-.-." :=
    trimAscii_toString_eq _ "   " _ (by decide) (by decide) (by decide) (by decide)
  have ht9 : ("   ..........").trimAscii.toString = ".........." :=
    trimAscii_toString_eq _ "   " _ (by decide) (by decide) (by decide) (by decide)
  have hfilt : (sampleInputPart1.splitOn "\n").filterMap (fun line =>
      let trimmed := line.trimAscii.toString
      if trimmed.isEmpty then none else some trimmed.toList) =
      sampleRowArr.toList := by
    rw [hlines]
    simp only [List.filterMap_cons, List.filterMap_nil, ht0, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9,
      show ("..........").isEmpty = false by decide,
      show (".|.F..|...").isEmpty = false by decide,
      show ("..|....-..").isEmpty = false by decide,
      show ("...L.F-..J").isEmpty = false by decide,
      show ("L...#...-.").isEmpty = false by decide,
      show (".....-...|").isEmpty = false by decide,
      show ("..7#L..|..").isEmpty = false by decide,
      show ("|.........").isEmpty = false by decide,
      show ("..||..-.-.").isEmpty = false by decide,
      Bool.false_eq_true, ↓reduceIte]
    rfl
  have hparse_fn : ∀ (ls : List (List Char)), ls = sampleRowArr.toList →
      (let rowArr := ls.toArray
       if hRows : 0 < rowArr.size then
         let cols := (rowArr[0]'hRows).length
         if hCols : 0 < cols then
           { rows := rowArr.size
             cols := cols
             rowsNeZero := ⟨Nat.ne_of_gt hRows⟩
             colsNeZero := ⟨Nat.ne_of_gt hCols⟩
             cells := fun y x =>
               match (rowArr[y.val]'y.isLt)[x.val]? with
               | some c => parseCell c
               | none => .damaged }
         else
           { rows := 1, cols := 1, rowsNeZero := ⟨by decide⟩, colsNeZero := ⟨by decide⟩,
             cells := fun _ _ => .damaged }
       else
         { rows := 1, cols := 1, rowsNeZero := ⟨by decide⟩, colsNeZero := ⟨by decide⟩,
           cells := fun _ _ => .damaged }) = sampleGrid := by
    intro ls hls; subst hls; rfl
  exact hparse_fn _ hfilt

/-! ### Local Fixed-Point Uniqueness (for Solvable Grids) -/

private lemma fin_sub_one_eq {n : Nat} [NeZero n] (a : Fin n) (ha : a.val > 0) :
    a - 1 = ⟨a.val - 1, by omega⟩ := by
  ext
  have h1 : (1 : Fin n).val = 1 % n := rfl
  have hn : n > 1 := by omega
  have h1' : (1 : Fin n).val = 1 := by rw [h1, Nat.mod_eq_of_lt hn]
  simp only [Fin.val_sub, h1']
  have : n - 1 + a.val = n + (a.val - 1) := by omega
  rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

private lemma fin_add_one_eq {n : Nat} [NeZero n] (a : Fin n) (ha : a.val + 1 < n) :
    a + 1 = ⟨a.val + 1, ha⟩ := by
  ext
  have h1 : (1 : Fin n).val = 1 % n := rfl
  have hn : n > 1 := by omega
  have h1' : (1 : Fin n).val = 1 := by rw [h1, Nat.mod_eq_of_lt hn]
  simp only [Fin.val_add, h1', Nat.mod_eq_of_lt ha]

private lemma localCompatible_mono {R C : Nat} [NeZero R] [NeZero C]
    {s1 s2 : Matrix (Fin R) (Fin C) TraceCell}
    (hext : extendsGrid R C s1 s2) (y : Fin R) (x : Fin C) (c : TraceCell)
    (hc : isLocallyCompatible R C s2 y x c = true) :
    isLocallyCompatible R C s1 y x c = true := by
  have hdir : ∀ (want : Bool) (nbr1 nbr2 : Option TraceCell) (opp : Direction),
      (match nbr1, nbr2 with
       | none, none => True
       | some a, some b => a ≠ .damaged → b = a
       | _, _ => False) →
      (match nbr2 with
       | none => !want
       | some nc => match cellEdgeReq nc opp with | .free => true | .on => want | .off => !want) = true →
      (match nbr1 with
       | none => !want
       | some nc => match cellEdgeReq nc opp with | .free => true | .on => want | .off => !want) = true := by
    intro want nbr1 nbr2 opp hrel h2
    cases nbr1 with
    | none =>
      cases nbr2 with
      | none => exact h2
      | some _ => cases hrel
    | some a =>
      cases nbr2 with
      | none => cases hrel
      | some b =>
        cases a with
        | damaged => rfl
        | _ =>
          have hab : b = _ := hrel (by decide)
          rw [← hab]; exact h2
  unfold isLocallyCompatible at hc ⊢
  cases c with
  | obstruction | damaged => exact hc
  | vertical | horizontal | down_and_right | down_and_left | up_and_right | up_and_left =>
    simp only [Bool.and_eq_true] at hc ⊢
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · apply hdir _ _ _ .down ?_ hc.1.1.1
      split_ifs with h <;> [exact hext ⟨y.val - 1, by omega⟩ x; trivial]
    · apply hdir _ _ _ .up ?_ hc.1.1.2
      split_ifs with h <;> [exact hext ⟨y.val + 1, h⟩ x; trivial]
    · apply hdir _ _ _ .right ?_ hc.1.2
      split_ifs with h <;> [exact hext y ⟨x.val - 1, by omega⟩; trivial]
    · apply hdir _ _ _ .left ?_ hc.2
      split_ifs with h <;> [exact hext y ⟨x.val + 1, h⟩; trivial]

private lemma localCompatible_of_complete {R C : Nat} [NeZero R] [NeZero C]
    {sol comp : Matrix (Fin R) (Fin C) TraceCell}
    (hcomp : isValidCompleteSolution R C sol comp) (y : Fin R) (x : Fin C)
    (hdam : sol y x = .damaged) :
    isLocallyCompatible R C sol y x (comp y x) = true := by
  have hext : extendsGrid R C sol comp := by
    intro y' x' hne
    have h1 := (hcomp x' y').1
    cases h : sol y' x' with
    | damaged => exact absurd h hne
    | _ => rw [h] at h1; exact h1
  apply localCompatible_mono hext y x (comp y x)
  have hxy := hcomp x y
  have hne_obs : comp y x ≠ .obstruction := by rw [hdam] at hxy; exact hxy.1
  have h2 := hxy.2
  have hup : ∀ (hy : y.val > 0), isUpValid R C false x y comp →
      cellEdgeReq (comp ⟨y.val - 1, by omega⟩ x) .down = .on := by
    intro hy hu
    have hsub := fin_sub_one_eq y hy
    have hu2 := hu.2; rw [hsub] at hu2
    cases h : comp ⟨y.val - 1, by omega⟩ x <;> simp [h] at hu2 <;> rfl
  have hdn : ∀ (hy : y.val + 1 < R), isDownValid R C false x y comp →
      cellEdgeReq (comp ⟨y.val + 1, hy⟩ x) .up = .on := by
    intro hy hd
    have hadd := fin_add_one_eq y hy
    have hd2 := hd.2; rw [hadd] at hd2
    cases h : comp ⟨y.val + 1, hy⟩ x <;> simp [h] at hd2 <;> rfl
  have hlt : ∀ (hx : x.val > 0), isLeftValid R C false x y comp →
      cellEdgeReq (comp y ⟨x.val - 1, by omega⟩) .right = .on := by
    intro hx hl
    have hsub := fin_sub_one_eq x hx
    have hl2 := hl.2; rw [hsub] at hl2
    cases h : comp y ⟨x.val - 1, by omega⟩ <;> simp [h] at hl2 <;> rfl
  have hrt : ∀ (hx : x.val + 1 < C), isRightValid R C false x y comp →
      cellEdgeReq (comp y ⟨x.val + 1, hx⟩) .left = .on := by
    intro hx hr
    have hadd := fin_add_one_eq x hx
    have hr2 := hr.2; rw [hadd] at hr2
    cases h : comp y ⟨x.val + 1, hx⟩ <;> simp [h] at hr2 <;> rfl
  have hno_up : ∀ (hy : y.val > 0), cellEdgeReq (comp y x) .up = .off →
      cellEdgeReq (comp ⟨y.val - 1, by omega⟩ x) .down = .off := by
    intro hy hoff
    have hn := (hcomp x ⟨y.val - 1, by omega⟩).2
    have hadd : (⟨y.val - 1, by omega⟩ : Fin R) + 1 = y := by
      have hylt := y.isLt
      rw [fin_add_one_eq _ (by dsimp; omega)]; ext; dsimp; omega
    cases hc : comp ⟨y.val - 1, by omega⟩ x with
    | obstruction => rfl
    | damaged => rw [hc] at hn; cases hn
    | horizontal | up_and_right | up_and_left => rfl
    | vertical =>
      rw [hc] at hn; have hd := hn.2.2; rw [hadd] at hd
      cases hcur : comp y x <;> rw [hcur] at hd hoff <;> simp [cellEdgeReq] at hd hoff
    | down_and_right =>
      rw [hc] at hn; have hd := hn.1.2; rw [hadd] at hd
      cases hcur : comp y x <;> rw [hcur] at hd hoff <;> simp [cellEdgeReq] at hd hoff
    | down_and_left =>
      rw [hc] at hn; have hd := hn.1.2; rw [hadd] at hd
      cases hcur : comp y x <;> rw [hcur] at hd hoff <;> simp [cellEdgeReq] at hd hoff
  have hno_dn : ∀ (hy : y.val + 1 < R), cellEdgeReq (comp y x) .down = .off →
      cellEdgeReq (comp ⟨y.val + 1, hy⟩ x) .up = .off := by
    intro hy hoff
    have hn := (hcomp x ⟨y.val + 1, hy⟩).2
    have hsub : (⟨y.val + 1, hy⟩ : Fin R) - 1 = y := by
      rw [fin_sub_one_eq _ (by dsimp; omega)]; ext; dsimp
    cases hc : comp ⟨y.val + 1, hy⟩ x with
    | obstruction => rfl
    | damaged => rw [hc] at hn; cases hn
    | horizontal | down_and_right | down_and_left => rfl
    | vertical =>
      rw [hc] at hn; have hu := hn.1.2; rw [hsub] at hu
      cases hcur : comp y x <;> rw [hcur] at hu hoff <;> simp [cellEdgeReq] at hu hoff
    | up_and_right =>
      rw [hc] at hn; have hu := hn.1.2; rw [hsub] at hu
      cases hcur : comp y x <;> rw [hcur] at hu hoff <;> simp [cellEdgeReq] at hu hoff
    | up_and_left =>
      rw [hc] at hn; have hu := hn.1.2; rw [hsub] at hu
      cases hcur : comp y x <;> rw [hcur] at hu hoff <;> simp [cellEdgeReq] at hu hoff
  have hno_lt : ∀ (hx : x.val > 0), cellEdgeReq (comp y x) .left = .off →
      cellEdgeReq (comp y ⟨x.val - 1, by omega⟩) .right = .off := by
    intro hx hoff
    have hn := (hcomp ⟨x.val - 1, by omega⟩ y).2
    have hadd : (⟨x.val - 1, by omega⟩ : Fin C) + 1 = x := by
      have hxlt := x.isLt
      rw [fin_add_one_eq _ (by dsimp; omega)]; ext; dsimp; omega
    cases hc : comp y ⟨x.val - 1, by omega⟩ with
    | obstruction => rfl
    | damaged => rw [hc] at hn; cases hn
    | vertical | down_and_left | up_and_left => rfl
    | horizontal =>
      rw [hc] at hn; have hr := hn.2.2; rw [hadd] at hr
      cases hcur : comp y x <;> rw [hcur] at hr hoff <;> simp [cellEdgeReq] at hr hoff
    | down_and_right =>
      rw [hc] at hn; have hr := hn.2.2; rw [hadd] at hr
      cases hcur : comp y x <;> rw [hcur] at hr hoff <;> simp [cellEdgeReq] at hr hoff
    | up_and_right =>
      rw [hc] at hn; have hr := hn.2.2; rw [hadd] at hr
      cases hcur : comp y x <;> rw [hcur] at hr hoff <;> simp [cellEdgeReq] at hr hoff
  have hno_rt : ∀ (hx : x.val + 1 < C), cellEdgeReq (comp y x) .right = .off →
      cellEdgeReq (comp y ⟨x.val + 1, hx⟩) .left = .off := by
    intro hx hoff
    have hn := (hcomp ⟨x.val + 1, hx⟩ y).2
    have hsub : (⟨x.val + 1, hx⟩ : Fin C) - 1 = x := by
      rw [fin_sub_one_eq _ (by dsimp; omega)]; ext; dsimp
    cases hc : comp y ⟨x.val + 1, hx⟩ with
    | obstruction => rfl
    | damaged => rw [hc] at hn; cases hn
    | vertical | down_and_right | up_and_right => rfl
    | horizontal =>
      rw [hc] at hn; have hl := hn.1.2; rw [hsub] at hl
      cases hcur : comp y x <;> rw [hcur] at hl hoff <;> simp [cellEdgeReq] at hl hoff
    | down_and_left =>
      rw [hc] at hn; have hl := hn.2.2; rw [hsub] at hl
      cases hcur : comp y x <;> rw [hcur] at hl hoff <;> simp [cellEdgeReq] at hl hoff
    | up_and_left =>
      rw [hc] at hn; have hl := hn.2.2; rw [hsub] at hl
      cases hcur : comp y x <;> rw [hcur] at hl hoff <;> simp [cellEdgeReq] at hl hoff
  have hchk_up_on : isUpValid R C false x y comp →
      (match (if h : y.val > 0 then some (comp ⟨y.val - 1, by omega⟩ x) else none) with
       | none => !true | some nc => match cellEdgeReq nc .down with | .free => true | .on => true | .off => !true) = true := by
    intro hu; have hy0 : y.val > 0 := hu.1; simp only [hy0, ↓reduceDIte, hup hy0 hu]
  have hchk_dn_on : isDownValid R C false x y comp →
      (match (if h : y.val + 1 < R then some (comp ⟨y.val + 1, h⟩ x) else none) with
       | none => !true | some nc => match cellEdgeReq nc .up with | .free => true | .on => true | .off => !true) = true := by
    intro hd; have hy1 : y.val + 1 < R := hd.1; simp only [hy1, ↓reduceDIte, hdn hy1 hd]
  have hchk_lt_on : isLeftValid R C false x y comp →
      (match (if h : x.val > 0 then some (comp y ⟨x.val - 1, by omega⟩) else none) with
       | none => !true | some nc => match cellEdgeReq nc .right with | .free => true | .on => true | .off => !true) = true := by
    intro hl; have hx0 : x.val > 0 := hl.1; simp only [hx0, ↓reduceDIte, hlt hx0 hl]
  have hchk_rt_on : isRightValid R C false x y comp →
      (match (if h : x.val + 1 < C then some (comp y ⟨x.val + 1, h⟩) else none) with
       | none => !true | some nc => match cellEdgeReq nc .left with | .free => true | .on => true | .off => !true) = true := by
    intro hr; have hx1 : x.val + 1 < C := hr.1; simp only [hx1, ↓reduceDIte, hrt hx1 hr]
  have hchk_up_off : cellEdgeReq (comp y x) .up = .off →
      (match (if h : y.val > 0 then some (comp ⟨y.val - 1, by omega⟩ x) else none) with
       | none => !false | some nc => match cellEdgeReq nc .down with | .free => true | .on => false | .off => !false) = true := by
    intro ho; by_cases hy : y.val > 0
    · simp only [hy, ↓reduceDIte, hno_up hy ho]; rfl
    · simp only [hy, ↓reduceDIte]; rfl
  have hchk_dn_off : cellEdgeReq (comp y x) .down = .off →
      (match (if h : y.val + 1 < R then some (comp ⟨y.val + 1, h⟩ x) else none) with
       | none => !false | some nc => match cellEdgeReq nc .up with | .free => true | .on => false | .off => !false) = true := by
    intro ho; by_cases hy : y.val + 1 < R
    · simp only [hy, ↓reduceDIte, hno_dn hy ho]; rfl
    · simp only [hy, ↓reduceDIte]; rfl
  have hchk_lt_off : cellEdgeReq (comp y x) .left = .off →
      (match (if h : x.val > 0 then some (comp y ⟨x.val - 1, by omega⟩) else none) with
       | none => !false | some nc => match cellEdgeReq nc .right with | .free => true | .on => false | .off => !false) = true := by
    intro ho; by_cases hx : x.val > 0
    · simp only [hx, ↓reduceDIte, hno_lt hx ho]; rfl
    · simp only [hx, ↓reduceDIte]; rfl
  have hchk_rt_off : cellEdgeReq (comp y x) .right = .off →
      (match (if h : x.val + 1 < C then some (comp y ⟨x.val + 1, h⟩) else none) with
       | none => !false | some nc => match cellEdgeReq nc .left with | .free => true | .on => false | .off => !false) = true := by
    intro ho; by_cases hx : x.val + 1 < C
    · simp only [hx, ↓reduceDIte, hno_rt hx ho]; rfl
    · simp only [hx, ↓reduceDIte]; rfl
  unfold isLocallyCompatible
  cases hcur : comp y x with
  | obstruction => exact absurd hcur hne_obs
  | damaged => rw [hcur] at h2; cases h2
  | vertical =>
    rw [hcur] at h2
    simp only [cellEdgeReq, beq_self_eq_true, Bool.and_eq_true]
    exact ⟨⟨⟨hchk_up_on h2.1, hchk_dn_on h2.2⟩,
      hchk_lt_off (by rw [hcur]; rfl)⟩, hchk_rt_off (by rw [hcur]; rfl)⟩
  | horizontal =>
    rw [hcur] at h2
    simp only [cellEdgeReq, beq_self_eq_true, Bool.and_eq_true]
    exact ⟨⟨⟨hchk_up_off (by rw [hcur]; rfl), hchk_dn_off (by rw [hcur]; rfl)⟩,
      hchk_lt_on h2.1⟩, hchk_rt_on h2.2⟩
  | down_and_right =>
    rw [hcur] at h2
    simp only [cellEdgeReq, beq_self_eq_true, Bool.and_eq_true]
    exact ⟨⟨⟨hchk_up_off (by rw [hcur]; rfl), hchk_dn_on h2.1⟩,
      hchk_lt_off (by rw [hcur]; rfl)⟩, hchk_rt_on h2.2⟩
  | down_and_left =>
    rw [hcur] at h2
    simp only [cellEdgeReq, beq_self_eq_true, Bool.and_eq_true]
    exact ⟨⟨⟨hchk_up_off (by rw [hcur]; rfl), hchk_dn_on h2.1⟩,
      hchk_lt_on h2.2⟩, hchk_rt_off (by rw [hcur]; rfl)⟩
  | up_and_right =>
    rw [hcur] at h2
    simp only [cellEdgeReq, beq_self_eq_true, Bool.and_eq_true]
    exact ⟨⟨⟨hchk_up_on h2.1, hchk_dn_off (by rw [hcur]; rfl)⟩,
      hchk_lt_off (by rw [hcur]; rfl)⟩, hchk_rt_on h2.2⟩
  | up_and_left =>
    rw [hcur] at h2
    simp only [cellEdgeReq, beq_self_eq_true, Bool.and_eq_true]
    exact ⟨⟨⟨hchk_up_on h2.1, hchk_dn_off (by rw [hcur]; rfl)⟩,
      hchk_lt_on h2.2⟩, hchk_rt_off (by rw [hcur]; rfl)⟩

private lemma localReachable_extends {R C : Nat} [NeZero R] [NeZero C]
    {s0 s : Matrix (Fin R) (Fin C) TraceCell} (h : localReachable R C s0 s) :
    extendsGrid R C s0 s := by
  induction h with
  | refl => intro y x _; rfl
  | @step s2 y x c _ hded ih =>
    intro y' x' hne
    by_cases heq : y' = y ∧ x' = x
    · rcases heq with ⟨rfl, rfl⟩
      have := ih y' x' hne
      rw [hded.1] at this
      exact absurd this.symm hne
    · simp only [heq, ↓reduceIte]
      exact ih y' x' hne

private lemma localReachable_complete {R C : Nat} [NeZero R] [NeZero C]
    {s0 s comp : Matrix (Fin R) (Fin C) TraceCell}
    (hcomp : isValidCompleteSolution R C s0 comp) (h : localReachable R C s0 s) :
    isValidCompleteSolution R C s comp := by
  induction h with
  | refl => exact hcomp
  | @step s2 y x c _ hded ih =>
    have hcomp_eq : comp y x = c :=
      hded.2.2 (comp y x) (localCompatible_of_complete ih y x hded.1)
    intro x' y'
    refine ⟨?_, (ih x' y').2⟩
    by_cases heq : y' = y ∧ x' = x
    · rcases heq with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte]
      cases hc : c with
      | damaged =>
        have hcomp_ne : comp y' x' ≠ .damaged := by
          have h2 := (ih x' y').2; rw [hcomp_eq, hc] at h2; cases h2
        exact absurd (hcomp_eq.trans hc) hcomp_ne
      | _ => exact hcomp_eq.trans hc
    · simp only [heq, ↓reduceIte]
      exact (ih x' y').1

private lemma localReachable_le_fixedPoint {R C : Nat} [NeZero R] [NeZero C]
    {s0 s t comp : Matrix (Fin R) (Fin C) TraceCell}
    (hcomp : isValidCompleteSolution R C s0 comp)
    (hs : localReachable R C s0 s) (ht : localReachable R C s0 t)
    (hfp : isLocalFixedPoint R C t) :
    extendsGrid R C s t := by
  have hcomp_t := localReachable_complete hcomp ht
  induction hs with
  | refl => exact localReachable_extends ht
  | @step s2 y x c hs2 hded ih =>
    have hcomp_s2 := localReachable_complete hcomp hs2
    have hcomp_eq : comp y x = c :=
      hded.2.2 (comp y x) (localCompatible_of_complete hcomp_s2 y x hded.1)
    have hty : t y x = c := by
      by_cases htdam : t y x = .damaged
      · exfalso
        apply hfp y x c
        refine ⟨htdam, ?_, ?_⟩
        · rw [← hcomp_eq]
          exact localCompatible_of_complete hcomp_t y x htdam
        · intro c' hc'
          exact hded.2.2 c' (localCompatible_mono ih y x c' hc')
      · have h1 := (hcomp_t x y).1
        cases hty_val : t y x with
        | damaged => exact absurd hty_val htdam
        | _ => rw [hty_val] at h1; exact h1.symm.trans hcomp_eq
    intro y' x' hne
    by_cases heq : y' = y ∧ x' = x
    · rcases heq with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte, hty]
    · simp only [heq, ↓reduceIte] at hne ⊢
      exact ih y' x' hne

private lemma localFixedPoint_unique {R C : Nat} [NeZero R] [NeZero C]
    {s0 s t comp : Matrix (Fin R) (Fin C) TraceCell}
    (hcomp : isValidCompleteSolution R C s0 comp)
    (hs : localReachable R C s0 s) (hfps : isLocalFixedPoint R C s)
    (ht : localReachable R C s0 t) (hfpt : isLocalFixedPoint R C t) :
    s = t := by
  have hst := localReachable_le_fixedPoint hcomp hs ht hfpt
  have hts := localReachable_le_fixedPoint hcomp ht hs hfps
  funext y x
  by_cases h1 : s y x = .damaged
  · by_cases h2 : t y x = .damaged
    · exact h1.trans h2.symm
    · exact (hts y x h2)
  · exact (hst y x h1).symm

/-! ### Decidable Checkers for Sample Verification -/

private def checkCompleteBool (a b : Nat) [NeZero a] [NeZero b]
    (inp sol : Matrix (Fin a) (Fin b) TraceCell) : Bool :=
  (List.finRange b).all fun x =>
    (List.finRange a).all fun y =>
      let c1 := match inp y x with
        | .damaged => sol y x != .obstruction
        | c => sol y x == c
      let upOk := if h : y.val > 0 then
          match sol ⟨y.val - 1, by omega⟩ x with
          | .vertical | .down_and_right | .down_and_left => true
          | _ => false
        else false
      let dnOk := if h : y.val + 1 < a then
          match sol ⟨y.val + 1, h⟩ x with
          | .vertical | .up_and_right | .up_and_left => true
          | _ => false
        else false
      let ltOk := if h : x.val > 0 then
          match sol y ⟨x.val - 1, by omega⟩ with
          | .horizontal | .down_and_right | .up_and_right => true
          | _ => false
        else false
      let rtOk := if h : x.val + 1 < b then
          match sol y ⟨x.val + 1, h⟩ with
          | .horizontal | .down_and_left | .up_and_left => true
          | _ => false
        else false
      let c2 := match sol y x with
        | .obstruction => true
        | .damaged => false
        | .vertical => upOk && dnOk
        | .horizontal => ltOk && rtOk
        | .down_and_right => dnOk && rtOk
        | .down_and_left => dnOk && ltOk
        | .up_and_right => upOk && rtOk
        | .up_and_left => upOk && ltOk
      c1 && c2

private lemma isValidCompleteSolution_of_checkCompleteBool {a b : Nat} [NeZero a] [NeZero b]
    (inp sol : Matrix (Fin a) (Fin b) TraceCell)
    (h : checkCompleteBool a b inp sol = true) :
    isValidCompleteSolution a b inp sol := by
  unfold checkCompleteBool at h
  simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true] at h
  intro x y
  obtain ⟨hc1, hc2⟩ := h x y
  constructor
  · cases hi : inp y x <;> rw [hi] at hc1
    · exact beq_iff_eq.mp hc1
    · simpa [bne_iff_ne] using hc1
    all_goals exact beq_iff_eq.mp hc1
  · have hup : (if h : y.val > 0 then
        match sol ⟨y.val - 1, by omega⟩ x with
        | .vertical | .down_and_right | .down_and_left => true | _ => false else false) = true →
        isUpValid a b false x y sol := by
      intro hu
      split_ifs at hu with hy
      · refine ⟨hy, ?_⟩
        rw [fin_sub_one_eq y hy]
        cases hcell : sol ⟨y.val - 1, by omega⟩ x <;> simp [hcell] at hu ⊢
    have hdn : (if h : y.val + 1 < a then
        match sol ⟨y.val + 1, h⟩ x with
        | .vertical | .up_and_right | .up_and_left => true | _ => false else false) = true →
        isDownValid a b false x y sol := by
      intro hd
      split_ifs at hd with hy
      · refine ⟨hy, ?_⟩
        rw [fin_add_one_eq y hy]
        cases hcell : sol ⟨y.val + 1, hy⟩ x <;> simp [hcell] at hd ⊢
    have hlt : (if h : x.val > 0 then
        match sol y ⟨x.val - 1, by omega⟩ with
        | .horizontal | .down_and_right | .up_and_right => true | _ => false else false) = true →
        isLeftValid a b false x y sol := by
      intro hl
      split_ifs at hl with hx
      · refine ⟨hx, ?_⟩
        rw [fin_sub_one_eq x hx]
        cases hcell : sol y ⟨x.val - 1, by omega⟩ <;> simp [hcell] at hl ⊢
    have hrt : (if h : x.val + 1 < b then
        match sol y ⟨x.val + 1, h⟩ with
        | .horizontal | .down_and_left | .up_and_left => true | _ => false else false) = true →
        isRightValid a b false x y sol := by
      intro hr
      split_ifs at hr with hx
      · refine ⟨hx, ?_⟩
        rw [fin_add_one_eq x hx]
        cases hcell : sol y ⟨x.val + 1, hx⟩ <;> simp [hcell] at hr ⊢
    cases hs : sol y x <;> rw [hs] at hc2
    · trivial
    · cases hc2
    · simp only [Bool.and_eq_true] at hc2; exact ⟨hup hc2.1, hdn hc2.2⟩
    · simp only [Bool.and_eq_true] at hc2; exact ⟨hlt hc2.1, hrt hc2.2⟩
    · simp only [Bool.and_eq_true] at hc2; exact ⟨hdn hc2.1, hrt hc2.2⟩
    · simp only [Bool.and_eq_true] at hc2; exact ⟨hdn hc2.1, hlt hc2.2⟩
    · simp only [Bool.and_eq_true] at hc2; exact ⟨hup hc2.1, hrt hc2.2⟩
    · simp only [Bool.and_eq_true] at hc2; exact ⟨hup hc2.1, hlt hc2.2⟩

private def checkLocalDedArr (R C : Nat) [NeZero R] [NeZero C] (arr : Array TraceCell)
    (y : Fin R) (x : Fin C) (c : TraceCell) : Bool :=
  let mat := arrToMat R C arr
  (arr[y.val * C + x.val]! == .damaged) &&
  isLocallyCompatible R C mat y x c &&
  allPipes.all (fun c' => !isLocallyCompatible R C mat y x c' || (c' == c))

private lemma isLocallyDeducible_of_checkLocalDedArr {R C : Nat} [NeZero R] [NeZero C]
    (arr : Array TraceCell) (y : Fin R) (x : Fin C) (c : TraceCell)
    (h : checkLocalDedArr R C arr y x c = true) :
    isLocallyDeducible R C (arrToMat R C arr) y x c := by
  unfold checkLocalDedArr at h
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    beq_iff_eq] at h
  refine ⟨h.1.1, h.1.2, ?_⟩
  intro c' hc'
  have hcmem : c' ∈ allPipes := by
    cases c' with
    | obstruction | damaged => simp [isLocallyCompatible] at hc'
    | _ => decide
  have hmem := h.2 c' hcmem
  rcases hmem with hfalse | heq
  · rw [hc'] at hfalse; cases hfalse
  · exact heq

private def runLocalStepsArr (R C : Nat) [NeZero R] [NeZero C]
    (arr : Array TraceCell) (steps : List (Fin R × Fin C × TraceCell)) : Option (Array TraceCell) :=
  match steps with
  | [] => some arr
  | (y, x, c) :: rest =>
    if checkLocalDedArr R C arr y x c then
      runLocalStepsArr R C (arr.set! (y.val * C + x.val) c) rest
    else none

private lemma localReachable_of_runLocalStepsArr {R C : Nat} [NeZero R] [NeZero C]
    (steps : List (Fin R × Fin C × TraceCell))
    (arr out : Array TraceCell) (hsize : arr.size = R * C)
    (h : runLocalStepsArr R C arr steps = some out) :
    localReachable R C (arrToMat R C arr) (arrToMat R C out) := by
  have htrans : ∀ {s1 s2 s3 : Matrix (Fin R) (Fin C) TraceCell},
      localReachable R C s1 s2 → localReachable R C s2 s3 → localReachable R C s1 s3 := by
    intro s1 s2 s3 h12 h23
    induction h23 with
    | refl => exact h12
    | step y x c _ hded ih => exact localReachable.step y x c ih hded
  induction steps generalizing arr with
  | nil =>
    simp only [runLocalStepsArr, Option.some.injEq] at h
    subst h
    exact localReachable.refl _
  | cons hd tl ih =>
    rcases hd with ⟨y, x, c⟩
    simp only [runLocalStepsArr] at h
    split_ifs at h with hchk
    have hded := isLocallyDeducible_of_checkLocalDedArr arr y x c hchk
    have hstep1 : localReachable R C (arrToMat R C arr) (arrToMat R C (arr.set! (y.val * C + x.val) c)) := by
      rw [arr_set_toMat arr hsize y x c]
      exact localReachable.step y x c (localReachable.refl _) hded
    have hsize' : (arr.set! (y.val * C + x.val) c).size = R * C := by
      rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]; exact hsize
    exact htrans hstep1 (ih _ hsize' h)

private def checkLocalFixedPointArr (R C : Nat) [NeZero R] [NeZero C] (arr : Array TraceCell) : Bool :=
  (List.finRange R).all fun y =>
    (List.finRange C).all fun x =>
      if arr[y.val * C + x.val]! == .damaged then
        allPipes.all (fun c => !checkLocalDedArr R C arr y x c)
      else true

private lemma isLocalFixedPoint_of_checkLocalFixedPointArr {R C : Nat} [NeZero R] [NeZero C]
    (arr : Array TraceCell) (h : checkLocalFixedPointArr R C arr = true) :
    isLocalFixedPoint R C (arrToMat R C arr) := by
  unfold checkLocalFixedPointArr at h
  simp only [List.all_eq_true, List.mem_finRange, true_implies] at h
  intro y x c hded
  have hyx := h y x
  have hdam : (arr[y.val * C + x.val]! == .damaged) = true := beq_iff_eq.mpr hded.1
  simp only [hdam, ↓reduceIte, List.all_eq_true, Bool.not_eq_true'] at hyx
  have hcmem : c ∈ allPipes := by
    have hcompat := hded.2.1
    cases c with
    | obstruction | damaged => simp [isLocallyCompatible] at hcompat
    | _ => decide
  have hnot := hyx c hcmem
  have htrue : checkLocalDedArr R C arr y x c = true := by
    unfold checkLocalDedArr
    simp only [hdam, hded.2.1, Bool.and_self, Bool.true_and, List.all_eq_true,
      Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq]
    intro c' _
    by_cases hc' : isLocallyCompatible R C (arrToMat R C arr) y x c' = true
    · exact Or.inr (hded.2.2 c' hc')
    · exact Or.inl (Bool.eq_false_iff.mpr hc')
  rw [htrue] at hnot; cases hnot

private def matFromRows (rows : List String) : Matrix (Fin 10) (Fin 10) TraceCell :=
  let arr := (rows.map String.toList).toArray
  fun y x =>
    match arr[y.val]!.getD x.val '.' with
    | c => parseCell c

private def arrFromRows (rows : List String) : Array TraceCell :=
  Array.ofFn (n := 100) fun i =>
    matFromRows rows ⟨i.val / 10, by omega⟩ ⟨i.val % 10, by omega⟩

private def sampleWitness0 : Matrix (Fin 10) (Fin 10) TraceCell :=
  matFromRows
    ["F7F---7F-7",
     "|||F-7|L-J",
     "||||FJL--7",
     "|||LJF---J",
     "LJL7#L---7",
     "F--JF-7F7|",
     "|F7#L-J|||",
     "|||F---JLJ",
     "||||F----7",
     "LJLJL----J"]

private def sampleWitness1 : Matrix (Fin 10) (Fin 10) TraceCell :=
  matFromRows
    ["F7F-7F7F-7",
     "|||FJ||L7|",
     "LJ||FJL-J|",
     "F-JLJF---J",
     "L7F7#L---7",
     "FJLJF-7F7|",
     "|F7#L7||||",
     "|||F7|LJLJ",
     "|||||L---7",
     "LJLJL----J"]

private lemma sampleWitness0_valid :
    isValidCompleteSolution 10 10 sampleGrid.cells sampleWitness0 :=
  isValidCompleteSolution_of_checkCompleteBool sampleGrid.cells sampleWitness0 (by decide)

private lemma sampleWitness1_valid :
    isValidCompleteSolution 10 10 sampleGrid.cells sampleWitness1 :=
  isValidCompleteSolution_of_checkCompleteBool sampleGrid.cells sampleWitness1 (by decide)

private def sampleInitArr : Array TraceCell :=
  Array.ofFn (n := 100) fun i =>
    sampleGrid.cells ⟨i.val / 10, show i.val / 10 < 10 by omega⟩
      ⟨i.val % 10, show i.val % 10 < 10 by omega⟩

private def samplePartialTargetArr : Array TraceCell :=
  arrFromRows
    ["F7F-.....7",
     "|||F..|L..",
     "..||FJL-..",
     "...LJF-..J",
     "L..7#L..-7",
     "F..JF-.F7|",
     "|F7#L..|||",
     "|||F...JLJ",
     "||||..---7",
     "LJLJL----J"]

private def sampleLocalSteps : List (Fin 10 × Fin 10 × TraceCell) :=
  [(0, 0, .down_and_right), (0, 1, .down_and_left), (0, 2, .down_and_right), (0, 3, .horizontal),
   (0, 9, .down_and_left), (1, 0, .vertical), (1, 2, .vertical), (1, 7, .up_and_right),
   (2, 3, .vertical), (2, 6, .up_and_right), (3, 4, .up_and_left), (4, 3, .down_and_left),
   (4, 5, .up_and_right), (4, 9, .down_and_left), (5, 0, .down_and_right), (5, 4, .down_and_right),
   (5, 8, .down_and_left), (6, 0, .vertical), (7, 2, .vertical), (7, 3, .down_and_right),
   (8, 7, .horizontal), (9, 0, .up_and_right), (9, 6, .horizontal), (9, 7, .horizontal),
   (9, 8, .horizontal), (9, 9, .up_and_left), (2, 5, .up_and_left), (5, 3, .up_and_left),
   (5, 7, .down_and_right), (7, 1, .vertical), (8, 0, .vertical), (8, 1, .vertical),
   (8, 9, .down_and_left), (9, 1, .up_and_left), (9, 2, .up_and_right), (9, 3, .up_and_left),
   (9, 4, .up_and_right), (9, 5, .horizontal), (2, 4, .down_and_right), (6, 1, .down_and_right),
   (7, 9, .up_and_left), (6, 9, .vertical), (6, 8, .vertical), (7, 8, .up_and_right),
   (7, 7, .up_and_left)]

set_option maxRecDepth 64000 in
private lemma sample_local_steps_ok :
    runLocalStepsArr 10 10 sampleInitArr sampleLocalSteps = some samplePartialTargetArr := by
  decide

set_option maxRecDepth 8000 in
private lemma part1Partial_sample_proof : solvePart1Partial (parse sampleInputPart1) = 1853455 := by
  rw [parse_sampleInputPart1]
  obtain ⟨sol, hreach, hfp, hcost⟩ := part1Partial_correct_proof sampleGrid
  have hinit_eq : arrToMat 10 10 sampleInitArr = sampleGrid.cells := by
    funext y x
    have hlt : y.val * 10 + x.val < 100 := by omega
    have hlt' : y.val * 10 + x.val < sampleInitArr.size := by simp [sampleInitArr, hlt]
    have hdiv : (y.val * 10 + x.val) / 10 = y.val := by omega
    have hmod : (y.val * 10 + x.val) % 10 = x.val := by omega
    unfold arrToMat
    rw [getElem!_pos sampleInitArr (y.val * 10 + x.val) hlt']
    simp only [sampleInitArr, Array.getElem_ofFn, hdiv, hmod]
    rfl
  have htarget_reach : localReachable 10 10 sampleGrid.cells (arrToMat 10 10 samplePartialTargetArr) := by
    rw [← hinit_eq]
    exact localReachable_of_runLocalStepsArr sampleLocalSteps sampleInitArr samplePartialTargetArr
      (by decide) sample_local_steps_ok
  have htarget_fp : isLocalFixedPoint 10 10 (arrToMat 10 10 samplePartialTargetArr) :=
    isLocalFixedPoint_of_checkLocalFixedPointArr samplePartialTargetArr (by decide)
  have hsol_eq : sol = arrToMat 10 10 samplePartialTargetArr :=
    localFixedPoint_unique sampleWitness0_valid hreach hfp htarget_reach htarget_fp
  rw [hcost, hsol_eq]
  change printingCost 10 10 (arrToMat 10 10 samplePartialTargetArr) = 1853455
  rw [← printingCost_eq_nested_forIn 10 10 (arrToMat 10 10 samplePartialTargetArr)]
  decide

/-! ## Section 3: General Edmonds' Blossom Soundness & Completeness (`edmondsAugment`) -/

/-! ### 3A: Undirected Graphs, Matchings, Tutte–Berge Barrier, and `AltWalk` -/

private def ValidGraph (n : Nat) (adj : Array (Array Nat)) (blocked : Array Bool) : Prop :=
  adj.size = n ∧ blocked.size = n ∧
  ∀ u < n, ∀ v ∈ adj[u]!, v < n ∧ v ≠ u ∧ u ∈ adj[v]!

private def Allowed (n : Nat) (adj : Array (Array Nat)) (blocked : Array Bool)
    (forbU forbV : Int) (u v : Nat) : Prop :=
  u < n ∧ v < n ∧ blocked[u]! = false ∧ blocked[v]! = false ∧
  v ∈ adj[u]! ∧ ¬((u : Int) = forbU ∧ (v : Int) = forbV) ∧ ¬((u : Int) = forbV ∧ (v : Int) = forbU)

private lemma Allowed.symm {n adj blocked forbU forbV u v}
    (hg : ValidGraph n adj blocked)
    (h : Allowed n adj blocked forbU forbV u v) :
    Allowed n adj blocked forbU forbV v u := by
  obtain ⟨hu, hv, hbu, hbv, hmem, hf1, hf2⟩ := h
  have hsym := (hg.2.2 u hu v hmem).2.2
  exact ⟨hv, hu, hbv, hbu, hsym, fun ⟨h1, h2⟩ => hf2 ⟨h2, h1⟩, fun ⟨h1, h2⟩ => hf1 ⟨h2, h1⟩⟩

private lemma Allowed.ne {n adj blocked forbU forbV u v}
    (hg : ValidGraph n adj blocked)
    (h : Allowed n adj blocked forbU forbV u v) : u ≠ v :=
  (hg.2.2 u h.1 v h.2.2.2.2.1).2.1.symm

private def IsMatching (n : Nat) (adj : Array (Array Nat)) (blocked : Array Bool)
    (forbU forbV : Int) (m : Array Int) : Prop :=
  m.size = n ∧
  ∀ u < n, blocked[u]! = false →
    m[u]! = -1 ∨
    (0 ≤ m[u]! ∧ Allowed n adj blocked forbU forbV u m[u]!.toNat ∧ m[m[u]!.toNat]! = (u : Int))

private def IsPerfectOnUnblocked (n : Nat) (adj : Array (Array Nat)) (blocked : Array Bool)
    (forbU forbV : Int) (m : Array Int) : Prop :=
  IsMatching n adj blocked forbU forbV m ∧
  ∀ u < n, blocked[u]! = false → m[u]! ≠ -1

private lemma even_card_of_invol :
    ∀ (k : Nat) (S : Finset Nat) (f : Nat → Nat),
      S.card = k →
      (∀ x ∈ S, f x ∈ S ∧ f x ≠ x ∧ f (f x) = x) →
      Even S.card := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro S f hcard hinv
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · obtain ⟨hfx_mem, hfx_ne, hffx⟩ := hinv x hx
      let S' := (S.erase x).erase (f x)
      have hfx_in : f x ∈ S.erase x := Finset.mem_erase.mpr ⟨hfx_ne, hfx_mem⟩
      have hcard' : S'.card + 2 = S.card := by
        have h1 : S'.card + 1 = (S.erase x).card := Finset.card_erase_add_one hfx_in
        have h2 : (S.erase x).card + 1 = S.card := Finset.card_erase_add_one hx
        omega
      have heven' : Even S'.card := by
        apply ih S'.card (by omega) S' f rfl
        intro y hy
        have hy1 : y ≠ f x := (Finset.mem_erase.mp hy).1
        have hy2 : y ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
        have hyS : y ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).2
        obtain ⟨hfyS, hfy_ne, hffy⟩ := hinv y hyS
        refine ⟨?_, hfy_ne, hffy⟩
        rw [Finset.mem_erase, Finset.mem_erase]
        refine ⟨?_, ?_, hfyS⟩
        · intro h; apply hy2; rw [← hffy, h, hffx]
        · intro h; apply hy1; rw [← hffy, h]
      rw [← hcard']
      obtain ⟨r, hr⟩ := heven'
      exact ⟨r + 1, by omega⟩

private lemma no_perfect_matching_of_barrier
    (n : Nat) (adj : Array (Array Nat)) (blocked : Array Bool) (forbU forbV : Int)
    (hg : ValidGraph n adj blocked)
    (base : Nat → Nat) (evenBases oddSet : Finset Nat)
    (heven_odd : ∀ b ∈ evenBases, Odd ((Finset.range n).filter (fun i => base i = b)).card)
    (heven_unblk : ∀ b ∈ evenBases, ∀ u < n, base u = b → blocked[u]! = false)
    (hbarrier : ∀ b ∈ evenBases, ∀ u < n, base u = b →
      ∀ w, Allowed n adj blocked forbU forbV u w → base w = b ∨ w ∈ oddSet)
    (hcard : oddSet.card < evenBases.card) :
    ¬ ∃ M, IsPerfectOnUnblocked n adj blocked forbU forbV M := by
  rintro ⟨M, hM, hperf⟩
  have hex_exit : ∀ b ∈ evenBases, ∃ u < n, base u = b ∧ M[u]!.toNat ∈ oddSet ∧ 0 ≤ M[u]! ∧
      M[M[u]!.toNat]! = (u : Int) := by
    intro b hb
    let B := (Finset.range n).filter (fun i => base i = b)
    by_contra hno
    push_neg at hno
    have hevenB : Even B.card := by
      apply even_card_of_invol B.card B (fun u => M[u]!.toNat) rfl
      intro u hu
      have hu_lt : u < n := Finset.mem_range.mp (Finset.mem_filter.mp hu).1
      have hub : base u = b := (Finset.mem_filter.mp hu).2
      have hbu : blocked[u]! = false := heven_unblk b hb u hu_lt hub
      have hMu := hM.2 u hu_lt hbu
      rcases hMu with hneg | ⟨hnn, hallow, hback⟩
      · exact absurd hneg (hperf u hu_lt hbu)
      · have hw_or := hbarrier b hb u hu_lt hub M[u]!.toNat hallow
        rcases hw_or with hwb | hw_odd
        · refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hallow.2.1, hwb⟩,
            (hallow.ne hg).symm, ?_⟩
          rw [hback]; exact Int.toNat_natCast u
        · exact absurd hback (hno u hu_lt hub hw_odd hnn)
    exact (Nat.not_even_iff_odd.mpr (heven_odd b hb)) hevenB
  choose uOf huOf using fun (b : evenBases) => hex_exit b.val b.property
  let f : Nat → Nat := fun b =>
    if h : b ∈ evenBases then M[(uOf ⟨b, h⟩)]!.toNat else 0
  have hmaps : Set.MapsTo f (evenBases : Set Nat) (oddSet : Set Nat) := by
    intro b hb
    have hb' : b ∈ evenBases := Finset.mem_coe.mp hb
    change f b ∈ oddSet
    simp only [f, hb', ↓reduceDIte]
    exact (huOf ⟨b, hb'⟩).2.2.1
  have hinj : Set.InjOn f (evenBases : Set Nat) := by
    intro b1 hb1 b2 hb2 hfeq
    have hb1' : b1 ∈ evenBases := Finset.mem_coe.mp hb1
    have hb2' : b2 ∈ evenBases := Finset.mem_coe.mp hb2
    simp only [f, hb1', hb2', ↓reduceDIte] at hfeq
    have h1 := huOf ⟨b1, hb1'⟩
    have h2 := huOf ⟨b2, hb2'⟩
    have hu_eq : (uOf ⟨b1, hb1'⟩ : Int) = (uOf ⟨b2, hb2'⟩ : Int) := by
      rw [← h1.2.2.2.2, hfeq, h2.2.2.2.2]
    have hu_eq' : uOf ⟨b1, hb1'⟩ = uOf ⟨b2, hb2'⟩ := Int.ofNat.inj hu_eq
    exact h1.2.1.symm.trans ((congrArg base hu_eq').trans h2.2.1)
  have hle : evenBases.card ≤ oddSet.card := Finset.card_le_card_of_injOn f hmaps hinj
  omega

/--
`AltWalk n adj matchInit p blocked forbU forbV S u dst vs` certifies that following
`x ↦ matchInit[x] ↦ p[matchInit[x]]` from `u` visits the exact vertex list `vs`
(of odd length `2k + 1`: even vertices at even indices, their mates at odd indices),
stays entirely inside `S`, has no duplicate vertices, uses only allowed edges, and ends at `dst`.
-/
private inductive AltWalk (n : Nat) (adj : Array (Array Nat)) (matchInit p : Array Int)
    (blocked : Array Bool) (forbU forbV : Int) (S : Nat → Prop) :
    Nat → Nat → List Nat → Prop
  | refl (dst : Nat) (hdst : S dst) :
      AltWalk n adj matchInit p blocked forbU forbV S dst dst [dst]
  | step {u dst : Nat} {vs : List Nat}
      (hu : S u)
      (hmu : 0 ≤ matchInit[u]!)
      (hmu_in : S matchInit[u]!.toNat)
      (hpm : 0 ≤ p[matchInit[u]!.toNat]!)
      (hallow : Allowed n adj blocked forbU forbV matchInit[u]!.toNat p[matchInit[u]!.toNat]!.toNat)
      (hrest : AltWalk n adj matchInit p blocked forbU forbV S p[matchInit[u]!.toNat]!.toNat dst vs)
      (hnd1 : u ∉ vs)
      (hnd2 : matchInit[u]!.toNat ∉ vs) :
      AltWalk n adj matchInit p blocked forbU forbV S u dst (u :: matchInit[u]!.toNat :: vs)

private lemma AltWalk.mem_S {n adj m p blk fU fV S u dst vs}
    (hw : AltWalk n adj m p blk fU fV S u dst vs) :
    ∀ x ∈ vs, S x := by
  induction hw with
  | refl _ hd => intro x hx; simp only [List.mem_singleton] at hx; exact hx ▸ hd
  | step hu _ hmu_in _ _ _ _ _ ih =>
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · exact hu
    · exact hmu_in
    · exact ih x hx

private lemma AltWalk.head_mem {n adj m p blk fU fV S u dst vs}
    (hw : AltWalk n adj m p blk fU fV S u dst vs) : u ∈ vs := by
  cases hw <;> simp

private lemma AltWalk.ne_nil {n adj m p blk fU fV S u dst vs}
    (hw : AltWalk n adj m p blk fU fV S u dst vs) : vs ≠ [] := by
  cases hw <;> simp

private lemma AltWalk.getLast_eq {n adj m p blk fU fV S u dst vs}
    (hw : AltWalk n adj m p blk fU fV S u dst vs) :
    vs.getLast hw.ne_nil = dst := by
  induction hw with
  | refl => rfl
  | step _ _ _ _ _ hrest _ _ ih =>
    simp [List.getLast_cons, hrest.ne_nil, ih]

private lemma AltWalk.length_dropLast_even {n adj m p blk fU fV S u dst vs}
    (hw : AltWalk n adj m p blk fU fV S u dst vs) : Even vs.dropLast.length := by
  induction hw with
  | refl => simp
  | @step u dst rest _ _ _ _ _ hrest _ _ ih =>
    have hdl : (u :: m[u]!.toNat :: rest).dropLast = u :: m[u]!.toNat :: rest.dropLast := by
      cases rest with
      | nil => exact absurd rfl hrest.ne_nil
      | cons _ _ => rfl
    rw [hdl]
    obtain ⟨r, hr⟩ := ih
    exact ⟨r + 1, by simp only [List.length_cons]; omega⟩

private lemma mem_of_mem_takeWhile {α : Type} {p : α → Bool} {l : List α} {x : α}
    (hx : x ∈ l.takeWhile p) : x ∈ l := by
  induction l with
  | nil => simp at hx
  | cons a tl ih =>
    rw [List.takeWhile_cons] at hx
    split_ifs at hx
    · simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih hx)
    · simp at hx

private lemma pred_of_mem_takeWhile {α : Type} {p : α → Bool} {l : List α} {x : α}
    (hx : x ∈ l.takeWhile p) : p x = true := by
  induction l with
  | nil => simp at hx
  | cons a tl ih =>
    rw [List.takeWhile_cons] at hx
    split_ifs at hx with hpa
    · simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hpa
      · exact ih hx
    · simp at hx

private lemma AltWalk.dst_mem {n adj m p blk fU fV S u dst vs}
    (hw : AltWalk n adj m p blk fU fV S u dst vs) : dst ∈ vs := by
  induction hw with
  | refl => simp
  | step _ _ _ _ _ _ _ _ ih => simp [ih]

private lemma AltWalk.nodup {n adj m p blk fU fV S u dst vs}
    (hg : ValidGraph n adj blk) (hm : IsMatching n adj blk fU fV m)
    (hS_ub : ∀ x, S x → x < n ∧ blk[x]! = false)
    (hw : AltWalk n adj m p blk fU fV S u dst vs) : vs.Nodup := by
  induction hw with
  | refl => exact List.nodup_singleton _
  | @step u dst vs hu hmu _ _ _ _ hnd1 hnd2 ih =>
    have hne : u ≠ m[u]!.toNat := by
      have ⟨hult, hub⟩ := hS_ub u hu
      rcases hm.2 u hult hub with hneg | ⟨_, hallow, _⟩
      · omega
      · exact hallow.ne hg
    rw [List.nodup_cons, List.nodup_cons]
    exact ⟨by simp [hne, hnd1], hnd2, ih⟩

private lemma AltWalk.length_le {n adj m p blk fU fV S u dst vs}
    (hg : ValidGraph n adj blk) (hm : IsMatching n adj blk fU fV m)
    (hS_ub : ∀ x, S x → x < n ∧ blk[x]! = false)
    (hw : AltWalk n adj m p blk fU fV S u dst vs) : vs.length ≤ n := by
  have hnd := hw.nodup hg hm hS_ub
  have hsub : vs.toFinset ⊆ Finset.range n := by
    intro x hx
    rw [List.mem_toFinset] at hx
    exact Finset.mem_range.mpr (hS_ub x (hw.mem_S x hx)).1
  calc vs.length = vs.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ (Finset.range n).card := Finset.card_le_card hsub
    _ = n := Finset.card_range n

private lemma AltWalk.mono_S {n adj m p blk fU fV S1 S2 u dst vs}
    (hsub : ∀ x, S1 x → S2 x)
    (hw : AltWalk n adj m p blk fU fV S1 u dst vs) :
    AltWalk n adj m p blk fU fV S2 u dst vs := by
  induction hw with
  | refl d hd => exact AltWalk.refl d (hsub d hd)
  | step hu hmu hmu_in hpm hallow _ hnd1 hnd2 ih =>
    exact AltWalk.step (hsub _ hu) hmu (hsub _ hmu_in) hpm hallow ih hnd1 hnd2

private lemma AltWalk.mono_p {n adj m p p' blk fU fV S u dst vs}
    (hw : AltWalk n adj m p blk fU fV S u dst vs)
    (hp : ∀ x ∈ vs, x ≠ dst → p'[x]! = p[x]!) :
    AltWalk n adj m p' blk fU fV S u dst vs := by
  induction hw with
  | refl d hd => exact AltWalk.refl d hd
  | @step u dst vs hu hmu hmu_in hpm hallow hrest hnd1 hnd2 ih =>
    have hmu_ne_dst : m[u]!.toNat ≠ dst := fun h => hnd2 (h ▸ hrest.dst_mem)
    have hpeq : p'[m[u]!.toNat]! = p[m[u]!.toNat]! :=
      hp _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) hmu_ne_dst
    have ih' := ih (fun x hx hne => hp x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)) hne)
    exact AltWalk.step hu hmu hmu_in (hpeq.symm ▸ hpm) (hpeq.symm ▸ hallow)
      (hpeq.symm ▸ ih') hnd1 hnd2

private lemma AltWalk.append {n adj m p blk fU fV S u mid dst vs1 vs2}
    (hw1 : AltWalk n adj m p blk fU fV S u mid vs1)
    (hw2 : AltWalk n adj m p blk fU fV S mid dst vs2)
    (hdisj : ∀ x ∈ vs1.dropLast, x ∉ vs2) :
    AltWalk n adj m p blk fU fV S u dst (vs1.dropLast ++ vs2) := by
  induction hw1 with
  | refl => simpa using hw2
  | @step u mid vs hu hmu hmu_in hpm hallow hrest hnd1 hnd2 ih =>
    have hvs_ne : vs ≠ [] := by cases hrest <;> simp
    have hdl : (u :: m[u]!.toNat :: vs).dropLast = u :: m[u]!.toNat :: vs.dropLast := by
      cases vs with
      | nil => exact absurd rfl hvs_ne
      | cons a tl => rfl
    rw [hdl, List.cons_append, List.cons_append]
    have hnd1' : u ∉ vs.dropLast ++ vs2 := by
      rw [List.mem_append]; push_neg
      exact ⟨fun h => hnd1 (List.dropLast_subset vs h),
        hdisj u (by rw [hdl]; simp)⟩
    have hnd2' : m[u]!.toNat ∉ vs.dropLast ++ vs2 := by
      rw [List.mem_append]; push_neg
      exact ⟨fun h => hnd2 (List.dropLast_subset vs h),
        hdisj m[u]!.toNat (by rw [hdl]; simp)⟩
    have hdisj' : ∀ x ∈ vs.dropLast, x ∉ vs2 := fun x hx =>
      hdisj x (by rw [hdl]; simp [hx])
    exact AltWalk.step hu hmu hmu_in hpm hallow (ih hw2 hdisj') hnd1' hnd2'

/-! ### 3B: `AltWalk` Reversal, Rerouting, and Augmenting-Path Flipping -/

private def evenVerts : List Nat → List Nat
  | u :: _ :: rest => u :: evenVerts rest
  | _ => []

private def oddVerts : List Nat → List Nat
  | _ :: m :: rest => m :: oddVerts rest
  | _ => []

private lemma evenVerts_append {l1 l2 : List Nat} (hev : Even l1.length) :
    evenVerts (l1 ++ l2) = evenVerts l1 ++ evenVerts l2 := by
  induction k : l1.length using Nat.strong_induction_on generalizing l1 with
  | h k ihk =>
    match l1 with
    | [] => rfl
    | [_] => simp at hev
    | a :: c :: tl =>
      simp only [List.cons_append, evenVerts]
      obtain ⟨r, hr⟩ := hev
      rw [ihk tl.length (by simp at k; omega) ⟨r - 1, by simp at hr; omega⟩ rfl]

private lemma oddVerts_append {l1 l2 : List Nat} (hev : Even l1.length) :
    oddVerts (l1 ++ l2) = oddVerts l1 ++ oddVerts l2 := by
  induction k : l1.length using Nat.strong_induction_on generalizing l1 with
  | h k ihk =>
    match l1 with
    | [] => rfl
    | [_] => simp at hev
    | a :: c :: tl =>
      simp only [List.cons_append, oddVerts]
      obtain ⟨r, hr⟩ := hev
      rw [ihk tl.length (by simp at k; omega) ⟨r - 1, by simp at hr; omega⟩ rfl]

private lemma mem_of_mem_evenVerts {l : List Nat} {x : Nat} (hx : x ∈ evenVerts l) : x ∈ l := by
  induction k : l.length using Nat.strong_induction_on generalizing l with
  | h k ihk =>
    match l with
    | [] => simp [evenVerts] at hx
    | [_] => simp [evenVerts] at hx
    | a :: c :: tl =>
      simp only [evenVerts, List.mem_cons] at hx
      rcases hx with rfl | h
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ihk tl.length (by simp at k; omega) h rfl))

private lemma mem_of_mem_oddVerts {l : List Nat} {x : Nat} (hx : x ∈ oddVerts l) : x ∈ l := by
  induction k : l.length using Nat.strong_induction_on generalizing l with
  | h k ihk =>
    match l with
    | [] => simp [oddVerts] at hx
    | [_] => simp [oddVerts] at hx
    | a :: c :: tl =>
      simp only [oddVerts, List.mem_cons] at hx
      rcases hx with rfl | h
      · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ihk tl.length (by simp at k; omega) h rfl))

private lemma mem_dropLast_iff_even_or_odd {n adj m p blk fU fV S u dst vs}
    (hw : AltWalk n adj m p blk fU fV S u dst vs) (x : Nat) :
    x ∈ vs.dropLast ↔ x ∈ evenVerts vs ∨ x ∈ oddVerts vs := by
  induction hw with
  | refl => simp [evenVerts, oddVerts]
  | @step u dst vs _ _ _ _ _ hrest _ _ ih =>
    have hvs_ne : vs ≠ [] := by cases hrest <;> simp
    have hdl : (u :: m[u]!.toNat :: vs).dropLast = u :: m[u]!.toNat :: vs.dropLast := by
      cases vs with
      | nil => exact absurd rfl hvs_ne
      | cons _ _ => rfl
    rw [hdl]
    simp only [evenVerts, oddVerts, List.mem_cons, ih]
    tauto

private lemma AltWalk.mono_p_odd {n adj m p p' blk fU fV S u dst vs}
    (hw : AltWalk n adj m p blk fU fV S u dst vs)
    (hp : ∀ x ∈ oddVerts vs, p'[x]! = p[x]!) :
    AltWalk n adj m p' blk fU fV S u dst vs := by
  induction hw with
  | refl d hd => exact AltWalk.refl d hd
  | @step u dst vs hu hmu hmu_in hpm hallow hrest hnd1 hnd2 ih =>
    have hpeq : p'[m[u]!.toNat]! = p[m[u]!.toNat]! :=
      hp _ (by simp [oddVerts])
    have ih' := ih (fun x hx => hp x (by simp [oddVerts, hx]))
    exact AltWalk.step hu hmu hmu_in (hpeq.symm ▸ hpm) (hpeq.symm ▸ hallow)
      (hpeq.symm ▸ ih') hnd1 hnd2

private lemma AltWalk.match_closed_dropLast {n adj m p blk fU fV S u dst vs}
    (hm : IsMatching n adj blk fU fV m)
    (hS_ub : ∀ x, S x → x < n ∧ blk[x]! = false)
    (hw : AltWalk n adj m p blk fU fV S u dst vs) :
    (∀ x ∈ evenVerts vs, 0 ≤ m[x]! ∧ m[x]!.toNat ∈ oddVerts vs) ∧
    (∀ y ∈ oddVerts vs, 0 ≤ m[y]! ∧ m[y]!.toNat ∈ evenVerts vs) := by
  induction hw with
  | refl => simp [evenVerts, oddVerts]
  | @step u dst vs hu hmu hmu_in _ _ _ _ _ ih =>
    have ⟨hult, hub⟩ := hS_ub u hu
    have hback : m[m[u]!.toNat]! = (u : Int) := by
      rcases hm.2 u hult hub with hneg | ⟨_, _, hb⟩
      · omega
      · exact hb
    constructor
    · intro x hx
      simp only [evenVerts, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ⟨hmu, by simp [oddVerts]⟩
      · obtain ⟨h1, h2⟩ := ih.1 x hx
        exact ⟨h1, by simp [oddVerts, h2]⟩
    · intro y hy
      simp only [oddVerts, List.mem_cons] at hy
      rcases hy with rfl | hy
      · refine ⟨by rw [hback]; omega, ?_⟩
        rw [hback, Int.toNat_natCast]
        simp [evenVerts]
      · obtain ⟨h1, h2⟩ := ih.2 y hy
        exact ⟨h1, by simp [evenVerts, h2]⟩

private lemma AltWalk.dropLast_subset_vs {vs : List Nat} {x : Nat} (hx : x ∈ vs.dropLast) :
    x ∈ vs := List.dropLast_subset vs hx

private lemma AltWalk.reverse_from_odd {n adj m p p' blk fU fV S u dst vs}
    (hg : ValidGraph n adj blk) (hm : IsMatching n adj blk fU fV m)
    (hS_ub : ∀ x, S x → x < n ∧ blk[x]! = false)
    (hw : AltWalk n adj m p blk fU fV S u dst vs)
    (child : Nat) (hchild_nd : child ∉ vs.dropLast)
    (hallow_c : u ≠ dst → Allowed n adj blk fU fV u child)
    (hp_head : ∀ (u0 : Nat) (m0 : Nat) (rest : List Nat), vs = u0 :: m0 :: rest →
      p'[u0]! = (child : Int))
    (hp_rev : ∀ (k : Nat) (a b c : Nat),
      vs[2 * k]? = some a → vs[2 * k + 1]? = some b → vs[2 * k + 2]? = some c →
      2 * k + 2 < vs.length - 1 → p'[c]! = (b : Int)) :
    ∀ y ∈ oddVerts vs, ∃ rev,
      AltWalk n adj m p' blk fU fV (fun x => x ∈ vs.dropLast ∨ x = child) y child rev ∧
      (∀ z ∈ rev.dropLast, z ∈ vs.dropLast) := by
  induction hw generalizing child with
  | refl => intro y hy; simp [oddVerts] at hy
  | @step u dst vs hu hmu hmu_in hpm hallow hrest hnd1 hnd2 ih =>
    have hvs_ne : vs ≠ [] := by cases hrest <;> simp
    have hdl : (u :: m[u]!.toNat :: vs).dropLast = u :: m[u]!.toNat :: vs.dropLast := by
      cases vs with
      | nil => exact absurd rfl hvs_ne
      | cons _ _ => rfl
    have hu_ne_dst : u ≠ dst := fun h => hnd1 (h ▸ hrest.dst_mem)
    have ⟨hult, hub⟩ := hS_ub u hu
    have hback : m[m[u]!.toNat]! = (u : Int) := by
      rcases hm.2 u hult hub with hneg | ⟨_, _, hb⟩
      · omega
      · exact hb
    have hpu : p'[u]! = (child : Int) := hp_head u m[u]!.toNat vs rfl
    have hbase_walk : AltWalk n adj m p' blk fU fV
        (fun x => x ∈ (u :: m[u]!.toNat :: vs).dropLast ∨ x = child)
        m[u]!.toNat child [m[u]!.toNat, u, child] := by
      have h1 : 0 ≤ m[m[u]!.toNat]! := by rw [hback]; omega
      have h2 : m[m[u]!.toNat]!.toNat = u := by rw [hback]; exact Int.toNat_natCast u
      have h3 : 0 ≤ p'[m[m[u]!.toNat]!.toNat]! := by rw [h2, hpu]; omega
      have h4 : p'[m[m[u]!.toNat]!.toNat]!.toNat = child := by rw [h2, hpu]; exact Int.toNat_natCast child
      have hm_ne_c : m[u]!.toNat ≠ child := fun h => hchild_nd (by rw [hdl, h]; simp)
      have hu_ne_c : u ≠ child := fun h => hchild_nd (by rw [hdl, h]; simp)
      have hstep := AltWalk.step
        (n := n) (adj := adj) (matchInit := m) (p := p') (blocked := blk) (forbU := fU) (forbV := fV)
        (S := fun x => x ∈ (u :: m[u]!.toNat :: vs).dropLast ∨ x = child)
        (u := m[u]!.toNat) (dst := child) (vs := [child])
        (Or.inl (by rw [hdl]; simp))
        h1
        (by rw [h2]; exact Or.inl (by rw [hdl]; simp))
        h3
        (by rw [h2, hpu, Int.toNat_natCast]; exact hallow_c hu_ne_dst)
        (by rw [h4]; exact AltWalk.refl child (Or.inr rfl))
        (by simp [hm_ne_c])
        (by rw [h2]; simp [hu_ne_c])
      simpa [h2] using hstep
    intro y hy
    simp only [oddVerts, List.mem_cons] at hy
    rcases hy with rfl | hy
    · refine ⟨[m[u]!.toNat, u, child], hbase_walk, ?_⟩
      intro z hz
      simp only [List.dropLast, List.mem_cons, List.not_mem_nil, or_false] at hz
      rw [hdl]
      rcases hz with rfl | rfl <;> simp
    · have hmu_nd : m[u]!.toNat ∉ vs.dropLast := fun h => hnd2 (List.dropLast_subset vs h)
      have hnext_head : ∀ (u0 m0 : Nat) (rest : List Nat), vs = u0 :: m0 :: rest →
          p'[u0]! = (m[u]!.toNat : Int) := by
        intro u0 m0 rest hvs_eq
        have hlen : 2 < (u :: m[u]!.toNat :: vs).length - 1 := by
          rw [hvs_eq]; simp
        exact hp_rev 0 u m[u]!.toNat u0 rfl rfl (by rw [hvs_eq]; rfl) hlen
      have hnext_rev : ∀ (k : Nat) (a b c : Nat),
          vs[2 * k]? = some a → vs[2 * k + 1]? = some b → vs[2 * k + 2]? = some c →
          2 * k + 2 < vs.length - 1 → p'[c]! = (b : Int) := by
        intro k a b c ha hb hc hlt
        exact hp_rev (k + 1) a b c
          (by simpa [Nat.mul_add] using ha)
          (by simpa [Nat.mul_add] using hb)
          (by simpa [Nat.mul_add] using hc)
          (by simp; omega)
      have hallow_next : p[m[u]!.toNat]!.toNat ≠ dst →
          Allowed n adj blk fU fV p[m[u]!.toNat]!.toNat m[u]!.toNat :=
        fun _ => hallow.symm hg
      obtain ⟨rev1, hrev1, hrev1_sub⟩ := ih m[u]!.toNat hmu_nd hallow_next hnext_head hnext_rev y hy
      have hrev1' : AltWalk n adj m p' blk fU fV
          (fun x => x ∈ (u :: m[u]!.toNat :: vs).dropLast ∨ x = child)
          y m[u]!.toNat rev1 :=
        hrev1.mono_S (fun x hx => by
          rw [hdl]
          rcases hx with hx | rfl
          · exact Or.inl (by simp [hx])
          · exact Or.inl (by simp))
      have hdisj : ∀ x ∈ rev1.dropLast, x ∉ [m[u]!.toNat, u, child] := by
        intro x hx hmem
        have hx_in : x ∈ vs.dropLast := hrev1_sub x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl
        · exact hnd2 (List.dropLast_subset vs hx_in)
        · exact hnd1 (List.dropLast_subset vs hx_in)
        · exact hchild_nd (by rw [hdl]; simp [hx_in])
      refine ⟨rev1.dropLast ++ [m[u]!.toNat, u, child], hrev1'.append hbase_walk hdisj, ?_⟩
      intro z hz
      have hdl_app : (rev1.dropLast ++ [m[u]!.toNat, u, child]).dropLast =
          rev1.dropLast ++ [m[u]!.toNat, u] := by
        rw [List.dropLast_append_of_ne_nil (by simp)]
        rfl
      rw [hdl_app, List.mem_append] at hz
      rw [hdl]
      rcases hz with hz | hz
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hrev1_sub z hz))
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl <;> simp

private lemma AltWalk.reroute {n adj m p p' blk fU fV S_orig u dst vs}
    (hm : IsMatching n adj blk fU fV m)
    (hS_ub : ∀ x, S_orig x → x < n ∧ blk[x]! = false)
    (hw : AltWalk n adj m p blk fU fV S_orig u dst vs)
    (P C_base : Nat → Prop) (curBase : Nat)
    (hP_closed : ∀ x, S_orig x → ¬ P x → 0 ≤ m[x]! → ¬ P m[x]!.toNat)
    (hp_out : ∀ x, S_orig x → ¬ P x → p'[x]! = p[x]!)
    (hP_walk : ∀ x, P x → ∃ wx, AltWalk n adj m p' blk fU fV (fun z => P z ∨ C_base z) x curBase wx)
    (hdst_walk : ∃ wd, AltWalk n adj m p' blk fU fV (fun z => P z ∨ C_base z) dst curBase wd)
    (hdisj_base : ∀ x, S_orig x → ¬ P x → ¬ C_base x) :
    ∃ vs', AltWalk n adj m p' blk fU fV (fun z => z ∈ vs ∨ P z ∨ C_base z) u curBase vs' := by
  induction hw with
  | refl d hd =>
    obtain ⟨wd, hwd⟩ := hdst_walk
    exact ⟨wd, hwd.mono_S (fun z hz => Or.inr hz)⟩
  | @step u dst vs hu hmu hmu_in hpm hallow hrest hnd1 hnd2 ih =>
    by_cases hPu : P u
    · obtain ⟨wu, hwu⟩ := hP_walk u hPu
      exact ⟨wu, hwu.mono_S (fun z hz => Or.inr hz)⟩
    · have hPmu : ¬ P m[u]!.toNat := hP_closed u hu hPu hmu
      have hCu : ¬ C_base u := hdisj_base u hu hPu
      have hCmu : ¬ C_base m[u]!.toNat := hdisj_base m[u]!.toNat hmu_in hPmu
      have hpeq : p'[m[u]!.toNat]! = p[m[u]!.toNat]! := hp_out m[u]!.toNat hmu_in hPmu
      obtain ⟨vs', hvs'⟩ := ih hdst_walk
      have hnd1' : u ∉ vs' := by
        intro hmem
        have hS := hvs'.mem_S u hmem
        rcases hS with h1 | h2 | h3
        · exact hnd1 h1
        · exact hPu h2
        · exact hCu h3
      have hnd2' : m[u]!.toNat ∉ vs' := by
        intro hmem
        have hS := hvs'.mem_S m[u]!.toNat hmem
        rcases hS with h1 | h2 | h3
        · exact hnd2 h1
        · exact hPmu h2
        · exact hCmu h3
      refine ⟨u :: m[u]!.toNat :: vs', ?_⟩
      exact AltWalk.step (Or.inl (by simp)) hmu (Or.inl (by simp))
        (hpeq.symm ▸ hpm) (hpeq.symm ▸ hallow)
        (hpeq.symm ▸ hvs'.mono_S (fun z hz => by
          rcases hz with hz | hz | hz
          · exact Or.inl (by simp [hz])
          · exact Or.inr (Or.inl hz)
          · exact Or.inr (Or.inr hz)))
        hnd1' hnd2'

private def flippedMatch (m : Array Int) (w : Nat) : List Nat → Array Int
  | [r] => (m.set! w (r : Int)).set! r (w : Int)
  | v :: mv :: rest => flippedMatch ((m.set! w (v : Int)).set! v (w : Int)) mv rest
  | _ => m

private lemma flippedMatch_size (m : Array Int) (w : Nat) (vs : List Nat) :
    (flippedMatch m w vs).size = m.size := by
  induction k : vs.length using Nat.strong_induction_on generalizing m w vs with
  | h k ih =>
    match vs with
    | [] => rfl
    | [r] => simp [flippedMatch, Array.set!_eq_setIfInBounds]
    | v :: mv :: rest =>
      simp only [flippedMatch]
      rw [ih rest.length (by simp at k; omega) _ mv rest rfl]
      simp [Array.set!_eq_setIfInBounds]

private lemma flippedMatch_get_of_not_mem {n : Nat} {m : Array Int} (hm_size : m.size = n)
    (w : Nat) (vs : List Nat) (x : Nat) (hx : x < n)
    (hx_w : x ≠ w) (hx_vs : x ∉ vs) :
    (flippedMatch m w vs)[x]! = m[x]! := by
  induction k : vs.length using Nat.strong_induction_on generalizing m w vs with
  | h k ih =>
    match vs with
    | [] => rfl
    | [a] =>
      simp only [flippedMatch]
      have hxa : x ≠ a := fun h => hx_vs (by simp [h])
      have hs1 : (m.set! w (a : Int)).size = n := by
        rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds, hm_size]
      by_cases ha : a < n
      · rw [array_getElem!_set! _ a x _ (by omega) (by omega), ite_eq_right_iff.mpr (fun h => absurd h hxa.symm)]
        by_cases hw : w < n
        · rw [array_getElem!_set! _ w x _ (by omega) (by omega), ite_eq_right_iff.mpr (fun h => absurd h hx_w.symm)]
        · rw [Array.set!_eq_setIfInBounds, Array.setIfInBounds, dite_eq_right_iff.mpr (fun h => absurd h (by omega))]
      · rw [Array.set!_eq_setIfInBounds, Array.setIfInBounds, dite_eq_right_iff.mpr (fun h => absurd h (by omega))]
        by_cases hw : w < n
        · rw [array_getElem!_set! _ w x _ (by omega) (by omega), ite_eq_right_iff.mpr (fun h => absurd h hx_w.symm)]
        · rw [Array.set!_eq_setIfInBounds, Array.setIfInBounds, dite_eq_right_iff.mpr (fun h => absurd h (by omega))]
    | a :: b :: rest =>
      have hxa : x ≠ a := fun h => hx_vs (by simp [h])
      have hxb : x ≠ b := fun h => hx_vs (by simp [h])
      have hxrest : x ∉ rest := fun h => hx_vs (by simp [h])
      simp only [flippedMatch]
      have hm1_size : ((m.set! w (a : Int)).set! a (w : Int)).size = n := by
        simp [Array.set!_eq_setIfInBounds, hm_size]
      rw [ih rest.length (by simp at k; omega) hm1_size b rest hxb hxrest rfl]
      have hs1 : (m.set! w (a : Int)).size = n := by
        simp [Array.set!_eq_setIfInBounds, hm_size]
      by_cases ha : a < n
      · rw [array_getElem!_set! _ a x _ (by omega) (by omega), ite_eq_right_iff.mpr (fun h => absurd h hxa.symm)]
        by_cases hw : w < n
        · rw [array_getElem!_set! _ w x _ (by omega) (by omega), ite_eq_right_iff.mpr (fun h => absurd h hx_w.symm)]
        · rw [Array.set!_eq_setIfInBounds, Array.setIfInBounds, dite_eq_right_iff.mpr (fun h => absurd h (by omega))]
      · rw [Array.set!_eq_setIfInBounds, Array.setIfInBounds, dite_eq_right_iff.mpr (fun h => absurd h (by omega))]
        by_cases hw : w < n
        · rw [array_getElem!_set! _ w x _ (by omega) (by omega), ite_eq_right_iff.mpr (fun h => absurd h hx_w.symm)]
        · rw [Array.set!_eq_setIfInBounds, Array.setIfInBounds, dite_eq_right_iff.mpr (fun h => absurd h (by omega))]

private lemma flippedMatch_spec {n adj m p blk fU fV S v root vs}
    (hg : ValidGraph n adj blk) (hm : IsMatching n adj blk fU fV m)
    (hS_ub : ∀ x, S x → x < n ∧ blk[x]! = false)
    (hw : AltWalk n adj m p blk fU fV S v root vs)
    (hroot_unm : m[root]! = -1)
    (w : Nat) (hw_lt : w < n) (hw_blk : blk[w]! = false) (hw_unm : m[w]! = -1)
    (hw_nd : w ∉ vs) (hallow_wv : Allowed n adj blk fU fV w v) :
    let m' := flippedMatch m w vs
    IsMatching n adj blk fU fV m' ∧
    m'[root]! ≠ -1 ∧
    m'[w]! ≠ -1 ∧
    (∀ u < n, u ∉ w :: vs → m'[u]! = m[u]!) ∧
    (∀ u < n, blk[u]! = false → m[u]! ≠ -1 → m'[u]! ≠ -1) := by
  have hflip_step : ∀ {mCur : Array Int} {w0 : Nat} {vs0 : List Nat} {v0 : Nat},
      AltWalk n adj m p blk fU fV S v0 root vs0 →
      mCur.size = n →
      w0 < n → blk[w0]! = false → w0 ∉ vs0 →
      Allowed n adj blk fU fV w0 v0 →
      (∀ u < n, u ∈ vs0 → mCur[u]! = m[u]!) →
      ∀ u < n,
        (u ∉ w0 :: vs0 → (flippedMatch mCur w0 vs0)[u]! = mCur[u]!) ∧
        (u ∈ w0 :: vs0 →
          0 ≤ (flippedMatch mCur w0 vs0)[u]! ∧
          Allowed n adj blk fU fV u (flippedMatch mCur w0 vs0)[u]!.toNat ∧
          (flippedMatch mCur w0 vs0)[(flippedMatch mCur w0 vs0)[u]!.toNat]! = (u : Int)) := by
    intro mCur w0 vs0 v0 hw0
    induction hw0 generalizing mCur w0 with
    | refl dst hdst =>
      intro hmC_sz hw0_lt hw0_blk hw0_nd hallow0 _ u hu
      have ⟨hd_lt, hd_blk⟩ := hS_ub dst hdst
      have hw0_ne_d : w0 ≠ dst := fun h => hw0_nd (by simp [h])
      simp only [flippedMatch]
      have hs1 : (mCur.set! w0 (dst : Int)).size = n := by
        simp [Array.set!_eq_setIfInBounds, hmC_sz]
      have hget_w : ((mCur.set! w0 (dst : Int)).set! dst (w0 : Int))[w0]! = (dst : Int) := by
        rw [array_getElem!_set! _ dst w0 _ (by omega) (by omega), if_neg hw0_ne_d.symm,
          array_getElem!_set! _ w0 w0 _ (by omega) (by omega), if_pos rfl]
      have hget_d : ((mCur.set! w0 (dst : Int)).set! dst (w0 : Int))[dst]! = (w0 : Int) := by
        rw [array_getElem!_set! _ dst dst _ (by omega) (by omega), if_pos rfl]
      constructor
      · intro hnot
        have h1 : u ≠ w0 := fun h => hnot (by simp [h])
        have h2 : u ≠ dst := fun h => hnot (by simp [h])
        rw [array_getElem!_set! _ dst u _ (by omega) (by omega), if_neg h2.symm,
          array_getElem!_set! _ w0 u _ (by omega) (by omega), if_neg h1.symm]
      · intro hmem
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl
        · rw [hget_w, Int.toNat_natCast]
          exact ⟨by omega, hallow0, hget_d⟩
        · rw [hget_d, Int.toNat_natCast]
          exact ⟨by omega, hallow0.symm hg, hget_w⟩
    | @step v0 dst rest hv0 hmv0 hmv0_in hpmv0 hallow_e hrest hnd1 hnd2 ih =>
      intro hmC_sz hw0_lt hw0_blk hw0_nd hallow0 hagree u hu
      have ⟨hv0_lt, _⟩ := hS_ub v0 hv0
      have ⟨hmv0_lt, hmv0_blk⟩ := hS_ub m[v0]!.toNat hmv0_in
      have hw0_ne_v0 : w0 ≠ v0 := fun h => hw0_nd (by simp [h])
      have hw0_ne_mv0 : w0 ≠ m[v0]!.toNat := fun h => hw0_nd (by simp [h])
      have hv0_ne_mv0 : v0 ≠ m[v0]!.toNat := by
        rcases hm.2 v0 hv0_lt (hS_ub v0 hv0).2 with hneg | ⟨_, ha, _⟩
        · omega
        · exact ha.ne hg
      set m1 := (mCur.set! w0 (v0 : Int)).set! v0 (w0 : Int)
      have hm1_sz : m1.size = n := by simp [m1, Array.set!_eq_setIfInBounds, hmC_sz]
      have hs1 : (mCur.set! w0 (v0 : Int)).size = n := by
        simp [Array.set!_eq_setIfInBounds, hmC_sz]
      have hm1_get : ∀ x < n, m1[x]! = if x = v0 then (w0 : Int) else if x = w0 then (v0 : Int) else mCur[x]! := by
        intro x hx
        simp only [m1]
        rw [array_getElem!_set! _ v0 x _ (by omega) (by omega)]
        by_cases hxv : v0 = x
        · subst hxv; simp
        · rw [if_neg hxv, if_neg (Ne.symm hxv)]
          rw [array_getElem!_set! _ w0 x _ (by omega) (by omega)]
          by_cases hxw : w0 = x
          · subst hxw; simp
          · rw [if_neg hxw, if_neg (Ne.symm hxw)]
      have hagree1 : ∀ x < n, x ∈ rest → m1[x]! = m[x]! := by
        intro x hx hxr
        have hxv : x ≠ v0 := fun h => hnd1 (h ▸ hxr)
        have hxw : x ≠ w0 := fun h => hw0_nd (by simp [h ▸ hxr])
        rw [hm1_get x hx, if_neg hxv, if_neg hxw]
        exact hagree x hx (by simp [hxr])
      have hih := ih hw hroot_unm hm1_sz hmv0_lt hmv0_blk hnd2 hallow_e hagree1
      simp only [flippedMatch]
      have hget_w0 : (flippedMatch m1 m[v0]!.toNat rest)[w0]! = (v0 : Int) := by
        have hnw : w0 ∉ m[v0]!.toNat :: rest := by
          simp only [List.mem_cons, not_or]
          exact ⟨hw0_ne_mv0, fun h => hw0_nd (by simp [h])⟩
        rw [(hih w0 hw0_lt).1 hnw, hm1_get w0 hw0_lt, if_neg hw0_ne_v0, if_pos rfl]
      have hget_v0 : (flippedMatch m1 m[v0]!.toNat rest)[v0]! = (w0 : Int) := by
        have hnv : v0 ∉ m[v0]!.toNat :: rest := by
          simp only [List.mem_cons, not_or]
          exact ⟨hv0_ne_mv0, hnd1⟩
        rw [(hih v0 hv0_lt).1 hnv, hm1_get v0 hv0_lt, if_pos rfl]
      constructor
      · intro hnot
        have h1 : u ≠ w0 := fun h => hnot (by simp [h])
        have h2 : u ≠ v0 := fun h => hnot (by simp [h])
        have h3 : u ∉ m[v0]!.toNat :: rest := fun h => hnot (by simp [h])
        rw [(hih u hu).1 h3, hm1_get u hu, if_neg h2, if_neg h1]
      · intro hmem
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | hmem
        · rw [hget_w0, Int.toNat_natCast]
          exact ⟨by omega, hallow0, hget_v0⟩
        · rcases hmem with rfl | hmem
          · rw [hget_v0, Int.toNat_natCast]
            exact ⟨by omega, hallow0.symm hg, hget_w0⟩
          · exact (hih u hu).2 (List.mem_cons.mpr hmem)
  have hmain := hflip_step hw hm.1 hw_lt hw_blk hw_nd hallow_wv (fun _ _ _ => rfl)
  refine ⟨⟨by rw [flippedMatch_size, hm.1], ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro u hu hbu
    by_cases hmem : u ∈ w :: vs
    · exact Or.inr ((hmain u hu).2 hmem)
    · rw [(hmain u hu).1 hmem]
      rcases hm.2 u hu hbu with hneg | ⟨hnn, hallow, hback⟩
      · exact Or.inl hneg
      · right
        refine ⟨hnn, hallow, ?_⟩
        have hmu_not : m[u]!.toNat ∉ w :: vs := by
          intro hm_mem
          simp only [List.mem_cons] at hm_mem
          rcases hm_mem with hmw | hmvs
          · rw [← hmw] at hw_unm; rw [hback] at hw_unm; omega
          · have hclosed := hw.match_closed_dropLast hm hS_ub
            by_cases hmr : m[u]!.toNat = root
            · rw [← hmr] at hroot_unm; rw [hback] at hroot_unm; omega
            · have hdl : m[u]!.toNat ∈ vs.dropLast := by
                have hsplit := List.dropLast_append_getLast hw.ne_nil
                rw [hw.getLast_eq] at hsplit
                rw [← hsplit, List.mem_append, List.mem_singleton] at hmvs
                rcases hmvs with h | h
                · exact h
                · exact absurd h hmr
              rw [mem_dropLast_iff_even_or_odd hw] at hdl
              have hu_in_dl : u ∈ vs.dropLast := by
                rw [mem_dropLast_iff_even_or_odd hw]
                rcases hdl with he | ho
                · have ⟨_, h2⟩ := hclosed.1 _ he
                  rw [hback, Int.toNat_natCast] at h2
                  exact Or.inr h2
                · have ⟨_, h2⟩ := hclosed.2 _ ho
                  rw [hback, Int.toNat_natCast] at h2
                  exact Or.inl h2
              exact hmem (List.mem_cons_of_mem _ (List.dropLast_subset vs hu_in_dl))
        rw [(hmain m[u]!.toNat hallow.2.1).1 hmu_not, hback]
  · have hrt_lt := (hS_ub root (hw.mem_S root hw.dst_mem)).1
    have hpos := ((hmain root hrt_lt).2 (by simp [hw.dst_mem])).1
    omega
  · have hpos := ((hmain w hw_lt).2 (by simp)).1
    omega
  · intro u hu hnot; exact (hmain u hu).1 hnot
  · intro u hu hbu hne
    by_cases hmem : u ∈ w :: vs
    · have hpos := ((hmain u hu).2 hmem).1; omega
    · rw [(hmain u hu).1 hmem]; exact hne

private lemma edFlip_eq_flippedMatch {n adj m p blk fU fV S v root vs}
    (hm_sz : m.size = n)
    (hS_ub : ∀ x, S x → x < n ∧ blk[x]! = false)
    (hw : AltWalk n adj m p blk fU fV S v root vs)
    (hroot_unm : m[root]! = -1)
    (w : Nat) (hw_lt : w < n) (hw_nd : w ∉ vs)
    (p' : Array Int) (hpw : p'[w]! = (v : Int)) (hp_odd : ∀ x ∈ oddVerts vs, p'[x]! = p[x]!)
    (fuel : Nat) (hfuel : vs.length / 2 + 1 ≤ fuel) :
    (forIn (m := Id) (List.range' 0 fuel) (m, (w : Int)) (fun _ s =>
      if s.2 == -1 then pure (ForInStep.done s)
      else
        let pv := p'[s.2.toNat]!.toNat
        let ppv := s.1[pv]!
        let m1 := (s.1.set! s.2.toNat (pv : Int)).set! pv (s.2.toNat : Int)
        pure (ForInStep.yield (m1, ppv)))).1 = flippedMatch m w vs := by
  have hgen : ∀ {mCur : Array Int} {w0 : Nat} {v0 : Nat} {vs0 : List Nat} {fuel0 : Nat},
      AltWalk n adj m p blk fU fV S v0 root vs0 →
      w0 < n → w0 ∉ vs0 →
      p'[w0]! = (v0 : Int) →
      (∀ x ∈ oddVerts vs0, p'[x]! = p[x]!) →
      (∀ x ∈ vs0, mCur[x]! = m[x]!) →
      mCur.size = n →
      vs0.length / 2 + 1 ≤ fuel0 →
      (forIn (m := Id) (List.range' 0 fuel0) (mCur, (w0 : Int)) (fun _ s =>
        if s.2 == -1 then pure (ForInStep.done s)
        else
          let pv := p'[s.2.toNat]!.toNat
          let ppv := s.1[pv]!
          let m1 := (s.1.set! s.2.toNat (pv : Int)).set! pv (s.2.toNat : Int)
          pure (ForInStep.yield (m1, ppv)))).1 = flippedMatch mCur w0 vs0 := by
    intro mCur w0 v0 vs0 fuel0 hw0
    induction hw0 generalizing mCur w0 fuel0 with
    | refl dst hdst =>
      intro _ _ hpw0 _ hagree _ hfuel0
      obtain ⟨f', rfl⟩ : ∃ f', fuel0 = f' + 1 := ⟨fuel0 - 1, by omega⟩
      rw [List.range'_succ, List.forIn_cons]
      have hne : ((w0 : Int) == -1) = false := beq_false_of_ne (by omega)
      simp only [hne, Bool.false_eq_true, ↓reduceIte, Int.toNat_natCast, hpw0,
        hagree dst (by simp), hroot_unm, bind, pure]
      cases f' with
      | zero => rfl
      | succ f'' =>
        rw [List.range'_succ, List.forIn_cons]
        simp [flippedMatch, bind, pure]
    | @step v0 dst rest hv0 hmv0 hmv0_in hpmv0 _ hrest hnd1 hnd2 ih =>
      intro hw0_lt hw0_nd hpw0 hp_o hagree hmC_sz hfuel0
      obtain ⟨f', rfl⟩ : ∃ f', fuel0 = f' + 1 := ⟨fuel0 - 1, by omega⟩
      rw [List.range'_succ, List.forIn_cons]
      have hne : ((w0 : Int) == -1) = false := beq_false_of_ne (by omega)
      have hmv0_eq : mCur[v0]! = (m[v0]!.toNat : Int) := by
        rw [hagree v0 (by simp)]
        exact (Int.toNat_of_nonneg hmv0).symm
      let stepFn : Nat → Array Int × Int → Id (ForInStep (Array Int × Int)) := fun _ s =>
        if s.2 == -1 then pure (ForInStep.done s)
        else
          let pv := p'[s.2.toNat]!.toNat
          let ppv := s.1[pv]!
          let m1 := (s.1.set! s.2.toNat (pv : Int)).set! pv (s.2.toNat : Int)
          pure (ForInStep.yield (m1, ppv))
      have hrange_shift : ∀ (k s0 : Nat) (init : Array Int × Int),
          forIn (m := Id) (List.range' s0 k) init stepFn =
          forIn (m := Id) (List.range' 0 k) init stepFn := by
        intro k
        induction k with
        | zero => intro _ _; rfl
        | succ k' ihk =>
          intro s0 init
          rw [List.range'_succ, List.range'_succ, List.forIn_cons, List.forIn_cons]
          dsimp only [stepFn]
          by_cases hs2 : (init.2 == -1) = true
          · simp only [hs2, ↓reduceIte, bind, pure]
          · simp only [hs2, Bool.false_eq_true, ↓reduceIte, bind, pure]
            exact (ihk (s0 + 1) _).trans (ihk 1 _).symm
      change (match stepFn 0 (mCur, (w0 : Int)) with
        | ForInStep.done b => b
        | ForInStep.yield b => forIn (m := Id) (List.range' 1 f') b stepFn).1 = _
      have hstep0 : stepFn 0 (mCur, (w0 : Int)) =
          ForInStep.yield ((mCur.set! w0 (v0 : Int)).set! v0 (w0 : Int), (m[v0]!.toNat : Int)) := by
        dsimp only [stepFn]
        simp only [hne, Bool.false_eq_true, ↓reduceIte, Int.toNat_natCast, hpw0, hmv0_eq, pure]
      rw [hstep0]
      change (forIn (m := Id) (List.range' 1 f')
        ((mCur.set! w0 (v0 : Int)).set! v0 (w0 : Int), (m[v0]!.toNat : Int)) stepFn).1 =
        flippedMatch ((mCur.set! w0 (v0 : Int)).set! v0 (w0 : Int)) m[v0]!.toNat rest
      rw [hrange_shift f' 1]
      apply ih hw hroot_unm (hS_ub m[v0]!.toNat hmv0_in).1 hnd2
      · rw [hp_o m[v0]!.toNat (by simp [oddVerts])]
        exact (Int.toNat_of_nonneg hpmv0).symm
      · intro x hx; exact hp_o x (by simp [oddVerts, hx])
      · intro x hx
        have hxv : x ≠ v0 := fun h => hnd1 (h ▸ hx)
        have hxw : x ≠ w0 := fun h => hw0_nd (by simp [h ▸ hx])
        have hx_lt : x < n := (hS_ub x (hrest.mem_S x hx)).1
        have hv0_lt : v0 < n := (hS_ub v0 hv0).1
        have hs1 : (mCur.set! w0 (v0 : Int)).size = n := by
          simp [Array.set!_eq_setIfInBounds, hmC_sz]
        rw [array_getElem!_set! _ v0 x _ (by omega) (by omega), if_neg hxv.symm,
          array_getElem!_set! _ w0 x _ (by omega) (by omega), if_neg hxw.symm]
        exact hagree x (by simp [hx])
      · simp [Array.set!_eq_setIfInBounds, hmC_sz]
      · simp only [List.length_cons] at hfuel0; omega
  exact hgen hw hw_lt hw_nd hpw hp_odd (fun _ _ => rfl) hm_sz hfuel

/-! ### 3C: `EdmondsInv`, Tutte–Berge Completeness, LCA Walks, and Full `AltWalk` Construction -/

private structure EdmondsInv (n : Nat) (adj : Array (Array Nat)) (m : Array Int)
    (root : Nat) (blk : Array Bool) (fU fV : Int)
    (p : Array Int) (base : Array Nat) (used : Array Bool) (q : Array Nat) (qh : Nat) : Prop where
  hp_sz : p.size = n
  hbase_sz : base.size = n
  hused_sz : used.size = n
  hbase_lt : ∀ i < n, base[i]! < n
  hbase_idem : ∀ i < n, base[base[i]!]! = base[i]!
  hbase_root : base[root]! = root
  hused_root : used[root]! = true
  hused_unblk : ∀ i < n, used[i]! = true → blk[i]! = false
  hused_base : ∀ i < n, used[i]! = used[base[i]!]!
  hnotused_sing : ∀ i < n, used[i]! = false → base[i]! = i
  hp_bounds : ∀ i < n, p[i]! = -1 ∨ (0 ≤ p[i]! ∧ p[i]!.toNat < n ∧ blk[p[i]!.toNat]! = false)
  hp_unblk : ∀ i < n, p[i]! ≠ -1 → blk[i]! = false
  hused_iff : ∀ w < n, blk[w]! = false →
    (used[w]! = true ↔ (w = root ∨ (m[w]! ≠ -1 ∧ p[m[w]!.toNat]! ≠ -1)))
  hqh_le : qh ≤ q.size
  hq_lt : ∀ j < q.size, q[j]! < n ∧ used[q[j]!]! = true
  hq_nodup : ∀ j1 j2, j1 < q.size → j2 < q.size → q[j1]! = q[j2]! → j1 = j2
  hq_mem : ∀ i < n, used[i]! = true → ∃ j < q.size, q[j]! = i
  hclass_match : ∀ i < n, used[i]! = true → i ≠ base[i]! →
    0 ≤ m[i]! ∧ base[m[i]!.toNat]! = base[i]! ∧ m[i]!.toNat ≠ base[i]!
  heven_exit : ∀ b < n, base[b]! = b → used[b]! = true → b ≠ root →
    0 ≤ m[b]! ∧ p[m[b]!.toNat]! ≠ -1 ∧ used[m[b]!.toNat]! = false
  hodd_mate : ∀ w < n, p[w]! ≠ -1 → used[w]! = false →
    0 ≤ m[w]! ∧ base[m[w]!.toNat]! = m[w]!.toNat ∧ used[m[w]!.toNat]! = true ∧ m[w]!.toNat ≠ root
  hwalk_in : ∀ u < n, used[u]! = true →
    ∃ vs, AltWalk n adj m p blk fU fV (fun x => x < n ∧ base[x]! = base[u]!) u base[u]! vs
  hrank : ∃ rank : Nat → Nat,
    rank root = 0 ∧
    ∀ b < n, base[b]! = b → used[b]! = true → b ≠ root →
      let mb := m[b]!.toNat
      0 ≤ p[mb]! ∧ Allowed n adj blk fU fV mb p[mb]!.toNat ∧
      used[p[mb]!.toNat]! = true ∧ rank (base[p[mb]!.toNat]!) < rank b
  hscanned : ∀ j < qh, ∀ w, Allowed n adj blk fU fV q[j]! w →
    base[w]! = base[q[j]!]! ∨
    (p[w]! ≠ -1 ∧ used[w]! = false) ∨
    (∃ j', qh ≤ j' ∧ j' < q.size ∧ q[j']! = w)

private lemma edmondsInv_init {n adj m root blk fU fV}
    (hm : IsMatching n adj blk fU fV m)
    (hroot_lt : root < n) (hroot_blk : blk[root]! = false) (hroot_unm : m[root]! = -1) :
    EdmondsInv n adj m root blk fU fV
      (Array.replicate n (-1))
      (Array.ofFn (n := n) (fun i => i.val))
      ((Array.replicate n false).set! root true)
      #[root] 0 := by
  have hrep_p : ∀ i < n, (Array.replicate n (-1 : Int))[i]! = -1 := by
    intro i hi
    rw [getElem!_pos _ i (by simp [hi])]; simp
  have hbase_get : ∀ i < n, (Array.ofFn (n := n) (fun j => j.val))[i]! = i := by
    intro i hi
    rw [getElem!_pos _ i (by simp [hi])]; simp
  have hused_sz : ((Array.replicate n false).set! root true).size = n := by
    simp [Array.set!_eq_setIfInBounds]
  have hused_get : ∀ i < n, ((Array.replicate n false).set! root true)[i]! = (i == root) := by
    intro i hi
    rw [array_getElem!_set! _ root i true (by simp [hroot_lt]) (by simp [hi])]
    by_cases h : root = i
    · subst h; simp
    · have h2 : (i == root) = false := beq_false_of_ne (Ne.symm h)
      rw [ite_eq_right_iff.mpr (fun heq => absurd heq h), h2]
      rw [getElem!_pos _ i (by simp [hi])]; simp
  refine
    { hp_sz := by simp
      hbase_sz := by simp
      hused_sz := hused_sz
      hbase_lt := fun i hi => by rw [hbase_get i hi]; exact hi
      hbase_idem := fun i hi => by rw [hbase_get i hi, hbase_get i hi]
      hbase_root := hbase_get root hroot_lt
      hused_root := by rw [hused_get root hroot_lt]; simp
      hused_unblk := fun i hi hu => by
        rw [hused_get i hi, beq_iff_eq] at hu; subst hu; exact hroot_blk
      hused_base := fun i hi => by rw [hbase_get i hi]
      hnotused_sing := fun i hi _ => hbase_get i hi
      hp_bounds := fun i hi => Or.inl (hrep_p i hi)
      hp_unblk := fun i hi hne => absurd (hrep_p i hi) hne
      hused_iff := fun w hw hbw => by
        rw [hused_get w hw, beq_iff_eq]
        constructor
        · intro h; exact Or.inl h
        · rintro (rfl | ⟨hmne, hpne⟩)
          · rfl
          · exfalso
            rcases hm.2 w hw hbw with hneg | ⟨_, hallow, _⟩
            · exact hmne hneg
            · exact hpne (hrep_p _ hallow.2.1)
      hqh_le := by simp
      hq_lt := fun j hj => by
        have hj0 : j = 0 := by simp at hj; omega
        subst hj0
        refine ⟨by simpa using hroot_lt, ?_⟩
        have h1 : #[root][0]! = root := rfl
        rw [h1, hused_get root hroot_lt]; simp
      hq_nodup := fun j1 j2 h1 h2 _ => by simp at h1 h2; omega
      hq_mem := fun i hi hu => by
        rw [hused_get i hi, beq_iff_eq] at hu; subst hu
        exact ⟨0, by simp, rfl⟩
      hclass_match := fun i hi _ hne => absurd (hbase_get i hi).symm hne
      heven_exit := fun b hb _ hu hne => by
        rw [hused_get b hb, beq_iff_eq] at hu; exact absurd hu hne
      hodd_mate := fun w hw hpne _ => absurd (hrep_p w hw) hpne
      hwalk_in := fun u hu hu_used => by
        rw [hbase_get u hu]
        exact ⟨[u], AltWalk.refl u ⟨hu, hbase_get u hu⟩⟩
      hrank := ⟨fun _ => 0, rfl, fun b hb _ hu hne => by
        rw [hused_get b hb, beq_iff_eq] at hu; exact absurd hu hne⟩
      hscanned := fun j hj => by omega }

private lemma edmondsInv_q_le_n {n adj m root blk fU fV p base used q qh}
    (hinv : EdmondsInv n adj m root blk fU fV p base used q qh) : q.size ≤ n := by
  have hmaps : Set.MapsTo (fun j => q[j]!) (Finset.range q.size : Set Nat) (Finset.range n : Set Nat) := by
    intro j hj
    exact Finset.mem_range.mpr (hinv.hq_lt j (Finset.mem_range.mp hj)).1
  have hinj : Set.InjOn (fun j => q[j]!) (Finset.range q.size : Set Nat) := by
    intro j1 h1 j2 h2 heq
    exact hinv.hq_nodup j1 j2 (Finset.mem_range.mp h1) (Finset.mem_range.mp h2) heq
  have hle := Finset.card_le_card_of_injOn (fun j => q[j]!) hmaps hinj
  simpa using hle

private lemma edmondsInv_no_pm {n adj m root blk fU fV p base used q qh}
    (hg : ValidGraph n adj blk) (hm : IsMatching n adj blk fU fV m)
    (hroot_lt : root < n)
    (hinv : EdmondsInv n adj m root blk fU fV p base used q qh)
    (hdone : qh = q.size) :
    ¬ ∃ M, IsPerfectOnUnblocked n adj blk fU fV M := by
  let evenBases := (Finset.range n).filter (fun b => base[b]! = b ∧ used[b]! = true)
  let oddSet := (Finset.range n).filter (fun w => p[w]! ≠ -1 ∧ used[w]! = false)
  apply no_perfect_matching_of_barrier n adj blk fU fV hg (fun i => base[i]!) evenBases oddSet
  · -- Every even class B(b) has odd cardinality because B(b) \ {b} is internally matched.
    intro b hb
    have hb_lt : b < n := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
    have hb_base : base[b]! = b := (Finset.mem_filter.mp hb).2.1
    have hb_used : used[b]! = true := (Finset.mem_filter.mp hb).2.2
    let B := (Finset.range n).filter (fun i => base[i]! = b)
    have hb_in_B : b ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb_lt, hb_base⟩
    have heven : Even (B.erase b).card := by
      apply even_card_of_invol (B.erase b).card (B.erase b) (fun i => m[i]!.toNat) rfl
      intro i hi
      have hi_ne : i ≠ b := (Finset.mem_erase.mp hi).1
      have hi_lt : i < n := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).1
      have hi_base : base[i]! = b := (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2
      have hi_used : used[i]! = true := by rw [hinv.hused_base i hi_lt, hi_base, hb_used]
      obtain ⟨hnn, hmb, hmne⟩ := hinv.hclass_match i hi_lt hi_used (by rw [hi_base]; exact hi_ne)
      have hmi_match := hm.2 i hi_lt (hinv.hused_unblk i hi_lt hi_used)
      rcases hmi_match with hneg | ⟨_, hallow, hback⟩
      · omega
      · refine ⟨Finset.mem_erase.mpr ⟨by rw [hi_base] at hmne; exact hmne,
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hallow.2.1, by rw [hi_base] at hmb; exact hmb⟩⟩,
          (hallow.ne hg).symm, ?_⟩
        rw [hback]; exact Int.toNat_natCast i
    have hcard : (B.erase b).card + 1 = B.card := Finset.card_erase_add_one hb_in_B
    obtain ⟨r, hr⟩ := heven
    exact ⟨r, by change B.card = 2 * r + 1; omega⟩
  · -- Every vertex in an even class is unblocked.
    intro b hb u hu hub
    have hb_used : used[b]! = true := (Finset.mem_filter.mp hb).2.2
    have hu_used : used[u]! = true := by rw [hinv.hused_base u hu, hub, hb_used]
    exact hinv.hused_unblk u hu hu_used
  · -- Barrier property: every allowed edge from B(b) stays in B(b) or enters oddSet.
    intro b hb u hu hub w hallow
    have hb_used : used[b]! = true := (Finset.mem_filter.mp hb).2.2
    have hu_used : used[u]! = true := by rw [hinv.hused_base u hu, hub, hb_used]
    obtain ⟨j, hj, hqj⟩ := hinv.hq_mem u hu hu_used
    have hsc := hinv.hscanned j (by omega) w (hqj.symm ▸ hallow)
    rcases hsc with hsame | hodd | ⟨j', hj1, hj2, _⟩
    · rw [hqj, hub] at hsame; exact Or.inl hsame
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hallow.2.1, hodd⟩)
    · omega
  · -- Cardinality: oddSet.card < evenBases.card via matching bijection oddSet ↔ evenBases \ {root}.
    have hroot_mem : root ∈ evenBases :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hroot_lt, hinv.hbase_root, hinv.hused_root⟩
    have hmaps : Set.MapsTo (fun w => m[w]!.toNat) (oddSet : Set Nat) ((evenBases.erase root) : Set Nat) := by
      intro w hw
      have hw_lt : w < n := Finset.mem_range.mp (Finset.mem_filter.mp hw).1
      have hw_p : p[w]! ≠ -1 := (Finset.mem_filter.mp hw).2.1
      have hw_u : used[w]! = false := (Finset.mem_filter.mp hw).2.2
      obtain ⟨hnn, hmb, hmu, hmne⟩ := hinv.hodd_mate w hw_lt hw_p hw_u
      have hblk : blk[w]! = false := hinv.hp_unblk w hw_lt hw_p
      have hmw_lt : m[w]!.toNat < n := by
        rcases hm.2 w hw_lt hblk with hneg | ⟨_, ha, _⟩
        · omega
        · exact ha.2.1
      exact Finset.mem_erase.mpr ⟨hmne, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmw_lt, hmb, hmu⟩⟩
    have hinj : Set.InjOn (fun w => m[w]!.toNat) (oddSet : Set Nat) := by
      intro w1 h1 w2 h2 heq
      have h1_lt : w1 < n := Finset.mem_range.mp (Finset.mem_filter.mp h1).1
      have h2_lt : w2 < n := Finset.mem_range.mp (Finset.mem_filter.mp h2).1
      have h1_p : p[w1]! ≠ -1 := (Finset.mem_filter.mp h1).2.1
      have h2_p : p[w2]! ≠ -1 := (Finset.mem_filter.mp h2).2.1
      obtain ⟨hnn1, _, _, _⟩ := hinv.hodd_mate w1 h1_lt h1_p (Finset.mem_filter.mp h1).2.2
      obtain ⟨hnn2, _, _, _⟩ := hinv.hodd_mate w2 h2_lt h2_p (Finset.mem_filter.mp h2).2.2
      have hb1 : m[m[w1]!.toNat]! = (w1 : Int) := by
        rcases hm.2 w1 h1_lt (hinv.hp_unblk w1 h1_lt h1_p) with hneg | ⟨_, _, hb⟩
        · omega
        · exact hb
      have hb2 : m[m[w2]!.toNat]! = (w2 : Int) := by
        rcases hm.2 w2 h2_lt (hinv.hp_unblk w2 h2_lt h2_p) with hneg | ⟨_, _, hb⟩
        · omega
        · exact hb
      dsimp only at heq
      have heq_int : (w1 : Int) = (w2 : Int) := by rw [← hb1, heq, hb2]
      exact Int.ofNat.inj heq_int
    have hle : oddSet.card ≤ (evenBases.erase root).card :=
      Finset.card_le_card_of_injOn (fun w => m[w]!.toNat) hmaps hinj
    have hcard_er : (evenBases.erase root).card + 1 = evenBases.card :=
      Finset.card_erase_add_one hroot_mem
    omega

private inductive BaseAncChain (m p : Array Int) (base : Array Nat) (root : Nat) :
    Nat → List Nat → Prop
  | refl : BaseAncChain m p base root root [root]
  | step {b : Nat} {rest : List Nat}
      (hne : b ≠ root) (hmb : 0 ≤ m[b]!) (hpm : 0 ≤ p[m[b]!.toNat]!)
      (hrest : BaseAncChain m p base root base[p[m[b]!.toNat]!.toNat]! rest) :
      BaseAncChain m p base root b (b :: rest)

private lemma exists_baseAncChain {n adj m root blk fU fV p base used q qh}
    (hroot_lt : root < n)
    (hinv : EdmondsInv n adj m root blk fU fV p base used q qh)
    (b : Nat) (hb_lt : b < n) (hb_base : base[b]! = b) (hb_used : used[b]! = true) :
    ∃ L, BaseAncChain m p base root b L ∧
      L.Nodup ∧
      (∀ x ∈ L, x < n ∧ base[x]! = x ∧ used[x]! = true) ∧
      root ∈ L ∧
      L.length ≤ n := by
  obtain ⟨rank, hrank_root, hrank_step⟩ := hinv.hrank
  have hgen : ∀ (r : Nat) (b : Nat), rank b = r →
      b < n → base[b]! = b → used[b]! = true →
      ∃ L, BaseAncChain m p base root b L ∧
        (∀ x ∈ L, x < n ∧ base[x]! = x ∧ used[x]! = true ∧ rank x ≤ rank b) ∧
        L.Nodup ∧ root ∈ L := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro b hr hb_lt hb_base hb_used
      by_cases hbr : b = root
      · subst b
        refine ⟨[root], BaseAncChain.refl, ?_, List.nodup_singleton _, by simp⟩
        intro x hx; simp only [List.mem_singleton] at hx; subst hx
        exact ⟨hroot_lt, hinv.hbase_root, hinv.hused_root, Nat.le_refl _⟩
      · obtain ⟨hmb, _, _⟩ := hinv.heven_exit b hb_lt hb_base hb_used hbr
        obtain ⟨hpm, hallow, hu_next, hr_lt⟩ := hrank_step b hb_lt hb_base hb_used hbr
        set b' := base[p[m[b]!.toNat]!.toNat]!
        have hb'_lt : b' < n := hinv.hbase_lt _ hallow.2.1
        have hb'_base : base[b']! = b' := hinv.hbase_idem _ hallow.2.1
        have hb'_used : used[b']! = true := by
          have := hinv.hused_base _ hallow.2.1
          rw [hu_next] at this; exact this.symm
        obtain ⟨rest, hrest, hrest_mem, hrest_nd, hrest_rt⟩ :=
          ih (rank b') (hr ▸ hr_lt) b' rfl hb'_lt hb'_base hb'_used
        have hb_nmem : b ∉ rest := by
          intro hmem
          have := (hrest_mem b hmem).2.2.2
          omega
        refine ⟨b :: rest, BaseAncChain.step hbr hmb hpm hrest, ?_,
          List.nodup_cons.mpr ⟨hb_nmem, hrest_nd⟩, List.mem_cons_of_mem _ hrest_rt⟩
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact ⟨hb_lt, hb_base, hb_used, Nat.le_refl _⟩
        · obtain ⟨h1, h2, h3, h4⟩ := hrest_mem x hx
          exact ⟨h1, h2, h3, by omega⟩
  obtain ⟨L, hL, hL_mem, hL_nd, hL_rt⟩ := hgen (rank b) b rfl hb_lt hb_base hb_used
  have hL_len : L.length ≤ n := by
    have hsub : L.toFinset ⊆ Finset.range n := by
      intro x hx; rw [List.mem_toFinset] at hx
      exact Finset.mem_range.mpr (hL_mem x hx).1
    calc L.length = L.toFinset.card := (List.toFinset_card_of_nodup hL_nd).symm
      _ ≤ (Finset.range n).card := Finset.card_le_card hsub
      _ = n := Finset.card_range n
  exact ⟨L, hL, hL_nd, fun x hx => ⟨(hL_mem x hx).1, (hL_mem x hx).2.1, (hL_mem x hx).2.2.1⟩,
    hL_rt, hL_len⟩

private lemma forIn_range'_shift {α : Type} (f : α → Id (ForInStep α)) :
    ∀ (k s0 : Nat) (init : α),
      forIn (m := Id) (List.range' s0 k) init (fun _ s => f s) =
      forIn (m := Id) (List.range' 0 k) init (fun _ s => f s) := by
  intro k
  induction k with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro s0 init
    rw [List.range'_succ, List.range'_succ, List.forIn_cons, List.forIn_cons]
    simp only [bind, pure]
    cases f init with
    | done b => rfl
    | yield b => exact (ih (s0 + 1) b).trans (ih 1 b).symm

private lemma edLca1_spec {n : Nat} {m p : Array Int} {base : Array Nat} {root : Nat}
    (hroot_unm : m[root]! = -1)
    {b : Nat} {L : List Nat}
    (hchain : BaseAncChain m p base root b L)
    (hL_lt : ∀ x ∈ L, x < n)
    (a : Nat) (ha : base[a]! = b)
    (usedLca : Array Bool) (hu_sz : usedLca.size = n)
    (fuel : Nat) (hfuel : L.length ≤ fuel) :
    let res := forIn (m := Id) (List.range' 0 fuel) (usedLca, a) (fun _ s =>
      let a1 := base[s.2]!
      let u1 := s.1.set! a1 true
      if m[a1]! == -1 then pure (ForInStep.done (u1, a1))
      else pure (ForInStep.yield (u1, p[m[a1]!.toNat]!.toNat)))
    res.1.size = n ∧
    ∀ x < n, res.1[x]! = (usedLca[x]! || decide (x ∈ L)) := by
  induction hchain generalizing a usedLca fuel with
  | refl =>
    obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by simp at hfuel; omega⟩
    rw [List.range'_succ, List.forIn_cons]
    have hrt_lt : root < n := hL_lt root (by simp)
    simp only [ha, hroot_unm, beq_self_eq_true, ↓reduceIte, bind, pure]
    refine ⟨by simp [Array.set!_eq_setIfInBounds, hu_sz], fun x hx => ?_⟩
    rw [array_getElem!_set! usedLca root x true (by omega) (by omega)]
    by_cases hrx : root = x
    · subst hrx; simp
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hrx)]
      have hne_mem : (x ∈ [root]) ↔ False := by simp [Ne.symm hrx]
      simp [hne_mem]
  | @step b rest hne hmb hpm hrest ih =>
    obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by simp at hfuel; omega⟩
    rw [List.range'_succ, List.forIn_cons]
    have hb_lt : b < n := hL_lt b (by simp)
    have hmb_ne : (m[b]! == -1) = false := beq_false_of_ne (by omega)
    let fStep : Array Bool × Nat → Id (ForInStep (Array Bool × Nat)) := fun s =>
      let a1 := base[s.2]!
      let u1 := s.1.set! a1 true
      if m[a1]! == -1 then pure (ForInStep.done (u1, a1))
      else pure (ForInStep.yield (u1, p[m[a1]!.toNat]!.toNat))
    simp only [ha, hmb_ne, Bool.false_eq_true, ↓reduceIte, bind, pure]
    have hshift :
        (forIn (m := Id) (List.range' (0 + 1) f') (usedLca.set! b true, p[m[b]!.toNat]!.toNat)
          (fun _ s => if (m[base[s.2]!]! == -1) = true then ForInStep.done (s.1.set! base[s.2]! true, base[s.2]!)
            else ForInStep.yield (s.1.set! base[s.2]! true, p[m[base[s.2]!]!.toNat]!.toNat))) =
        forIn (m := Id) (List.range' 0 f') (usedLca.set! b true, p[m[b]!.toNat]!.toNat) (fun _ s => fStep s) :=
      forIn_range'_shift fStep f' 1 _
    rw [hshift]
    have hu1_sz : (usedLca.set! b true).size = n := by
      simp [Array.set!_eq_setIfInBounds, hu_sz]
    obtain ⟨hsz, hget⟩ := ih (fun x hx => hL_lt x (List.mem_cons_of_mem _ hx))
      p[m[b]!.toNat]!.toNat rfl (usedLca.set! b true) hu1_sz f' (by simp at hfuel; omega)
    refine ⟨hsz, fun x hx => ?_⟩
    rw [hget x hx, array_getElem!_set! usedLca b x true (by omega) (by omega)]
    by_cases hbx : b = x
    · subst hbx; simp
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hbx)]
      simp [Ne.symm hbx]

private lemma edLca2_spec {n : Nat} {m p : Array Int} {base : Array Nat} {root : Nat}
    (hroot_unm : m[root]! = -1)
    {b : Nat} {L : List Nat}
    (hchain : BaseAncChain m p base root b L)
    (usedLca : Array Bool) (hused_root : usedLca[root]! = true)
    (w0 cur0 : Nat) (hw0 : base[w0]! = b)
    (fuel : Nat) (hfuel : L.length ≤ fuel) :
    let res := forIn (m := Id) (List.range' 0 fuel) (w0, cur0) (fun _ s =>
      let b1 := base[s.1]!
      if usedLca[b1]! then pure (ForInStep.done (b1, b1))
      else if m[b1]! == -1 then pure (ForInStep.done (b1, b1))
      else pure (ForInStep.yield (p[m[b1]!.toNat]!.toNat, s.2)))
    res.2 ∈ L ∧
    usedLca[res.2]! = true ∧
    ∀ x ∈ L.takeWhile (fun z => decide (z ≠ res.2)), usedLca[x]! = false := by
  induction hchain generalizing w0 cur0 fuel with
  | refl =>
    obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by simp at hfuel; omega⟩
    rw [List.range'_succ, List.forIn_cons]
    simp only [hw0, hused_root, ↓reduceIte, bind, pure]
    exact ⟨by simp, trivial, by simp⟩
  | @step b rest hne hmb hpm hrest ih =>
    obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by simp at hfuel; omega⟩
    rw [List.range'_succ, List.forIn_cons]
    let fStep : Nat × Nat → Id (ForInStep (Nat × Nat)) := fun s =>
      let b1 := base[s.1]!
      if usedLca[b1]! then pure (ForInStep.done (b1, b1))
      else if m[b1]! == -1 then pure (ForInStep.done (b1, b1))
      else pure (ForInStep.yield (p[m[b1]!.toNat]!.toNat, s.2))
    by_cases hu : usedLca[b]! = true
    · simp only [hw0, hu, ↓reduceIte, bind, pure]
      exact ⟨by simp, trivial, by simp⟩
    · have huf : usedLca[b]! = false := Bool.eq_false_iff.mpr hu
      have hmb_ne : (m[b]! == -1) = false := beq_false_of_ne (by omega)
      simp only [hw0, huf, Bool.false_eq_true, hmb_ne, ↓reduceIte, bind, pure]
      have hshift :
          (forIn (m := Id) (List.range' (0 + 1) f') (p[m[b]!.toNat]!.toNat, cur0)
            (fun _ s => if usedLca[base[s.1]!]! = true then ForInStep.done (base[s.1]!, base[s.1]!)
              else if (m[base[s.1]!]! == -1) = true then ForInStep.done (base[s.1]!, base[s.1]!)
              else ForInStep.yield (p[m[base[s.1]!]!.toNat]!.toNat, s.2))) =
          forIn (m := Id) (List.range' 0 f') (p[m[b]!.toNat]!.toNat, cur0) (fun _ s => fStep s) :=
        forIn_range'_shift fStep f' 1 _
      rw [hshift]
      obtain ⟨hmem, htr, htw⟩ := ih p[m[b]!.toNat]!.toNat cur0 rfl f' (by simp at hfuel; omega)
      have hb_ne_res : b ≠ (forIn (m := Id) (List.range' 0 f') (p[m[b]!.toNat]!.toNat, cur0)
          (fun _ s => fStep s)).2 := by
        intro heq; rw [← heq, huf] at htr; cases htr
      refine ⟨List.mem_cons_of_mem _ hmem, htr, ?_⟩
      intro x hx
      rw [List.takeWhile_cons, ite_eq_left_iff.mpr (fun h => absurd (decide_eq_true hb_ne_res) h)] at hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact huf
      · exact htw x hx

private lemma baseAncChain_ne_root_of_takeWhile {m p : Array Int} {base : Array Nat} {root b : Nat}
    {L : List Nat} (hchain : BaseAncChain m p base root b L) {anc x : Nat}
    (hanc : anc ∈ L) (hx : x ∈ L.takeWhile (fun z => decide (z ≠ anc))) : x ≠ root := by
  induction hchain with
  | refl =>
    have ha : anc = root := by simpa using hanc
    subst ha; simp at hx
  | @step b rest hne _ _ hrest ih =>
    by_cases hba : b = anc
    · subst hba; simp at hx
    · have hanc' : anc ∈ rest := by
        simp only [List.mem_cons] at hanc; exact hanc.resolve_left (Ne.symm hba)
      rw [List.takeWhile_cons] at hx
      simp only [hba, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hne
      · exact ih hanc' hx

private lemma altWalk_to_ancestor {n adj m root blk fU fV p base used q qh}
    (hg : ValidGraph n adj blk) (hm : IsMatching n adj blk fU fV m)
    (hinv : EdmondsInv n adj m root blk fU fV p base used q qh)
    {b0 : Nat} {L : List Nat}
    (hchain : BaseAncChain m p base root b0 L)
    (hL_nd : L.Nodup)
    (hL_mem : ∀ x ∈ L, x < n ∧ base[x]! = x ∧ used[x]! = true)
    (u : Nat) (hu_lt : u < n) (hu_base : base[u]! = b0)
    (anc : Nat) (hanc : anc ∈ L) :
    let pref := L.takeWhile (fun z => decide (z ≠ anc))
    ∃ dst vs,
      dst < n ∧ base[dst]! = anc ∧ used[dst]! = true ∧
      AltWalk n adj m p blk fU fV
        (fun x => x < n ∧ (base[x]! ∈ pref ∨ (∃ b ∈ pref, x = m[b]!.toNat) ∨ x = dst)) u dst vs ∧
      (∀ x ∈ vs.dropLast, base[x]! ≠ anc) ∧
      (∀ x ∈ evenVerts vs, base[x]! ∈ pref) ∧
      (∀ y ∈ oddVerts vs, base[y]! ∈ pref ∨ ∃ b ∈ pref, y = m[b]!.toNat) ∧
      (∀ b ∈ pref, b ∈ evenVerts vs ∧ m[b]!.toNat ∈ oddVerts vs) := by
  induction hchain generalizing u with
  | refl =>
    have hanc_eq : anc = root := by simpa using hanc
    subst hanc_eq
    refine ⟨u, [u], hu_lt, hu_base, by rw [hinv.hused_base u hu_lt, hu_base, hinv.hused_root],
      AltWalk.refl u ⟨hu_lt, Or.inr (Or.inr rfl)⟩, by simp, by simp [evenVerts],
      by simp [oddVerts], by simp⟩
  | @step b rest hne hmb hpm hrest ih =>
    have hb_info := hL_mem b (by simp)
    have hu_used : used[u]! = true := by rw [hinv.hused_base u hu_lt, hu_base, hb_info.2.2]
    by_cases hba : b = anc
    · subst hba
      refine ⟨u, [u], hu_lt, hu_base, hu_used,
        AltWalk.refl u ⟨hu_lt, Or.inr (Or.inr rfl)⟩, by simp, by simp [evenVerts],
        by simp [oddVerts], by simp⟩
    · have hanc_rest : anc ∈ rest := by
        simp only [List.mem_cons] at hanc
        exact hanc.resolve_left (Ne.symm hba)
      have hnd_cons := List.nodup_cons.mp hL_nd
      have hpref_eq : (b :: rest).takeWhile (fun z => decide (z ≠ anc)) =
          b :: rest.takeWhile (fun z => decide (z ≠ anc)) := by
        rw [List.takeWhile_cons]; simp [hba]
      set prefRest := rest.takeWhile (fun z => decide (z ≠ anc))
      -- Get exit edge b == mb -- uNext
      obtain ⟨_, hp_mb_ne, hmb_nused⟩ := hinv.heven_exit b hb_info.1 hb_info.2.1 hb_info.2.2 hne
      obtain ⟨rank, _, hrank_step⟩ := hinv.hrank
      obtain ⟨hpm', hallow_mb, huNext_used, _⟩ := hrank_step b hb_info.1 hb_info.2.1 hb_info.2.2 hne
      have hmb_lt : m[b]!.toNat < n := hallow_mb.1
      have hmb_base : base[m[b]!.toNat]! = m[b]!.toNat := hinv.hnotused_sing _ hmb_lt hmb_nused
      -- Within-class walk from u to b
      obtain ⟨vsIn, hvsIn⟩ := hinv.hwalk_in u hu_lt hu_used
      rw [hu_base] at hvsIn
      -- Recursive walk from uNext = p[mb] to anc
      obtain ⟨dst, vsRest, hdst_lt, hdst_base, hdst_used, hvsRest, hdl_ne, hev_r, hod_r, hpref_r⟩ :=
        ih hnd_cons.2 (fun x hx => hL_mem x (List.mem_cons_of_mem _ hx))
          p[m[b]!.toNat]!.toNat hallow_mb.2.1 rfl hanc_rest
      -- Check that prefRest does not contain b, and all vertices of vsRest are disjoint from B(b) ∪ {m[b]}
      have hb_not_prefRest : b ∉ prefRest := fun h => hnd_cons.1 (mem_of_mem_takeWhile h)
      have hanc_in_rest_info := hL_mem anc (List.mem_cons_of_mem _ hanc_rest)
      have hdisj_vsRest : ∀ x ∈ vsRest, base[x]! ≠ b ∧ x ≠ m[b]!.toNat := by
        intro x hx
        have hSx := hvsRest.mem_S x hx
        have hx_lt : x < n := hSx.1
        rcases hSx.2 with hx_p | ⟨b', hb', rfl⟩ | rfl
        · refine ⟨fun heq => hb_not_prefRest (heq ▸ hx_p), fun heq => ?_⟩
          have : used[x]! = true := by
            have hb'_info := hL_mem (base[x]!) (List.mem_cons_of_mem _ (mem_of_mem_takeWhile hx_p))
            rw [hinv.hused_base x hx_lt, hb'_info.2.2]
          rw [heq, hmb_nused] at this; cases this
        · have hb'_info := hL_mem b' (List.mem_cons_of_mem _ (mem_of_mem_takeWhile hb'))
          have hb'_ne_rt : b' ≠ root := baseAncChain_ne_root_of_takeWhile hrest hanc_rest hb'
          obtain ⟨hmb', hp_mb'_ne, hmb'_nused⟩ := hinv.heven_exit b' hb'_info.1 hb'_info.2.1 hb'_info.2.2 hb'_ne_rt
          have hmb'_lt : m[b']!.toNat < n := by
            rcases hm.2 b' hb'_info.1 (hinv.hused_unblk b' hb'_info.1 hb'_info.2.2) with hneg | ⟨_, ha, _⟩
            · omega
            · exact ha.2.1
          have hmb'_base : base[m[b']!.toNat]! = m[b']!.toNat := hinv.hnotused_sing _ hmb'_lt hmb'_nused
          refine ⟨fun heq => ?_, fun heq => ?_⟩
          · rw [hmb'_base] at heq; rw [heq, hb_info.2.2] at hmb'_nused; cases hmb'_nused
          · have hb_back : m[m[b]!.toNat]! = (b : Int) := by
              rcases hm.2 b hb_info.1 (hinv.hused_unblk b hb_info.1 hb_info.2.2) with hneg | ⟨_, _, hbck⟩
              · omega
              · exact hbck
            have hb'_back : m[m[b']!.toNat]! = (b' : Int) := by
              rcases hm.2 b' hb'_info.1 (hinv.hused_unblk b' hb'_info.1 hb'_info.2.2) with hneg | ⟨_, _, hbck⟩
              · omega
              · exact hbck
            have heq_int : (b' : Int) = (b : Int) := by rw [← hb'_back, heq, hb_back]
            have heq_b : b' = b := Int.ofNat.inj heq_int
            exact hb_not_prefRest (heq_b ▸ hb')
        · refine ⟨by rw [hdst_base]; exact Ne.symm hba, fun heq => ?_⟩
          rw [heq, hmb_nused] at hdst_used; cases hdst_used
      -- Build the 1-step walk from b to dst: b :: m[b] :: vsRest
      let Sbig : Nat → Prop := fun x => x < n ∧ (base[x]! ∈ (b :: prefRest) ∨ (∃ b' ∈ (b :: prefRest), x = m[b']!.toNat) ∨ x = dst)
      have hvsRest_big : AltWalk n adj m p blk fU fV Sbig p[m[b]!.toNat]!.toNat dst vsRest :=
        hvsRest.mono_S (fun x ⟨hx_lt, hx⟩ => ⟨hx_lt, by
          rcases hx with h1 | ⟨b', hb', h2⟩ | h3
          · exact Or.inl (List.mem_cons_of_mem _ h1)
          · exact Or.inr (Or.inl ⟨b', List.mem_cons_of_mem _ hb', h2⟩)
          · exact Or.inr (Or.inr h3)⟩)
      have hstep_b : AltWalk n adj m p blk fU fV Sbig b dst (b :: m[b]!.toNat :: vsRest) :=
        AltWalk.step
          ⟨hb_info.1, Or.inl (by simp [hb_info.2.1])⟩
          hmb
          ⟨hmb_lt, Or.inr (Or.inl ⟨b, by simp, rfl⟩)⟩
          hpm
          hallow_mb
          hvsRest_big
          (fun h => (hdisj_vsRest b h).1 hb_info.2.1)
          (fun h => (hdisj_vsRest m[b]!.toNat h).2 rfl)
      have hvsIn_big : AltWalk n adj m p blk fU fV Sbig u b vsIn :=
        hvsIn.mono_S (fun x ⟨hx_lt, hxb⟩ => ⟨hx_lt, Or.inl (by simp [hxb])⟩)
      have hdisj_in : ∀ x ∈ vsIn.dropLast, x ∉ b :: m[b]!.toNat :: vsRest := by
        intro x hx hmem
        have ⟨hx_lt, hxb⟩ := hvsIn.mem_S x (List.dropLast_subset vsIn hx)
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | rfl | hmem
        · have hS_ub : ∀ z, (z < n ∧ base[z]! = x) → z < n ∧ blk[z]! = false := fun z ⟨hz_lt, hzb⟩ =>
            ⟨hz_lt, hinv.hused_unblk z hz_lt (by rw [hinv.hused_base z hz_lt, hzb, hb_info.2.2])⟩
          have hnd_in := hvsIn.nodup hg hm hS_ub
          have hsp := List.dropLast_append_getLast hvsIn.ne_nil
          rw [hvsIn.getLast_eq] at hsp
          rw [← hsp, List.nodup_append] at hnd_in
          exact hnd_in.2.2 x hx x (by simp) rfl
        · rw [hmb_base] at hxb; rw [hxb, hb_info.2.2] at hmb_nused; cases hmb_nused
        · exact (hdisj_vsRest x hmem).1 hxb
      have hlen_dl : Even vsIn.dropLast.length := hvsIn.length_dropLast_even
      refine ⟨dst, vsIn.dropLast ++ (b :: m[b]!.toNat :: vsRest), hdst_lt, hdst_base, hdst_used,
        by rw [hpref_eq]; exact hvsIn_big.append hstep_b hdisj_in, ?_, ?_, ?_, ?_⟩
      · intro x hx
        have hdl_app : (vsIn.dropLast ++ (b :: m[b]!.toNat :: vsRest)).dropLast =
            vsIn.dropLast ++ b :: m[b]!.toNat :: vsRest.dropLast := by
          rw [List.dropLast_append_of_ne_nil (by simp)]
          cases vsRest with
          | nil => exact absurd rfl hvsRest.ne_nil
          | cons _ _ => rfl
        rw [hdl_app, List.mem_append, List.mem_cons, List.mem_cons] at hx
        rcases hx with hx | rfl | rfl | hx
        · rw [(hvsIn.mem_S x (List.dropLast_subset vsIn hx)).2]; exact hba
        · rw [hb_info.2.1]; exact hba
        · rw [hmb_base]; intro heq; rw [heq, hanc_in_rest_info.2.2] at hmb_nused; cases hmb_nused
        · exact hdl_ne x hx
      · rw [hpref_eq, evenVerts_append hlen_dl]
        intro x hx
        rw [List.mem_append] at hx
        rcases hx with hx | hx
        · have hx_in : x ∈ vsIn := List.dropLast_subset vsIn (mem_of_mem_evenVerts hx)
          rw [(hvsIn.mem_S x hx_in).2]; simp
        · simp only [evenVerts, List.mem_cons] at hx
          rcases hx with rfl | hx
          · simp [hb_info.2.1]
          · exact List.mem_cons_of_mem _ (hev_r x hx)
      · rw [hpref_eq, oddVerts_append hlen_dl]
        intro y hy
        rw [List.mem_append] at hy
        rcases hy with hy | hy
        · have hy_in : y ∈ vsIn := List.dropLast_subset vsIn (mem_of_mem_oddVerts hy)
          exact Or.inl (by rw [(hvsIn.mem_S y hy_in).2]; simp)
        · simp only [oddVerts, List.mem_cons] at hy
          rcases hy with rfl | hy
          · exact Or.inr ⟨b, by simp, rfl⟩
          · rcases hod_r y hy with h1 | ⟨b', hb', h2⟩
            · exact Or.inl (List.mem_cons_of_mem _ h1)
            · exact Or.inr ⟨b', List.mem_cons_of_mem _ hb', h2⟩
      · rw [hpref_eq, evenVerts_append hlen_dl, oddVerts_append hlen_dl]
        intro b' hb'
        simp only [List.mem_cons] at hb'
        rcases hb' with rfl | hb'
        · exact ⟨List.mem_append_right _ (by simp [evenVerts]),
                 List.mem_append_right _ (by simp [oddVerts])⟩
        · obtain ⟨h1, h2⟩ := hpref_r b' hb'
          exact ⟨List.mem_append_right _ (by simp [evenVerts, h1]),
                 List.mem_append_right _ (by simp [oddVerts, h2])⟩

private lemma altWalk_to_root {n adj m root blk fU fV p base used q qh}
    (hg : ValidGraph n adj blk) (hm : IsMatching n adj blk fU fV m)
    (hroot_lt : root < n)
    (hinv : EdmondsInv n adj m root blk fU fV p base used q qh)
    (u : Nat) (hu_lt : u < n) (hu_used : used[u]! = true) :
    ∃ vs, AltWalk n adj m p blk fU fV (fun x => x < n ∧ blk[x]! = false) u root vs := by
  have hb_lt : base[u]! < n := hinv.hbase_lt u hu_lt
  have hb_idem : base[base[u]!]! = base[u]! := hinv.hbase_idem u hu_lt
  have hb_used : used[base[u]!]! = true := by rw [← hinv.hused_base u hu_lt, hu_used]
  obtain ⟨L, hchain, hL_nd, hL_mem, hrt_mem, _⟩ :=
    exists_baseAncChain hroot_lt hinv base[u]! hb_lt hb_idem hb_used
  obtain ⟨dst, vs1, hdst_lt, hdst_base, hdst_used, hvs1, hdl_ne, _, _, _⟩ :=
    altWalk_to_ancestor hg hm hinv hchain hL_nd hL_mem u hu_lt rfl root hrt_mem
  obtain ⟨vs2, hvs2⟩ := hinv.hwalk_in dst hdst_lt hdst_used
  rw [hdst_base] at hvs2
  have hvs1' : AltWalk n adj m p blk fU fV (fun x => x < n ∧ blk[x]! = false) u dst vs1 :=
    hvs1.mono_S (fun x ⟨hx_lt, hx⟩ => ⟨hx_lt, by
      rcases hx with h1 | ⟨b', hb', rfl⟩ | rfl
      · have hb'_info := hL_mem (base[x]!) (mem_of_mem_takeWhile h1)
        exact hinv.hused_unblk x hx_lt (by rw [hinv.hused_base x hx_lt, hb'_info.2.2])
      · have hb'_info := hL_mem b' (mem_of_mem_takeWhile hb')
        have hb'_ne_rt : b' ≠ root := by
          have := pred_of_mem_takeWhile hb'; simpa using this
        obtain ⟨_, hpne, _⟩ := hinv.heven_exit b' hb'_info.1 hb'_info.2.1 hb'_info.2.2 hb'_ne_rt
        exact hinv.hp_unblk _ hx_lt hpne
      · exact hinv.hused_unblk x hx_lt hdst_used⟩)
  have hvs2' : AltWalk n adj m p blk fU fV (fun x => x < n ∧ blk[x]! = false) dst root vs2 :=
    hvs2.mono_S (fun x ⟨hx_lt, hxb⟩ =>
      ⟨hx_lt, hinv.hused_unblk x hx_lt (by rw [hinv.hused_base x hx_lt, hxb, hinv.hused_root])⟩)
  have hdisj : ∀ x ∈ vs1.dropLast, x ∉ vs2 := by
    intro x hx hmem
    have hxb := (hvs2.mem_S x hmem).2
    exact hdl_ne x hx hxb
  exact ⟨vs1.dropLast ++ vs2, hvs1'.append hvs2' hdisj⟩

/-! ### 3D: `edMarkPath`, `edContract`, Blossom Step, and Odd-Discovery Step -/

private lemma BaseAncChain.head_eq {m p : Array Int} {base : Array Nat} {root b : Nat} {L : List Nat}
    (hc : BaseAncChain m p base root b L) : ∃ tl, L = b :: tl := by
  cases hc with
  | refl => exact ⟨[], rfl⟩
  | step _ _ _ _ => exact ⟨_, rfl⟩

private lemma baseAncChain_rank_lt {n adj m root blk fU fV p base used q qh}
    (hinv : EdmondsInv n adj m root blk fU fV p base used q qh)
    {rank : Nat → Nat}
    (hrank_step : ∀ b < n, base[b]! = b → used[b]! = true → b ≠ root →
      let mb := m[b]!.toNat
      0 ≤ p[mb]! ∧ Allowed n adj blk fU fV mb p[mb]!.toNat ∧
      used[p[mb]!.toNat]! = true ∧ rank (base[p[mb]!.toNat]!) < rank b)
    {b0 : Nat} {L : List Nat}
    (hchain : BaseAncChain m p base root b0 L)
    (hL_mem : ∀ x ∈ L, x < n ∧ base[x]! = x ∧ used[x]! = true)
    {anc : Nat} (hanc : anc ∈ L) :
    ∀ x ∈ L.takeWhile (fun z => decide (z ≠ anc)), rank anc < rank x := by
  induction hchain with
  | refl =>
    have ha : anc = root := by simpa using hanc
    subst ha; simp
  | @step b rest hne hmb hpm hrest ih =>
    by_cases hba : b = anc
    · subst hba; simp
    · have hanc' : anc ∈ rest := by
        simp only [List.mem_cons] at hanc; exact hanc.resolve_left (Ne.symm hba)
      have hb_info := hL_mem b (by simp)
      have hr_lt := (hrank_step b hb_info.1 hb_info.2.1 hb_info.2.2 hne).2.2.2
      have hrest_mem := fun z hz => hL_mem z (List.mem_cons_of_mem _ hz)
      have hle_anc : ∀ (b1 : Nat) (L1 : List Nat), BaseAncChain m p base root b1 L1 →
          (∀ z ∈ L1, z < n ∧ base[z]! = z ∧ used[z]! = true) → anc ∈ L1 → rank anc ≤ rank b1 := by
        intro b1 L1 hc1
        induction hc1 with
        | refl =>
          intro _ ha
          have : anc = root := by simpa using ha
          subst this; exact Nat.le_refl _
        | @step b1 rest1 hne1 _ _ hrest1 ih1 =>
          intro hmem1 ha
          simp only [List.mem_cons] at ha
          rcases ha with rfl | hanc1
          · exact Nat.le_refl _
          · have hb1 := hmem1 b1 (by simp)
            have hr1 := (hrank_step b1 hb1.1 hb1.2.1 hb1.2.2 hne1).2.2.2
            have := ih1 (fun z hz => hmem1 z (List.mem_cons_of_mem _ hz)) hanc1
            omega
      have hle_anc' := hle_anc _ _ hrest hrest_mem hanc'
      intro x hx
      rw [List.takeWhile_cons] at hx
      simp only [hba, ne_eq, not_false_eq_true, decide_true, ↓reduceIte, List.mem_cons] at hx
      rcases hx with rfl | hx
      · omega
      · exact ih hrest_mem hanc' x hx

private lemma AltWalk.tighten {n adj m p blk fU fV S u dst vs}
    (hw : AltWalk n adj m p blk fU fV S u dst vs) :
    AltWalk n adj m p blk fU fV (fun x => x ∈ vs) u dst vs := by
  induction hw with
  | refl d _ => exact AltWalk.refl d (by simp)
  | step _ hmu _ hpm hallow _ hnd1 hnd2 ih =>
    exact AltWalk.step (by simp) hmu (by simp) hpm hallow
      (ih.mono_S (fun z hz => by simp [hz])) hnd1 hnd2

private lemma evenVerts_disjoint_oddVerts {l : List Nat} (hnd : l.Nodup)
    {a : Nat} (ha : a ∈ evenVerts l) : a ∉ oddVerts l := by
  induction k : l.length using Nat.strong_induction_on generalizing l with
  | h k ihk =>
    match l with
    | [] | [_] => simp [evenVerts] at ha
    | x1 :: x2 :: tl =>
      rw [List.nodup_cons, List.nodup_cons] at hnd
      simp only [evenVerts, oddVerts, List.mem_cons] at ha ⊢
      rintro (rfl | ho)
      · rcases ha with rfl | ha
        · exact hnd.1 (List.mem_cons_self ..)
        · exact hnd.2.1 (mem_of_mem_evenVerts ha)
      · rcases ha with rfl | ha
        · exact hnd.1 (List.mem_cons_of_mem _ (mem_of_mem_oddVerts ho))
        · exact ihk tl.length (by simp at k; omega) hnd.2.2 ha rfl ho

private lemma AltWalk.suffix_of_even {n adj m p blk fU fV S u dst vs}
    (hw : AltWalk n adj m p blk fU fV S u dst vs)
    {x : Nat} (hx : x ∈ evenVerts vs) :
    ∃ vs', AltWalk n adj m p blk fU fV (fun z => z ∈ vs) x dst vs' ∧
      (∀ z ∈ oddVerts vs', z ∈ oddVerts vs) ∧
      (∀ z ∈ vs', z ∈ vs) := by
  induction hw with
  | refl => simp [evenVerts] at hx
  | @step u dst rest hu hmu hmu_in hpm hallow hrest hnd1 hnd2 ih =>
    simp only [evenVerts, List.mem_cons] at hx
    rcases hx with rfl | hx
    · refine ⟨x :: m[x]!.toNat :: rest, ?_, fun _ h => h, fun _ h => h⟩
      exact AltWalk.step (by simp) hmu (by simp) hpm hallow
        (hrest.tighten.mono_S (fun z hz => by simp [hz])) hnd1 hnd2
    · obtain ⟨vs', hvs', hod, hsub⟩ := ih hx
      exact ⟨vs', hvs'.mono_S (fun z hz => by simp [hz]),
        fun z hz => List.mem_cons_of_mem _ (hod z hz),
        fun z hz => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hsub z hz))⟩

private lemma edMarkPath_spec {n adj m p0 blk fU fV S u dst vs}
    (hg : ValidGraph n adj blk) (hm : IsMatching n adj blk fU fV m)
    (hS_ub : ∀ x, S x → x < n ∧ blk[x]! = false)
    (hw : AltWalk n adj m p0 blk fU fV S u dst vs)
    (base : Array Nat) (hbase_lt : ∀ i < n, base[i]! < n)
    (curBase : Nat)
    (hdst_base : base[dst]! = curBase)
    (hdl_ne : ∀ x ∈ vs.dropLast, base[x]! ≠ curBase)
    (blossom : Array Bool) (hbl_sz : blossom.size = n)
    (p : Array Int) (hp_sz : p.size = n)
    (hp_odd : ∀ y ∈ oddVerts vs, p[y]! = p0[y]!)
    (child : Int) (fuel : Nat) (hfuel : vs.length / 2 + 1 ≤ fuel) :
    let res := forIn (m := Id) (List.range' 0 fuel) (blossom, p, u, child) (fun _ s =>
      let bl := s.1
      let pc := s.2.1
      let x := s.2.2.1
      let ch := s.2.2.2
      if base[x]! == curBase then pure (ForInStep.done (bl, pc, x, ch))
      else
        let mx := m[x]!.toNat
        let bl1 := (bl.set! base[x]! true).set! base[mx]! true
        let pc1 := pc.set! x ch
        pure (ForInStep.yield (bl1, pc1, pc1[mx]!.toNat, (mx : Int))))
    res.1.size = n ∧ res.2.1.size = n ∧
    (∀ z < n, res.1[z]! = (blossom[z]! || decide (∃ x ∈ vs.dropLast, base[x]! = z))) ∧
    (∀ z < n, z ∉ evenVerts vs → res.2.1[z]! = p[z]!) ∧
    (∀ u0 m0 rest, vs = u0 :: m0 :: rest → res.2.1[u0]! = child) ∧
    (∀ (k a b c : Nat), vs[2 * k]? = some a → vs[2 * k + 1]? = some b → vs[2 * k + 2]? = some c →
      2 * k + 2 < vs.length - 1 → res.2.1[c]! = (b : Int)) := by
  induction hw generalizing blossom p child fuel with
  | refl dst hdst =>
    obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by simp at hfuel; omega⟩
    rw [List.range'_succ, List.forIn_cons]
    simp only [hdst_base, beq_self_eq_true, ↓reduceIte, bind, pure,
      List.dropLast_singleton, List.not_mem_nil, false_and, exists_false, decide_false,
      Bool.or_false, evenVerts, implies_true, true_and]
    refine ⟨hbl_sz, hp_sz, ?_, ?_⟩
    · intro u0 m0 rest h; cases h
    · intro k a b c _ _ _ hlt; simp at hlt
  | @step u dst rest hu hmu hmu_in hpm hallow hrest hnd1 hnd2 ih =>
    obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by simp at hfuel; omega⟩
    have hdl : (u :: m[u]!.toNat :: rest).dropLast = u :: m[u]!.toNat :: rest.dropLast := by
      cases rest with
      | nil => exact absurd rfl hrest.ne_nil
      | cons _ _ => rfl
    have hu_lt : u < n := (hS_ub u hu).1
    have hmu_lt : m[u]!.toNat < n := (hS_ub m[u]!.toNat hmu_in).1
    have hu_ne_mu : u ≠ m[u]!.toNat := by
      rcases hm.2 u hu_lt (hS_ub u hu).2 with hneg | ⟨_, ha, _⟩
      · omega
      · exact ha.ne hg
    have hbu_ne : (base[u]! == curBase) = false :=
      beq_false_of_ne (hdl_ne u (by rw [hdl]; simp))
    have hpc1_mu : (p.set! u child)[m[u]!.toNat]! = p0[m[u]!.toNat]! := by
      rw [array_getElem!_set! p u m[u]!.toNat child (by omega) (by omega),
        ite_eq_right_iff.mpr (fun h => absurd h hu_ne_mu)]
      exact hp_odd m[u]!.toNat (by simp [oddVerts])
    rw [List.range'_succ, List.forIn_cons]
    let fStep : Array Bool × Array Int × Nat × Int → Id (ForInStep (Array Bool × Array Int × Nat × Int)) :=
      fun s =>
        let bl := s.1; let pc := s.2.1; let x := s.2.2.1; let ch := s.2.2.2
        if base[x]! == curBase then pure (ForInStep.done (bl, pc, x, ch))
        else
          let mx := m[x]!.toNat
          let bl1 := (bl.set! base[x]! true).set! base[mx]! true
          let pc1 := pc.set! x ch
          pure (ForInStep.yield (bl1, pc1, pc1[mx]!.toNat, (mx : Int)))
    simp only [hbu_ne, Bool.false_eq_true, ↓reduceIte, hpc1_mu, bind, pure]
    set bl1 := (blossom.set! base[u]! true).set! base[m[u]!.toNat]! true
    set pc1 := p.set! u child
    have hshift :
        forIn (m := Id) (List.range' (0 + 1) f') (bl1, pc1, p0[m[u]!.toNat]!.toNat, (m[u]!.toNat : Int))
          (fun _ s =>
            if (base[s.2.2.1]! == curBase) = true then ForInStep.done (s.1, s.2.1, s.2.2.1, s.2.2.2)
            else ForInStep.yield
              ((s.1.set! base[s.2.2.1]! true).set! base[m[s.2.2.1]!.toNat]! true,
               s.2.1.set! s.2.2.1 s.2.2.2,
               (s.2.1.set! s.2.2.1 s.2.2.2)[m[s.2.2.1]!.toNat]!.toNat,
               ↑m[s.2.2.1]!.toNat)) =
        forIn (m := Id) (List.range' 0 f') (bl1, pc1, p0[m[u]!.toNat]!.toNat, (m[u]!.toNat : Int))
          (fun _ s => fStep s) :=
      forIn_range'_shift fStep f' 1 _
    rw [hshift]
    have hbl1_sz : bl1.size = n := by simp [bl1, Array.set!_eq_setIfInBounds, hbl_sz]
    have hpc1_sz : pc1.size = n := by simp [pc1, Array.set!_eq_setIfInBounds, hp_sz]
    have hpc1_odd : ∀ y ∈ oddVerts rest, pc1[y]! = p0[y]! := by
      intro y hy
      have hy_rest : y ∈ rest := mem_of_mem_oddVerts hy
      have hy_lt : y < n := (hS_ub y (hrest.mem_S y hy_rest)).1
      have huy : u ≠ y := fun h => hnd1 (h ▸ hy_rest)
      simp only [pc1]
      rw [array_getElem!_set! p u y child (by omega) (by omega),
        ite_eq_right_iff.mpr (fun h => absurd h huy)]
      exact hp_odd y (by simp [oddVerts, hy])
    obtain ⟨hsz1, hsz2, hbl_out, hp_out, hp_hd, hp_rv⟩ :=
      ih hdst_base (fun x hx => hdl_ne x (by rw [hdl]; simp [hx]))
        bl1 hbl1_sz pc1 hpc1_sz hpc1_odd (m[u]!.toNat : Int) f'
        (by simp only [List.length_cons] at hfuel; omega)
    refine ⟨hsz1, hsz2, ?_, ?_, ?_, ?_⟩
    · intro z hz
      rw [hbl_out z hz]
      have hbl1_z : bl1[z]! = (blossom[z]! || decide (base[u]! = z) || decide (base[m[u]!.toNat]! = z)) := by
        have hbu_lt : base[u]! < n := hbase_lt u hu_lt
        have hbmu_lt : base[m[u]!.toNat]! < n := hbase_lt _ hmu_lt
        have hs1 : (blossom.set! base[u]! true).size = n := by
          simp [Array.set!_eq_setIfInBounds, hbl_sz]
        simp only [bl1]
        rw [array_getElem!_set! _ base[m[u]!.toNat]! z true (by omega) (by omega)]
        by_cases h2 : base[m[u]!.toNat]! = z
        · subst h2; simp
        · rw [ite_eq_right_iff.mpr (fun h => absurd h h2), decide_eq_false h2, Bool.or_false]
          rw [array_getElem!_set! blossom base[u]! z true (by omega) (by omega)]
          by_cases h1 : base[u]! = z
          · subst h1; simp
          · rw [ite_eq_right_iff.mpr (fun h => absurd h h1), decide_eq_false h1, Bool.or_false]
      rw [hbl1_z, hdl]
      cases hblz : blossom[z]! <;> by_cases h1 : base[u]! = z <;> by_cases h2 : base[m[u]!.toNat]! = z <;>
        simp [h1, h2]
    · intro z hz hnot
      have hzu : z ≠ u := fun h => hnot (by simp [evenVerts, h])
      have hzrest : z ∉ evenVerts rest := fun h => hnot (by simp [evenVerts, h])
      rw [hp_out z hz hzrest]
      simp only [pc1]
      rw [array_getElem!_set! p u z child (by omega) (by omega),
        ite_eq_right_iff.mpr (fun h => absurd h hzu.symm)]
    · intro u0 m0 rest0 heq
      injection heq with h1 h2; subst h1
      have hu_nrest : u ∉ evenVerts rest := fun h => hnd1 (mem_of_mem_evenVerts h)
      rw [hp_out u hu_lt hu_nrest]
      simp only [pc1]
      rw [array_getElem!_set! p u u child (by omega) (by omega), ite_eq_left_iff.mpr (fun h => absurd rfl h)]
    · intro k a b c ha hb hc hlt
      cases k with
      | zero =>
        simp only [Nat.mul_zero, Nat.zero_add] at ha hb hc
        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at ha hb hc
        subst ha; subst hb
        match hrest_eq : rest with
        | [] => simp at hc
        | [r0] => simp at hlt
        | u1 :: m1 :: rest1 =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hc
          subst hc
          exact hp_hd u1 m1 rest1 rfl
      | succ k' =>
        have ha' : rest[2 * k']? = some a := by simpa [Nat.mul_add] using ha
        have hb' : rest[2 * k' + 1]? = some b := by simpa [Nat.mul_add] using hb
        have hc' : rest[2 * k' + 2]? = some c := by simpa [Nat.mul_add] using hc
        exact hp_rv k' a b c ha' hb' hc' (by simp at hlt; omega)

private lemma edContract_spec {n : Nat}
    (blossom : Array Bool) (hbl_sz : blossom.size = n)
    (base : Array Nat) (hbase_sz : base.size = n) (hbase_lt : ∀ i < n, base[i]! < n)
    (used : Array Bool) (hused_sz : used.size = n)
    (q : Array Nat) (hq_lt : ∀ j < q.size, q[j]! < n ∧ used[q[j]!]! = true)
    (hq_nodup : ∀ j1 j2, j1 < q.size → j2 < q.size → q[j1]! = q[j2]! → j1 = j2)
    (curBase : Nat) :
    let res := forIn (m := Id) (List.range' 0 n) (base, used, q) (fun i s =>
      let b := s.1; let u := s.2.1; let qc := s.2.2
      if blossom[b[i]!]! then
        let b1 := b.set! i curBase
        if !u[i]! then pure (ForInStep.yield (b1, u.set! i true, qc.push i))
        else pure (ForInStep.yield (b1, u, qc))
      else pure (ForInStep.yield (b, u, qc)))
    res.1.size = n ∧ res.2.1.size = n ∧
    (∀ i < n, res.1[i]! = if blossom[base[i]!]! then curBase else base[i]!) ∧
    (∀ i < n, res.2.1[i]! = if blossom[base[i]!]! then true else used[i]!) ∧
    q.size ≤ res.2.2.size ∧
    (∀ j < q.size, res.2.2[j]! = q[j]!) ∧
    (∀ j, q.size ≤ j → j < res.2.2.size →
      res.2.2[j]! < n ∧ blossom[base[res.2.2[j]!]!]! = true ∧ used[res.2.2[j]!]! = false) ∧
    (∀ i < n, blossom[base[i]!]! = true → used[i]! = false →
      ∃ j, q.size ≤ j ∧ j < res.2.2.size ∧ res.2.2[j]! = i) ∧
    (∀ j1 j2, j1 < res.2.2.size → j2 < res.2.2.size → res.2.2[j1]! = res.2.2[j2]! → j1 = j2) := by
  let I (k : Nat) (s : Array Nat × Array Bool × Array Nat) : Prop :=
    s.1.size = n ∧ s.2.1.size = n ∧
    (∀ i < n, s.1[i]! = if i < k then (if blossom[base[i]!]! then curBase else base[i]!) else base[i]!) ∧
    (∀ i < n, s.2.1[i]! = if i < k then (if blossom[base[i]!]! then true else used[i]!) else used[i]!) ∧
    q.size ≤ s.2.2.size ∧
    (∀ j < q.size, s.2.2[j]! = q[j]!) ∧
    (∀ j, q.size ≤ j → j < s.2.2.size →
      s.2.2[j]! < k ∧ blossom[base[s.2.2[j]!]!]! = true ∧ used[s.2.2[j]!]! = false) ∧
    (∀ i < k, blossom[base[i]!]! = true → used[i]! = false →
      ∃ j, q.size ≤ j ∧ j < s.2.2.size ∧ s.2.2[j]! = i) ∧
    (∀ j1 j2, j1 < s.2.2.size → j2 < s.2.2.size → s.2.2[j1]! = s.2.2[j2]! → j1 = j2)
  have hres := forIn_range'_inv_or_done I (fun _ => False) n (base, used, q)
    (fun i s =>
      let b := s.1; let u := s.2.1; let qc := s.2.2
      if blossom[b[i]!]! then
        let b1 := b.set! i curBase
        if !u[i]! then pure (ForInStep.yield (b1, u.set! i true, qc.push i))
        else pure (ForInStep.yield (b1, u, qc))
      else pure (ForInStep.yield (b, u, qc)))
    ⟨hbase_sz, hused_sz, fun i _ => by simp, fun i _ => by simp, Nat.le_refl _,
     fun _ _ => rfl, fun _ h1 h2 => by dsimp only at h1 h2; omega, fun _ hi => by omega, hq_nodup⟩
    (fun k hk s ⟨hs1, hs2, hb_eq, hu_eq, hqle, hqpref, hqnew, hqcov, hqnd⟩ => by
      rcases s with ⟨b, u, qc⟩
      dsimp only at hs1 hs2 hb_eq hu_eq hqle hqpref hqnew hqcov hqnd ⊢
      have hbk : b[k]! = base[k]! := by rw [hb_eq k hk]; simp
      have huk : u[k]! = used[k]! := by rw [hu_eq k hk]; simp
      by_cases hbl : blossom[base[k]!]! = true
      · simp only [hbk, hbl, ↓reduceIte]
        have hb1_sz : (b.set! k curBase).size = n := by simp [Array.set!_eq_setIfInBounds, hs1]
        have hb1_get : ∀ i < n, (b.set! k curBase)[i]! =
            if i < k + 1 then (if blossom[base[i]!]! then curBase else base[i]!) else base[i]! := by
          intro i hi
          rw [array_getElem!_set! b k i curBase (by omega) (by omega)]
          by_cases hki : k = i
          · subst hki; simp [hbl]
          · rw [ite_eq_right_iff.mpr (fun h => absurd h hki), hb_eq i hi]
            by_cases hik : i < k
            · have hik1 : i < k + 1 := by omega
              simp [hik, hik1]
            · have hik1 : ¬ (i < k + 1) := by omega
              simp [hik, hik1]
        by_cases hu_f : used[k]! = false
        · have hnotu : (!u[k]!) = true := by rw [huk, hu_f]; rfl
          simp only [hnotu, ↓reduceIte]
          change I (k + 1) (b.set! k curBase, u.set! k true, qc.push k)
          refine ⟨hb1_sz, by simp [Array.set!_eq_setIfInBounds, hs2], hb1_get, ?_,
            by simp; omega, ?_, ?_, ?_, ?_⟩
          · intro i hi
            rw [array_getElem!_set! u k i true (by omega) (by omega)]
            by_cases hki : k = i
            · subst hki; simp [hbl]
            · rw [ite_eq_right_iff.mpr (fun h => absurd h hki), hu_eq i hi]
              by_cases hik : i < k
              · have hik1 : i < k + 1 := by omega
                simp [hik, hik1]
              · have hik1 : ¬ (i < k + 1) := by omega
                simp [hik, hik1]
          · intro j hj
            rw [array_getElem!_push qc k j (by simp; omega),
              ite_eq_left_iff.mpr (fun h => absurd (by omega : j < qc.size) h)]
            exact hqpref j hj
          · intro j hj1 hj2
            simp only [Array.size_push] at hj2
            rw [array_getElem!_push qc k j (by simp; omega)]
            by_cases hlt : j < qc.size
            · rw [ite_eq_left_iff.mpr (fun h => absurd hlt h)]
              obtain ⟨a, b', c⟩ := hqnew j hj1 hlt
              exact ⟨by omega, b', c⟩
            · rw [ite_eq_right_iff.mpr (fun h => absurd h hlt)]
              exact ⟨by omega, hbl, hu_f⟩
          · intro i hi hbli hui
            by_cases hik : i < k
            · obtain ⟨j, hj1, hj2, hj3⟩ := hqcov i hik hbli hui
              refine ⟨j, hj1, by simp; omega, ?_⟩
              rw [array_getElem!_push qc k j (by simp; omega),
                ite_eq_left_iff.mpr (fun h => absurd hj2 h), hj3]
            · have hik_eq : i = k := by omega
              subst hik_eq
              refine ⟨qc.size, hqle, by simp, ?_⟩
              rw [array_getElem!_push qc i qc.size (by simp),
                ite_eq_right_iff.mpr (fun h => by omega)]
          · intro j1 j2 h1 h2 heq
            simp only [Array.size_push] at h1 h2
            rw [array_getElem!_push qc k j1 (by simp; omega),
              array_getElem!_push qc k j2 (by simp; omega)] at heq
            by_cases hj1 : j1 < qc.size <;> by_cases hj2 : j2 < qc.size
            · simp only [hj1, hj2, ↓reduceIte] at heq
              exact hqnd j1 j2 hj1 hj2 heq
            · simp only [hj1, hj2, ↓reduceIte] at heq
              exfalso
              by_cases hq1 : j1 < q.size
              · rw [hqpref j1 hq1] at heq
                have := (hq_lt j1 hq1).2; rw [heq, hu_f] at this; cases this
              · have := (hqnew j1 (by omega) hj1).1; omega
            · simp only [hj1, hj2, ↓reduceIte] at heq
              exfalso
              by_cases hq2 : j2 < q.size
              · rw [hqpref j2 hq2] at heq
                have := (hq_lt j2 hq2).2; rw [← heq, hu_f] at this; cases this
              · have := (hqnew j2 (by omega) hj2).1; omega
            · omega
        · have hu_t : used[k]! = true := Bool.eq_true_of_not_eq_false hu_f
          have hnotu : (!u[k]!) = false := by rw [huk, hu_t]; rfl
          simp only [hnotu, Bool.false_eq_true, ↓reduceIte]
          change I (k + 1) (b.set! k curBase, u, qc)
          refine ⟨hb1_sz, hs2, hb1_get, ?_, hqle, hqpref,
            (fun j hj1 hj2 => by
              dsimp only at hj1 hj2 ⊢
              obtain ⟨a, b', c⟩ := hqnew j hj1 hj2
              exact ⟨by omega, b', c⟩),
            (fun i hi hbli hui => by
              by_cases hik : i < k
              · exact hqcov i hik hbli hui
              · have : i = k := by omega
                subst this; rw [hu_t] at hui; cases hui),
            hqnd⟩
          intro i hi
          rw [hu_eq i hi]
          by_cases hki : i = k
          · subst hki; simp [hbl, hu_t]
          · by_cases hik : i < k
            · have hik1 : i < k + 1 := by omega
              simp [hik, hik1]
            · have hik1 : ¬ (i < k + 1) := by omega
              simp [hik, hik1]
      · have hblf : blossom[base[k]!]! = false := Bool.eq_false_iff.mpr hbl
        simp only [hbk, hblf, Bool.false_eq_true, ↓reduceIte]
        change I (k + 1) (b, u, qc)
        refine ⟨hs1, hs2, ?_, ?_, hqle, hqpref,
          (fun j hj1 hj2 => by
            dsimp only at hj1 hj2 ⊢
            obtain ⟨a, b', c⟩ := hqnew j hj1 hj2
            exact ⟨by omega, b', c⟩),
          (fun i hi hbli hui => by
            by_cases hik : i < k
            · exact hqcov i hik hbli hui
            · have : i = k := by omega
              subst this; rw [hblf] at hbli; cases hbli),
          hqnd⟩
        · intro i hi
          rw [hb_eq i hi]
          by_cases hki : i = k
          · subst hki; simp [hblf]
          · by_cases hik : i < k
            · have hik1 : i < k + 1 := by omega
              simp [hik, hik1]
            · have hik1 : ¬ (i < k + 1) := by omega
              simp [hik, hik1]
        · intro i hi
          rw [hu_eq i hi]
          by_cases hki : i = k
          · subst hki; simp [hblf]
          · by_cases hik : i < k
            · have hik1 : i < k + 1 := by omega
              simp [hik, hik1]
            · have hik1 : ¬ (i < k + 1) := by omega
              simp [hik, hik1])
  rcases hres with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ | hfalse
  · refine ⟨h1, h2, fun i hi => ?_, fun i hi => ?_, h5, h6, h7, h8, h9⟩
    · rw [h3 i hi]; simp [hi]
    · rw [h4 i hi]; simp [hi]
  · cases hfalse

private lemma discover_odd_step_preserves_EdmondsInv {n adj m root blk fU fV p base used q qh}
    (hg : ValidGraph n adj blk) (hm : IsMatching n adj blk fU fV m)
    (hroot_lt : root < n) (hroot_unm : m[root]! = -1)
    (hinv : EdmondsInv n adj m root blk fU fV p base used q qh)
    (v w : Nat) (hv_lt : v < n) (hv_used : used[v]! = true)
    (hallow : Allowed n adj blk fU fV v w)
    (hw_nused : used[w]! = false) (hpw : p[w]! = -1) (hmw_ne : m[w]! ≠ -1) :
    let mw := m[w]!.toNat
    let p' := p.set! w (v : Int)
    let used' := used.set! mw true
    let q' := q.push mw
    used[mw]! = false ∧
    EdmondsInv n adj m root blk fU fV p' base used' q' qh ∧
    p'[w]! ≠ -1 ∧ used'[w]! = false := by
  have hw_lt : w < n := hallow.2.1
  have hw_blk : blk[w]! = false := hallow.2.2.2.1
  have hmw_match := (hm.2 w hw_lt hw_blk).resolve_left hmw_ne
  obtain ⟨hmw_nn, hallow_wmw, hback_mw⟩ := hmw_match
  set mw := m[w]!.toNat
  have hmw_lt : mw < n := hallow_wmw.2.1
  have hmw_blk : blk[mw]! = false := hallow_wmw.2.2.2.1
  have hmw_ne_w : mw ≠ w := (hallow_wmw.ne hg).symm
  have hmw_ne_rt : mw ≠ root := by
    intro h; rw [h, hroot_unm] at hback_mw; omega
  have hmw_nused : used[mw]! = false := by
    by_contra h
    have ht : used[mw]! = true := Bool.eq_true_of_not_eq_false h
    rcases (hinv.hused_iff mw hmw_lt hmw_blk).mp ht with hrt | ⟨_, hpne⟩
    · exact hmw_ne_rt hrt
    · rw [hback_mw, Int.toNat_natCast] at hpne; exact hpne hpw
  have hpmw : p[mw]! = -1 := by
    by_contra hpne
    have : used[w]! = true := (hinv.hused_iff w hw_lt hw_blk).mpr (Or.inr ⟨hmw_ne, hpne⟩)
    rw [hw_nused] at this; cases this
  have hbase_mw : base[mw]! = mw := hinv.hnotused_sing mw hmw_lt hmw_nused
  have hbase_w : base[w]! = w := hinv.hnotused_sing w hw_lt hw_nused
  set p' := p.set! w (v : Int)
  set used' := used.set! mw true
  set q' := q.push mw
  have hp'_sz : p'.size = n := by simp [p', Array.set!_eq_setIfInBounds, hinv.hp_sz]
  have hu'_sz : used'.size = n := by simp [used', Array.set!_eq_setIfInBounds, hinv.hused_sz]
  have hp'_get : ∀ i < n, p'[i]! = if w = i then (v : Int) else p[i]! := fun i hi =>
    array_getElem!_set! p w i (v : Int) (by have := hinv.hp_sz; omega) (by have := hinv.hp_sz; omega)
  have hu'_get : ∀ i < n, used'[i]! = if mw = i then true else used[i]! := fun i hi =>
    array_getElem!_set! used mw i true (by have := hinv.hused_sz; omega) (by have := hinv.hused_sz; omega)
  have hbase_ne_mw : ∀ i < n, i ≠ mw → base[i]! ≠ mw := by
    intro i hi hne heq
    have hu_i := hinv.hused_base i hi
    rw [heq, hmw_nused] at hu_i
    have := hinv.hnotused_sing i hi hu_i
    rw [heq] at this; exact hne this.symm
  refine ⟨hmw_nused, ?_,
    by rw [hp'_get w hw_lt, ite_eq_left_iff.mpr (fun h => absurd rfl h)]; omega,
    by rw [hu'_get w hw_lt, ite_eq_right_iff.mpr (fun h => absurd h hmw_ne_w), hw_nused]⟩
  refine
    { hp_sz := hp'_sz
      hbase_sz := hinv.hbase_sz
      hused_sz := hu'_sz
      hbase_lt := hinv.hbase_lt
      hbase_idem := hinv.hbase_idem
      hbase_root := hinv.hbase_root
      hused_root := by
        rw [hu'_get root hroot_lt, ite_eq_right_iff.mpr (fun h => absurd h hmw_ne_rt)]
        exact hinv.hused_root
      hused_unblk := fun i hi hui => by
        rw [hu'_get i hi] at hui
        by_cases h : mw = i
        · subst h; exact hmw_blk
        · rw [ite_eq_right_iff.mpr (fun heq => absurd heq h)] at hui
          exact hinv.hused_unblk i hi hui
      hused_base := fun i hi => by
        rw [hu'_get i hi, hu'_get base[i]! (hinv.hbase_lt i hi)]
        by_cases h : mw = i
        · subst h; simp [hbase_mw]
        · rw [ite_eq_right_iff.mpr (fun heq => absurd heq h),
            ite_eq_right_iff.mpr (fun heq => absurd heq.symm (hbase_ne_mw i hi (Ne.symm h)))]
          exact hinv.hused_base i hi
      hnotused_sing := fun i hi hui => by
        rw [hu'_get i hi] at hui
        by_cases h : mw = i
        · subst h; simp at hui
        · rw [ite_eq_right_iff.mpr (fun heq => absurd heq h)] at hui
          exact hinv.hnotused_sing i hi hui
      hp_bounds := fun i hi => by
        rw [hp'_get i hi]
        by_cases h : w = i
        · subst h; simp only [↓reduceIte, Int.toNat_natCast]
          exact Or.inr ⟨by omega, hv_lt, hinv.hused_unblk v hv_lt hv_used⟩
        · rw [ite_eq_right_iff.mpr (fun heq => absurd heq h)]
          exact hinv.hp_bounds i hi
      hp_unblk := fun i hi hne => by
        rw [hp'_get i hi] at hne
        by_cases h : w = i
        · subst h; exact hw_blk
        · rw [ite_eq_right_iff.mpr (fun heq => absurd heq h)] at hne
          exact hinv.hp_unblk i hi hne
      hused_iff := fun x hx hbx => by
        rw [hu'_get x hx]
        by_cases h : mw = x
        · subst h
          simp only [↓reduceIte, true_iff]
          right
          refine ⟨by rw [hback_mw]; omega, ?_⟩
          rw [hback_mw, Int.toNat_natCast, hp'_get w hw_lt, ite_eq_left_iff.mpr (fun h => absurd rfl h)]
          omega
        · rw [ite_eq_right_iff.mpr (fun heq => absurd heq h), hinv.hused_iff x hx hbx]
          have hmx_ne_w : m[x]! ≠ -1 → m[x]!.toNat ≠ w := by
            intro hne hmw_eq
            rcases hm.2 x hx hbx with hneg | ⟨_, ha, hbck⟩
            · exact hne hneg
            · rw [hmw_eq] at hbck
              have heq_m : m[w]!.toNat = x := by rw [hbck, Int.toNat_natCast]
              exact h heq_m
          constructor
          · rintro (rfl | ⟨hne, hpne⟩)
            · exact Or.inl rfl
            · right; refine ⟨hne, ?_⟩
              have hmx_lt : m[x]!.toNat < n := by
                rcases hm.2 x hx hbx with hneg | ⟨_, ha, _⟩
                · exact absurd hneg hne
                · exact ha.2.1
              rw [hp'_get _ hmx_lt, ite_eq_right_iff.mpr (fun heq => absurd heq.symm (hmx_ne_w hne))]
              exact hpne
          · rintro (rfl | ⟨hne, hpne⟩)
            · exact Or.inl rfl
            · right; refine ⟨hne, ?_⟩
              have hmx_lt : m[x]!.toNat < n := by
                rcases hm.2 x hx hbx with hneg | ⟨_, ha, _⟩
                · exact absurd hneg hne
                · exact ha.2.1
              rw [hp'_get _ hmx_lt, ite_eq_right_iff.mpr (fun heq => absurd heq.symm (hmx_ne_w hne))] at hpne
              exact hpne
      hqh_le := by simp [q']; have := hinv.hqh_le; omega
      hq_lt := fun j hj => by
        simp only [q', Array.size_push] at hj
        rw [array_getElem!_push q mw j (by simp; omega)]
        by_cases hlt : j < q.size
        · rw [ite_eq_left_iff.mpr (fun h => absurd hlt h)]
          obtain ⟨a, b⟩ := hinv.hq_lt j hlt
          refine ⟨a, ?_⟩
          rw [hu'_get _ a]; split_ifs <;> [rfl; exact b]
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hlt)]
          exact ⟨hmw_lt, by rw [hu'_get mw hmw_lt]; simp⟩
      hq_nodup := fun j1 j2 h1 h2 heq => by
        simp only [q', Array.size_push] at h1 h2
        rw [array_getElem!_push q mw j1 (by simp; omega),
          array_getElem!_push q mw j2 (by simp; omega)] at heq
        by_cases hj1 : j1 < q.size <;> by_cases hj2 : j2 < q.size
        · simp only [hj1, hj2, ↓reduceIte] at heq
          exact hinv.hq_nodup j1 j2 hj1 hj2 heq
        · simp only [hj1, hj2, ↓reduceIte] at heq
          have := (hinv.hq_lt j1 hj1).2; rw [heq, hmw_nused] at this; cases this
        · simp only [hj1, hj2, ↓reduceIte] at heq
          have := (hinv.hq_lt j2 hj2).2; rw [← heq, hmw_nused] at this; cases this
        · omega
      hq_mem := fun i hi hui => by
        rw [hu'_get i hi] at hui
        by_cases h : mw = i
        · subst h
          refine ⟨q.size, by simp [q'], ?_⟩
          rw [array_getElem!_push q mw q.size (by simp), ite_eq_right_iff.mpr (fun h => by omega)]
        · rw [ite_eq_right_iff.mpr (fun heq => absurd heq h)] at hui
          obtain ⟨j, hj, hqj⟩ := hinv.hq_mem i hi hui
          refine ⟨j, by simp [q']; omega, ?_⟩
          rw [array_getElem!_push q mw j (by simp; omega),
            ite_eq_left_iff.mpr (fun h' => absurd hj h'), hqj]
      hclass_match := fun i hi hui hne => by
        rw [hu'_get i hi] at hui
        by_cases h : mw = i
        · subst h; exact absurd hbase_mw.symm hne
        · rw [ite_eq_right_iff.mpr (fun heq => absurd heq h)] at hui
          exact hinv.hclass_match i hi hui hne
      heven_exit := fun b hb hbb hub hne => by
        rw [hu'_get b hb] at hub
        by_cases h : mw = b
        · subst h
          refine ⟨by rw [hback_mw]; omega, ?_, ?_⟩
          · rw [hback_mw, Int.toNat_natCast, hp'_get w hw_lt]; simp
          · rw [hback_mw, Int.toNat_natCast, hu'_get w hw_lt,
              ite_eq_right_iff.mpr (fun heq => absurd heq hmw_ne_w), hw_nused]
        · rw [ite_eq_right_iff.mpr (fun heq => absurd heq h)] at hub
          obtain ⟨hmb, hpne, hnu⟩ := hinv.heven_exit b hb hbb hub hne
          have hmb_lt : m[b]!.toNat < n := by
            rcases hm.2 b hb (hinv.hused_unblk b hb hub) with hneg | ⟨_, ha, _⟩
            · omega
            · exact ha.2.1
          have hmb_ne_w : m[b]!.toNat ≠ w := by
            intro heq; rw [heq] at hpne; exact hpne hpw
          have hmb_ne_mw : m[b]!.toNat ≠ mw := by
            intro heq; rw [heq] at hpne; exact hpne hpmw
          refine ⟨hmb, ?_, ?_⟩
          · rw [hp'_get _ hmb_lt, ite_eq_right_iff.mpr (fun heq => absurd heq.symm hmb_ne_w)]
            exact hpne
          · rw [hu'_get _ hmb_lt, ite_eq_right_iff.mpr (fun heq => absurd heq.symm hmb_ne_mw)]
            exact hnu
      hodd_mate := fun x hx hpne hnu => by
        rw [hu'_get x hx] at hnu
        by_cases hxm : mw = x
        · subst hxm; simp at hnu
        · rw [ite_eq_right_iff.mpr (fun heq => absurd heq hxm)] at hnu
          rw [hp'_get x hx] at hpne
          by_cases hxw : w = x
          · subst hxw
            exact ⟨hmw_nn, hbase_mw, by rw [hu'_get mw hmw_lt]; simp, hmw_ne_rt⟩
          · rw [ite_eq_right_iff.mpr (fun heq => absurd heq hxw)] at hpne
            obtain ⟨h1, h2, h3, h4⟩ := hinv.hodd_mate x hx hpne hnu
            have hmx_lt : m[x]!.toNat < n := by
              rcases hm.2 x hx (hinv.hp_unblk x hx hpne) with hneg | ⟨_, ha, _⟩
              · omega
              · exact ha.2.1
            refine ⟨h1, h2, ?_, h4⟩
            rw [hu'_get _ hmx_lt]; split_ifs <;> [rfl; exact h3]
      hwalk_in := fun u hu huu => by
        rw [hu'_get u hu] at huu
        by_cases h : mw = u
        · subst h
          rw [hbase_mw]
          exact ⟨[mw], AltWalk.refl mw ⟨hmw_lt, hbase_mw⟩⟩
        · rw [ite_eq_right_iff.mpr (fun heq => absurd heq h)] at huu
          obtain ⟨vs, hvs⟩ := hinv.hwalk_in u hu huu
          refine ⟨vs, hvs.mono_p_odd ?_⟩
          intro y hy
          have ⟨hy_lt, hy_base⟩ := hvs.mem_S y (mem_of_mem_oddVerts hy)
          have hy_used : used[y]! = true := by
            rw [hinv.hused_base y hy_lt, hy_base, ← hinv.hused_base u hu, huu]
          have hy_ne_w : w ≠ y := by intro heq; rw [← heq, hw_nused] at hy_used; cases hy_used
          rw [hp'_get y hy_lt, ite_eq_right_iff.mpr (fun heq => absurd heq hy_ne_w)]
      hrank := by
        obtain ⟨rank, hrt0, hstep⟩ := hinv.hrank
        refine ⟨Function.update rank mw (rank base[v]! + 1), ?_, ?_⟩
        · rw [Function.update_of_ne hmw_ne_rt.symm, hrt0]
        · intro b hb hbb hub hne
          rw [hu'_get b hb] at hub
          by_cases h : mw = b
          · subst h
            have hmb_eq : m[mw]!.toNat = w := by rw [hback_mw, Int.toNat_natCast]
            have hpw_eq : p'[w]! = (v : Int) := by rw [hp'_get w hw_lt]; simp
            have hbv_ne_mw : base[v]! ≠ mw := by
              intro heq
              have := hinv.hused_base v hv_lt
              rw [heq, hmw_nused, hv_used] at this; cases this
            simp only [hmb_eq, hpw_eq, Int.toNat_natCast]
            refine ⟨by omega, hallow.symm hg,
              by rw [hu'_get v hv_lt]; split_ifs <;> [rfl; exact hv_used], ?_⟩
            rw [Function.update_self, Function.update_of_ne hbv_ne_mw]; omega
          · rw [ite_eq_right_iff.mpr (fun heq => absurd heq h)] at hub
            obtain ⟨_, hpne, _⟩ := hinv.heven_exit b hb hbb hub hne
            obtain ⟨hpm, hall, hun, hrlt⟩ := hstep b hb hbb hub hne
            have hmb_lt : m[b]!.toNat < n := hall.1
            have hmb_ne_w : m[b]!.toNat ≠ w := by intro heq; rw [heq] at hpne; exact hpne hpw
            have hpeq : p'[m[b]!.toNat]! = p[m[b]!.toNat]! := by
              rw [hp'_get _ hmb_lt, ite_eq_right_iff.mpr (fun heq => absurd heq.symm hmb_ne_w)]
            dsimp only
            rw [hpeq]
            have hbn_ne_mw : base[p[m[b]!.toNat]!.toNat]! ≠ mw := by
              intro heq
              have := hinv.hused_base _ hall.2.1
              rw [heq, hmw_nused, hun] at this; cases this
            refine ⟨hpm, hall,
              by rw [hu'_get _ hall.2.1]; split_ifs <;> [rfl; exact hun], ?_⟩
            rw [Function.update_of_ne (Ne.symm h), Function.update_of_ne hbn_ne_mw]
            exact hrlt
      hscanned := fun j hj z hall => by
        have hj_lt : j < q.size := Nat.lt_of_lt_of_le hj hinv.hqh_le
        have hq'_j : q'[j]! = q[j]! := by
          rw [array_getElem!_push q mw j (by simp; omega),
            ite_eq_left_iff.mpr (fun h => absurd hj_lt h)]
        rw [hq'_j] at hall ⊢
        rcases hinv.hscanned j hj z hall with hsame | ⟨hpz, huz⟩ | ⟨j', hj1, hj2, hqj'⟩
        · exact Or.inl hsame
        · right; left
          have hz_lt : z < n := hall.2.1
          have hz_ne_mw : mw ≠ z := by intro heq; rw [← heq] at hpz; exact hpz hpmw
          refine ⟨?_, by rw [hu'_get z hz_lt, ite_eq_right_iff.mpr (fun h => absurd h hz_ne_mw), huz]⟩
          rw [hp'_get z hz_lt]
          by_cases hzw : w = z
          · subst hzw; simp
          · rw [ite_eq_right_iff.mpr (fun h => absurd h hzw)]; exact hpz
        · right; right
          refine ⟨j', hj1, by simp [q']; omega, ?_⟩
          rw [array_getElem!_push q mw j' (by simp; omega),
            ite_eq_left_iff.mpr (fun h => absurd hj2 h), hqj'] }

private lemma blossom_step_preserves_EdmondsInv {n adj m root blk fU fV p base used q qh}
    (hg : ValidGraph n adj blk) (hm : IsMatching n adj blk fU fV m)
    (hroot_lt : root < n) (hroot_unm : m[root]! = -1)
    (hinv : EdmondsInv n adj m root blk fU fV p base used q qh)
    (v w : Nat) (hv_lt : v < n) (hw_lt : w < n)
    (hv_used : used[v]! = true) (hw_used : used[w]! = true)
    (hbase_ne : base[v]! ≠ base[w]!)
    (hallow : Allowed n adj blk fU fV v w) :
    let usedLca := (forIn (m := Id) (List.range' 0 (n + 1)) (Array.replicate n false, v) (fun _ s =>
      let a1 := base[s.2]!
      let u1 := s.1.set! a1 true
      if m[a1]! == -1 then pure (ForInStep.done (u1, a1))
      else pure (ForInStep.yield (u1, p[m[a1]!.toNat]!.toNat)))).1
    let curBase := (forIn (m := Id) (List.range' 0 (n + 1)) (w, root) (fun _ s =>
      let b1 := base[s.1]!
      if usedLca[b1]! then pure (ForInStep.done (b1, b1))
      else if m[b1]! == -1 then pure (ForInStep.done (b1, b1))
      else pure (ForInStep.yield (p[m[b1]!.toNat]!.toNat, s.2)))).2
    let mp1 := forIn (m := Id) (List.range' 0 (n + 1)) (Array.replicate n false, p, v, (w : Int)) (fun _ s =>
      let bl := s.1; let pc := s.2.1; let x := s.2.2.1; let ch := s.2.2.2
      if base[x]! == curBase then pure (ForInStep.done (bl, pc, x, ch))
      else
        let mx := m[x]!.toNat
        let bl1 := (bl.set! base[x]! true).set! base[mx]! true
        let pc1 := pc.set! x ch
        pure (ForInStep.yield (bl1, pc1, pc1[mx]!.toNat, (mx : Int))))
    let mp2 := forIn (m := Id) (List.range' 0 (n + 1)) (mp1.1, mp1.2.1, w, (v : Int)) (fun _ s =>
      let bl := s.1; let pc := s.2.1; let x := s.2.2.1; let ch := s.2.2.2
      if base[x]! == curBase then pure (ForInStep.done (bl, pc, x, ch))
      else
        let mx := m[x]!.toNat
        let bl1 := (bl.set! base[x]! true).set! base[mx]! true
        let pc1 := pc.set! x ch
        pure (ForInStep.yield (bl1, pc1, pc1[mx]!.toNat, (mx : Int))))
    let cRes := forIn (m := Id) (List.range' 0 n) (base, used, q) (fun i s =>
      let b := s.1; let u := s.2.1; let qc := s.2.2
      if mp2.1[b[i]!]! then
        let b1 := b.set! i curBase
        if !u[i]! then pure (ForInStep.yield (b1, u.set! i true, qc.push i))
        else pure (ForInStep.yield (b1, u, qc))
      else pure (ForInStep.yield (b, u, qc)))
    EdmondsInv n adj m root blk fU fV mp2.2.1 cRes.1 cRes.2.1 cRes.2.2 qh ∧
    cRes.1[v]! = cRes.1[w]! := by
  -- 1. Ancestor chains of base[v] and base[w]
  have hbv_lt := hinv.hbase_lt v hv_lt
  have hbw_lt := hinv.hbase_lt w hw_lt
  have hbv_u : used[base[v]!]! = true := by rw [← hinv.hused_base v hv_lt, hv_used]
  have hbw_u : used[base[w]!]! = true := by rw [← hinv.hused_base w hw_lt, hw_used]
  obtain ⟨Lv, hLv_ch, hLv_nd, hLv_mem, hrt_Lv, hLv_len⟩ :=
    exists_baseAncChain hroot_lt hinv base[v]! hbv_lt (hinv.hbase_idem v hv_lt) hbv_u
  obtain ⟨Lw, hLw_ch, hLw_nd, hLw_mem, hrt_Lw, hLw_len⟩ :=
    exists_baseAncChain hroot_lt hinv base[w]! hbw_lt (hinv.hbase_idem w hw_lt) hbw_u
  -- 2. LCA walk 1 & 2
  set usedLca := (forIn (m := Id) (List.range' 0 (n + 1)) (Array.replicate n false, v) (fun _ s =>
    let a1 := base[s.2]!
    let u1 := s.1.set! a1 true
    if m[a1]! == -1 then pure (ForInStep.done (u1, a1))
    else pure (ForInStep.yield (u1, p[m[a1]!.toNat]!.toNat)))).1
  obtain ⟨husedLca_sz, husedLca_get⟩ :=
    edLca1_spec hroot_unm hLv_ch (fun x hx => (hLv_mem x hx).1) v rfl
      (Array.replicate n false) (by simp) (n + 1) (by omega)
  have husedLca_iff : ∀ x < n, usedLca[x]! = decide (x ∈ Lv) := by
    intro x hx
    rw [husedLca_get x hx]
    have hrep : (Array.replicate n false)[x]! = false := by
      rw [getElem!_pos _ x (by simp [hx])]; simp
    simp [hrep]
  have husedLca_rt : usedLca[root]! = true := by rw [husedLca_iff root hroot_lt]; simp [hrt_Lv]
  set curBase := (forIn (m := Id) (List.range' 0 (n + 1)) (w, root) (fun _ s =>
    let b1 := base[s.1]!
    if usedLca[b1]! then pure (ForInStep.done (b1, b1))
    else if m[b1]! == -1 then pure (ForInStep.done (b1, b1))
    else pure (ForInStep.yield (p[m[b1]!.toNat]!.toNat, s.2)))).2
  obtain ⟨hcb_Lw, hcb_usedLca, hprefW_nLca⟩ :=
    edLca2_spec (n := n) hroot_unm hLw_ch usedLca husedLca_rt w root rfl (n + 1) (by omega)
  have hcb_info := hLw_mem curBase hcb_Lw
  have hcb_Lv : curBase ∈ Lv := by
    have := husedLca_iff curBase hcb_info.1
    rw [hcb_usedLca] at this; exact of_decide_eq_true this.symm
  set prefV := Lv.takeWhile (fun z => decide (z ≠ curBase))
  set prefW := Lw.takeWhile (fun z => decide (z ≠ curBase))
  have hdisj_pref : ∀ x, x ∈ prefV → x ∉ prefW := by
    intro x hxv hxw
    have hx_Lv : x ∈ Lv := mem_of_mem_takeWhile hxv
    have hx_lt : x < n := (hLv_mem x hx_Lv).1
    have hfalse := hprefW_nLca x hxw
    rw [husedLca_iff x hx_lt, decide_eq_true hx_Lv] at hfalse
    cases hfalse
  have hcb_not_prefV : curBase ∉ prefV := fun h => by
    have := pred_of_mem_takeWhile h; simp at this
  have hcb_not_prefW : curBase ∉ prefW := fun h => by
    have := pred_of_mem_takeWhile h; simp at this
  -- 3. Vertex walks from v and w to curBase
  obtain ⟨dstV, vsV, hdstV_lt, hdstV_base, hdstV_u, hvsV, hdlV_ne, hevV, hodV, hprefV_cov⟩ :=
    altWalk_to_ancestor hg hm hinv hLv_ch hLv_nd hLv_mem v hv_lt rfl curBase hcb_Lv
  obtain ⟨dstW, vsW, hdstW_lt, hdstW_base, hdstW_u, hvsW, hdlW_ne, hevW, hodW, hprefW_cov⟩ :=
    altWalk_to_ancestor hg hm hinv hLw_ch hLw_nd hLw_mem w hw_lt rfl curBase hcb_Lw
  have hSv_ub : ∀ x, (x < n ∧ (base[x]! ∈ prefV ∨ (∃ b ∈ prefV, x = m[b]!.toNat) ∨ x = dstV)) →
      x < n ∧ blk[x]! = false := by
    intro x ⟨hx_lt, hx⟩; refine ⟨hx_lt, ?_⟩
    rcases hx with h1 | ⟨b, hb, rfl⟩ | rfl
    · exact hinv.hused_unblk x hx_lt (by rw [hinv.hused_base x hx_lt, (hLv_mem _ (mem_of_mem_takeWhile h1)).2.2])
    · have hb_i := hLv_mem b (mem_of_mem_takeWhile hb)
      have hb_ne_rt := baseAncChain_ne_root_of_takeWhile hLv_ch hcb_Lv hb
      obtain ⟨_, hpne, _⟩ := hinv.heven_exit b hb_i.1 hb_i.2.1 hb_i.2.2 hb_ne_rt
      exact hinv.hp_unblk _ hx_lt hpne
    · exact hinv.hused_unblk x hx_lt hdstV_u
  have hSw_ub : ∀ x, (x < n ∧ (base[x]! ∈ prefW ∨ (∃ b ∈ prefW, x = m[b]!.toNat) ∨ x = dstW)) →
      x < n ∧ blk[x]! = false := by
    intro x ⟨hx_lt, hx⟩; refine ⟨hx_lt, ?_⟩
    rcases hx with h1 | ⟨b, hb, rfl⟩ | rfl
    · exact hinv.hused_unblk x hx_lt (by rw [hinv.hused_base x hx_lt, (hLw_mem _ (mem_of_mem_takeWhile h1)).2.2])
    · have hb_i := hLw_mem b (mem_of_mem_takeWhile hb)
      have hb_ne_rt := baseAncChain_ne_root_of_takeWhile hLw_ch hcb_Lw hb
      obtain ⟨_, hpne, _⟩ := hinv.heven_exit b hb_i.1 hb_i.2.1 hb_i.2.2 hb_ne_rt
      exact hinv.hp_unblk _ hx_lt hpne
    · exact hinv.hused_unblk x hx_lt hdstW_u
  have hvsV_len : vsV.length ≤ n := hvsV.length_le hg hm hSv_ub
  have hvsW_len : vsW.length ≤ n := hvsW.length_le hg hm hSw_ub
  -- Helper: vertices in oddOf(prefV) have used = false and base = self
  have hoddV_info : ∀ b ∈ prefV, 0 ≤ m[b]! ∧ m[b]!.toNat < n ∧
      p[m[b]!.toNat]! ≠ -1 ∧ used[m[b]!.toNat]! = false ∧ base[m[b]!.toNat]! = m[b]!.toNat := by
    intro b hb
    have hb_i := hLv_mem b (mem_of_mem_takeWhile hb)
    have hb_ne_rt := baseAncChain_ne_root_of_takeWhile hLv_ch hcb_Lv hb
    obtain ⟨hmb, hpne, hnu⟩ := hinv.heven_exit b hb_i.1 hb_i.2.1 hb_i.2.2 hb_ne_rt
    have hlt : m[b]!.toNat < n := by
      rcases hm.2 b hb_i.1 (hinv.hused_unblk b hb_i.1 hb_i.2.2) with hneg | ⟨_, ha, _⟩
      · omega
      · exact ha.2.1
    exact ⟨hmb, hlt, hpne, hnu, hinv.hnotused_sing _ hlt hnu⟩
  have hoddW_info : ∀ b ∈ prefW, 0 ≤ m[b]! ∧ m[b]!.toNat < n ∧
      p[m[b]!.toNat]! ≠ -1 ∧ used[m[b]!.toNat]! = false ∧ base[m[b]!.toNat]! = m[b]!.toNat := by
    intro b hb
    have hb_i := hLw_mem b (mem_of_mem_takeWhile hb)
    have hb_ne_rt := baseAncChain_ne_root_of_takeWhile hLw_ch hcb_Lw hb
    obtain ⟨hmb, hpne, hnu⟩ := hinv.heven_exit b hb_i.1 hb_i.2.1 hb_i.2.2 hb_ne_rt
    have hlt : m[b]!.toNat < n := by
      rcases hm.2 b hb_i.1 (hinv.hused_unblk b hb_i.1 hb_i.2.2) with hneg | ⟨_, ha, _⟩
      · omega
      · exact ha.2.1
    exact ⟨hmb, hlt, hpne, hnu, hinv.hnotused_sing _ hlt hnu⟩
  -- Disjointness of vsV.dropLast and vsW.dropLast
  have hdl_disj : ∀ x, x ∈ vsV.dropLast → x ∉ vsW.dropLast := by
    intro x hxv hxw
    rw [mem_dropLast_iff_even_or_odd hvsV] at hxv
    rw [mem_dropLast_iff_even_or_odd hvsW] at hxw
    have hbx_V : base[x]! ∈ prefV ∨ ∃ b ∈ prefV, x = m[b]!.toNat := by
      rcases hxv with he | ho
      · exact Or.inl (hevV x he)
      · exact hodV x ho
    have hbx_W : base[x]! ∈ prefW ∨ ∃ b ∈ prefW, x = m[b]!.toNat := by
      rcases hxw with he | ho
      · exact Or.inl (hevW x he)
      · exact hodW x ho
    rcases hbx_V with h1 | ⟨b1, hb1, rfl⟩
    · rcases hbx_W with h2 | ⟨b2, hb2, rfl⟩
      · exact hdisj_pref _ h1 h2
      · have hi2 := hoddW_info b2 hb2
        have hu : used[m[b2]!.toNat]! = true := by
          rw [hinv.hused_base _ hi2.2.1, (hLv_mem _ (mem_of_mem_takeWhile h1)).2.2]
        rw [hi2.2.2.2.1] at hu; cases hu
    · have hi1 := hoddV_info b1 hb1
      rcases hbx_W with h2 | ⟨b2, hb2, heq⟩
      · have hu : used[m[b1]!.toNat]! = true := by
          rw [hinv.hused_base _ hi1.2.1, (hLw_mem _ (mem_of_mem_takeWhile h2)).2.2]
        rw [hi1.2.2.2.1] at hu; cases hu
      · have hb1_i := hLv_mem b1 (mem_of_mem_takeWhile hb1)
        have hb2_i := hLw_mem b2 (mem_of_mem_takeWhile hb2)
        have hback1 : m[m[b1]!.toNat]! = (b1 : Int) := by
          rcases hm.2 b1 hb1_i.1 (hinv.hused_unblk b1 hb1_i.1 hb1_i.2.2) with hneg | ⟨_, _, hbck⟩
          · omega
          · exact hbck
        have hback2 : m[m[b2]!.toNat]! = (b2 : Int) := by
          have := (hoddW_info b2 hb2).1
          rcases hm.2 b2 hb2_i.1 (hinv.hused_unblk b2 hb2_i.1 hb2_i.2.2) with hneg | ⟨_, _, hbck⟩
          · omega
          · exact hbck
        have heq_int : (b1 : Int) = (b2 : Int) := by rw [← hback1, heq, hback2]
        have heq_b : b1 = b2 := Int.ofNat.inj heq_int
        exact hdisj_pref b1 hb1 (heq_b ▸ hb2)
  -- 4. Run markPath #1 (v → curBase) and #2 (w → curBase)
  set mp1 := forIn (m := Id) (List.range' 0 (n + 1)) (Array.replicate n false, p, v, (w : Int)) (fun _ s =>
    let bl := s.1; let pc := s.2.1; let x := s.2.2.1; let ch := s.2.2.2
    if base[x]! == curBase then pure (ForInStep.done (bl, pc, x, ch))
    else
      let mx := m[x]!.toNat
      let bl1 := (bl.set! base[x]! true).set! base[mx]! true
      let pc1 := pc.set! x ch
      pure (ForInStep.yield (bl1, pc1, pc1[mx]!.toNat, (mx : Int))))
  obtain ⟨hmp1_bl_sz, hmp1_p_sz, hmp1_bl, hmp1_p_out, hmp1_p_hd, hmp1_p_rv⟩ :=
    edMarkPath_spec hg hm hSv_ub hvsV base hinv.hbase_lt curBase hdstV_base hdlV_ne
      (Array.replicate n false) (by simp) p hinv.hp_sz (fun _ _ => rfl) (w : Int) (n + 1) (by omega)
  have hmp1_p_oddW : ∀ y ∈ oddVerts vsW, mp1.2.1[y]! = p[y]! := by
    intro y hy
    have hy_lt : y < n := (hvsW.mem_S y (mem_of_mem_oddVerts hy)).1
    have hy_dlW : y ∈ vsW.dropLast := (mem_dropLast_iff_even_or_odd hvsW y).mpr (Or.inr hy)
    have hy_nevV : y ∉ evenVerts vsV := fun h =>
      hdl_disj y ((mem_dropLast_iff_even_or_odd hvsV y).mpr (Or.inl h)) hy_dlW
    exact hmp1_p_out y hy_lt hy_nevV
  set mp2 := forIn (m := Id) (List.range' 0 (n + 1)) (mp1.1, mp1.2.1, w, (v : Int)) (fun _ s =>
    let bl := s.1; let pc := s.2.1; let x := s.2.2.1; let ch := s.2.2.2
    if base[x]! == curBase then pure (ForInStep.done (bl, pc, x, ch))
    else
      let mx := m[x]!.toNat
      let bl1 := (bl.set! base[x]! true).set! base[mx]! true
      let pc1 := pc.set! x ch
      pure (ForInStep.yield (bl1, pc1, pc1[mx]!.toNat, (mx : Int))))
  obtain ⟨hmp2_bl_sz, hmp2_p_sz, hmp2_bl, hmp2_p_out, hmp2_p_hd, hmp2_p_rv⟩ :=
    edMarkPath_spec hg hm hSw_ub hvsW base hinv.hbase_lt curBase hdstW_base hdlW_ne
      mp1.1 hmp1_bl_sz mp1.2.1 hmp1_p_sz hmp1_p_oddW (v : Int) (n + 1) (by omega)
  -- Characterize blossom = mp2.1
  have hbl_iff : ∀ z < n, mp2.1[z]! = true ↔
      (z ∈ prefV ∨ z ∈ prefW ∨ (∃ b ∈ prefV, z = m[b]!.toNat) ∨ (∃ b ∈ prefW, z = m[b]!.toNat)) := by
    intro z hz
    rw [hmp2_bl z hz, hmp1_bl z hz]
    have hrep : (Array.replicate n false)[z]! = false := by
      rw [getElem!_pos _ z (by simp [hz])]; simp
    simp only [hrep, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · rw [mem_dropLast_iff_even_or_odd hvsV] at hx
        rcases hx with he | ho
        · exact Or.inl (hevV x he)
        · rcases hodV x ho with h1 | ⟨b, hb, rfl⟩
          · exact Or.inl h1
          · rw [(hoddV_info b hb).2.2.2.2]; exact Or.inr (Or.inr (Or.inl ⟨b, hb, rfl⟩))
      · rw [mem_dropLast_iff_even_or_odd hvsW] at hx
        rcases hx with he | ho
        · exact Or.inr (Or.inl (hevW x he))
        · rcases hodW x ho with h1 | ⟨b, hb, rfl⟩
          · exact Or.inr (Or.inl h1)
          · rw [(hoddW_info b hb).2.2.2.2]; exact Or.inr (Or.inr (Or.inr ⟨b, hb, rfl⟩))
    · rintro (hzV | hzW | ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩)
      · left
        refine ⟨z, (mem_dropLast_iff_even_or_odd hvsV z).mpr (Or.inl (hprefV_cov z hzV).1),
          (hLv_mem z (mem_of_mem_takeWhile hzV)).2.1⟩
      · right
        refine ⟨z, (mem_dropLast_iff_even_or_odd hvsW z).mpr (Or.inl (hprefW_cov z hzW).1),
          (hLw_mem z (mem_of_mem_takeWhile hzW)).2.1⟩
      · left
        refine ⟨m[b]!.toNat, (mem_dropLast_iff_even_or_odd hvsV _).mpr (Or.inr (hprefV_cov b hb).2),
          (hoddV_info b hb).2.2.2.2⟩
      · right
        refine ⟨m[b]!.toNat, (mem_dropLast_iff_even_or_odd hvsW _).mpr (Or.inr (hprefW_cov b hb).2),
          (hoddW_info b hb).2.2.2.2⟩
  have hbl_cb_false : mp2.1[curBase]! = false := by
    rw [Bool.eq_false_iff, ne_eq, hbl_iff curBase hcb_info.1]
    rintro (h | h | ⟨b, hb, heq⟩ | ⟨b, hb, heq⟩)
    · exact hcb_not_prefV h
    · exact hcb_not_prefW h
    · have := (hoddV_info b hb).2.2.2.1; rw [← heq, hcb_info.2.2] at this; cases this
    · have := (hoddW_info b hb).2.2.2.1; rw [← heq, hcb_info.2.2] at this; cases this
  -- 5. Contract loop
  set cRes := forIn (m := Id) (List.range' 0 n) (base, used, q) (fun i s =>
    let b := s.1; let u := s.2.1; let qc := s.2.2
    if mp2.1[b[i]!]! then
      let b1 := b.set! i curBase
      if !u[i]! then pure (ForInStep.yield (b1, u.set! i true, qc.push i))
      else pure (ForInStep.yield (b1, u, qc))
    else pure (ForInStep.yield (b, u, qc)))
  obtain ⟨hb'_sz, hu'_sz, hb'_get, hu'_get, hqle, hqpref, hqnew, hqcov, hqnd⟩ :=
    edContract_spec mp2.1 hmp2_bl_sz base hinv.hbase_sz hinv.hbase_lt
      used hinv.hused_sz q hinv.hq_lt hinv.hq_nodup curBase
  -- Helper: mp2.1[base[i]!]! = true ↔ ...
  have hinBlos_iff : ∀ i < n, mp2.1[base[i]!]! = true ↔
      (base[i]! ∈ prefV ∨ base[i]! ∈ prefW ∨
       (∃ b ∈ prefV, i = m[b]!.toNat) ∨ (∃ b ∈ prefW, i = m[b]!.toNat)) := by
    intro i hi
    rw [hbl_iff base[i]! (hinv.hbase_lt i hi)]
    constructor
    · rintro (h | h | ⟨b, hb, heq⟩ | ⟨b, hb, heq⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · have hbi_u := hinv.hused_base i hi
        rw [heq, (hoddV_info b hb).2.2.2.1] at hbi_u
        have hsing := hinv.hnotused_sing i hi hbi_u
        rw [hsing] at heq; exact Or.inr (Or.inr (Or.inl ⟨b, hb, heq⟩))
      · have hbi_u := hinv.hused_base i hi
        rw [heq, (hoddW_info b hb).2.2.2.1] at hbi_u
        have hsing := hinv.hnotused_sing i hi hbi_u
        rw [hsing] at heq; exact Or.inr (Or.inr (Or.inr ⟨b, hb, heq⟩))
    · rintro (h | h | ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl ⟨b, hb, (hoddV_info b hb).2.2.2.2⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨b, hb, (hoddW_info b hb).2.2.2.2⟩))
  -- Check that base'[v] = curBase = base'[w]
  have hbv_cb : cRes.1[v]! = curBase := by
    rw [hb'_get v hv_lt]
    by_cases h : base[v]! = curBase
    · rw [h, hbl_cb_false]; simp
    · have hmem_pv : base[v]! ∈ prefV := by
        obtain ⟨tl, htl⟩ := hLv_ch.head_eq
        simp only [prefV, htl, List.takeWhile_cons]
        simp [h]
      rw [(hinBlos_iff v hv_lt).mpr (Or.inl hmem_pv)]; simp
  have hbw_cb : cRes.1[w]! = curBase := by
    rw [hb'_get w hw_lt]
    by_cases h : base[w]! = curBase
    · rw [h, hbl_cb_false]; simp
    · have hmem_pw : base[w]! ∈ prefW := by
        obtain ⟨tl, htl⟩ := hLw_ch.head_eq
        simp only [prefW, htl, List.takeWhile_cons]
        simp [h]
      rw [(hinBlos_iff w hw_lt).mpr (Or.inr (Or.inl hmem_pw))]; simp
  -- Helper: mp2.2.1 agrees with p outside evenVerts vsV ∪ evenVerts vsW
  have hp2_out : ∀ z < n, z ∉ evenVerts vsV → z ∉ evenVerts vsW → mp2.2.1[z]! = p[z]! := by
    intro z hz h1 h2
    rw [hmp2_p_out z hz h2, hmp1_p_out z hz h1]
  have hp2_on_evV : ∀ z < n, z ∈ evenVerts vsV → mp2.2.1[z]! = mp1.2.1[z]! := by
    intro z hz h1
    apply hmp2_p_out z hz
    intro h2
    exact hdl_disj z ((mem_dropLast_iff_even_or_odd hvsV z).mpr (Or.inl h1))
      ((mem_dropLast_iff_even_or_odd hvsW z).mpr (Or.inl h2))
  have hp2_bounds_ev : ∀ z < n, (z ∈ evenVerts vsV ∨ z ∈ evenVerts vsW) →
      0 ≤ mp2.2.1[z]! ∧ mp2.2.1[z]!.toNat < n ∧ blk[mp2.2.1[z]!.toNat]! = false := by
    -- Every modified p[z] is set to w, v, or some mx ∈ oddVerts vsV ∪ oddVerts vsW!
    have hmp_vals : ∀ {S0 : Nat → Prop} {u0 dst0 : Nat} {vs0 : List Nat},
        AltWalk n adj m p blk fU fV S0 u0 dst0 vs0 →
        (∀ x, S0 x → x < n ∧ blk[x]! = false) →
        ∀ (pX : Array Int) (c0 : Nat), c0 < n → blk[c0]! = false →
        (∀ u1 m1 rest1, vs0 = u1 :: m1 :: rest1 → pX[u1]! = (c0 : Int)) →
        (∀ (k a b c : Nat), vs0[2 * k]? = some a → vs0[2 * k + 1]? = some b → vs0[2 * k + 2]? = some c →
          2 * k + 2 < vs0.length - 1 → pX[c]! = (b : Int)) →
        ∀ z ∈ evenVerts vs0, 0 ≤ pX[z]! ∧ pX[z]!.toNat < n ∧ blk[pX[z]!.toNat]! = false := by
      intro S0 u0 dst0 vs0 hw0 hS0
      induction hw0 with
      | refl => intro _ _ _ _ _ _ z hz; simp [evenVerts] at hz
      | @step u0 dst0 rest0 hu0 hmu0 hmu0_in _ _ hrest0 _ _ ih =>
        intro pX c0 hc0_lt hc0_blk hhd hrv z hz
        simp only [evenVerts, List.mem_cons] at hz
        rcases hz with rfl | hz
        · rw [hhd z m[z]!.toNat rest0 rfl, Int.toNat_natCast]
          exact ⟨by omega, hc0_lt, hc0_blk⟩
        · have ⟨hmu0_lt, hmu0_blk⟩ := hS0 _ hmu0_in
          refine ih pX m[u0]!.toNat hmu0_lt hmu0_blk ?_ ?_ z hz
          · intro u1 m1 rest1 hreq
            exact hrv 0 u0 m[u0]!.toNat u1 rfl rfl (by rw [hreq]; rfl) (by rw [hreq]; simp)
          · intro k a b c ha hb hc hlt
            exact hrv (k + 1) a b c (by simpa [Nat.mul_add] using ha)
              (by simpa [Nat.mul_add] using hb) (by simpa [Nat.mul_add] using hc) (by simp; omega)
    intro z hz hmem
    rcases hmem with hv | hw
    · rw [hp2_on_evV z hz hv]
      exact hmp_vals hvsV hSv_ub mp1.2.1 w hw_lt (hinv.hused_unblk w hw_lt hw_used)
        hmp1_p_hd hmp1_p_rv z hv
    · exact hmp_vals hvsW hSw_ub mp2.2.1 v hv_lt (hinv.hused_unblk v hv_lt hv_used)
        hmp2_p_hd hmp2_p_rv z hw
  -- Helper: root is NOT in blossom
  have hbl_rt_false : mp2.1[root]! = false := by
    rw [Bool.eq_false_iff, ne_eq, hbl_iff root hroot_lt]
    rintro (h | h | ⟨b, hb, heq⟩ | ⟨b, hb, heq⟩)
    · exact baseAncChain_ne_root_of_takeWhile hLv_ch hcb_Lv h rfl
    · exact baseAncChain_ne_root_of_takeWhile hLw_ch hcb_Lw h rfl
    · have := (hoddV_info b hb).2.2.2.1; rw [← heq, hinv.hused_root] at this; cases this
    · have := (hoddW_info b hb).2.2.2.1; rw [← heq, hinv.hused_root] at this; cases this
  -- Build within-class AltWalks for the new merged blossom B_new = {x < n | cRes.1[x]! = curBase}
  have hwalk_new_cb : ∀ u < n, cRes.1[u]! = curBase →
      ∃ vs, AltWalk n adj m mp2.2.1 blk fU fV (fun x => x < n ∧ cRes.1[x]! = curBase) u curBase vs := by
    let Bnew : Nat → Prop := fun x => x < n ∧ cRes.1[x]! = curBase
    let Cbase : Nat → Prop := fun x => x < n ∧ base[x]! = curBase
    let Pset : Nat → Prop := fun x => x ∈ vsV.dropLast ∨ x ∈ vsW.dropLast
    have hC_sub : ∀ x, Cbase x → Bnew x := fun x ⟨hx_lt, hxb⟩ =>
      ⟨hx_lt, by rw [hb'_get x hx_lt, hxb, hbl_cb_false]; simp⟩
    have hP_sub : ∀ x, Pset x → Bnew x := by
      intro x hx
      rcases hx with hxv | hxw
      · have hx_lt : x < n := (hvsV.mem_S x (List.dropLast_subset vsV hxv)).1
        refine ⟨hx_lt, ?_⟩
        rw [hb'_get x hx_lt]
        have hblx : mp2.1[base[x]!]! = true := by
          rw [hmp2_bl _ (hinv.hbase_lt x hx_lt), hmp1_bl _ (hinv.hbase_lt x hx_lt)]
          simp [show ∃ y ∈ vsV.dropLast, base[y]! = base[x]! from ⟨x, hxv, rfl⟩]
        simp [hblx]
      · have hx_lt : x < n := (hvsW.mem_S x (List.dropLast_subset vsW hxw)).1
        refine ⟨hx_lt, ?_⟩
        rw [hb'_get x hx_lt]
        have hblx : mp2.1[base[x]!]! = true := by
          rw [hmp2_bl _ (hinv.hbase_lt x hx_lt)]
          simp [show ∃ y ∈ vsW.dropLast, base[y]! = base[x]! from ⟨x, hxw, rfl⟩]
        simp [hblx]
    -- 5a. Every x ∈ Cbase keeps its old walk inside Cbase
    have hwalk_C : ∀ x, Cbase x → ∃ wx, AltWalk n adj m mp2.2.1 blk fU fV Cbase x curBase wx := by
      intro x ⟨hx_lt, hxb⟩
      have hxu : used[x]! = true := by rw [hinv.hused_base x hx_lt, hxb, hcb_info.2.2]
      obtain ⟨wx, hwx⟩ := hinv.hwalk_in x hx_lt hxu
      rw [hxb] at hwx
      refine ⟨wx, hwx.mono_p_odd ?_⟩
      intro y hy
      have ⟨hy_lt, hyb⟩ := hwx.mem_S y (mem_of_mem_oddVerts hy)
      apply hp2_out y hy_lt
      · intro h; exact hcb_not_prefV (hyb ▸ hevV y h)
      · intro h; exact hcb_not_prefW (hyb ▸ hevW y h)
    -- 5b. Full forward walks from v → curBase and w → curBase in mp2.2.1
    obtain ⟨wDstV, hwDstV⟩ := hwalk_C dstV ⟨hdstV_lt, hdstV_base⟩
    obtain ⟨wDstW, hwDstW⟩ := hwalk_C dstW ⟨hdstW_lt, hdstW_base⟩
    have hndV := hvsV.nodup hg hm hSv_ub
    have hndW := hvsW.nodup hg hm hSw_ub
    have hvsV_p2 : AltWalk n adj m mp2.2.1 blk fU fV (fun z => z ∈ vsV.dropLast ∨ Cbase z) v dstV vsV := by
      have h1 := hvsV.tighten.mono_p_odd (p' := mp2.2.1) (fun y hy => by
        have hy_lt : y < n := (hvsV.mem_S y (mem_of_mem_oddVerts hy)).1
        have hy_dlV : y ∈ vsV.dropLast := (mem_dropLast_iff_even_or_odd hvsV y).mpr (Or.inr hy)
        exact hp2_out y hy_lt (fun h => evenVerts_disjoint_oddVerts hndV h hy)
          (fun h => hdl_disj y hy_dlV ((mem_dropLast_iff_even_or_odd hvsW y).mpr (Or.inl h))))
      exact h1.mono_S (fun z hz => by
        have hsp := List.dropLast_append_getLast hvsV.ne_nil
        rw [hvsV.getLast_eq] at hsp
        rw [← hsp, List.mem_append, List.mem_singleton] at hz
        rcases hz with h | rfl
        · exact Or.inl h
        · exact Or.inr ⟨hdstV_lt, hdstV_base⟩)
    have hvsW_p2 : AltWalk n adj m mp2.2.1 blk fU fV (fun z => z ∈ vsW.dropLast ∨ Cbase z) w dstW vsW := by
      have h1 := hvsW.tighten.mono_p_odd (p' := mp2.2.1) (fun y hy => by
        have hy_lt : y < n := (hvsW.mem_S y (mem_of_mem_oddVerts hy)).1
        have hy_dlW : y ∈ vsW.dropLast := (mem_dropLast_iff_even_or_odd hvsW y).mpr (Or.inr hy)
        exact hp2_out y hy_lt
          (fun h => hdl_disj y ((mem_dropLast_iff_even_or_odd hvsV y).mpr (Or.inl h)) hy_dlW)
          (fun h => evenVerts_disjoint_oddVerts hndW h hy))
      exact h1.mono_S (fun z hz => by
        have hsp := List.dropLast_append_getLast hvsW.ne_nil
        rw [hvsW.getLast_eq] at hsp
        rw [← hsp, List.mem_append, List.mem_singleton] at hz
        rcases hz with h | rfl
        · exact Or.inl h
        · exact Or.inr ⟨hdstW_lt, hdstW_base⟩)
    have hwalk_v_cb : AltWalk n adj m mp2.2.1 blk fU fV (fun z => z ∈ vsV.dropLast ∨ Cbase z)
        v curBase (vsV.dropLast ++ wDstV) :=
      hvsV_p2.append (hwDstV.mono_S (fun z hz => Or.inr hz))
        (fun x hx hmem => hdlV_ne x hx (hwDstV.mem_S x hmem).2)
    have hwalk_w_cb : AltWalk n adj m mp2.2.1 blk fU fV (fun z => z ∈ vsW.dropLast ∨ Cbase z)
        w curBase (vsW.dropLast ++ wDstW) :=
      hvsW_p2.append (hwDstW.mono_S (fun z hz => Or.inr hz))
        (fun x hx hmem => hdlW_ne x hx (hwDstW.mem_S x hmem).2)
    -- 5c. Walks from EVERY vertex in Pset to curBase staying inside Pset ∪ Cbase
    have hwalk_P : ∀ x, Pset x → ∃ wx, AltWalk n adj m mp2.2.1 blk fU fV (fun z => Pset z ∨ Cbase z) x curBase wx := by
      intro x hx
      rcases hx with hxv | hxw
      · rw [mem_dropLast_iff_even_or_odd hvsV] at hxv
        rcases hxv with hev | hod
        · obtain ⟨suf, hsuf, hsuf_od, hsuf_sub⟩ := hvsV.suffix_of_even hev
          have hsuf_p2 : AltWalk n adj m mp2.2.1 blk fU fV (fun z => Pset z ∨ Cbase z) x dstV suf := by
            have h1 := hsuf.mono_p_odd (p' := mp2.2.1) (fun y hy => by
              have hyV := hsuf_od y hy
              have hy_lt : y < n := (hvsV.mem_S y (mem_of_mem_oddVerts hyV)).1
              have hy_dlV : y ∈ vsV.dropLast := (mem_dropLast_iff_even_or_odd hvsV y).mpr (Or.inr hyV)
              exact hp2_out y hy_lt (fun h => evenVerts_disjoint_oddVerts hndV h hyV)
                (fun h => hdl_disj y hy_dlV ((mem_dropLast_iff_even_or_odd hvsW y).mpr (Or.inl h))))
            exact h1.mono_S (fun z hz => by
              have hsp := List.dropLast_append_getLast hvsV.ne_nil
              rw [hvsV.getLast_eq] at hsp
              rw [← hsp, List.mem_append, List.mem_singleton] at hz
              rcases hz with h | rfl
              · exact Or.inl (Or.inl h)
              · exact Or.inr ⟨hdstV_lt, hdstV_base⟩)
          have hdisj : ∀ z ∈ suf.dropLast, z ∉ wDstV := by
            intro z hz hmem
            have hz_suf : z ∈ suf := List.dropLast_subset suf hz
            have hzV : z ∈ vsV := hsuf_sub z hz_suf
            have hzb : base[z]! = curBase := (hwDstV.mem_S z hmem).2
            have hz_ne_dst : z ≠ dstV := by
              have hnd_suf := hsuf.nodup hg hm (fun a ha => hSv_ub a (hvsV.mem_S a ha))
              have hsp := List.dropLast_append_getLast hsuf.ne_nil
              rw [hsuf.getLast_eq] at hsp
              rw [← hsp, List.nodup_append] at hnd_suf
              intro heq; subst heq; exact hnd_suf.2.2 z hz z (by simp) rfl
            have hspV := List.dropLast_append_getLast hvsV.ne_nil
            rw [hvsV.getLast_eq] at hspV
            rw [← hspV, List.mem_append, List.mem_singleton] at hzV
            exact hdlV_ne z (hzV.resolve_right hz_ne_dst) hzb
          exact ⟨suf.dropLast ++ wDstV,
            hsuf_p2.append (hwDstV.mono_S (fun z hz => Or.inr hz)) hdisj⟩
        · -- x ∈ oddVerts vsV: reverse along vsV to w, then follow hwalk_w_cb!
          have hw_not_dlV : w ∉ vsV.dropLast := by
            intro hmem
            by_cases hbw_cb' : base[w]! = curBase
            · exact hdlV_ne w hmem hbw_cb'
            · have hw_dlW : w ∈ vsW.dropLast := by
                have hsp := List.dropLast_append_getLast hvsW.ne_nil
                rw [hvsW.getLast_eq] at hsp
                have hw_ne_dW : w ≠ dstW := fun h => hbw_cb' (h ▸ hdstW_base)
                have hmemW := hvsW.head_mem
                rw [← hsp, List.mem_append, List.mem_singleton] at hmemW
                exact hmemW.resolve_right hw_ne_dW
              exact hdl_disj w hmem hw_dlW
          have hrev_hd : ∀ u0 m0 rest, vsV = u0 :: m0 :: rest → mp2.2.1[u0]! = (w : Int) := by
            intro u0 m0 rest heq
            have hu0_ev : u0 ∈ evenVerts vsV := by rw [heq]; simp [evenVerts]
            have hu0_lt : u0 < n := (hvsV.mem_S u0 (by rw [heq]; simp)).1
            rw [hp2_on_evV u0 hu0_lt hu0_ev]
            exact hmp1_p_hd u0 m0 rest heq
          have hrev_rv : ∀ (k a b c : Nat), vsV[2 * k]? = some a → vsV[2 * k + 1]? = some b →
              vsV[2 * k + 2]? = some c → 2 * k + 2 < vsV.length - 1 → mp2.2.1[c]! = (b : Int) := by
            intro k a b c ha hb hc hlt
            have hc_ev : c ∈ evenVerts vsV := by
              have haux : ∀ (l : List Nat) (k : Nat) (c : Nat),
                  l[2 * k]? = some c → 2 * k < l.length - 1 → c ∈ evenVerts l := by
                intro l
                induction m0 : l.length using Nat.strong_induction_on generalizing l with
                | h m0 ihm =>
                  intro k c hget hlt0
                  rw [← m0] at hlt0
                  cases l with
                  | nil => simp at hlt0
                  | cons x1 l1 =>
                    cases l1 with
                    | nil => simp at hlt0
                    | cons x2 tl =>
                      cases k with
                      | zero => simp at hget; subst hget; simp [evenVerts]
                      | succ k' =>
                        simp only [evenVerts, List.mem_cons]
                        right
                        exact ihm tl.length (by simp at m0; omega) tl rfl k' c
                          (by simpa [Nat.mul_add] using hget) (by simp at hlt0; omega)
              exact haux vsV (k + 1) c (by simpa [Nat.mul_add] using hc) hlt
            have hc_lt : c < n := (hvsV.mem_S c (mem_of_mem_evenVerts hc_ev)).1
            rw [hp2_on_evV c hc_lt hc_ev]
            exact hmp1_p_rv k a b c ha hb hc hlt
          obtain ⟨rev, hrev, hrev_sub⟩ := hvsV.reverse_from_odd hg hm hSv_ub w hw_not_dlV
            (fun _ => hallow) hrev_hd hrev_rv x hod
          have hrev' : AltWalk n adj m mp2.2.1 blk fU fV (fun z => Pset z ∨ Cbase z) x w rev :=
            hrev.mono_S (fun z hz => by
              rcases hz with h | hzw
              · exact Or.inl (Or.inl h)
              · subst hzw
                by_cases hbw_cb' : base[z]! = curBase
                · exact Or.inr ⟨hw_lt, hbw_cb'⟩
                · have hw_dlW : z ∈ vsW.dropLast := by
                    have hsp := List.dropLast_append_getLast hvsW.ne_nil
                    rw [hvsW.getLast_eq] at hsp
                    have hw_ne_dW : z ≠ dstW := fun h => hbw_cb' (h ▸ hdstW_base)
                    have hmemW := hvsW.head_mem
                    rw [← hsp, List.mem_append, List.mem_singleton] at hmemW
                    exact hmemW.resolve_right hw_ne_dW
                  exact Or.inl (Or.inr hw_dlW))
          have hdisj : ∀ z ∈ rev.dropLast, z ∉ vsW.dropLast ++ wDstW := by
            intro z hz hmem
            have hzV : z ∈ vsV.dropLast := hrev_sub z hz
            rw [List.mem_append] at hmem
            rcases hmem with h1 | h2
            · exact hdl_disj z hzV h1
            · exact hdlV_ne z hzV (hwDstW.mem_S z h2).2
          exact ⟨rev.dropLast ++ (vsW.dropLast ++ wDstW),
            hrev'.append (hwalk_w_cb.mono_S (fun z hz => by
              rcases hz with h | h
              · exact Or.inl (Or.inr h)
              · exact Or.inr h)) hdisj⟩
      · -- Symmetric case: x ∈ vsW.dropLast
        rw [mem_dropLast_iff_even_or_odd hvsW] at hxw
        rcases hxw with hev | hod
        · obtain ⟨suf, hsuf, hsuf_od, hsuf_sub⟩ := hvsW.suffix_of_even hev
          have hsuf_p2 : AltWalk n adj m mp2.2.1 blk fU fV (fun z => Pset z ∨ Cbase z) x dstW suf := by
            have h1 := hsuf.mono_p_odd (p' := mp2.2.1) (fun y hy => by
              have hyW := hsuf_od y hy
              have hy_lt : y < n := (hvsW.mem_S y (mem_of_mem_oddVerts hyW)).1
              have hy_dlW : y ∈ vsW.dropLast := (mem_dropLast_iff_even_or_odd hvsW y).mpr (Or.inr hyW)
              exact hp2_out y hy_lt
                (fun h => hdl_disj y ((mem_dropLast_iff_even_or_odd hvsV y).mpr (Or.inl h)) hy_dlW)
                (fun h => evenVerts_disjoint_oddVerts hndW h hyW))
            exact h1.mono_S (fun z hz => by
              have hsp := List.dropLast_append_getLast hvsW.ne_nil
              rw [hvsW.getLast_eq] at hsp
              rw [← hsp, List.mem_append, List.mem_singleton] at hz
              rcases hz with h | rfl
              · exact Or.inl (Or.inr h)
              · exact Or.inr ⟨hdstW_lt, hdstW_base⟩)
          have hdisj : ∀ z ∈ suf.dropLast, z ∉ wDstW := by
            intro z hz hmem
            have hz_suf : z ∈ suf := List.dropLast_subset suf hz
            have hzW : z ∈ vsW := hsuf_sub z hz_suf
            have hzb : base[z]! = curBase := (hwDstW.mem_S z hmem).2
            have hz_ne_dst : z ≠ dstW := by
              have hnd_suf := hsuf.nodup hg hm (fun a ha => hSw_ub a (hvsW.mem_S a ha))
              have hsp := List.dropLast_append_getLast hsuf.ne_nil
              rw [hsuf.getLast_eq] at hsp
              rw [← hsp, List.nodup_append] at hnd_suf
              intro heq; subst heq; exact hnd_suf.2.2 z hz z (by simp) rfl
            have hspW := List.dropLast_append_getLast hvsW.ne_nil
            rw [hvsW.getLast_eq] at hspW
            rw [← hspW, List.mem_append, List.mem_singleton] at hzW
            exact hdlW_ne z (hzW.resolve_right hz_ne_dst) hzb
          exact ⟨suf.dropLast ++ wDstW,
            hsuf_p2.append (hwDstW.mono_S (fun z hz => Or.inr hz)) hdisj⟩
        · have hv_not_dlW : v ∉ vsW.dropLast := by
            intro hmem
            by_cases hbv_cb' : base[v]! = curBase
            · exact hdlW_ne v hmem hbv_cb'
            · have hv_dlV : v ∈ vsV.dropLast := by
                have hsp := List.dropLast_append_getLast hvsV.ne_nil
                rw [hvsV.getLast_eq] at hsp
                have hv_ne_dV : v ≠ dstV := fun h => hbv_cb' (h ▸ hdstV_base)
                have hmemV := hvsV.head_mem
                rw [← hsp, List.mem_append, List.mem_singleton] at hmemV
                exact hmemV.resolve_right hv_ne_dV
              exact hdl_disj v hv_dlV hmem
          obtain ⟨rev, hrev, hrev_sub⟩ := hvsW.reverse_from_odd hg hm hSw_ub v hv_not_dlW
            (fun _ => hallow.symm hg) hmp2_p_hd hmp2_p_rv x hod
          have hrev' : AltWalk n adj m mp2.2.1 blk fU fV (fun z => Pset z ∨ Cbase z) x v rev :=
            hrev.mono_S (fun z hz => by
              rcases hz with h | rfl
              · exact Or.inl (Or.inr h)
              · by_cases hbv_cb' : base[z]! = curBase
                · exact Or.inr ⟨hv_lt, hbv_cb'⟩
                · have hv_dlV : z ∈ vsV.dropLast := by
                    have hsp := List.dropLast_append_getLast hvsV.ne_nil
                    rw [hvsV.getLast_eq] at hsp
                    have hv_ne_dV : z ≠ dstV := fun h => hbv_cb' (h ▸ hdstV_base)
                    have hmemV := hvsV.head_mem
                    rw [← hsp, List.mem_append, List.mem_singleton] at hmemV
                    exact hmemV.resolve_right hv_ne_dV
                  exact Or.inl (Or.inl hv_dlV))
          have hdisj : ∀ z ∈ rev.dropLast, z ∉ vsV.dropLast ++ wDstV := by
            intro z hz hmem
            have hzW : z ∈ vsW.dropLast := hrev_sub z hz
            rw [List.mem_append] at hmem
            rcases hmem with h1 | h2
            · exact hdl_disj z h1 hzW
            · exact hdlW_ne z hzW (hwDstV.mem_S z h2).2
          exact ⟨rev.dropLast ++ (vsV.dropLast ++ wDstV),
            hrev'.append (hwalk_v_cb.mono_S (fun z hz => by
              rcases hz with h | h
              · exact Or.inl (Or.inl h)
              · exact Or.inr h)) hdisj⟩
    -- 5d. Finally, construct walk from ANY u ∈ Bnew to curBase!
    intro u hu_lt hu_cb
    rw [hb'_get u hu_lt] at hu_cb
    by_cases hblu : mp2.1[base[u]!]! = true
    · have hu_in := (hinBlos_iff u hu_lt).mp hblu
      rcases hu_in with huV | huW | ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
      · -- u ∈ B(base[u]) with base[u] ∈ prefV: reroute old walk u → base[u]!
        have hb_i := hLv_mem base[u]! (mem_of_mem_takeWhile huV)
        have hu_used : used[u]! = true := by rw [hinv.hused_base u hu_lt, hb_i.2.2]
        obtain ⟨ws, hws⟩ := hinv.hwalk_in u hu_lt hu_used
        have hP_cl : ∀ x, (x < n ∧ base[x]! = base[u]!) → ¬ Pset x → 0 ≤ m[x]! → ¬ Pset m[x]!.toNat := by
          intro x ⟨hx_lt, hxb⟩ hnot hmx hPm
          have hback : m[m[x]!.toNat]! = (x : Int) := by
            rcases hm.2 x hx_lt (hinv.hused_unblk x hx_lt (by rw [hinv.hused_base x hx_lt, hxb, hb_i.2.2])) with hneg | ⟨_, _, hbck⟩
            · omega
            · exact hbck
          rcases hPm with h1 | h2
          · have hcl := hvsV.match_closed_dropLast hm hSv_ub
            rw [mem_dropLast_iff_even_or_odd hvsV] at h1
            apply hnot; left; rw [mem_dropLast_iff_even_or_odd hvsV]
            rcases h1 with he | ho
            · have ⟨_, h2'⟩ := hcl.1 _ he; rw [hback, Int.toNat_natCast] at h2'; exact Or.inr h2'
            · have ⟨_, h2'⟩ := hcl.2 _ ho; rw [hback, Int.toNat_natCast] at h2'; exact Or.inl h2'
          · have hcl := hvsW.match_closed_dropLast hm hSw_ub
            rw [mem_dropLast_iff_even_or_odd hvsW] at h2
            apply hnot; right; rw [mem_dropLast_iff_even_or_odd hvsW]
            rcases h2 with he | ho
            · have ⟨_, h2'⟩ := hcl.1 _ he; rw [hback, Int.toNat_natCast] at h2'; exact Or.inr h2'
            · have ⟨_, h2'⟩ := hcl.2 _ ho; rw [hback, Int.toNat_natCast] at h2'; exact Or.inl h2'
        have hdst_P : Pset base[u]! :=
          Or.inl ((mem_dropLast_iff_even_or_odd hvsV _).mpr (Or.inl (hprefV_cov _ huV).1))
        obtain ⟨vs', hvs'⟩ := hws.reroute hm (fun x ⟨hx_lt, hxb⟩ =>
          ⟨hx_lt, hinv.hused_unblk x hx_lt (by rw [hinv.hused_base x hx_lt, hxb, hb_i.2.2])⟩)
          Pset Cbase curBase hP_cl
          (fun x ⟨hx_lt, _⟩ hnot => hp2_out x hx_lt
            (fun h => hnot (Or.inl ((mem_dropLast_iff_even_or_odd hvsV x).mpr (Or.inl h))))
            (fun h => hnot (Or.inr ((mem_dropLast_iff_even_or_odd hvsW x).mpr (Or.inl h)))))
          hwalk_P (hwalk_P _ hdst_P)
          (fun x ⟨_, hxb⟩ _ hCb => hcb_not_prefV (hCb.2 ▸ hxb ▸ huV))
        exact ⟨vs', hvs'.mono_S (fun z hz => by
          rcases hz with h1 | h2 | h3
          · have ⟨hz_lt, hzb⟩ := hws.mem_S z h1
            exact ⟨hz_lt, by rw [hb'_get z hz_lt, hzb, (hbl_iff _ hb_i.1).mpr (Or.inl huV)]; simp⟩
          · exact hP_sub z h2
          · exact hC_sub z h3)⟩
      · -- u ∈ B(base[u]) with base[u] ∈ prefW: reroute old walk u → base[u]!
        have hb_i := hLw_mem base[u]! (mem_of_mem_takeWhile huW)
        have hu_used : used[u]! = true := by rw [hinv.hused_base u hu_lt, hb_i.2.2]
        obtain ⟨ws, hws⟩ := hinv.hwalk_in u hu_lt hu_used
        have hP_cl : ∀ x, (x < n ∧ base[x]! = base[u]!) → ¬ Pset x → 0 ≤ m[x]! → ¬ Pset m[x]!.toNat := by
          intro x ⟨hx_lt, hxb⟩ hnot hmx hPm
          have hback : m[m[x]!.toNat]! = (x : Int) := by
            rcases hm.2 x hx_lt (hinv.hused_unblk x hx_lt (by rw [hinv.hused_base x hx_lt, hxb, hb_i.2.2])) with hneg | ⟨_, _, hbck⟩
            · omega
            · exact hbck
          rcases hPm with h1 | h2
          · have hcl := hvsV.match_closed_dropLast hm hSv_ub
            rw [mem_dropLast_iff_even_or_odd hvsV] at h1
            apply hnot; left; rw [mem_dropLast_iff_even_or_odd hvsV]
            rcases h1 with he | ho
            · have ⟨_, h2'⟩ := hcl.1 _ he; rw [hback, Int.toNat_natCast] at h2'; exact Or.inr h2'
            · have ⟨_, h2'⟩ := hcl.2 _ ho; rw [hback, Int.toNat_natCast] at h2'; exact Or.inl h2'
          · have hcl := hvsW.match_closed_dropLast hm hSw_ub
            rw [mem_dropLast_iff_even_or_odd hvsW] at h2
            apply hnot; right; rw [mem_dropLast_iff_even_or_odd hvsW]
            rcases h2 with he | ho
            · have ⟨_, h2'⟩ := hcl.1 _ he; rw [hback, Int.toNat_natCast] at h2'; exact Or.inr h2'
            · have ⟨_, h2'⟩ := hcl.2 _ ho; rw [hback, Int.toNat_natCast] at h2'; exact Or.inl h2'
        have hdst_P : Pset base[u]! :=
          Or.inr ((mem_dropLast_iff_even_or_odd hvsW _).mpr (Or.inl (hprefW_cov _ huW).1))
        obtain ⟨vs', hvs'⟩ := hws.reroute hm (fun x ⟨hx_lt, hxb⟩ =>
          ⟨hx_lt, hinv.hused_unblk x hx_lt (by rw [hinv.hused_base x hx_lt, hxb, hb_i.2.2])⟩)
          Pset Cbase curBase hP_cl
          (fun x ⟨hx_lt, _⟩ hnot => hp2_out x hx_lt
            (fun h => hnot (Or.inl ((mem_dropLast_iff_even_or_odd hvsV x).mpr (Or.inl h))))
            (fun h => hnot (Or.inr ((mem_dropLast_iff_even_or_odd hvsW x).mpr (Or.inl h)))))
          hwalk_P (hwalk_P _ hdst_P)
          (fun x ⟨_, hxb⟩ _ hCb => hcb_not_prefW (hCb.2 ▸ hxb ▸ huW))
        exact ⟨vs', hvs'.mono_S (fun z hz => by
          rcases hz with h1 | h2 | h3
          · have ⟨hz_lt, hzb⟩ := hws.mem_S z h1
            exact ⟨hz_lt, by rw [hb'_get z hz_lt, hzb, (hbl_iff _ hb_i.1).mpr (Or.inr (Or.inl huW))]; simp⟩
          · exact hP_sub z h2
          · exact hC_sub z h3)⟩
      · -- u = m[b] for b ∈ prefV: already in Pset!
        obtain ⟨wx, hwx⟩ := hwalk_P m[b]!.toNat
          (Or.inl ((mem_dropLast_iff_even_or_odd hvsV _).mpr (Or.inr (hprefV_cov b hb).2)))
        exact ⟨wx, hwx.mono_S (fun z hz => hz.elim (hP_sub z) (hC_sub z))⟩
      · -- u = m[b] for b ∈ prefW: already in Pset!
        obtain ⟨wx, hwx⟩ := hwalk_P m[b]!.toNat
          (Or.inr ((mem_dropLast_iff_even_or_odd hvsW _).mpr (Or.inr (hprefW_cov b hb).2)))
        exact ⟨wx, hwx.mono_S (fun z hz => hz.elim (hP_sub z) (hC_sub z))⟩
    · have hblf : mp2.1[base[u]!]! = false := Bool.eq_false_iff.mpr hblu
      rw [hblf] at hu_cb; simp only [Bool.false_eq_true, ↓reduceIte] at hu_cb
      obtain ⟨wx, hwx⟩ := hwalk_C u ⟨hu_lt, hu_cb⟩
      exact ⟨wx, hwx.mono_S (fun z hz => hC_sub z hz)⟩
  -- 6. Assemble all fields of EdmondsInv!
  change EdmondsInv n adj m root blk fU fV mp2.2.1 cRes.1 cRes.2.1 cRes.2.2 qh ∧
    cRes.1[v]! = cRes.1[w]!
  refine ⟨?_, by rw [hbv_cb, hbw_cb]⟩
  refine
    { hp_sz := hmp2_p_sz
      hbase_sz := hb'_sz
      hused_sz := hu'_sz
      hbase_lt := fun i hi => by
        rw [hb'_get i hi]; split_ifs
        · exact hcb_info.1
        · exact hinv.hbase_lt i hi
      hbase_idem := fun i hi => by
        rw [hb'_get i hi]
        by_cases h : mp2.1[base[i]!]! = true
        · simp only [h, ↓reduceIte]
          rw [hb'_get curBase hcb_info.1, hcb_info.2.1, hbl_cb_false]; simp
        · have hf : mp2.1[base[i]!]! = false := Bool.eq_false_iff.mpr h
          simp only [hf, Bool.false_eq_true, ↓reduceIte]
          rw [hb'_get base[i]! (hinv.hbase_lt i hi), hinv.hbase_idem i hi, hf]; simp
      hbase_root := by
        rw [hb'_get root hroot_lt, hinv.hbase_root, hbl_rt_false]; simp
      hused_root := by
        rw [hu'_get root hroot_lt]; split_ifs <;> [rfl; exact hinv.hused_root]
      hused_unblk := fun i hi hui => by
        rw [hu'_get i hi] at hui
        by_cases h : mp2.1[base[i]!]! = true
        · rcases (hinBlos_iff i hi).mp h with h1 | h2 | ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
          · exact hinv.hused_unblk i hi (by rw [hinv.hused_base i hi, (hLv_mem _ (mem_of_mem_takeWhile h1)).2.2])
          · exact hinv.hused_unblk i hi (by rw [hinv.hused_base i hi, (hLw_mem _ (mem_of_mem_takeWhile h2)).2.2])
          · exact hinv.hp_unblk _ hi (hoddV_info b hb).2.2.1
          · exact hinv.hp_unblk _ hi (hoddW_info b hb).2.2.1
        · have hf : mp2.1[base[i]!]! = false := Bool.eq_false_iff.mpr h
          rw [hf] at hui; simp only [Bool.false_eq_true, ↓reduceIte] at hui
          exact hinv.hused_unblk i hi hui
      hused_base := fun i hi => by
        rw [hu'_get i hi, hb'_get i hi]
        by_cases h : mp2.1[base[i]!]! = true
        · simp only [h, ↓reduceIte]
          rw [hu'_get curBase hcb_info.1, hcb_info.2.1, hbl_cb_false]; simp [hcb_info.2.2]
        · have hf : mp2.1[base[i]!]! = false := Bool.eq_false_iff.mpr h
          simp only [hf, Bool.false_eq_true, ↓reduceIte]
          rw [hu'_get base[i]! (hinv.hbase_lt i hi), hinv.hbase_idem i hi, hf]
          simp [hinv.hused_base i hi]
      hnotused_sing := fun i hi hui => by
        rw [hu'_get i hi] at hui
        by_cases h : mp2.1[base[i]!]! = true
        · simp [h] at hui
        · have hf : mp2.1[base[i]!]! = false := Bool.eq_false_iff.mpr h
          rw [hf] at hui; simp only [Bool.false_eq_true, ↓reduceIte] at hui
          rw [hb'_get i hi, hf]; simp [hinv.hnotused_sing i hi hui]
      hp_bounds := fun i hi => by
        by_cases h : i ∈ evenVerts vsV ∨ i ∈ evenVerts vsW
        · exact Or.inr (hp2_bounds_ev i hi h)
        · push Not at h
          rw [hp2_out i hi h.1 h.2]; exact hinv.hp_bounds i hi
      hp_unblk := fun i hi hne => by
        by_cases h : i ∈ evenVerts vsV ∨ i ∈ evenVerts vsW
        · rcases h with h1 | h2
          · exact (hSv_ub i (hvsV.mem_S i (mem_of_mem_evenVerts h1))).2
          · exact (hSw_ub i (hvsW.mem_S i (mem_of_mem_evenVerts h2))).2
        · push Not at h
          rw [hp2_out i hi h.1 h.2] at hne; exact hinv.hp_unblk i hi hne
      hused_iff := fun x hx hbx => by
        rw [hu'_get x hx]
        by_cases h : mp2.1[base[x]!]! = true
        · simp only [h, ↓reduceIte, true_iff]
          by_cases hu_old : used[x]! = true
          · rcases (hinv.hused_iff x hx hbx).mp hu_old with rfl | ⟨hmne, hpne⟩
            · exact Or.inl rfl
            · right; refine ⟨hmne, ?_⟩
              have hmx_lt : m[x]!.toNat < n := by
                rcases hm.2 x hx hbx with hneg | ⟨_, ha, _⟩
                · exact absurd hneg hmne
                · exact ha.2.1
              by_cases hmx_ev : m[x]!.toNat ∈ evenVerts vsV ∨ m[x]!.toNat ∈ evenVerts vsW
              · have := (hp2_bounds_ev _ hmx_lt hmx_ev).1; omega
              · push Not at hmx_ev
                rw [hp2_out _ hmx_lt hmx_ev.1 hmx_ev.2]; exact hpne
          · have hu_f : used[x]! = false := Bool.eq_false_iff.mpr hu_old
            rcases (hinBlos_iff x hx).mp h with h1 | h2 | ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
            · have := hinv.hused_base x hx
              rw [hu_f, (hLv_mem _ (mem_of_mem_takeWhile h1)).2.2] at this; cases this
            · have := hinv.hused_base x hx
              rw [hu_f, (hLw_mem _ (mem_of_mem_takeWhile h2)).2.2] at this; cases this
            · have hb_i := hLv_mem b (mem_of_mem_takeWhile hb)
              have hodd := hoddV_info b hb
              have hback : m[m[b]!.toNat]! = (b : Int) := by
                rcases hm.2 b hb_i.1 (hinv.hused_unblk b hb_i.1 hb_i.2.2) with hneg | ⟨_, _, hbck⟩
                · omega
                · exact hbck
              right; refine ⟨by rw [hback]; omega, ?_⟩
              rw [hback, Int.toNat_natCast]
              have := (hp2_bounds_ev b hb_i.1 (Or.inl (hprefV_cov b hb).1)).1; omega
            · have hb_i := hLw_mem b (mem_of_mem_takeWhile hb)
              have hodd := hoddW_info b hb
              have hback : m[m[b]!.toNat]! = (b : Int) := by
                rcases hm.2 b hb_i.1 (hinv.hused_unblk b hb_i.1 hb_i.2.2) with hneg | ⟨_, _, hbck⟩
                · omega
                · exact hbck
              right; refine ⟨by rw [hback]; omega, ?_⟩
              rw [hback, Int.toNat_natCast]
              have := (hp2_bounds_ev b hb_i.1 (Or.inr (hprefW_cov b hb).1)).1; omega
        · have hf : mp2.1[base[x]!]! = false := Bool.eq_false_iff.mpr h
          simp only [hf, Bool.false_eq_true, ↓reduceIte]
          rw [hinv.hused_iff x hx hbx]
          have hmx_not_ev : m[x]! ≠ -1 → m[x]!.toNat ∉ evenVerts vsV ∧ m[x]!.toNat ∉ evenVerts vsW := by
            intro hmne
            rcases hm.2 x hx hbx with hneg | ⟨hnn, ha, hback⟩
            · exact absurd hneg hmne
            · constructor
              · intro hev
                have ⟨_, hod⟩ := (hvsV.match_closed_dropLast hm hSv_ub).1 _ hev
                rw [hback, Int.toNat_natCast] at hod
                have hblx : mp2.1[base[x]!]! = true := by
                  rw [hmp2_bl _ (hinv.hbase_lt x hx), hmp1_bl _ (hinv.hbase_lt x hx)]
                  simp [show ∃ y ∈ vsV.dropLast, base[y]! = base[x]! from
                    ⟨x, (mem_dropLast_iff_even_or_odd hvsV x).mpr (Or.inr hod), rfl⟩]
                rw [hf] at hblx; cases hblx
              · intro hev
                have ⟨_, hod⟩ := (hvsW.match_closed_dropLast hm hSw_ub).1 _ hev
                rw [hback, Int.toNat_natCast] at hod
                have hblx : mp2.1[base[x]!]! = true := by
                  rw [hmp2_bl _ (hinv.hbase_lt x hx)]
                  simp [show ∃ y ∈ vsW.dropLast, base[y]! = base[x]! from
                    ⟨x, (mem_dropLast_iff_even_or_odd hvsW x).mpr (Or.inr hod), rfl⟩]
                rw [hf] at hblx; cases hblx
          constructor
          · rintro (rfl | ⟨hmne, hpne⟩)
            · exact Or.inl rfl
            · right; refine ⟨hmne, ?_⟩
              have hmx_lt : m[x]!.toNat < n := by
                rcases hm.2 x hx hbx with hneg | ⟨_, ha, _⟩
                · exact absurd hneg hmne
                · exact ha.2.1
              have ⟨h1, h2⟩ := hmx_not_ev hmne
              rw [hp2_out _ hmx_lt h1 h2]; exact hpne
          · rintro (rfl | ⟨hmne, hpne⟩)
            · exact Or.inl rfl
            · right; refine ⟨hmne, ?_⟩
              have hmx_lt : m[x]!.toNat < n := by
                rcases hm.2 x hx hbx with hneg | ⟨_, ha, _⟩
                · exact absurd hneg hmne
                · exact ha.2.1
              have ⟨h1, h2⟩ := hmx_not_ev hmne
              rw [hp2_out _ hmx_lt h1 h2] at hpne; exact hpne
      hqh_le := Nat.le_trans hinv.hqh_le hqle
      hq_lt := fun j hj => by
        by_cases hlt : j < q.size
        · rw [hqpref j hlt]
          obtain ⟨a, b⟩ := hinv.hq_lt j hlt
          refine ⟨a, ?_⟩
          rw [hu'_get _ a]; split_ifs <;> [rfl; exact b]
        · obtain ⟨a, b, _⟩ := hqnew j (by omega) hj
          refine ⟨a, ?_⟩
          rw [hu'_get _ a, b]; simp
      hq_nodup := hqnd
      hq_mem := fun i hi hui => by
        rw [hu'_get i hi] at hui
        by_cases hu_old : used[i]! = true
        · obtain ⟨j, hj, hqj⟩ := hinv.hq_mem i hi hu_old
          exact ⟨j, Nat.lt_of_lt_of_le hj hqle, by rw [hqpref j hj, hqj]⟩
        · have hu_f : used[i]! = false := Bool.eq_false_iff.mpr hu_old
          have hbli : mp2.1[base[i]!]! = true := by
            by_contra hn; rw [Bool.eq_false_iff.mpr hn] at hui; simp [hu_f] at hui
          obtain ⟨j, _, hj2, hj3⟩ := hqcov i hi hbli hu_f
          exact ⟨j, hj2, hj3⟩
      hclass_match := fun i hi hui hne => by
        rw [hb'_get i hi] at hne ⊢
        by_cases h : mp2.1[base[i]!]! = true
        · simp only [h, ↓reduceIte] at hne ⊢
          rcases (hinBlos_iff i hi).mp h with h1 | h2 | ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
          · -- i ∈ B(base[i]) with base[i] ∈ prefV
            have hb_i := hLv_mem base[i]! (mem_of_mem_takeWhile h1)
            have hi_u : used[i]! = true := by rw [hinv.hused_base i hi, hb_i.2.2]
            by_cases hib : i = base[i]!
            · have hb_ne_rt := baseAncChain_ne_root_of_takeWhile hLv_ch hcb_Lv h1
              have hodd := hoddV_info base[i]! h1
              rw [hib]
              refine ⟨hodd.1, ?_, ?_⟩
              · rw [hb'_get _ hodd.2.1, (hinBlos_iff _ hodd.2.1).mpr (Or.inr (Or.inr (Or.inl ⟨base[i]!, h1, rfl⟩)))]; simp
              · intro heq; rw [heq, hcb_info.2.2] at hodd; exact absurd hodd.2.2.2.1 (by decide)
            · obtain ⟨hnn, hmb, _⟩ := hinv.hclass_match i hi hi_u hib
              have hmi_lt : m[i]!.toNat < n := by
                rcases hm.2 i hi (hinv.hused_unblk i hi hi_u) with hneg | ⟨_, ha, _⟩
                · omega
                · exact ha.2.1
              refine ⟨hnn, ?_, ?_⟩
              · rw [hb'_get _ hmi_lt, hmb, h]; simp
              · intro heq; rw [heq, hcb_info.2.1] at hmb; exact hcb_not_prefV (hmb ▸ h1)
          · -- i ∈ B(base[i]) with base[i] ∈ prefW
            have hb_i := hLw_mem base[i]! (mem_of_mem_takeWhile h2)
            have hi_u : used[i]! = true := by rw [hinv.hused_base i hi, hb_i.2.2]
            by_cases hib : i = base[i]!
            · have hodd := hoddW_info base[i]! h2
              rw [hib]
              refine ⟨hodd.1, ?_, ?_⟩
              · rw [hb'_get _ hodd.2.1, (hinBlos_iff _ hodd.2.1).mpr (Or.inr (Or.inr (Or.inr ⟨base[i]!, h2, rfl⟩)))]; simp
              · intro heq; rw [heq, hcb_info.2.2] at hodd; exact absurd hodd.2.2.2.1 (by decide)
            · obtain ⟨hnn, hmb, _⟩ := hinv.hclass_match i hi hi_u hib
              have hmi_lt : m[i]!.toNat < n := by
                rcases hm.2 i hi (hinv.hused_unblk i hi hi_u) with hneg | ⟨_, ha, _⟩
                · omega
                · exact ha.2.1
              refine ⟨hnn, ?_, ?_⟩
              · rw [hb'_get _ hmi_lt, hmb, h]; simp
              · intro heq; rw [heq, hcb_info.2.1] at hmb; exact hcb_not_prefW (hmb ▸ h2)
          · -- i = m[b] for b ∈ prefV
            have hb_i := hLv_mem b (mem_of_mem_takeWhile hb)
            have hodd := hoddV_info b hb
            have hback : m[m[b]!.toNat]! = (b : Int) := by
              rcases hm.2 b hb_i.1 (hinv.hused_unblk b hb_i.1 hb_i.2.2) with hneg | ⟨_, _, hbck⟩
              · omega
              · exact hbck
            refine ⟨by rw [hback]; omega, ?_, ?_⟩
            · rw [hback, Int.toNat_natCast, hb'_get b hb_i.1,
                (hinBlos_iff b hb_i.1).mpr (Or.inl (by rw [hb_i.2.1]; exact hb))]; simp
            · rw [hback, Int.toNat_natCast]; intro heq; exact hcb_not_prefV (heq ▸ hb)
          · -- i = m[b] for b ∈ prefW
            have hb_i := hLw_mem b (mem_of_mem_takeWhile hb)
            have hodd := hoddW_info b hb
            have hback : m[m[b]!.toNat]! = (b : Int) := by
              rcases hm.2 b hb_i.1 (hinv.hused_unblk b hb_i.1 hb_i.2.2) with hneg | ⟨_, _, hbck⟩
              · omega
              · exact hbck
            refine ⟨by rw [hback]; omega, ?_, ?_⟩
            · rw [hback, Int.toNat_natCast, hb'_get b hb_i.1,
                (hinBlos_iff b hb_i.1).mpr (Or.inr (Or.inl (by rw [hb_i.2.1]; exact hb)))]; simp
            · rw [hback, Int.toNat_natCast]; intro heq; exact hcb_not_prefW (heq ▸ hb)
        · have hf : mp2.1[base[i]!]! = false := Bool.eq_false_iff.mpr h
          simp only [hf, Bool.false_eq_true, ↓reduceIte] at hne ⊢
          rw [hu'_get i hi, hf] at hui; simp only [Bool.false_eq_true, ↓reduceIte] at hui
          obtain ⟨hnn, hmb, hmne⟩ := hinv.hclass_match i hi hui hne
          have hmi_lt : m[i]!.toNat < n := by
            rcases hm.2 i hi (hinv.hused_unblk i hi hui) with hneg | ⟨_, ha, _⟩
            · omega
            · exact ha.2.1
          refine ⟨hnn, ?_, hmne⟩
          rw [hb'_get _ hmi_lt, hmb, hf]; simp
      heven_exit := fun b hb hbb hub hne => by
        rw [hb'_get b hb] at hbb
        rw [hu'_get b hb] at hub
        have hblb : mp2.1[base[b]!]! = false := by
          by_contra htr
          have ht : mp2.1[base[b]!]! = true := Bool.eq_true_of_not_eq_false htr
          simp only [ht, ↓reduceIte] at hbb
          subst hbb; rw [hcb_info.2.1, hbl_cb_false] at ht; cases ht
        simp only [hblb, Bool.false_eq_true, ↓reduceIte] at hbb hub
        obtain ⟨hmb, hpne, hnu⟩ := hinv.heven_exit b hb hbb hub hne
        have hmb_lt : m[b]!.toNat < n := by
          rcases hm.2 b hb (hinv.hused_unblk b hb hub) with hneg | ⟨_, ha, _⟩
          · omega
          · exact ha.2.1
        have hmb_nbl : mp2.1[base[m[b]!.toNat]!]! = false := by
          rw [Bool.eq_false_iff, ne_eq, hinBlos_iff _ hmb_lt]
          rintro (h1 | h2 | ⟨b', hb', heq⟩ | ⟨b', hb', heq⟩)
          · have := hinv.hused_base _ hmb_lt
            rw [hnu, (hLv_mem _ (mem_of_mem_takeWhile h1)).2.2] at this; cases this
          · have := hinv.hused_base _ hmb_lt
            rw [hnu, (hLw_mem _ (mem_of_mem_takeWhile h2)).2.2] at this; cases this
          · have hb'_i := hLv_mem b' (mem_of_mem_takeWhile hb')
            have hb'_ne_rt := baseAncChain_ne_root_of_takeWhile hLv_ch hcb_Lv hb'
            have hmb'_nn : 0 ≤ m[b']! := (hinv.heven_exit b' hb'_i.1 hb'_i.2.1 hb'_i.2.2 hb'_ne_rt).1
            have hb_back : m[m[b]!.toNat]! = (b : Int) := by
              rcases hm.2 b hb (hinv.hused_unblk b hb hub) with hneg | ⟨_, _, hbck⟩
              · omega
              · exact hbck
            have hb'_back : m[m[b']!.toNat]! = (b' : Int) := by
              rcases hm.2 b' hb'_i.1 (hinv.hused_unblk b' hb'_i.1 hb'_i.2.2) with hneg | ⟨_, _, hbck⟩
              · omega
              · exact hbck
            have heq_b : b = b' := by
              have hcast : (b : Int) = (b' : Int) := by rw [← hb_back, heq, hb'_back]
              omega
            subst heq_b
            have : mp2.1[base[b]!]! = true := (hinBlos_iff b hb).mpr (Or.inl (by rw [hbb]; exact hb'))
            rw [hblb] at this; cases this
          · have hb'_i := hLw_mem b' (mem_of_mem_takeWhile hb')
            have hb'_ne_rt := baseAncChain_ne_root_of_takeWhile hLw_ch hcb_Lw hb'
            have hmb'_nn : 0 ≤ m[b']! := (hinv.heven_exit b' hb'_i.1 hb'_i.2.1 hb'_i.2.2 hb'_ne_rt).1
            have hb_back : m[m[b]!.toNat]! = (b : Int) := by
              rcases hm.2 b hb (hinv.hused_unblk b hb hub) with hneg | ⟨_, _, hbck⟩
              · omega
              · exact hbck
            have hb'_back : m[m[b']!.toNat]! = (b' : Int) := by
              rcases hm.2 b' hb'_i.1 (hinv.hused_unblk b' hb'_i.1 hb'_i.2.2) with hneg | ⟨_, _, hbck⟩
              · omega
              · exact hbck
            have heq_b : b = b' := by
              have hcast : (b : Int) = (b' : Int) := by rw [← hb_back, heq, hb'_back]
              omega
            subst heq_b
            have : mp2.1[base[b]!]! = true := (hinBlos_iff b hb).mpr (Or.inr (Or.inl (by rw [hbb]; exact hb')))
            rw [hblb] at this; cases this
        have hmb_nev : m[b]!.toNat ∉ evenVerts vsV ∧ m[b]!.toNat ∉ evenVerts vsW := by
          constructor
          · intro h; exact absurd ((hinBlos_iff _ hmb_lt).mpr (Or.inl (hevV _ h))) (by rw [hmb_nbl]; decide)
          · intro h; exact absurd ((hinBlos_iff _ hmb_lt).mpr (Or.inr (Or.inl (hevW _ h)))) (by rw [hmb_nbl]; decide)
        refine ⟨hmb, ?_, ?_⟩
        · rw [hp2_out _ hmb_lt hmb_nev.1 hmb_nev.2]; exact hpne
        · rw [hu'_get _ hmb_lt, hmb_nbl]; simp [hnu]
      hodd_mate := fun x hx hpne hnu => by
        rw [hu'_get x hx] at hnu
        have hblx : mp2.1[base[x]!]! = false := by
          by_contra htr; rw [Bool.eq_true_of_not_eq_false htr] at hnu; simp at hnu
        simp only [hblx, Bool.false_eq_true, ↓reduceIte] at hnu
        have hx_nev : x ∉ evenVerts vsV ∧ x ∉ evenVerts vsW := by
          constructor
          · intro h; exact absurd ((hinBlos_iff x hx).mpr (Or.inl (hevV x h))) (by rw [hblx]; decide)
          · intro h; exact absurd ((hinBlos_iff x hx).mpr (Or.inr (Or.inl (hevW x h)))) (by rw [hblx]; decide)
        rw [hp2_out x hx hx_nev.1 hx_nev.2] at hpne
        obtain ⟨hnn, hmb, hmu, hmne⟩ := hinv.hodd_mate x hx hpne hnu
        have hmx_lt : m[x]!.toNat < n := by
          rcases hm.2 x hx (hinv.hp_unblk x hx hpne) with hneg | ⟨_, ha, _⟩
          · omega
          · exact ha.2.1
        have hmx_nbl : mp2.1[base[m[x]!.toNat]!]! = false := by
          rw [Bool.eq_false_iff, ne_eq, hinBlos_iff _ hmx_lt]
          rintro (h1 | h2 | ⟨b, hb, heq⟩ | ⟨b, hb, heq⟩)
          · rw [hmb] at h1
            have hback : m[m[x]!.toNat]! = (x : Int) := by
              rcases hm.2 x hx (hinv.hp_unblk x hx hpne) with hneg | ⟨_, _, hbck⟩
              · omega
              · exact hbck
            have hx_eq : x = m[m[x]!.toNat]!.toNat := by rw [hback, Int.toNat_natCast]
            have : mp2.1[base[x]!]! = true := (hinBlos_iff x hx).mpr (Or.inr (Or.inr (Or.inl ⟨m[x]!.toNat, h1, hx_eq⟩)))
            rw [hblx] at this; cases this
          · rw [hmb] at h2
            have hback : m[m[x]!.toNat]! = (x : Int) := by
              rcases hm.2 x hx (hinv.hp_unblk x hx hpne) with hneg | ⟨_, _, hbck⟩
              · omega
              · exact hbck
            have hx_eq : x = m[m[x]!.toNat]!.toNat := by rw [hback, Int.toNat_natCast]
            have : mp2.1[base[x]!]! = true := (hinBlos_iff x hx).mpr (Or.inr (Or.inr (Or.inr ⟨m[x]!.toNat, h2, hx_eq⟩)))
            rw [hblx] at this; cases this
          · have := (hoddV_info b hb).2.2.2.1; rw [← heq, hmu] at this; cases this
          · have := (hoddW_info b hb).2.2.2.1; rw [← heq, hmu] at this; cases this
        refine ⟨hnn, ?_, ?_, hmne⟩
        · rw [hb'_get _ hmx_lt, hmx_nbl]; simp [hmb]
        · rw [hu'_get _ hmx_lt, hmx_nbl]; simp [hmu]
      hwalk_in := fun u hu huu => by
        by_cases hcb : cRes.1[u]! = curBase
        · rw [hcb]; exact hwalk_new_cb u hu hcb
        · have hblu : mp2.1[base[u]!]! = false := by
            by_contra htr
            have ht := Bool.eq_true_of_not_eq_false htr
            apply hcb; rw [hb'_get u hu, ht]; simp
          rw [hb'_get u hu, hblu] at hcb ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hcb ⊢
          rw [hu'_get u hu, hblu] at huu; simp only [Bool.false_eq_true, ↓reduceIte] at huu
          obtain ⟨ws, hws⟩ := hinv.hwalk_in u hu huu
          refine ⟨ws, (hws.mono_p_odd ?_).mono_S ?_⟩
          · intro y hy
            have ⟨hy_lt, hyb⟩ := hws.mem_S y (mem_of_mem_oddVerts hy)
            have hbly : mp2.1[base[y]!]! = false := by rw [hyb]; exact hblu
            exact hp2_out y hy_lt
              (fun h => absurd ((hinBlos_iff y hy_lt).mpr (Or.inl (hevV y h))) (by rw [hbly]; decide))
              (fun h => absurd ((hinBlos_iff y hy_lt).mpr (Or.inr (Or.inl (hevW y h)))) (by rw [hbly]; decide))
          · intro z ⟨hz_lt, hzb⟩
            exact ⟨hz_lt, by rw [hb'_get z hz_lt, hzb, hblu]; simp⟩
      hrank := by
        obtain ⟨rank, hrt0, hstep⟩ := hinv.hrank
        refine ⟨rank, hrt0, ?_⟩
        intro b hb hbb hub hne
        rw [hb'_get b hb] at hbb
        rw [hu'_get b hb] at hub
        have hblb : mp2.1[base[b]!]! = false := by
          by_contra htr
          have ht := Bool.eq_true_of_not_eq_false htr
          simp only [ht, ↓reduceIte] at hbb; subst hbb
          rw [hcb_info.2.1, hbl_cb_false] at ht; cases ht
        simp only [hblb, Bool.false_eq_true, ↓reduceIte] at hbb hub
        obtain ⟨_, hpne, hnu⟩ := hinv.heven_exit b hb hbb hub hne
        obtain ⟨hpm, hall, hun, hrlt⟩ := hstep b hb hbb hub hne
        have hmb_lt : m[b]!.toNat < n := hall.1
        have hmb_nev : m[b]!.toNat ∉ evenVerts vsV ∧ m[b]!.toNat ∉ evenVerts vsW := by
          constructor
          · intro h
            have := hinv.hused_base _ hmb_lt
            rw [hnu, (hLv_mem _ (mem_of_mem_takeWhile (hevV _ h))).2.2] at this; cases this
          · intro h
            have := hinv.hused_base _ hmb_lt
            rw [hnu, (hLw_mem _ (mem_of_mem_takeWhile (hevW _ h))).2.2] at this; cases this
        dsimp only
        rw [hp2_out _ hmb_lt hmb_nev.1 hmb_nev.2]
        refine ⟨hpm, hall, by rw [hu'_get _ hall.2.1]; split_ifs <;> [rfl; exact hun], ?_⟩
        rw [hb'_get _ hall.2.1]
        by_cases hbln : mp2.1[base[p[m[b]!.toNat]!.toNat]!]! = true
        · simp only [hbln, ↓reduceIte]
          rcases (hinBlos_iff _ hall.2.1).mp hbln with h1 | h2 | ⟨b', hb', heq⟩ | ⟨b', hb', heq⟩
          · have hr_cb := baseAncChain_rank_lt hinv hstep hLv_ch hLv_mem hcb_Lv _ h1
            exact Nat.lt_trans hr_cb hrlt
          · have hr_cb := baseAncChain_rank_lt hinv hstep hLw_ch hLw_mem hcb_Lw _ h2
            exact Nat.lt_trans hr_cb hrlt
          · have := (hoddV_info b' hb').2.2.2.1; rw [← heq, hun] at this; cases this
          · have := (hoddW_info b' hb').2.2.2.1; rw [← heq, hun] at this; cases this
        · have hf : mp2.1[base[p[m[b]!.toNat]!.toNat]!]! = false := Bool.eq_false_iff.mpr hbln
          simp only [hf, Bool.false_eq_true, ↓reduceIte]; exact hrlt
      hscanned := fun j hj z hall => by
        have hj_q : j < q.size := Nat.lt_of_lt_of_le hj hinv.hqh_le
        rw [hqpref j hj_q] at hall ⊢
        have hqj_lt : q[j]! < n := (hinv.hq_lt j hj_q).1
        have hz_lt : z < n := hall.2.1
        rcases hinv.hscanned j hj z hall with hsame | ⟨hpz, huz⟩ | ⟨j', hj1, hj2, hqj'⟩
        · left
          rw [hb'_get z hz_lt, hb'_get q[j]! hqj_lt, hsame]
        · by_cases hblz : mp2.1[base[z]!]! = true
          · right; right
            obtain ⟨j', hj'1, hj'2, hj'3⟩ := hqcov z hz_lt hblz huz
            exact ⟨j', Nat.le_trans hinv.hqh_le hj'1, hj'2, hj'3⟩
          · have hfz : mp2.1[base[z]!]! = false := Bool.eq_false_iff.mpr hblz
            right; left
            have hz_nev : z ∉ evenVerts vsV ∧ z ∉ evenVerts vsW := by
              constructor
              · intro h; exact absurd ((hinBlos_iff z hz_lt).mpr (Or.inl (hevV z h))) (by rw [hfz]; decide)
              · intro h; exact absurd ((hinBlos_iff z hz_lt).mpr (Or.inr (Or.inl (hevW z h)))) (by rw [hfz]; decide)
            exact ⟨by rw [hp2_out z hz_lt hz_nev.1 hz_nev.2]; exact hpz,
              by rw [hu'_get z hz_lt, hfz]; simp [huz]⟩
        · right; right
          exact ⟨j', hj1, Nat.lt_of_lt_of_le hj2 hqle, by rw [hqpref j' hj2, hqj']⟩ }

/-! ### 3E: Main Theorem for General Edmonds' Blossom (`edmondsAugment_spec`) -/

private lemma forIn_swap_mp (m : Array Int) (base : Array Nat) (curBase : Nat)
    (l : List Nat) (p : Array Int) (bl : Array Bool) (x : Nat) (ch : Int) :
    let r1 := forIn (m := Id) l (p, bl, x, ch) (fun _ s =>
      let pc := s.1; let blc := s.2.1; let xc := s.2.2.1; let chc := s.2.2.2
      if base[xc]! == curBase then pure (ForInStep.done (pc, blc, xc, chc))
      else
        let mx := m[xc]!.toNat
        let bl1 := (blc.set! base[xc]! true).set! base[mx]! true
        let pc1 := pc.set! xc chc
        pure (ForInStep.yield (pc1, bl1, pc1[mx]!.toNat, (mx : Int))))
    let r2 := forIn (m := Id) l (bl, p, x, ch) (fun _ s =>
      let blc := s.1; let pc := s.2.1; let xc := s.2.2.1; let chc := s.2.2.2
      if base[xc]! == curBase then pure (ForInStep.done (blc, pc, xc, chc))
      else
        let mx := m[xc]!.toNat
        let bl1 := (blc.set! base[xc]! true).set! base[mx]! true
        let pc1 := pc.set! xc chc
        pure (ForInStep.yield (bl1, pc1, pc1[mx]!.toNat, (mx : Int))))
    r1.1 = r2.2.1 ∧ r1.2.1 = r2.1 ∧ r1.2.2 = r2.2.2 := by
  induction l generalizing p bl x ch with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons _ tl ih =>
    simp only [List.forIn_cons, bind, pure]
    by_cases h : (base[x]! == curBase) = true
    · simp [h]
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      exact ih _ _ _ _

private def AugResultOk (n : Nat) (adj : Array (Array Nat)) (matchInit : Array Int)
    (root : Nat) (blocked : Array Bool) (forbU forbV : Int) (m' : Array Int) : Prop :=
  IsMatching n adj blocked forbU forbV m' ∧
  m'[root]! ≠ -1 ∧
  (∀ u < n, blocked[u]! = false → matchInit[u]! ≠ -1 → m'[u]! ≠ -1) ∧
  (∀ u < n, blocked[u]! = true → m'[u]! = matchInit[u]!)

private lemma edmondsAugment_spec
    (n : Nat) (adj : Array (Array Nat)) (matchInit : Array Int)
    (root : Nat) (blocked : Array Bool) (forbU forbV : Int)
    (hg : ValidGraph n adj blocked)
    (hm : IsMatching n adj blocked forbU forbV matchInit)
    (hroot_lt : root < n) (hroot_blk : blocked[root]! = false) (hroot_unm : matchInit[root]! = -1) :
    match edmondsAugment n adj matchInit root blocked forbU forbV with
    | some m' => AugResultOk n adj matchInit root blocked forbU forbV m'
    | none => ¬ ∃ M, IsPerfectOnUnblocked n adj blocked forbU forbV M := by
  let OuterSt := Option (Option (Array Int)) × Array Int × Array Int × Array Nat × Array Bool × Array Nat × Nat
  let InnerSt := Option (Option (Array Int)) × Array Int × Array Int × Array Nat × Array Bool × Array Nat
  let OuterInv (k : Nat) (s : OuterSt) : Prop :=
    s.1 = none ∧ s.2.1 = matchInit ∧
    EdmondsInv n adj matchInit root blocked forbU forbV
      s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2.1 s.2.2.2.2.2.2 ∧
    s.2.2.2.2.2.2 = k
  let OuterDone (s : OuterSt) : Prop :=
    (∃ m', s.1 = some (some m') ∧ AugResultOk n adj matchInit root blocked forbU forbV m') ∨
    (s.1 = none ∧ s.2.1 = matchInit ∧
      EdmondsInv n adj matchInit root blocked forbU forbV
        s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2.1 s.2.2.2.2.2.2 ∧
      s.2.2.2.2.2.2 = s.2.2.2.2.2.1.size)
  let outerStep : Nat → OuterSt → Id (ForInStep OuterSt) := fun _ __s =>
    let matchOf := __s.2.1
    let p := __s.2.2.1
    let base := __s.2.2.2.1
    let used := __s.2.2.2.2.1
    let q := __s.2.2.2.2.2.1
    let qh := __s.2.2.2.2.2.2
    if hq : qh < q.size then
      let v := q[qh]
      let qh' := qh + 1
      let nbrs := adj[v]!
      let innerRes : InnerSt :=
        forIn (m := Id) (List.range' 0 nbrs.size) (none, matchOf, p, base, used, q) (fun idx is =>
          let matchOf := is.2.1
          let p := is.2.2.1
          let base := is.2.2.2.1
          let used := is.2.2.2.2.1
          let q := is.2.2.2.2.2
          let w := nbrs[idx]!
          if blocked[w]! then pure (ForInStep.yield (none, matchOf, p, base, used, q))
          else if ((v : Int) == forbU && (w : Int) == forbV) || ((v : Int) == forbV && (w : Int) == forbU) then
            pure (ForInStep.yield (none, matchOf, p, base, used, q))
          else if base[v]! == base[w]! || matchOf[v]! == (w : Int) then
            pure (ForInStep.yield (none, matchOf, p, base, used, q))
          else if w == root || (matchOf[w]! != -1 && p[matchOf[w]!.toNat]! != -1) then
            let usedLca := (forIn (m := Id) (List.range' 0 (n + 1)) (Array.replicate n false, v) (fun _ ls =>
              let a1 := base[ls.2]!
              let u1 := ls.1.set! a1 true
              if matchOf[a1]! == -1 then pure (ForInStep.done (u1, a1))
              else pure (ForInStep.yield (u1, p[matchOf[a1]!.toNat]!.toNat)))).1
            let curBase := (forIn (m := Id) (List.range' 0 (n + 1)) (w, root) (fun _ ls =>
              let b1 := base[ls.1]!
              if usedLca[b1]! then pure (ForInStep.done (b1, b1))
              else if matchOf[b1]! == -1 then pure (ForInStep.done (b1, b1))
              else pure (ForInStep.yield (p[matchOf[b1]!.toNat]!.toNat, ls.2)))).2
            let mp1 := forIn (m := Id) (List.range' 0 (n + 1)) (p, Array.replicate n false, v, (w : Int)) (fun _ ls =>
              let pc := ls.1; let bl := ls.2.1; let x := ls.2.2.1; let ch := ls.2.2.2
              if base[x]! == curBase then pure (ForInStep.done (pc, bl, x, ch))
              else
                let mx := matchOf[x]!.toNat
                let bl1 := (bl.set! base[x]! true).set! base[mx]! true
                let pc1 := pc.set! x ch
                pure (ForInStep.yield (pc1, bl1, pc1[mx]!.toNat, (mx : Int))))
            let mp2 := forIn (m := Id) (List.range' 0 (n + 1)) (mp1.1, mp1.2.1, w, (v : Int)) (fun _ ls =>
              let pc := ls.1; let bl := ls.2.1; let x := ls.2.2.1; let ch := ls.2.2.2
              if base[x]! == curBase then pure (ForInStep.done (pc, bl, x, ch))
              else
                let mx := matchOf[x]!.toNat
                let bl1 := (bl.set! base[x]! true).set! base[mx]! true
                let pc1 := pc.set! x ch
                pure (ForInStep.yield (pc1, bl1, pc1[mx]!.toNat, (mx : Int))))
            let cRes := forIn (m := Id) (List.range' 0 n) (base, used, q) (fun i ls =>
              let b := ls.1; let u := ls.2.1; let qc := ls.2.2
              if mp2.2.1[b[i]!]! then
                let b1 := b.set! i curBase
                if !u[i]! then pure (ForInStep.yield (b1, u.set! i true, qc.push i))
                else pure (ForInStep.yield (b1, u, qc))
              else pure (ForInStep.yield (b, u, qc)))
            pure (ForInStep.yield (none, matchOf, mp2.1, cRes.1, cRes.2.1, cRes.2.2))
          else if p[w]! == -1 then
            let p' := p.set! w (v : Int)
            if matchOf[w]! == -1 then
              let flipRes := forIn (m := Id) (List.range' 0 (n + 1)) (matchOf, (w : Int)) (fun _ ls =>
                if ls.2 == -1 then pure (ForInStep.done ls)
                else
                  let pv := p'[ls.2.toNat]!.toNat
                  let ppv := ls.1[pv]!
                  let m1 := (ls.1.set! ls.2.toNat (pv : Int)).set! pv (ls.2.toNat : Int)
                  pure (ForInStep.yield (m1, ppv)))
              pure (ForInStep.done (some (some flipRes.1), flipRes.1, p', base, used, q))
            else
              let mw := matchOf[w]!.toNat
              if !used[mw]! then
                pure (ForInStep.yield (none, matchOf, p', base, used.set! mw true, q.push mw))
              else
                pure (ForInStep.yield (none, matchOf, p', base, used, q))
          else pure (ForInStep.yield (none, matchOf, p, base, used, q)))
      Option.casesOn innerRes.1
        (pure (ForInStep.yield (none, innerRes.2.1, innerRes.2.2.1,
          innerRes.2.2.2.1, innerRes.2.2.2.2.1, innerRes.2.2.2.2.2, qh')))
        (fun r => pure (ForInStep.done (some r, innerRes.2.1, innerRes.2.2.1,
          innerRes.2.2.2.1, innerRes.2.2.2.2.1, innerRes.2.2.2.2.2, qh')))
    else
      pure (ForInStep.done (none, matchOf, p, base, used, q, qh))
  let initSt : OuterSt :=
    (none, matchInit, Array.replicate n (-1), Array.ofFn (n := n) (fun i => i.val),
     (Array.replicate n false).set! root true, #[root], 0)
  have houter := forIn_range'_inv_or_done OuterInv OuterDone n initSt outerStep
    ⟨rfl, rfl, edmondsInv_init hm hroot_lt hroot_blk hroot_unm, rfl⟩
    (fun k hk st ⟨hret, hm_eq, hinv, hqh_eq⟩ => by
      rcases st with ⟨ret, mCur, p0, base0, used0, q0, qh0⟩
      dsimp only at hret hm_eq hinv hqh_eq
      subst ret; subst mCur; subst qh0
      dsimp only [outerStep]
      by_cases hq : k < q0.size
      · simp only [hq, ↓reduceDIte]
        set v := q0[k]
        have hv_eq : q0[k]! = v := getElem!_pos q0 k hq
        have ⟨hv_lt, hv_used⟩ := hinv.hq_lt k hq
        rw [hv_eq] at hv_lt hv_used
        have hv_blk : blocked[v]! = false := hinv.hused_unblk v hv_lt hv_used
        set nbrs := adj[v]!
        let InnerInv (idx : Nat) (is : InnerSt) : Prop :=
          is.1 = none ∧ is.2.1 = matchInit ∧
          EdmondsInv n adj matchInit root blocked forbU forbV
            is.2.2.1 is.2.2.2.1 is.2.2.2.2.1 is.2.2.2.2.2 k ∧
          q0.size ≤ is.2.2.2.2.2.size ∧
          (∀ j < q0.size, is.2.2.2.2.2[j]! = q0[j]!) ∧
          (∀ idx' < idx, Allowed n adj blocked forbU forbV v nbrs[idx']! →
            is.2.2.2.1[nbrs[idx']!]! = is.2.2.2.1[v]! ∨
            (is.2.2.1[nbrs[idx']!]! ≠ -1 ∧ is.2.2.2.2.1[nbrs[idx']!]! = false) ∨
            (∃ j', k + 1 ≤ j' ∧ j' < is.2.2.2.2.2.size ∧ is.2.2.2.2.2[j']! = nbrs[idx']!))
        let InnerDone (is : InnerSt) : Prop :=
          ∃ m', is.1 = some (some m') ∧ AugResultOk n adj matchInit root blocked forbU forbV m'
        have hinner := forIn_range'_inv_or_done InnerInv InnerDone nbrs.size
          (none, matchInit, p0, base0, used0, q0)
          (fun idx is =>
            let matchOf := is.2.1; let p := is.2.2.1; let base := is.2.2.2.1
            let used := is.2.2.2.2.1; let q := is.2.2.2.2.2
            let w := nbrs[idx]!
            if blocked[w]! then pure (ForInStep.yield (none, matchOf, p, base, used, q))
            else if ((v : Int) == forbU && (w : Int) == forbV) || ((v : Int) == forbV && (w : Int) == forbU) then
              pure (ForInStep.yield (none, matchOf, p, base, used, q))
            else if base[v]! == base[w]! || matchOf[v]! == (w : Int) then
              pure (ForInStep.yield (none, matchOf, p, base, used, q))
            else if w == root || (matchOf[w]! != -1 && p[matchOf[w]!.toNat]! != -1) then
              let usedLca := (forIn (m := Id) (List.range' 0 (n + 1)) (Array.replicate n false, v) (fun _ ls =>
                let a1 := base[ls.2]!
                let u1 := ls.1.set! a1 true
                if matchOf[a1]! == -1 then pure (ForInStep.done (u1, a1))
                else pure (ForInStep.yield (u1, p[matchOf[a1]!.toNat]!.toNat)))).1
              let curBase := (forIn (m := Id) (List.range' 0 (n + 1)) (w, root) (fun _ ls =>
                let b1 := base[ls.1]!
                if usedLca[b1]! then pure (ForInStep.done (b1, b1))
                else if matchOf[b1]! == -1 then pure (ForInStep.done (b1, b1))
                else pure (ForInStep.yield (p[matchOf[b1]!.toNat]!.toNat, ls.2)))).2
              let mp1 := forIn (m := Id) (List.range' 0 (n + 1)) (p, Array.replicate n false, v, (w : Int)) (fun _ ls =>
                let pc := ls.1; let bl := ls.2.1; let x := ls.2.2.1; let ch := ls.2.2.2
                if base[x]! == curBase then pure (ForInStep.done (pc, bl, x, ch))
                else
                  let mx := matchOf[x]!.toNat
                  let bl1 := (bl.set! base[x]! true).set! base[mx]! true
                  let pc1 := pc.set! x ch
                  pure (ForInStep.yield (pc1, bl1, pc1[mx]!.toNat, (mx : Int))))
              let mp2 := forIn (m := Id) (List.range' 0 (n + 1)) (mp1.1, mp1.2.1, w, (v : Int)) (fun _ ls =>
                let pc := ls.1; let bl := ls.2.1; let x := ls.2.2.1; let ch := ls.2.2.2
                if base[x]! == curBase then pure (ForInStep.done (pc, bl, x, ch))
                else
                  let mx := matchOf[x]!.toNat
                  let bl1 := (bl.set! base[x]! true).set! base[mx]! true
                  let pc1 := pc.set! x ch
                  pure (ForInStep.yield (pc1, bl1, pc1[mx]!.toNat, (mx : Int))))
              let cRes := forIn (m := Id) (List.range' 0 n) (base, used, q) (fun i ls =>
                let b := ls.1; let u := ls.2.1; let qc := ls.2.2
                if mp2.2.1[b[i]!]! then
                  let b1 := b.set! i curBase
                  if !u[i]! then pure (ForInStep.yield (b1, u.set! i true, qc.push i))
                  else pure (ForInStep.yield (b1, u, qc))
                else pure (ForInStep.yield (b, u, qc)))
              pure (ForInStep.yield (none, matchOf, mp2.1, cRes.1, cRes.2.1, cRes.2.2))
            else if p[w]! == -1 then
              let p' := p.set! w (v : Int)
              if matchOf[w]! == -1 then
                let flipRes := forIn (m := Id) (List.range' 0 (n + 1)) (matchOf, (w : Int)) (fun _ ls =>
                  if ls.2 == -1 then pure (ForInStep.done ls)
                  else
                    let pv := p'[ls.2.toNat]!.toNat
                    let ppv := ls.1[pv]!
                    let m1 := (ls.1.set! ls.2.toNat (pv : Int)).set! pv (ls.2.toNat : Int)
                    pure (ForInStep.yield (m1, ppv)))
                pure (ForInStep.done (some (some flipRes.1), flipRes.1, p', base, used, q))
              else
                let mw := matchOf[w]!.toNat
                if !used[mw]! then
                  pure (ForInStep.yield (none, matchOf, p', base, used.set! mw true, q.push mw))
                else
                  pure (ForInStep.yield (none, matchOf, p', base, used, q))
            else pure (ForInStep.yield (none, matchOf, p, base, used, q)))
          ⟨rfl, rfl, hinv, Nat.le_refl _, fun _ _ => rfl, fun _ h => by omega⟩
          (fun idx hidx is ⟨hiret, him, hiinv, hqle, hqpref, hprev⟩ => by
            rcases is with ⟨iret, mI, p, base, used, q⟩
            dsimp only at hiret him hiinv hqle hqpref hprev ⊢
            subst iret; subst mI
            set w := nbrs[idx]!
            have hw_mem : w ∈ adj[v]! := by
              change nbrs[idx]! ∈ nbrs
              rw [getElem!_pos nbrs idx hidx]
              exact Array.getElem_mem hidx
            have hw_lt : w < n := (hg.2.2 v hv_lt w hw_mem).1
            have hv_used_now : used[v]! = true := by
              have := (hiinv.hq_lt k (Nat.lt_of_lt_of_le hq hqle)).2
              rwa [hqpref k hq, hv_eq] at this
            by_cases hbw : blocked[w]! = true
            · simp only [hbw, ↓reduceIte]
              refine ⟨rfl, rfl, hiinv, hqle, hqpref, fun idx' hlt hall => ?_⟩
              by_cases heq : idx' < idx
              · exact hprev idx' heq hall
              · have : idx' = idx := by omega
                subst this; rw [hall.2.2.2.1] at hbw; cases hbw
            · have hbw_f : blocked[w]! = false := Bool.eq_false_iff.mpr hbw
              simp only [hbw_f, Bool.false_eq_true, ↓reduceIte]
              by_cases hforb : (((v : Int) == forbU && (w : Int) == forbV) ||
                  ((v : Int) == forbV && (w : Int) == forbU)) = true
              · simp only [hforb, ↓reduceIte]
                refine ⟨rfl, rfl, hiinv, hqle, hqpref, fun idx' hlt hall => ?_⟩
                by_cases heq : idx' < idx
                · exact hprev idx' heq hall
                · have : idx' = idx := by omega
                  subst this
                  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hforb
                  rcases hforb with h1 | h2
                  · exact absurd h1 hall.2.2.2.2.2.1
                  · exact absurd h2 hall.2.2.2.2.2.2
              · have hforb_f : (((v : Int) == forbU && (w : Int) == forbV) ||
                    ((v : Int) == forbV && (w : Int) == forbU)) = false := Bool.eq_false_iff.mpr hforb
                simp only [hforb_f, Bool.false_eq_true, ↓reduceIte]
                have hallow_vw : Allowed n adj blocked forbU forbV v w := by
                  refine ⟨hv_lt, hw_lt, hv_blk, hbw_f, hw_mem, ?_, ?_⟩
                  · intro ⟨h1, h2⟩
                    have : (((v : Int) == forbU && (w : Int) == forbV) ||
                        ((v : Int) == forbV && (w : Int) == forbU)) = true := by simp [h1, h2]
                    rw [hforb_f] at this; cases this
                  · intro ⟨h1, h2⟩
                    have : (((v : Int) == forbU && (w : Int) == forbV) ||
                        ((v : Int) == forbV && (w : Int) == forbU)) = true := by simp [h1, h2]
                    rw [hforb_f] at this; cases this
                by_cases hskip : (base[v]! == base[w]! || matchInit[v]! == (w : Int)) = true
                · simp only [hskip, ↓reduceIte]
                  refine ⟨rfl, rfl, hiinv, hqle, hqpref, fun idx' hlt hall => ?_⟩
                  by_cases heq : idx' < idx
                  · exact hprev idx' heq hall
                  · have : idx' = idx := by omega
                    subst this
                    simp only [Bool.or_eq_true, beq_iff_eq] at hskip
                    rcases hskip with hsame | hmat
                    · exact Or.inl hsame.symm
                    · by_cases hvb : v = base[v]!
                      · have hv_ne_rt : v ≠ root := by intro h; rw [h, hroot_unm] at hmat; omega
                        obtain ⟨_, hpne, hnu⟩ := hiinv.heven_exit v hv_lt hvb.symm hv_used_now hv_ne_rt
                        rw [hmat, Int.toNat_natCast] at hpne hnu
                        exact Or.inr (Or.inl ⟨hpne, hnu⟩)
                      · obtain ⟨_, hmb, _⟩ := hiinv.hclass_match v hv_lt hv_used_now hvb
                        rw [hmat, Int.toNat_natCast] at hmb
                        exact Or.inl hmb
                · have hskip_f : (base[v]! == base[w]! || matchInit[v]! == (w : Int)) = false :=
                    Bool.eq_false_iff.mpr hskip
                  simp only [hskip_f, Bool.false_eq_true, ↓reduceIte]
                  have hbase_ne : base[v]! ≠ base[w]! := by
                    intro heq; simp [heq] at hskip_f
                  by_cases hblos : (w == root || (matchInit[w]! != -1 && p[matchInit[w]!.toNat]! != -1)) = true
                  · simp only [hblos, ↓reduceIte]
                    have hw_used : used[w]! = true := by
                      rw [hiinv.hused_iff w hw_lt hbw_f]
                      simpa [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] using hblos
                    -- Connect swapped markPath tuples to blossom_step_preserves_EdmondsInv
                    set usedLca := (forIn (m := Id) (List.range' 0 (n + 1)) (Array.replicate n false, v) (fun _ ls =>
                      let a1 := base[ls.2]!
                      let u1 := ls.1.set! a1 true
                      if matchInit[a1]! == -1 then pure (ForInStep.done (u1, a1))
                      else pure (ForInStep.yield (u1, p[matchInit[a1]!.toNat]!.toNat)))).1
                    set curBase := (forIn (m := Id) (List.range' 0 (n + 1)) (w, root) (fun _ ls =>
                      let b1 := base[ls.1]!
                      if usedLca[b1]! then pure (ForInStep.done (b1, b1))
                      else if matchInit[b1]! == -1 then pure (ForInStep.done (b1, b1))
                      else pure (ForInStep.yield (p[matchInit[b1]!.toNat]!.toNat, ls.2)))).2
                    set mp1_s := forIn (m := Id) (List.range' 0 (n + 1)) (Array.replicate n false, p, v, (w : Int)) (fun _ ls =>
                      let bl := ls.1; let pc := ls.2.1; let x := ls.2.2.1; let ch := ls.2.2.2
                      if base[x]! == curBase then pure (ForInStep.done (bl, pc, x, ch))
                      else
                        let mx := matchInit[x]!.toNat
                        let bl1 := (bl.set! base[x]! true).set! base[mx]! true
                        let pc1 := pc.set! x ch
                        pure (ForInStep.yield (bl1, pc1, pc1[mx]!.toNat, (mx : Int))))
                    set mp2_s := forIn (m := Id) (List.range' 0 (n + 1)) (mp1_s.1, mp1_s.2.1, w, (v : Int)) (fun _ ls =>
                      let bl := ls.1; let pc := ls.2.1; let x := ls.2.2.1; let ch := ls.2.2.2
                      if base[x]! == curBase then pure (ForInStep.done (bl, pc, x, ch))
                      else
                        let mx := matchInit[x]!.toNat
                        let bl1 := (bl.set! base[x]! true).set! base[mx]! true
                        let pc1 := pc.set! x ch
                        pure (ForInStep.yield (bl1, pc1, pc1[mx]!.toNat, (mx : Int))))
                    have hsw1 := forIn_swap_mp matchInit base curBase (List.range' 0 (n + 1))
                      p (Array.replicate n false) v (w : Int)
                    have hsw2 := forIn_swap_mp matchInit base curBase (List.range' 0 (n + 1))
                      mp1_s.2.1 mp1_s.1 w (v : Int)
                    obtain ⟨hinv', hbv_eq_bw⟩ := blossom_step_preserves_EdmondsInv hg hm hroot_lt hroot_unm
                      hiinv v w hv_lt hw_lt hv_used_now hw_used hbase_ne hallow_vw
                    -- Rewrite mp1 / mp2 using hsw1, hsw2
                    rw [hsw1.1, hsw1.2.1, hsw2.1, hsw2.2.1]
                    have hmp2_bl_sz : mp2_s.1.size = n := by
                      have hsz_loop : ∀ (l : List Nat) (bl : Array Bool) (pc : Array Int) (x : Nat) (ch : Int),
                          bl.size = n →
                          (forIn (m := Id) l (bl, pc, x, ch) (fun _ ls =>
                            let bl := ls.1; let pc := ls.2.1; let x := ls.2.2.1; let ch := ls.2.2.2
                            if base[x]! == curBase then pure (ForInStep.done (bl, pc, x, ch))
                            else
                              let mx := matchInit[x]!.toNat
                              let bl1 := (bl.set! base[x]! true).set! base[mx]! true
                              let pc1 := pc.set! x ch
                              pure (ForInStep.yield (bl1, pc1, pc1[mx]!.toNat, (mx : Int))))).1.size = n := by
                        intro l
                        induction l with
                        | nil => intro _ _ _ _ h; exact h
                        | cons _ tl ih =>
                          intro bl pc x ch hsz
                          simp only [List.forIn_cons, bind, pure]
                          split_ifs
                          · exact hsz
                          · exact ih _ _ _ _ (by simp [Array.set!_eq_setIfInBounds, hsz])
                      exact hsz_loop _ _ _ _ _ (hsz_loop _ _ _ _ _ (by simp))
                    obtain ⟨_, _, hcb_get, hcu_get, hcq_le, hcq_pref, _, hcq_cov, _⟩ :=
                      edContract_spec mp2_s.1 hmp2_bl_sz base hiinv.hbase_sz hiinv.hbase_lt
                        used hiinv.hused_sz q hiinv.hq_lt hiinv.hq_nodup curBase
                    refine ⟨rfl, rfl, hinv', Nat.le_trans hqle hcq_le,
                      fun j hj => by rw [hcq_pref j (Nat.lt_of_lt_of_le hj hqle), hqpref j hj],
                      fun idx' hlt hall => ?_⟩
                    by_cases heq : idx' < idx
                    · have hz_lt : nbrs[idx']! < n := hall.2.1
                      rcases hprev idx' heq hall with hsame | ⟨hpz, huz⟩ | ⟨j', hj1, hj2, hqj'⟩
                      · left; rw [hcb_get _ hz_lt, hcb_get v hv_lt, hsame]
                      · by_cases hblz : mp2_s.1[base[nbrs[idx']!]!]! = true
                        · right; right
                          obtain ⟨j', hj'1, hj'2, hj'3⟩ := hcq_cov _ hz_lt hblz huz
                          exact ⟨j', by omega, hj'2, hj'3⟩
                        · have hfz : mp2_s.1[base[nbrs[idx']!]!]! = false := Bool.eq_false_iff.mpr hblz
                          right; left
                          -- Wait: could mp2_s.2.1[z] become -1? NO, markPath only sets to ≥ 0 (≠ -1)!
                          have hpz' : mp2_s.2.1[nbrs[idx']!]! ≠ -1 := by
                            have hmono_p : ∀ (l : List Nat) (bl : Array Bool) (pc : Array Int) (x : Nat) (ch : Int),
                                pc.size = n → 0 ≤ ch → pc[nbrs[idx']!]! ≠ -1 →
                                (forIn (m := Id) l (bl, pc, x, ch) (fun _ ls =>
                                  let bl := ls.1; let pc := ls.2.1; let x := ls.2.2.1; let ch := ls.2.2.2
                                  if base[x]! == curBase then pure (ForInStep.done (bl, pc, x, ch))
                                  else
                                    let mx := matchInit[x]!.toNat
                                    let bl1 := (bl.set! base[x]! true).set! base[mx]! true
                                    let pc1 := pc.set! x ch
                                    pure (ForInStep.yield (bl1, pc1, pc1[mx]!.toNat, (mx : Int))))).2.1[nbrs[idx']!]! ≠ -1 := by
                              intro l
                              induction l with
                              | nil => intro _ _ _ _ _ _ h; exact h
                              | cons _ tl ih =>
                                intro bl pc x ch hsz hch hne
                                simp only [List.forIn_cons, bind, pure]
                                split_ifs
                                · exact hne
                                · apply ih _ _ _ _ (by simp [Array.set!_eq_setIfInBounds, hsz]) (by omega)
                                  by_cases hxlt : x < n
                                  · rw [array_getElem!_set! pc x _ ch (by omega) (by omega)]
                                    split_ifs <;> [omega; exact hne]
                                  · rw [Array.set!_eq_setIfInBounds, Array.setIfInBounds,
                                      dite_eq_right_iff.mpr (fun h => by omega)]
                                    exact hne
                            have hsz1 : mp1_s.2.1.size = n := by
                              have hsz_loop : ∀ (l : List Nat) (bl : Array Bool) (pc : Array Int) (x : Nat) (ch : Int),
                                  pc.size = n →
                                  (forIn (m := Id) l (bl, pc, x, ch) (fun _ ls =>
                                    let bl := ls.1; let pc := ls.2.1; let x := ls.2.2.1; let ch := ls.2.2.2
                                    if base[x]! == curBase then pure (ForInStep.done (bl, pc, x, ch))
                                    else
                                      let mx := matchInit[x]!.toNat
                                      let bl1 := (bl.set! base[x]! true).set! base[mx]! true
                                      let pc1 := pc.set! x ch
                                      pure (ForInStep.yield (bl1, pc1, pc1[mx]!.toNat, (mx : Int))))).2.1.size = n := by
                                intro l
                                induction l with
                                | nil => intro _ _ _ _ h; exact h
                                | cons _ tl ih =>
                                  intro bl pc x ch hsz
                                  simp only [List.forIn_cons, bind, pure]
                                  split_ifs
                                  · exact hsz
                                  · exact ih _ _ _ _ (by simp [Array.set!_eq_setIfInBounds, hsz])
                              exact hsz_loop _ _ _ _ _ hiinv.hp_sz
                            exact hmono_p _ _ _ _ _ hsz1 (by omega) (hmono_p _ _ _ _ _ hiinv.hp_sz (by omega) hpz)
                          exact ⟨hpz', by rw [hcu_get _ hz_lt, hfz]; simp [huz]⟩
                      · right; right
                        exact ⟨j', hj1, Nat.lt_of_lt_of_le hj2 hcq_le, by rw [hcq_pref j' hj2, hqj']⟩
                    · have : idx' = idx := by omega
                      subst this; exact Or.inl hbv_eq_bw.symm
                  · have hblos_f : (w == root || (matchInit[w]! != -1 && p[matchInit[w]!.toNat]! != -1)) = false :=
                      Bool.eq_false_iff.mpr hblos
                    simp only [hblos_f, Bool.false_eq_true, ↓reduceIte]
                    have hw_nused : used[w]! = false := by
                      rw [Bool.eq_false_iff, ne_eq, hiinv.hused_iff w hw_lt hbw_f]
                      intro h
                      have : (w == root || (matchInit[w]! != -1 && p[matchInit[w]!.toNat]! != -1)) = true := by
                        rcases h with rfl | ⟨h1, h2⟩
                        · simp
                        · simp [h1, h2]
                      rw [hblos_f] at this; cases this
                    by_cases hpw : (p[w]! == -1) = true
                    · simp only [hpw, ↓reduceIte]
                      have hpw_eq : p[w]! = -1 := beq_iff_eq.mp hpw
                      by_cases hmw : (matchInit[w]! == -1) = true
                      · -- Augmenting path found!
                        simp only [hmw, ↓reduceIte]
                        have hmw_eq : matchInit[w]! = -1 := beq_iff_eq.mp hmw
                        obtain ⟨vs, hvs⟩ := altWalk_to_root hg hm hroot_lt hiinv v hv_lt hv_used_now
                        have hvs_len := hvs.length_le hg hm (fun _ h => h)
                        have hw_not_vs : w ∉ vs := by
                          intro hmem
                          have hne_rt : w ≠ root := by intro h; simp [h] at hblos_f
                          have hsp := List.dropLast_append_getLast hvs.ne_nil
                          rw [hvs.getLast_eq] at hsp
                          rw [← hsp, List.mem_append, List.mem_singleton] at hmem
                          have hdl := hmem.resolve_right hne_rt
                          have hcl := hvs.match_closed_dropLast hm (fun _ h => h)
                          rw [mem_dropLast_iff_even_or_odd hvs] at hdl
                          rcases hdl with he | ho
                          · have := (hcl.1 w he).1; omega
                          · have := (hcl.2 w ho).1; omega
                        have hp'_w : (p.set! w (v : Int))[w]! = (v : Int) := by
                          rw [array_getElem!_set! p w w (v : Int) (by have := hiinv.hp_sz; omega) (by have := hiinv.hp_sz; omega)]
                          simp
                        have hp'_odd : ∀ x ∈ oddVerts vs, (p.set! w (v : Int))[x]! = p[x]! := by
                          intro x hx
                          have hx_vs := mem_of_mem_oddVerts hx
                          have hx_lt := (hvs.mem_S x hx_vs).1
                          have hwx : w ≠ x := fun h => hw_not_vs (h ▸ hx_vs)
                          rw [array_getElem!_set! p w x (v : Int) (by have := hiinv.hp_sz; omega) (by have := hiinv.hp_sz; omega),
                            ite_eq_right_iff.mpr (fun h => absurd h hwx)]
                        have hflip_eq := edFlip_eq_flippedMatch hm.1 (fun _ h => h) hvs hroot_unm
                          w hw_lt hw_not_vs (p.set! w (v : Int)) hp'_w hp'_odd (n + 1) (by omega)
                        obtain ⟨hm', hrt', _, hout', hpres'⟩ := flippedMatch_spec hg hm (fun _ h => h)
                          hvs hroot_unm w hw_lt hbw_f hmw_eq hw_not_vs (hallow_vw.symm hg)
                        refine ⟨_, rfl, ?_⟩
                        rw [hflip_eq]
                        refine ⟨hm', hrt', hpres', fun u hu hbu => hout' u hu ?_⟩
                        intro hmem
                        simp only [List.mem_cons] at hmem
                        rcases hmem with rfl | hmem
                        · rw [hbw_f] at hbu; cases hbu
                        · rw [(hvs.mem_S u hmem).2] at hbu; cases hbu
                      · -- Discover odd vertex `w`, push its mate `mw`
                        have hmw_f : (matchInit[w]! == -1) = false := Bool.eq_false_iff.mpr hmw
                        have hmw_ne : matchInit[w]! ≠ -1 := by intro h; simp [h] at hmw_f
                        simp only [hmw_f, Bool.false_eq_true, ↓reduceIte]
                        obtain ⟨hmw_nu, hinv', hpw_ne', hwu_f'⟩ :=
                          discover_odd_step_preserves_EdmondsInv hg hm hroot_lt hroot_unm hiinv
                            v w hv_lt hv_used_now hallow_vw hw_nused hpw_eq hmw_ne
                        simp only [hmw_nu, Bool.not_false, ↓reduceIte]
                        refine ⟨rfl, rfl, hinv', by simp; omega,
                          fun j hj => by
                            rw [array_getElem!_push q _ j (by simp; omega),
                              ite_eq_left_iff.mpr (fun h => absurd (Nat.lt_of_lt_of_le hj hqle) h),
                              hqpref j hj],
                          fun idx' hlt hall => ?_⟩
                        by_cases heq : idx' < idx
                        · have hz_lt : nbrs[idx']! < n := hall.2.1
                          rcases hprev idx' heq hall with hsame | ⟨hpz, huz⟩ | ⟨j', hj1, hj2, hqj'⟩
                          · exact Or.inl hsame
                          · by_cases hzm : matchInit[w]!.toNat = nbrs[idx']!
                            · right; right
                              refine ⟨q.size, by omega, by simp, ?_⟩
                              rw [array_getElem!_push q _ q.size (by simp),
                                ite_eq_right_iff.mpr (fun h => by omega), hzm]
                            · right; left
                              refine ⟨?_, ?_⟩
                              · rw [array_getElem!_set! p w _ (v : Int) (by have := hiinv.hp_sz; omega) (by have := hiinv.hp_sz; omega)]
                                split_ifs <;> [omega; exact hpz]
                              · have hmw_lt : matchInit[w]!.toNat < n := by
                                  rcases hm.2 w hw_lt hbw_f with hneg | ⟨_, ha, _⟩
                                  · exact absurd hneg hmw_ne
                                  · exact ha.2.1
                                rw [array_getElem!_set! used _ _ true (by have := hiinv.hused_sz; omega) (by have := hiinv.hused_sz; omega),
                                  ite_eq_right_iff.mpr (fun h => absurd h hzm), huz]
                          · right; right
                            refine ⟨j', hj1, by simp; omega, ?_⟩
                            rw [array_getElem!_push q _ j' (by simp; omega),
                              ite_eq_left_iff.mpr (fun h => absurd hj2 h), hqj']
                        · have : idx' = idx := by omega
                          subst this; exact Or.inr (Or.inl ⟨hpw_ne', hwu_f'⟩)
                    · have hpw_f : (p[w]! == -1) = false := Bool.eq_false_iff.mpr hpw
                      have hpw_ne : p[w]! ≠ -1 := by intro h; simp [h] at hpw_f
                      simp only [hpw_f, Bool.false_eq_true, ↓reduceIte]
                      refine ⟨rfl, rfl, hiinv, hqle, hqpref, fun idx' hlt hall => ?_⟩
                      by_cases heq : idx' < idx
                      · exact hprev idx' heq hall
                      · have : idx' = idx := by omega
                        subst this; exact Or.inr (Or.inl ⟨hpw_ne, hw_nused⟩))
        generalize hinner_eq : (forIn (m := Id) (List.range' 0 nbrs.size) (none, matchInit, p0, base0, used0, q0) _) = innerRes at hinner ⊢
        rcases hinner with ⟨hiret, him, hiinv, hqle, hqpref, hprev⟩ | ⟨m', hret_eq, haug⟩
        · simp only [hiret]
          change OuterInv (k + 1) _
          refine ⟨rfl, him, ?_, rfl⟩
          refine
            { hiinv with
              hqh_le := Nat.succ_le_of_lt (Nat.lt_of_lt_of_le hq hqle)
              hscanned := fun j hj z hall => by
                dsimp only at hj ⊢
                by_cases hjk : j < k
                · rcases hiinv.hscanned j hjk z hall with hsame | hodd | ⟨j', hj1, hj2, hqj'⟩
                  · exact Or.inl hsame
                  · exact Or.inr (Or.inl hodd)
                  · by_cases hj'k : j' = k
                    · -- z = q[k] = v was JUST scanned! By symmetry, q[j] ∈ adj[v]!
                      subst j'
                      have hz_v : z = v := by rw [← hqj', hqpref k hq, hv_eq]
                      subst hz_v
                      have hqj_mem : innerRes.2.2.2.2.2[j]! ∈ nbrs := (hall.symm hg).2.2.2.2.1
                      have hqj_idx : ∃ idx' < nbrs.size, nbrs[idx']! = innerRes.2.2.2.2.2[j]! := by
                        obtain ⟨idx', hidx', heq⟩ := Array.mem_iff_getElem.mp hqj_mem
                        exact ⟨idx', hidx', by rw [getElem!_pos nbrs idx' hidx', heq]⟩
                      obtain ⟨idx', hidx', hne_eq⟩ := hqj_idx
                      have hsc_v := hprev idx' hidx' (hne_eq.symm ▸ hall.symm hg)
                      rw [hne_eq] at hsc_v
                      rcases hsc_v with hsame | ⟨_, hnu⟩ | ⟨j'', hj''1, hj''2, hqj''⟩
                      · exact Or.inl hsame.symm
                      · have hu_j := (hiinv.hq_lt j (Nat.lt_of_lt_of_le hjk hiinv.hqh_le)).2
                        rw [hnu] at hu_j; cases hu_j
                      · exfalso
                        have := hiinv.hq_nodup j j'' (Nat.lt_of_lt_of_le hjk hiinv.hqh_le) hj''2 hqj''.symm
                        omega
                    · exact Or.inr (Or.inr ⟨j', by omega, hj2, hqj'⟩)
                · have hjk_eq : j = k := by omega
                  subst j
                  have hqk_v : innerRes.2.2.2.2.2[k]! = v := (hqpref k hq).trans hv_eq
                  rw [hqk_v] at hall ⊢
                  obtain ⟨idx', hidx', heq⟩ := Array.mem_iff_getElem.mp hall.2.2.2.2.1
                  have hne_eq : nbrs[idx']! = z := by rw [getElem!_pos nbrs idx' hidx', heq]
                  have hsc := hprev idx' hidx' (hne_eq.symm ▸ hall)
                  rwa [hne_eq] at hsc }
        · simp only [hret_eq]
          show OuterDone _
          exact Or.inl ⟨m', rfl, haug⟩
      · simp only [hq, ↓reduceDIte]
        show OuterDone _
        exact Or.inr ⟨rfl, rfl, hinv, by dsimp only; have := hinv.hqh_le; omega⟩)
  -- Match `edmondsAugment`'s outer `forIn` with `outerStep` and finish!
  have h_eq : edmondsAugment n adj matchInit root blocked forbU forbV =
      Option.casesOn (forIn (m := Id) (List.range' 0 n) initSt outerStep).1 none (fun r => r) := by
    unfold edmondsAugment
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
      Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, Id.run_bind]
    dsimp only [Id.run, pure, bind]
    set_option linter.auxLemma false in
    unfold Break.runK.match_1
    rfl
  change match edmondsAugment n adj matchInit root blocked forbU forbV with
    | some m' => AugResultOk n adj matchInit root blocked forbU forbV m'
    | none => ¬ ∃ M, IsPerfectOnUnblocked n adj blocked forbU forbV M
  rw [h_eq]
  rcases houter with ⟨hret, hm_eq, hinv, hqh_n⟩ | (⟨m', hret, haug⟩ | ⟨hret, hm_eq, hinv, hdone⟩)
  · have hdone : (forIn (m := Id) (List.range' 0 n) initSt outerStep).2.2.2.2.2.2 =
        (forIn (m := Id) (List.range' 0 n) initSt outerStep).2.2.2.2.2.1.size := by
      have hle1 := hinv.hqh_le
      have hle2 := edmondsInv_q_le_n hinv
      omega
    rw [hret]
    exact edmondsInv_no_pm hg hm hroot_lt hinv hdone
  · rw [hret]; exact haug
  · rw [hret]
    exact edmondsInv_no_pm hg hm hroot_lt hinv hdone

/-!
## Section 4: Gadget Graph Reduction and Global Part 1 Proof (`part1_correct`)
-/

/-! ### 4A: Edge-Grid Characterization of Complete Solutions -/

private def cellDirOn (c : TraceCell) (d : Direction) : Bool :=
  cellEdgeReq c d == .on

private def combineReqSpec (r1 r2 : EdgeReq) : Option UInt8 :=
  match r1, r2 with
  | .free, .free => some 2
  | .on, .on | .on, .free | .free, .on => some 1
  | .off, .off | .off, .free | .free, .off => some 0
  | .on, .off | .off, .on => none

private lemma combineReqSpec_eq_some_two (c1 c2 : TraceCell) (d1 d2 : Direction)
    (h : combineReqSpec (cellEdgeReq c1 d1) (cellEdgeReq c2 d2) = some 2) :
    c1 = .damaged ∧ c2 = .damaged := by
  cases c1 <;> cases c2 <;> cases d1 <;> cases d2 <;>
    first | exact ⟨rfl, rfl⟩ | exact absurd h (by decide)

private lemma pipeFromDirs_of_deg_two (u d l r : Bool)
    (hdeg : u.toNat + d.toNat + l.toNat + r.toNat = 2) :
    let c := pipeFromDirs u d l r
    c ≠ .damaged ∧ c ≠ .obstruction ∧
    cellDirOn c .up = u ∧ cellDirOn c .down = d ∧
    cellDirOn c .left = l ∧ cellDirOn c .right = r := by
  cases u <;> cases d <;> cases l <;> cases r <;> first | (exfalso; revert hdeg; decide) | decide

private lemma cell_deg_two_of_pipe (c : TraceCell) (hnd : c ≠ .damaged) (hno : c ≠ .obstruction) :
    (cellDirOn c .up).toNat + (cellDirOn c .down).toNat +
    (cellDirOn c .left).toNat + (cellDirOn c .right).toNat = 2 ∧
    pipeFromDirs (cellDirOn c .up) (cellDirOn c .down) (cellDirOn c .left) (cellDirOn c .right) = c := by
  cases c <;> first | contradiction | decide

private lemma cellDirOn_eq_of_eq_or_pipe (c1 c2 : TraceCell)
    (h1 : c1 ≠ .damaged ∧ c1 ≠ .obstruction) (h2 : c2 ≠ .damaged ∧ c2 ≠ .obstruction)
    (hu : cellDirOn c1 .up = cellDirOn c2 .up)
    (hd : cellDirOn c1 .down = cellDirOn c2 .down)
    (hl : cellDirOn c1 .left = cellDirOn c2 .left)
    (hr : cellDirOn c1 .right = cellDirOn c2 .right) : c1 = c2 := by
  have hc1 := (cell_deg_two_of_pipe c1 h1.1 h1.2).2
  have hc2 := (cell_deg_two_of_pipe c2 h2.1 h2.2).2
  rw [← hc1, ← hc2, hu, hd, hl, hr]

private lemma cellEdgeReq_agree_complete (orig c : TraceCell) (d : Direction)
    (hext : match orig with | .damaged => c ≠ .obstruction | x => c = x)
    (hnd : c ≠ .damaged) :
    (cellEdgeReq orig d = .on → cellDirOn c d = true) ∧
    (cellEdgeReq orig d = .off → cellDirOn c d = false) := by
  cases orig <;> cases c <;> cases d <;> simp [cellEdgeReq, cellDirOn] at hext hnd ⊢

private lemma isValidCompleteSolution_iff (a b : Nat) [NeZero a] [NeZero b]
    (input S : Matrix (Fin a) (Fin b) TraceCell) :
    isValidCompleteSolution a b input S ↔
    (∀ (y : Fin a) (x : Fin b),
      S y x ≠ .damaged ∧
      (match input y x with | .damaged => S y x ≠ .obstruction | c => S y x = c)) ∧
    (∀ (y : Fin a) (x : Fin b),
      (y.val = 0 → cellDirOn (S y x) .up = false) ∧
      (y.val + 1 = a → cellDirOn (S y x) .down = false) ∧
      (x.val = 0 → cellDirOn (S y x) .left = false) ∧
      (x.val + 1 = b → cellDirOn (S y x) .right = false)) ∧
    (∀ (y : Fin a) (x : Nat) (hx : x < b) (hx1 : x + 1 < b),
      cellDirOn (S y ⟨x, hx⟩) .right = cellDirOn (S y ⟨x + 1, hx1⟩) .left) ∧
    (∀ (y : Nat) (hy : y < a) (hy1 : y + 1 < a) (x : Fin b),
      cellDirOn (S ⟨y, hy⟩ x) .down = cellDirOn (S ⟨y + 1, hy1⟩ x) .up) := by
  constructor
  · intro hS
    have hcell : ∀ (y : Fin a) (x : Fin b), S y x ≠ .damaged ∧
        (match input y x with | .damaged => S y x ≠ .obstruction | c => S y x = c) := by
      intro y x
      have ⟨h1, h2⟩ := hS x y
      refine ⟨?_, h1⟩
      intro hdam; rw [hdam] at h2; cases h2
    have hdir : ∀ (y : Fin a) (x : Fin b),
        (cellDirOn (S y x) .up = true → isUpValid a b false x y S) ∧
        (cellDirOn (S y x) .down = true → isDownValid a b false x y S) ∧
        (cellDirOn (S y x) .left = true → isLeftValid a b false x y S) ∧
        (cellDirOn (S y x) .right = true → isRightValid a b false x y S) := by
      intro y x
      have h2 := (hS x y).2
      cases hc : S y x <;> rw [hc] at h2 <;> simp [cellDirOn, cellEdgeReq] at h2 ⊢ <;>
        exact ⟨h2.1, h2.2⟩
    refine ⟨hcell, ?_, ?_, ?_⟩
    · intro y x
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro hy0; by_contra hne
        have htr : cellDirOn (S y x) .up = true := Bool.eq_true_of_not_eq_false hne
        have ⟨hgt, _⟩ := (hdir y x).1 htr
        have : y.val > 0 := hgt
        omega
      · intro hy1; by_contra hne
        have htr : cellDirOn (S y x) .down = true := Bool.eq_true_of_not_eq_false hne
        have ⟨hlt, _⟩ := (hdir y x).2.1 htr
        omega
      · intro hx0; by_contra hne
        have htr : cellDirOn (S y x) .left = true := Bool.eq_true_of_not_eq_false hne
        have ⟨hgt, _⟩ := (hdir y x).2.2.1 htr
        have : x.val > 0 := hgt
        omega
      · intro hx1; by_contra hne
        have htr : cellDirOn (S y x) .right = true := Bool.eq_true_of_not_eq_false hne
        have ⟨hlt, _⟩ := (hdir y x).2.2.2 htr
        omega
    · intro y x hx hx1
      apply Bool.eq_iff_iff.mpr
      constructor
      · intro hrt
        have ⟨_, hmatch⟩ := (hdir y ⟨x, hx⟩).2.2.2 hrt
        have hadd : (⟨x, hx⟩ : Fin b) + 1 = ⟨x + 1, hx1⟩ := fin_add_one_eq ⟨x, hx⟩ hx1
        rw [hadd] at hmatch
        cases hc : S y ⟨x + 1, hx1⟩ <;> rw [hc] at hmatch <;> simp [cellDirOn, cellEdgeReq] at hmatch ⊢
      · intro hlt
        have ⟨_, hmatch⟩ := (hdir y ⟨x + 1, hx1⟩).2.2.1 hlt
        have hsub : (⟨x + 1, hx1⟩ : Fin b) - 1 = ⟨x, hx⟩ := by
          have := fin_sub_one_eq (⟨x + 1, hx1⟩ : Fin b) (by omega)
          simpa using this
        rw [hsub] at hmatch
        cases hc : S y ⟨x, hx⟩ <;> rw [hc] at hmatch <;> simp [cellDirOn, cellEdgeReq] at hmatch ⊢
    · intro y hy hy1 x
      apply Bool.eq_iff_iff.mpr
      constructor
      · intro hdn
        have ⟨_, hmatch⟩ := (hdir ⟨y, hy⟩ x).2.1 hdn
        have hadd : (⟨y, hy⟩ : Fin a) + 1 = ⟨y + 1, hy1⟩ := fin_add_one_eq ⟨y, hy⟩ hy1
        rw [hadd] at hmatch
        cases hc : S ⟨y + 1, hy1⟩ x <;> rw [hc] at hmatch <;> simp [cellDirOn, cellEdgeReq] at hmatch ⊢
      · intro hup
        have ⟨_, hmatch⟩ := (hdir ⟨y + 1, hy1⟩ x).1 hup
        have hsub : (⟨y + 1, hy1⟩ : Fin a) - 1 = ⟨y, hy⟩ := by
          have := fin_sub_one_eq (⟨y + 1, hy1⟩ : Fin a) (by omega)
          simpa using this
        rw [hsub] at hmatch
        cases hc : S ⟨y, hy⟩ x <;> rw [hc] at hmatch <;> simp [cellDirOn, cellEdgeReq] at hmatch ⊢
  · rintro ⟨hcell, hbdy, hhor, hver⟩
    intro x y
    refine ⟨(hcell y x).2, ?_⟩
    have hup_ok : cellDirOn (S y x) .up = true → isUpValid a b false x y S := by
      intro hon
      have hy_pos : y.val > 0 := by
        by_contra h0; have : y.val = 0 := by omega
        rw [(hbdy y x).1 this] at hon; cases hon
      have hsub : y - 1 = ⟨y.val - 1, by omega⟩ := fin_sub_one_eq y hy_pos
      have hdn : cellDirOn (S (y - 1) x) .down = true := by
        rw [hsub]
        have heq := hver (y.val - 1) (by omega) (by omega) x
        have hfin : (⟨y.val - 1 + 1, by omega⟩ : Fin a) = y := Fin.ext (by dsimp; omega)
        rw [hfin] at heq; rw [heq]; exact hon
      refine ⟨hy_pos, ?_⟩
      cases hc : S (y - 1) x <;> rw [hc] at hdn <;> simp [cellDirOn, cellEdgeReq] at hdn ⊢
    have hdn_ok : cellDirOn (S y x) .down = true → isDownValid a b false x y S := by
      intro hon
      have hy1 : y.val + 1 < a := by
        by_contra hge; have : y.val + 1 = a := by omega
        rw [(hbdy y x).2.1 this] at hon; cases hon
      have hadd : y + 1 = ⟨y.val + 1, hy1⟩ := fin_add_one_eq y hy1
      have hup : cellDirOn (S (y + 1) x) .up = true := by
        rw [hadd]
        have heq := hver y.val y.isLt hy1 x
        rw [← heq]; exact hon
      refine ⟨hy1, ?_⟩
      cases hc : S (y + 1) x <;> rw [hc] at hup <;> simp [cellDirOn, cellEdgeReq] at hup ⊢
    have hlt_ok : cellDirOn (S y x) .left = true → isLeftValid a b false x y S := by
      intro hon
      have hx_pos : x.val > 0 := by
        by_contra h0; have : x.val = 0 := by omega
        rw [(hbdy y x).2.2.1 this] at hon; cases hon
      have hsub : x - 1 = ⟨x.val - 1, by omega⟩ := fin_sub_one_eq x hx_pos
      have hrt : cellDirOn (S y (x - 1)) .right = true := by
        rw [hsub]
        have heq := hhor y (x.val - 1) (by omega) (by omega)
        have hfin : (⟨x.val - 1 + 1, by omega⟩ : Fin b) = x := Fin.ext (by dsimp; omega)
        rw [hfin] at heq; rw [heq]; exact hon
      refine ⟨hx_pos, ?_⟩
      cases hc : S y (x - 1) <;> rw [hc] at hrt <;> simp [cellDirOn, cellEdgeReq] at hrt ⊢
    have hrt_ok : cellDirOn (S y x) .right = true → isRightValid a b false x y S := by
      intro hon
      have hx1 : x.val + 1 < b := by
        by_contra hge; have : x.val + 1 = b := by omega
        rw [(hbdy y x).2.2.2 this] at hon; cases hon
      have hadd : x + 1 = ⟨x.val + 1, hx1⟩ := fin_add_one_eq x hx1
      have hlt : cellDirOn (S y (x + 1)) .left = true := by
        rw [hadd]
        have heq := hhor y x.val x.isLt hx1
        rw [← heq]; exact hon
      refine ⟨hx1, ?_⟩
      cases hc : S y (x + 1) <;> rw [hc] at hlt <;> simp [cellDirOn, cellEdgeReq] at hlt ⊢
    have hnd := (hcell y x).1
    cases hc : S y x
    · trivial
    · exact absurd hc hnd
    · exact ⟨hup_ok (by rw [hc]; rfl), hdn_ok (by rw [hc]; rfl)⟩
    · exact ⟨hlt_ok (by rw [hc]; rfl), hrt_ok (by rw [hc]; rfl)⟩
    · exact ⟨hdn_ok (by rw [hc]; rfl), hrt_ok (by rw [hc]; rfl)⟩
    · exact ⟨hdn_ok (by rw [hc]; rfl), hlt_ok (by rw [hc]; rfl)⟩
    · exact ⟨hup_ok (by rw [hc]; rfl), hrt_ok (by rw [hc]; rfl)⟩
    · exact ⟨hup_ok (by rw [hc]; rfl), hlt_ok (by rw [hc]; rfl)⟩

private def solEdgeBit (grid : Grid)
    (S : Matrix (Fin grid.rows) (Fin grid.cols) TraceCell) (slot : Nat) : Bool :=
  let R := grid.rows; let C := grid.cols; let numCells := R * C
  if slot < numCells then
    let y := slot / C; let x := slot % C
    if hy : y < R then if hx : x < C then cellDirOn (S ⟨y, hy⟩ ⟨x, hx⟩) .right else false else false
  else if slot < 2 * numCells then
    let s := slot - numCells; let y := s / C; let x := s % C
    if hy : y < R then if hx : x < C then cellDirOn (S ⟨y, hy⟩ ⟨x, hx⟩) .down else false else false
  else false

private lemma solEdgeBit_hor (grid : Grid) (S : Matrix (Fin grid.rows) (Fin grid.cols) TraceCell)
    (y x : Nat) (hy : y < grid.rows) (hx : x < grid.cols) :
    solEdgeBit grid S (y * grid.cols + x) = cellDirOn (S ⟨y, hy⟩ ⟨x, hx⟩) .right := by
  have hlt : y * grid.cols + x < grid.rows * grid.cols := by nlinarith
  have hdiv : (y * grid.cols + x) / grid.cols = y := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hx, Nat.add_zero]
  have hmod : (y * grid.cols + x) % grid.cols = x := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hx]
  unfold solEdgeBit
  simp only [hlt, ↓reduceIte, hdiv, hmod, hy, hx, ↓reduceDIte]

private lemma solEdgeBit_ver (grid : Grid) (S : Matrix (Fin grid.rows) (Fin grid.cols) TraceCell)
    (y x : Nat) (hy : y < grid.rows) (hx : x < grid.cols) :
    solEdgeBit grid S (grid.rows * grid.cols + y * grid.cols + x) =
      cellDirOn (S ⟨y, hy⟩ ⟨x, hx⟩) .down := by
  have hlt1 : y * grid.cols + x < grid.rows * grid.cols := by nlinarith
  have hge : ¬ (grid.rows * grid.cols + y * grid.cols + x < grid.rows * grid.cols) := by omega
  have hlt2 : grid.rows * grid.cols + y * grid.cols + x < 2 * (grid.rows * grid.cols) := by omega
  have hsub : grid.rows * grid.cols + y * grid.cols + x - grid.rows * grid.cols = y * grid.cols + x := by omega
  have hdiv : (y * grid.cols + x) / grid.cols = y := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hx, Nat.add_zero]
  have hmod : (y * grid.cols + x) % grid.cols = x := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hx]
  unfold solEdgeBit
  simp only [hge, ↓reduceIte, hlt2, hsub, hdiv, hmod, hy, hx, ↓reduceDIte]

/--
Specification of the edge classification built by Phases 1–2 of `solvePart1`.
-/
private structure GridEdgeSpec (grid : Grid) (edgeState : Array UInt8)
    (forcedDeg : Array Nat) (freeEdgeList : Array (Nat × Nat × Nat)) : Prop where
  hes_sz : edgeState.size = 2 * (grid.rows * grid.cols)
  hfd_sz : forcedDeg.size = grid.rows * grid.cols
  hhor : ∀ (y : Nat) (hy : y < grid.rows) (x : Nat) (hx : x < grid.cols) (hx1 : x + 1 < grid.cols),
    combineReqSpec (cellEdgeReq (grid.cells ⟨y, hy⟩ ⟨x, hx⟩) .right)
      (cellEdgeReq (grid.cells ⟨y, hy⟩ ⟨x + 1, hx1⟩) .left) = some edgeState[y * grid.cols + x]!
  hver : ∀ (y : Nat) (hy : y < grid.rows) (hy1 : y + 1 < grid.rows) (x : Nat) (hx : x < grid.cols),
    combineReqSpec (cellEdgeReq (grid.cells ⟨y, hy⟩ ⟨x, hx⟩) .down)
      (cellEdgeReq (grid.cells ⟨y + 1, hy1⟩ ⟨x, hx⟩) .up) =
      some edgeState[grid.rows * grid.cols + y * grid.cols + x]!
  hfd_eq : ∀ (y : Nat) (hy : y < grid.rows) (x : Nat) (hx : x < grid.cols),
    let R := grid.rows; let C := grid.cols; let numCells := R * C
    forcedDeg[y * C + x]! =
      (if y > 0 then (edgeState[numCells + (y - 1) * C + x]! == 1).toNat else 0) +
      (if y + 1 < R then (edgeState[numCells + y * C + x]! == 1).toNat else 0) +
      (if x > 0 then (edgeState[y * C + (x - 1)]! == 1).toNat else 0) +
      (if x + 1 < C then (edgeState[y * C + x]! == 1).toNat else 0)
  hfree_nodup : ∀ i j, i < freeEdgeList.size → j < freeEdgeList.size →
    freeEdgeList[i]!.1 = freeEdgeList[j]!.1 → i = j
  hfree_valid : ∀ i < freeEdgeList.size,
    let R := grid.rows; let C := grid.cols; let numCells := R * C
    edgeState[freeEdgeList[i]!.1]! = 2 ∧
    ((∃ (y : Nat) (hy : y < R) (x : Nat) (hx : x < C) (hx1 : x + 1 < C),
        freeEdgeList[i]!.1 = y * C + x ∧ freeEdgeList[i]!.2.1 = y * C + x ∧ freeEdgeList[i]!.2.2 = y * C + (x + 1)) ∨
     (∃ (y : Nat) (hy : y < R) (hy1 : y + 1 < R) (x : Nat) (hx : x < C),
        freeEdgeList[i]!.1 = numCells + y * C + x ∧ freeEdgeList[i]!.2.1 = y * C + x ∧ freeEdgeList[i]!.2.2 = (y + 1) * C + x))
  hfree_cov_hor : ∀ (y : Nat) (hy : y < grid.rows) (x : Nat) (hx : x < grid.cols) (hx1 : x + 1 < grid.cols),
    edgeState[y * grid.cols + x]! = 2 →
    ∃ i < freeEdgeList.size, freeEdgeList[i]! = (y * grid.cols + x, y * grid.cols + x, y * grid.cols + (x + 1))
  hfree_cov_ver : ∀ (y : Nat) (hy : y < grid.rows) (hy1 : y + 1 < grid.rows) (x : Nat) (hx : x < grid.cols),
    edgeState[grid.rows * grid.cols + y * grid.cols + x]! = 2 →
    ∃ i < freeEdgeList.size, freeEdgeList[i]! =
      (grid.rows * grid.cols + y * grid.cols + x, y * grid.cols + x, (y + 1) * grid.cols + x)

private lemma GridEdgeSpec.free_uv_props {grid edgeState forcedDeg freeEdgeList}
    (hge : GridEdgeSpec grid edgeState forcedDeg freeEdgeList)
    (i : Nat) (hi : i < freeEdgeList.size) :
    freeEdgeList[i]!.1 < 2 * (grid.rows * grid.cols) ∧
    freeEdgeList[i]!.2.1 < grid.rows * grid.cols ∧ freeEdgeList[i]!.2.2 < grid.rows * grid.cols ∧
    freeEdgeList[i]!.2.1 ≠ freeEdgeList[i]!.2.2 ∧
    grid.cells ⟨freeEdgeList[i]!.2.1 / grid.cols, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact (by
      rcases (hge.hfree_valid i hi).2 with ⟨y, hy, x, hx, hx1, _, hu, _⟩ | ⟨y, hy, hy1, x, hx, _, hu, _⟩
      · rw [hu]; nlinarith
      · rw [hu]; nlinarith))⟩
      ⟨freeEdgeList[i]!.2.1 % grid.cols, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne grid.cols))⟩ = .damaged ∧
    grid.cells ⟨freeEdgeList[i]!.2.2 / grid.cols, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact (by
      rcases (hge.hfree_valid i hi).2 with ⟨y, hy, x, hx, hx1, _, _, hv⟩ | ⟨y, hy, hy1, x, hx, _, _, hv⟩
      · rw [hv]; nlinarith
      · rw [hv]; nlinarith))⟩
      ⟨freeEdgeList[i]!.2.2 % grid.cols, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne grid.cols))⟩ = .damaged := by
  have ⟨hes2, hslot⟩ := hge.hfree_valid i hi
  have hCpos : 0 < grid.cols := Nat.pos_of_ne_zero (NeZero.ne grid.cols)
  rcases hslot with ⟨y, hy, x, hx, hx1, hs, hu, hv⟩ | ⟨y, hy, hy1, x, hx, hs, hu, hv⟩
  · have hcomb := hge.hhor y hy x hx hx1
    rw [← hs, hes2] at hcomb
    have hreq : cellEdgeReq (grid.cells ⟨y, hy⟩ ⟨x, hx⟩) .right = .free ∧
        cellEdgeReq (grid.cells ⟨y, hy⟩ ⟨x + 1, hx1⟩) .left = .free := by
      cases h1 : cellEdgeReq (grid.cells ⟨y, hy⟩ ⟨x, hx⟩) .right <;>
        cases h2 : cellEdgeReq (grid.cells ⟨y, hy⟩ ⟨x + 1, hx1⟩) .left <;>
        simp [combineReqSpec, h1, h2] at hcomb ⊢
    have hdu : grid.cells ⟨y, hy⟩ ⟨x, hx⟩ = .damaged := by
      cases hc : grid.cells ⟨y, hy⟩ ⟨x, hx⟩ <;> simp [cellEdgeReq, hc] at hreq ⊢
    have hdv : grid.cells ⟨y, hy⟩ ⟨x + 1, hx1⟩ = .damaged := by
      cases hc : grid.cells ⟨y, hy⟩ ⟨x + 1, hx1⟩ <;> simp [cellEdgeReq, hc] at hreq ⊢
    have hu_lt : y * grid.cols + x < grid.rows * grid.cols := by nlinarith
    have hv_lt : y * grid.cols + (x + 1) < grid.rows * grid.cols := by nlinarith
    have hu_div : (y * grid.cols + x) / grid.cols = y := by
      rw [Nat.mul_comm, Nat.mul_add_div hCpos, Nat.div_eq_of_lt hx, Nat.add_zero]
    have hu_mod : (y * grid.cols + x) % grid.cols = x := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hx]
    have hv_div : (y * grid.cols + (x + 1)) / grid.cols = y := by
      rw [Nat.mul_comm, Nat.mul_add_div hCpos, Nat.div_eq_of_lt hx1, Nat.add_zero]
    have hv_mod : (y * grid.cols + (x + 1)) % grid.cols = x + 1 := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hx1]
    refine ⟨by rw [hs]; omega, by rw [hu]; exact hu_lt, by rw [hv]; exact hv_lt, by rw [hu, hv]; omega, ?_, ?_⟩
    · convert hdu using 2
      · exact Fin.ext (by dsimp only; rw [hu]; exact hu_div)
      · exact Fin.ext (by dsimp only; rw [hu]; exact hu_mod)
    · convert hdv using 2
      · exact Fin.ext (by dsimp only; rw [hv]; exact hv_div)
      · exact Fin.ext (by dsimp only; rw [hv]; exact hv_mod)
  · have hcomb := hge.hver y hy hy1 x hx
    rw [← hs, hes2] at hcomb
    have hreq : cellEdgeReq (grid.cells ⟨y, hy⟩ ⟨x, hx⟩) .down = .free ∧
        cellEdgeReq (grid.cells ⟨y + 1, hy1⟩ ⟨x, hx⟩) .up = .free := by
      cases h1 : cellEdgeReq (grid.cells ⟨y, hy⟩ ⟨x, hx⟩) .down <;>
        cases h2 : cellEdgeReq (grid.cells ⟨y + 1, hy1⟩ ⟨x, hx⟩) .up <;>
        simp [combineReqSpec, h1, h2] at hcomb ⊢
    have hdu : grid.cells ⟨y, hy⟩ ⟨x, hx⟩ = .damaged := by
      cases hc : grid.cells ⟨y, hy⟩ ⟨x, hx⟩ <;> simp [cellEdgeReq, hc] at hreq ⊢
    have hdv : grid.cells ⟨y + 1, hy1⟩ ⟨x, hx⟩ = .damaged := by
      cases hc : grid.cells ⟨y + 1, hy1⟩ ⟨x, hx⟩ <;> simp [cellEdgeReq, hc] at hreq ⊢
    have hu_lt : y * grid.cols + x < grid.rows * grid.cols := by nlinarith
    have hv_lt : (y + 1) * grid.cols + x < grid.rows * grid.cols := by nlinarith
    have hu_div : (y * grid.cols + x) / grid.cols = y := by
      rw [Nat.mul_comm, Nat.mul_add_div hCpos, Nat.div_eq_of_lt hx, Nat.add_zero]
    have hu_mod : (y * grid.cols + x) % grid.cols = x := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hx]
    have hv_div : ((y + 1) * grid.cols + x) / grid.cols = y + 1 := by
      rw [Nat.mul_comm, Nat.mul_add_div hCpos, Nat.div_eq_of_lt hx, Nat.add_zero]
    have hv_mod : ((y + 1) * grid.cols + x) % grid.cols = x := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hx]
    refine ⟨by rw [hs]; omega, by rw [hu]; exact hu_lt, by rw [hv]; exact hv_lt, by rw [hu, hv]; nlinarith, ?_, ?_⟩
    · convert hdu using 2
      · exact Fin.ext (by dsimp only; rw [hu]; exact hu_div)
      · exact Fin.ext (by dsimp only; rw [hu]; exact hu_mod)
    · convert hdv using 2
      · exact Fin.ext (by dsimp only; rw [hv]; exact hv_div)
      · exact Fin.ext (by dsimp only; rw [hv]; exact hv_mod)

private lemma GridEdgeSpec.edge_forced_complete {grid edgeState forcedDeg freeEdgeList}
    (hge : GridEdgeSpec grid edgeState forcedDeg freeEdgeList)
    (S : Matrix (Fin grid.rows) (Fin grid.cols) TraceCell)
    (hS : isValidCompleteSolution grid.rows grid.cols grid.cells S) :
    (∀ (y : Nat) (hy : y < grid.rows) (x : Nat) (hx : x < grid.cols) (hx1 : x + 1 < grid.cols),
      (edgeState[y * grid.cols + x]! = 0 → solEdgeBit grid S (y * grid.cols + x) = false) ∧
      (edgeState[y * grid.cols + x]! = 1 → solEdgeBit grid S (y * grid.cols + x) = true)) ∧
    (∀ (y : Nat) (hy : y < grid.rows) (hy1 : y + 1 < grid.rows) (x : Nat) (hx : x < grid.cols),
      (edgeState[grid.rows * grid.cols + y * grid.cols + x]! = 0 →
        solEdgeBit grid S (grid.rows * grid.cols + y * grid.cols + x) = false) ∧
      (edgeState[grid.rows * grid.cols + y * grid.cols + x]! = 1 →
        solEdgeBit grid S (grid.rows * grid.cols + y * grid.cols + x) = true)) := by
  have ⟨hcell, _, hhor_S, hver_S⟩ := (isValidCompleteSolution_iff _ _ _ _).mp hS
  constructor
  · intro y hy x hx hx1
    have hcomb := hge.hhor y hy x hx hx1
    have h1 := cellEdgeReq_agree_complete _ _ .right (hcell ⟨y, hy⟩ ⟨x, hx⟩).2 (hcell ⟨y, hy⟩ ⟨x, hx⟩).1
    have h2 := cellEdgeReq_agree_complete _ _ .left (hcell ⟨y, hy⟩ ⟨x + 1, hx1⟩).2 (hcell ⟨y, hy⟩ ⟨x + 1, hx1⟩).1
    have hag := hhor_S ⟨y, hy⟩ x hx hx1
    rw [solEdgeBit_hor grid S y x hy hx]
    constructor <;> intro hst <;> rw [hst] at hcomb
    · cases hr1 : cellEdgeReq (grid.cells ⟨y, hy⟩ ⟨x, hx⟩) .right <;>
        cases hr2 : cellEdgeReq (grid.cells ⟨y, hy⟩ ⟨x + 1, hx1⟩) .left <;>
        simp [combineReqSpec, hr1, hr2] at hcomb
      · exact h1.2 hr1
      · exact h1.2 hr1
      · rw [hag]; exact h2.2 hr2
    · cases hr1 : cellEdgeReq (grid.cells ⟨y, hy⟩ ⟨x, hx⟩) .right <;>
        cases hr2 : cellEdgeReq (grid.cells ⟨y, hy⟩ ⟨x + 1, hx1⟩) .left <;>
        simp [combineReqSpec, hr1, hr2] at hcomb
      · exact h1.1 hr1
      · exact h1.1 hr1
      · rw [hag]; exact h2.1 hr2
  · intro y hy hy1 x hx
    have hcomb := hge.hver y hy hy1 x hx
    have h1 := cellEdgeReq_agree_complete _ _ .down (hcell ⟨y, hy⟩ ⟨x, hx⟩).2 (hcell ⟨y, hy⟩ ⟨x, hx⟩).1
    have h2 := cellEdgeReq_agree_complete _ _ .up (hcell ⟨y + 1, hy1⟩ ⟨x, hx⟩).2 (hcell ⟨y + 1, hy1⟩ ⟨x, hx⟩).1
    have hag := hver_S y hy hy1 ⟨x, hx⟩
    rw [solEdgeBit_ver grid S y x hy hx]
    constructor <;> intro hst <;> rw [hst] at hcomb
    · cases hr1 : cellEdgeReq (grid.cells ⟨y, hy⟩ ⟨x, hx⟩) .down <;>
        cases hr2 : cellEdgeReq (grid.cells ⟨y + 1, hy1⟩ ⟨x, hx⟩) .up <;>
        simp [combineReqSpec, hr1, hr2] at hcomb
      · exact h1.2 hr1
      · exact h1.2 hr1
      · rw [hag]; exact h2.2 hr2
    · cases hr1 : cellEdgeReq (grid.cells ⟨y, hy⟩ ⟨x, hx⟩) .down <;>
        cases hr2 : cellEdgeReq (grid.cells ⟨y + 1, hy1⟩ ⟨x, hx⟩) .up <;>
        simp [combineReqSpec, hr1, hr2] at hcomb
      · exact h1.1 hr1
      · exact h1.1 hr1
      · rw [hag]; exact h2.1 hr2

private lemma GridEdgeSpec.edgeState_vals {grid edgeState forcedDeg freeEdgeList}
    (hge : GridEdgeSpec grid edgeState forcedDeg freeEdgeList) :
    (∀ (y : Nat) (hy : y < grid.rows) (x : Nat) (hx : x < grid.cols) (hx1 : x + 1 < grid.cols),
      edgeState[y * grid.cols + x]! = 0 ∨ edgeState[y * grid.cols + x]! = 1 ∨ edgeState[y * grid.cols + x]! = 2) ∧
    (∀ (y : Nat) (hy : y < grid.rows) (hy1 : y + 1 < grid.rows) (x : Nat) (hx : x < grid.cols),
      edgeState[grid.rows * grid.cols + y * grid.cols + x]! = 0 ∨
      edgeState[grid.rows * grid.cols + y * grid.cols + x]! = 1 ∨
      edgeState[grid.rows * grid.cols + y * grid.cols + x]! = 2) := by
  constructor
  · intro y hy x hx hx1
    have h := hge.hhor y hy x hx hx1
    cases r1 : cellEdgeReq (grid.cells ⟨y, hy⟩ ⟨x, hx⟩) .right <;>
      cases r2 : cellEdgeReq (grid.cells ⟨y, hy⟩ ⟨x + 1, hx1⟩) .left <;>
      simp [combineReqSpec, r1, r2] at h <;>
      first | (left; exact h.symm) | (right; left; exact h.symm) | (right; right; exact h.symm)
  · intro y hy hy1 x hx
    have h := hge.hver y hy hy1 x hx
    cases r1 : cellEdgeReq (grid.cells ⟨y, hy⟩ ⟨x, hx⟩) .down <;>
      cases r2 : cellEdgeReq (grid.cells ⟨y + 1, hy1⟩ ⟨x, hx⟩) .up <;>
      simp [combineReqSpec, r1, r2] at h <;>
      first | (left; exact h.symm) | (right; left; exact h.symm) | (right; right; exact h.symm)

private lemma GridEdgeSpec.forcedDeg_plus_free {grid edgeState forcedDeg freeEdgeList}
    (hge : GridEdgeSpec grid edgeState forcedDeg freeEdgeList)
    (S : Matrix (Fin grid.rows) (Fin grid.cols) TraceCell)
    (hS : isValidCompleteSolution grid.rows grid.cols grid.cells S)
    (y : Nat) (hy : y < grid.rows) (x : Nat) (hx : x < grid.cols)
    (hdam : grid.cells ⟨y, hy⟩ ⟨x, hx⟩ = .damaged) :
    let R := grid.rows; let C := grid.cols; let numCells := R * C
    forcedDeg[y * C + x]! +
      (if y > 0 then (edgeState[numCells + (y - 1) * C + x]! == 2 &&
          solEdgeBit grid S (numCells + (y - 1) * C + x)).toNat else 0) +
      (if y + 1 < R then (edgeState[numCells + y * C + x]! == 2 &&
          solEdgeBit grid S (numCells + y * C + x)).toNat else 0) +
      (if x > 0 then (edgeState[y * C + (x - 1)]! == 2 &&
          solEdgeBit grid S (y * C + (x - 1))).toNat else 0) +
      (if x + 1 < C then (edgeState[y * C + x]! == 2 &&
          solEdgeBit grid S (y * C + x)).toNat else 0) = 2 := by
  have ⟨hcell, hbdy, hhor_S, hver_S⟩ := (isValidCompleteSolution_iff _ _ _ _).mp hS
  have ⟨hnd, hno⟩ := hcell ⟨y, hy⟩ ⟨x, hx⟩
  rw [hdam] at hno
  have hdeg2 := (cell_deg_two_of_pipe (S ⟨y, hy⟩ ⟨x, hx⟩) hnd hno).1
  have ⟨hfor_h, hfor_v⟩ := hge.edge_forced_complete S hS
  have ⟨hval_h, hval_v⟩ := hge.edgeState_vals
  have hup : (if y > 0 then (edgeState[grid.rows * grid.cols + (y - 1) * grid.cols + x]! == 1).toNat else 0) +
      (if y > 0 then (edgeState[grid.rows * grid.cols + (y - 1) * grid.cols + x]! == 2 &&
        solEdgeBit grid S (grid.rows * grid.cols + (y - 1) * grid.cols + x)).toNat else 0) =
      (cellDirOn (S ⟨y, hy⟩ ⟨x, hx⟩) .up).toNat := by
    by_cases hy0 : y > 0
    · simp only [hy0, ↓reduceIte]
      have hbit : solEdgeBit grid S (grid.rows * grid.cols + (y - 1) * grid.cols + x) =
          cellDirOn (S ⟨y, hy⟩ ⟨x, hx⟩) .up := by
        rw [solEdgeBit_ver grid S (y - 1) x (by omega) hx]
        have heq := hver_S (y - 1) (by omega) (by omega) ⟨x, hx⟩
        have hfin : (⟨y - 1 + 1, by omega⟩ : Fin grid.rows) = ⟨y, hy⟩ := Fin.ext (by dsimp; omega)
        rw [hfin] at heq; exact heq
      rcases hval_v (y - 1) (by omega) (by omega) x hx with h0 | h1 | h2
      · have hf := (hfor_v (y - 1) (by omega) (by omega) x hx).1 h0
        rw [hbit] at hf; simp [h0, hf]
      · have ht := (hfor_v (y - 1) (by omega) (by omega) x hx).2 h1
        rw [hbit] at ht; simp [h1, ht]
      · rw [h2, hbit]; simp
    · simp only [hy0, ↓reduceIte, Nat.add_zero]
      have : y = 0 := by omega
      rw [(hbdy ⟨y, hy⟩ ⟨x, hx⟩).1 this]; rfl
  have hdn : (if y + 1 < grid.rows then (edgeState[grid.rows * grid.cols + y * grid.cols + x]! == 1).toNat else 0) +
      (if y + 1 < grid.rows then (edgeState[grid.rows * grid.cols + y * grid.cols + x]! == 2 &&
        solEdgeBit grid S (grid.rows * grid.cols + y * grid.cols + x)).toNat else 0) =
      (cellDirOn (S ⟨y, hy⟩ ⟨x, hx⟩) .down).toNat := by
    by_cases hy1 : y + 1 < grid.rows
    · simp only [hy1, ↓reduceIte]
      have hbit : solEdgeBit grid S (grid.rows * grid.cols + y * grid.cols + x) =
          cellDirOn (S ⟨y, hy⟩ ⟨x, hx⟩) .down := solEdgeBit_ver grid S y x hy hx
      rcases hval_v y hy hy1 x hx with h0 | h1 | h2
      · have hf := (hfor_v y hy hy1 x hx).1 h0
        rw [hbit] at hf; simp [h0, hf]
      · have ht := (hfor_v y hy hy1 x hx).2 h1
        rw [hbit] at ht; simp [h1, ht]
      · rw [h2, hbit]; simp
    · simp only [hy1, ↓reduceIte, Nat.add_zero]
      have : y + 1 = grid.rows := by omega
      rw [(hbdy ⟨y, hy⟩ ⟨x, hx⟩).2.1 this]; rfl
  have hlt : (if x > 0 then (edgeState[y * grid.cols + (x - 1)]! == 1).toNat else 0) +
      (if x > 0 then (edgeState[y * grid.cols + (x - 1)]! == 2 &&
        solEdgeBit grid S (y * grid.cols + (x - 1))).toNat else 0) =
      (cellDirOn (S ⟨y, hy⟩ ⟨x, hx⟩) .left).toNat := by
    by_cases hx0 : x > 0
    · simp only [hx0, ↓reduceIte]
      have hbit : solEdgeBit grid S (y * grid.cols + (x - 1)) =
          cellDirOn (S ⟨y, hy⟩ ⟨x, hx⟩) .left := by
        rw [solEdgeBit_hor grid S y (x - 1) hy (by omega)]
        have heq := hhor_S ⟨y, hy⟩ (x - 1) (by omega) (by omega)
        have hfin : (⟨x - 1 + 1, by omega⟩ : Fin grid.cols) = ⟨x, hx⟩ := Fin.ext (by dsimp; omega)
        rw [hfin] at heq; exact heq
      rcases hval_h y hy (x - 1) (by omega) (by omega) with h0 | h1 | h2
      · have hf := (hfor_h y hy (x - 1) (by omega) (by omega)).1 h0
        rw [hbit] at hf; simp [h0, hf]
      · have ht := (hfor_h y hy (x - 1) (by omega) (by omega)).2 h1
        rw [hbit] at ht; simp [h1, ht]
      · rw [h2, hbit]; simp
    · simp only [hx0, ↓reduceIte, Nat.add_zero]
      have : x = 0 := by omega
      rw [(hbdy ⟨y, hy⟩ ⟨x, hx⟩).2.2.1 this]; rfl
  have hrt : (if x + 1 < grid.cols then (edgeState[y * grid.cols + x]! == 1).toNat else 0) +
      (if x + 1 < grid.cols then (edgeState[y * grid.cols + x]! == 2 &&
        solEdgeBit grid S (y * grid.cols + x)).toNat else 0) =
      (cellDirOn (S ⟨y, hy⟩ ⟨x, hx⟩) .right).toNat := by
    by_cases hx1 : x + 1 < grid.cols
    · simp only [hx1, ↓reduceIte]
      have hbit : solEdgeBit grid S (y * grid.cols + x) =
          cellDirOn (S ⟨y, hy⟩ ⟨x, hx⟩) .right := solEdgeBit_hor grid S y x hy hx
      rcases hval_h y hy x hx hx1 with h0 | h1 | h2
      · have hf := (hfor_h y hy x hx hx1).1 h0
        rw [hbit] at hf; simp [h0, hf]
      · have ht := (hfor_h y hy x hx hx1).2 h1
        rw [hbit] at ht; simp [h1, ht]
      · rw [h2, hbit]; simp
    · simp only [hx1, ↓reduceIte, Nat.add_zero]
      have : x + 1 = grid.cols := by omega
      rw [(hbdy ⟨y, hy⟩ ⟨x, hx⟩).2.2.2 this]; rfl
  dsimp only
  rw [hge.hfd_eq y hy x hx]
  omega

/-! ### 4B: Gadget Graph `G'` Invariant, `pmToSol`, `solToPM`, and Parity Helper -/

/--
Specification of the Tutte/Cornuéjols gadget graph `G'` built by Phases 3–4 of `solvePart1`.
-/
private structure GadgetGraph (grid : Grid) (edgeState : Array UInt8)
    (forcedDeg : Array Nat) (freeEdgeList : Array (Nat × Nat × Nat))
    (cellVerts : Array (Array Nat)) (freeEdgeVerts : Array (Nat × Nat × Nat))
    (nVerts : Nat) (adj : Array (Array Nat)) : Prop where
  hge : GridEdgeSpec grid edgeState forcedDeg freeEdgeList
  hcv_sz : cellVerts.size = grid.rows * grid.cols
  hfev_sz : freeEdgeVerts.size = freeEdgeList.size
  hfev_slot : ∀ i < freeEdgeList.size, freeEdgeVerts[i]!.1 = freeEdgeList[i]!.1
  hcv_card : ∀ (y : Nat) (hy : y < grid.rows) (x : Nat) (hx : x < grid.cols),
    let cid := y * grid.cols + x
    if grid.cells ⟨y, hy⟩ ⟨x, hx⟩ = .damaged then
      forcedDeg[cid]! ≤ 2 ∧ cellVerts[cid]!.size = 2 - forcedDeg[cid]!
    else
      cellVerts[cid]!.size = 0
  hcv_lt : ∀ cid < grid.rows * grid.cols, ∀ p < cellVerts[cid]!.size, (cellVerts[cid]!)[p]! < nVerts
  hcv_nodup : ∀ cid1 cid2, cid1 < grid.rows * grid.cols → cid2 < grid.rows * grid.cols →
    ∀ p1 < cellVerts[cid1]!.size, ∀ p2 < cellVerts[cid2]!.size,
      (cellVerts[cid1]!)[p1]! = (cellVerts[cid2]!)[p2]! → cid1 = cid2 ∧ p1 = p2
  hfev_lt : ∀ i < freeEdgeVerts.size,
    freeEdgeVerts[i]!.2.1 < nVerts ∧ freeEdgeVerts[i]!.2.2 < nVerts ∧
    freeEdgeVerts[i]!.2.1 ≠ freeEdgeVerts[i]!.2.2
  hfev_disj_cv : ∀ i < freeEdgeVerts.size, ∀ cid < grid.rows * grid.cols, ∀ p < cellVerts[cid]!.size,
    freeEdgeVerts[i]!.2.1 ≠ (cellVerts[cid]!)[p]! ∧ freeEdgeVerts[i]!.2.2 ≠ (cellVerts[cid]!)[p]!
  hfev_nodup : ∀ i j, i < freeEdgeVerts.size → j < freeEdgeVerts.size → i ≠ j →
    freeEdgeVerts[i]!.2.1 ≠ freeEdgeVerts[j]!.2.1 ∧
    freeEdgeVerts[i]!.2.1 ≠ freeEdgeVerts[j]!.2.2 ∧
    freeEdgeVerts[i]!.2.2 ≠ freeEdgeVerts[j]!.2.1 ∧
    freeEdgeVerts[i]!.2.2 ≠ freeEdgeVerts[j]!.2.2
  hvert_cov : ∀ v < nVerts,
    (∃ cid < grid.rows * grid.cols, ∃ p < cellVerts[cid]!.size, (cellVerts[cid]!)[p]! = v) ∨
    (∃ i < freeEdgeVerts.size, freeEdgeVerts[i]!.2.1 = v ∨ freeEdgeVerts[i]!.2.2 = v)
  hvalid : ValidGraph nVerts adj (Array.replicate nVerts false)
  hadj_iff : ∀ a < nVerts, ∀ b < nVerts,
    b ∈ adj[a]! ↔
      (∃ i < freeEdgeVerts.size,
        (a = freeEdgeVerts[i]!.2.1 ∧ b = freeEdgeVerts[i]!.2.2) ∨
        (a = freeEdgeVerts[i]!.2.2 ∧ b = freeEdgeVerts[i]!.2.1) ∨
        (a = freeEdgeVerts[i]!.2.1 ∧ ∃ p < cellVerts[freeEdgeList[i]!.2.1]!.size, b = (cellVerts[freeEdgeList[i]!.2.1]!)[p]!) ∨
        (b = freeEdgeVerts[i]!.2.1 ∧ ∃ p < cellVerts[freeEdgeList[i]!.2.1]!.size, a = (cellVerts[freeEdgeList[i]!.2.1]!)[p]!) ∨
        (a = freeEdgeVerts[i]!.2.2 ∧ ∃ p < cellVerts[freeEdgeList[i]!.2.2]!.size, b = (cellVerts[freeEdgeList[i]!.2.2]!)[p]!) ∨
        (b = freeEdgeVerts[i]!.2.2 ∧ ∃ p < cellVerts[freeEdgeList[i]!.2.2]!.size, a = (cellVerts[freeEdgeList[i]!.2.2]!)[p]!))

private lemma GadgetGraph.valid_with_blk {grid es fd fel cv fev n adj}
    (hG : GadgetGraph grid es fd fel cv fev n adj) (blk : Array Bool) (hblk : blk.size = n) :
    ValidGraph n adj blk :=
  ⟨hG.hvalid.1, hblk, hG.hvalid.2.2⟩

/-- Helper: count of free edges incident to `cid = y*C + x` satisfying predicate `P : Nat → Bool`
equals the sum over the 4 in-bounds neighbor directions. -/
private lemma count_incident_free_edges {grid es fd fel}
    (hge : GridEdgeSpec grid es fd fel)
    (P : Nat → Bool) (y : Nat) (hy : y < grid.rows) (x : Nat) (hx : x < grid.cols) :
    let R := grid.rows; let C := grid.cols; let numCells := R * C; let cid := y * C + x
    ((Finset.range fel.size).filter (fun i =>
      (fel[i]!.2.1 == cid || fel[i]!.2.2 == cid) && P fel[i]!.1)).card =
    (if y > 0 then (es[numCells + (y - 1) * C + x]! == 2 && P (numCells + (y - 1) * C + x)).toNat else 0) +
    (if y + 1 < R then (es[numCells + y * C + x]! == 2 && P (numCells + y * C + x)).toNat else 0) +
    (if x > 0 then (es[y * C + (x - 1)]! == 2 && P (y * C + (x - 1))).toNat else 0) +
    (if x + 1 < C then (es[y * C + x]! == 2 && P (y * C + x)).toNat else 0) := by
  let R := grid.rows; let C := grid.cols; let numCells := R * C; let cid := y * C + x
  have hCpos : 0 < C := Nat.pos_of_ne_zero (NeZero.ne grid.cols)
  -- The 4 candidate slots (up, down, left, right)
  let sUp := numCells + (y - 1) * C + x
  let sDn := numCells + y * C + x
  let sLt := y * C + (x - 1)
  let sRt := y * C + x
  -- Map each matching index i to its slot; injective by hfree_nodup!
  let S_idx := (Finset.range fel.size).filter (fun i =>
    (fel[i]!.2.1 == cid || fel[i]!.2.2 == cid) && P fel[i]!.1)
  let S_slot : Finset Nat :=
    (if y > 0 ∧ es[sUp]! = 2 ∧ P sUp = true then {sUp} else ∅) ∪
    (if y + 1 < R ∧ es[sDn]! = 2 ∧ P sDn = true then {sDn} else ∅) ∪
    (if x > 0 ∧ es[sLt]! = 2 ∧ P sLt = true then {sLt} else ∅) ∪
    (if x + 1 < C ∧ es[sRt]! = 2 ∧ P sRt = true then {sRt} else ∅)
  have hbij : S_idx.card = S_slot.card := by
    refine Finset.card_bij (fun i _ => fel[i]!.1) ?_ ?_ ?_
    · intro i hi
      simp only [S_idx, Finset.mem_filter, Finset.mem_range, Bool.and_eq_true,
        Bool.or_eq_true, beq_iff_eq] at hi
      obtain ⟨hilt, huv, hP⟩ := hi
      have ⟨hes2, hslot⟩ := hge.hfree_valid i hilt
      simp only [S_slot, Finset.mem_union]
      rcases hslot with ⟨y', hy', x', hx', hx1', hs, hu, hv⟩ | ⟨y', hy', hy1', x', hx', hs, hu, hv⟩
      · rcases huv with hu_eq | hv_eq
        · rw [hu] at hu_eq
          have hy_eq : y' = y := by
            have h1 : (y' * C + x') / C = y' := by rw [Nat.mul_comm, Nat.mul_add_div hCpos, Nat.div_eq_of_lt hx', Nat.add_zero]
            have h2 : (y * C + x) / C = y := by rw [Nat.mul_comm, Nat.mul_add_div hCpos, Nat.div_eq_of_lt hx, Nat.add_zero]
            rw [← h1, hu_eq, h2]
          have hx_eq : x' = x := by
            have h1 : (y' * C + x') % C = x' := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hx']
            have h2 : (y * C + x) % C = x := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hx]
            rw [← h1, hu_eq, h2]
          subst hy_eq; subst hx_eq
          right
          rw [hs] at hes2 hP ⊢
          dsimp only [R, C, numCells, sRt]
          simp [hx1', hes2, hP]
        · rw [hv] at hv_eq
          have hy_eq : y' = y := by
            have h1 : (y' * C + (x' + 1)) / C = y' := by rw [Nat.mul_comm, Nat.mul_add_div hCpos, Nat.div_eq_of_lt hx1', Nat.add_zero]
            have h2 : (y * C + x) / C = y := by rw [Nat.mul_comm, Nat.mul_add_div hCpos, Nat.div_eq_of_lt hx, Nat.add_zero]
            rw [← h1, hv_eq, h2]
          have hx_eq : x' + 1 = x := by
            have h1 : (y' * C + (x' + 1)) % C = x' + 1 := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hx1']
            have h2 : (y * C + x) % C = x := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hx]
            rw [← h1, hv_eq, h2]
          subst hy_eq
          have hx'e : x' = x - 1 := by omega
          have hxpos : x > 0 := by omega
          subst hx'e
          left; right
          rw [hs] at hes2 hP ⊢
          dsimp only [R, C, numCells, sLt]
          simp [hxpos, hes2, hP]
      · rcases huv with hu_eq | hv_eq
        · rw [hu] at hu_eq
          have hy_eq : y' = y := by
            have h1 : (y' * C + x') / C = y' := by rw [Nat.mul_comm, Nat.mul_add_div hCpos, Nat.div_eq_of_lt hx', Nat.add_zero]
            have h2 : (y * C + x) / C = y := by rw [Nat.mul_comm, Nat.mul_add_div hCpos, Nat.div_eq_of_lt hx, Nat.add_zero]
            rw [← h1, hu_eq, h2]
          have hx_eq : x' = x := by
            have h1 : (y' * C + x') % C = x' := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hx']
            have h2 : (y * C + x) % C = x := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hx]
            rw [← h1, hu_eq, h2]
          subst hy_eq; subst hx_eq
          left; left; right
          rw [hs] at hes2 hP ⊢
          dsimp only [R, C, numCells, sDn]
          simp [hy1', hes2, hP]
        · rw [hv] at hv_eq
          have hy_eq : y' + 1 = y := by
            have h1 : ((y' + 1) * C + x') / C = y' + 1 := by rw [Nat.mul_comm, Nat.mul_add_div hCpos, Nat.div_eq_of_lt hx', Nat.add_zero]
            have h2 : (y * C + x) / C = y := by rw [Nat.mul_comm, Nat.mul_add_div hCpos, Nat.div_eq_of_lt hx, Nat.add_zero]
            rw [← h1, hv_eq, h2]
          have hx_eq : x' = x := by
            have h1 : ((y' + 1) * C + x') % C = x' := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hx']
            have h2 : (y * C + x) % C = x := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hx]
            rw [← h1, hv_eq, h2]
          subst hx_eq
          have hy'e : y' = y - 1 := by omega
          have hypos : y > 0 := by omega
          subst hy'e
          left; left; left
          rw [hs] at hes2 hP ⊢
          dsimp only [R, C, numCells, sUp]
          simp [hypos, hes2, hP]
    · intro i1 hi1 i2 hi2 heq
      simp only [S_idx, Finset.mem_filter, Finset.mem_range] at hi1 hi2
      exact hge.hfree_nodup i1 i2 hi1.1 hi2.1 heq
    · intro s hs
      simp only [S_slot, Finset.mem_union] at hs
      rcases hs with ((h1 | h2) | h3) | h4
      · split_ifs at h1 with hcond
        · rw [Finset.mem_singleton] at h1; subst h1
          obtain ⟨i, hilt, hieq⟩ := hge.hfree_cov_ver (y - 1) (by omega) (by omega) x hx hcond.2.1
          refine ⟨i, ?_, by rw [hieq]⟩
          simp only [S_idx, Finset.mem_filter, Finset.mem_range, Bool.and_eq_true,
            Bool.or_eq_true, beq_iff_eq, hieq]
          refine ⟨hilt, Or.inr ?_, hcond.2.2⟩
          have hy1 : y - 1 + 1 = y := by have := hcond.1; omega
          dsimp only [cid]; rw [hy1]
        · simp at h1
      · split_ifs at h2 with hcond
        · rw [Finset.mem_singleton] at h2; subst h2
          obtain ⟨i, hilt, hieq⟩ := hge.hfree_cov_ver y hy hcond.1 x hx hcond.2.1
          refine ⟨i, ?_, by rw [hieq]⟩
          simp only [S_idx, Finset.mem_filter, Finset.mem_range, Bool.and_eq_true,
            Bool.or_eq_true, beq_iff_eq, hieq]
          exact ⟨hilt, Or.inl rfl, hcond.2.2⟩
        · simp at h2
      · split_ifs at h3 with hcond
        · rw [Finset.mem_singleton] at h3; subst h3
          obtain ⟨i, hilt, hieq⟩ := hge.hfree_cov_hor y hy (x - 1) (by omega) (by omega) hcond.2.1
          refine ⟨i, ?_, by rw [hieq]⟩
          simp only [S_idx, Finset.mem_filter, Finset.mem_range, Bool.and_eq_true,
            Bool.or_eq_true, beq_iff_eq, hieq]
          refine ⟨hilt, Or.inr ?_, hcond.2.2⟩
          have hx1 : x - 1 + 1 = x := by have := hcond.1; omega
          dsimp only [cid]; rw [hx1]
        · simp at h3
      · split_ifs at h4 with hcond
        · rw [Finset.mem_singleton] at h4; subst h4
          obtain ⟨i, hilt, hieq⟩ := hge.hfree_cov_hor y hy x hx hcond.1 hcond.2.1
          refine ⟨i, ?_, by rw [hieq]⟩
          simp only [S_idx, Finset.mem_filter, Finset.mem_range, Bool.and_eq_true,
            Bool.or_eq_true, beq_iff_eq, hieq]
          exact ⟨hilt, Or.inl rfl, hcond.2.2⟩
        · simp at h4
  dsimp only
  change S_idx.card = _
  rw [hbij]
  -- Now compute S_slot.card by pairwise disjointness of sUp, sDn, sLt, sRt (when in bounds)!
  have hcard_union : ∀ (A B : Finset Nat), Disjoint A B → (A ∪ B).card = A.card + B.card :=
    fun _ _ h => Finset.card_union_of_disjoint h
  have h12 : Disjoint (if y > 0 ∧ es[sUp]! = 2 ∧ P sUp = true then ({sUp} : Finset Nat) else ∅)
      (if y + 1 < R ∧ es[sDn]! = 2 ∧ P sDn = true then ({sDn} : Finset Nat) else ∅) := by
    split_ifs with h1 h2 <;> simp only [Finset.disjoint_empty_left, Finset.disjoint_empty_right,
      Finset.disjoint_singleton]
    have : (y - 1) * C + C = y * C := by rw [← Nat.succ_mul]; congr 1; have := h1.1; omega
    omega
  have h12_3 : Disjoint ((if y > 0 ∧ es[sUp]! = 2 ∧ P sUp = true then ({sUp} : Finset Nat) else ∅) ∪
      (if y + 1 < R ∧ es[sDn]! = 2 ∧ P sDn = true then ({sDn} : Finset Nat) else ∅))
      (if x > 0 ∧ es[sLt]! = 2 ∧ P sLt = true then ({sLt} : Finset Nat) else ∅) := by
    rw [Finset.disjoint_union_left]
    refine ⟨?_, ?_⟩
    · split_ifs with h1 h2 <;> simp only [Finset.disjoint_empty_left,
        Finset.disjoint_empty_right, Finset.disjoint_singleton]
      dsimp only [sUp, sLt, R, C, numCells]
      have : x - 1 < grid.cols := by omega
      have hlt_lt : y * grid.cols + (x - 1) < grid.rows * grid.cols := by nlinarith
      omega
    · split_ifs with h1 h2 <;> simp only [Finset.disjoint_empty_left,
        Finset.disjoint_empty_right, Finset.disjoint_singleton]
      dsimp only [sDn, sLt, R, C, numCells]
      have : x - 1 < grid.cols := by omega
      have hlt_lt : y * grid.cols + (x - 1) < grid.rows * grid.cols := by nlinarith
      omega
  have h123_4 : Disjoint (((if y > 0 ∧ es[sUp]! = 2 ∧ P sUp = true then ({sUp} : Finset Nat) else ∅) ∪
      (if y + 1 < R ∧ es[sDn]! = 2 ∧ P sDn = true then ({sDn} : Finset Nat) else ∅)) ∪
      (if x > 0 ∧ es[sLt]! = 2 ∧ P sLt = true then ({sLt} : Finset Nat) else ∅))
      (if x + 1 < C ∧ es[sRt]! = 2 ∧ P sRt = true then ({sRt} : Finset Nat) else ∅) := by
    rw [Finset.disjoint_union_left, Finset.disjoint_union_left]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · split_ifs with h1 h2 <;> simp only [Finset.disjoint_empty_left, Finset.disjoint_empty_right,
        Finset.disjoint_singleton]; dsimp only [sUp, sRt, R, C, numCells];
      have hlt_rt : y * grid.cols + x < grid.rows * grid.cols := by nlinarith
      omega
    · split_ifs with h1 h2 <;> simp only [Finset.disjoint_empty_left, Finset.disjoint_empty_right,
        Finset.disjoint_singleton]; dsimp only [sDn, sRt, R, C, numCells];
      have hlt_rt : y * grid.cols + x < grid.rows * grid.cols := by nlinarith
      omega
    · split_ifs with h1 h2 <;> simp only [Finset.disjoint_empty_left, Finset.disjoint_empty_right,
        Finset.disjoint_singleton]; dsimp only [sLt, sRt, R, C, numCells]; have := h1.1; omega
  dsimp only [S_slot]
  rw [hcard_union _ _ h123_4, hcard_union _ _ h12_3, hcard_union _ _ h12]
  have hite_card : ∀ (c : Prop) [Decidable c] (a : UInt8) (b : Bool) (v : Nat),
      (if c ∧ a = 2 ∧ b = true then ({v} : Finset Nat) else ∅).card =
      (if c then (a == 2 && b).toNat else 0) := by
    intro c _ a b v
    by_cases hc : c
    · by_cases ha : a = 2
      · cases b <;> simp [hc, ha]
      · have haf : (a == 2) = false := beq_false_of_ne ha
        cases b <;> simp [hc, ha, haf]
    · simp [hc]
  rw [hite_card, hite_card, hite_card, hite_card]

/--
Convert a perfect matching `M` of the gadget graph `G'` into a valid complete solution `S`
such that every free edge `(slot, eu, ev)` has `solEdgeBit grid S slot = !(M[eu]! == ev)`.
-/
private lemma pmToSol {grid es fd fel cv fev n adj}
    (hpart : isValidPartialSolution grid.rows grid.cols grid.cells grid.cells)
    (hG : GadgetGraph grid es fd fel cv fev n adj)
    (M : Array Int) (hM : IsPerfectOnUnblocked n adj (Array.replicate n false) (-1) (-1) M) :
    ∃ S : Matrix (Fin grid.rows) (Fin grid.cols) TraceCell,
      isValidCompleteSolution grid.rows grid.cols grid.cells S ∧
      (∀ i < fev.size, solEdgeBit grid S fev[i]!.1 = !(M[fev[i]!.2.1]! == (fev[i]!.2.2 : Int))) := by
  let R := grid.rows; let C := grid.cols; let numCells := R * C
  have hCpos : 0 < C := Nat.pos_of_ne_zero (NeZero.ne grid.cols)
  -- For any slot, compute its bit from `es` (if forced) or `M` (if free)
  let edgeOn (slot : Nat) : Bool :=
    if es[slot]! == 1 then true
    else if es[slot]! == 2 then
      match (List.range' 0 fev.size).find? (fun i => fev[i]!.1 == slot) with
      | some i => !(M[fev[i]!.2.1]! == (fev[i]!.2.2 : Int))
      | none => false
    else false
  have hedgeOn_free : ∀ i < fev.size,
      edgeOn fev[i]!.1 = !(M[fev[i]!.2.1]! == (fev[i]!.2.2 : Int)) := by
    intro i hi
    have hhi : i < fel.size := by rw [← hG.hfev_sz]; exact hi
    have hsl := hG.hfev_slot i hhi
    have hes2 : es[fev[i]!.1]! = 2 := by rw [hsl]; exact (hG.hge.hfree_valid i hhi).1
    have hfind : (List.range' 0 fev.size).find? (fun j => fev[j]!.1 == fev[i]!.1) = some i := by
      have hmem : i ∈ List.range' 0 fev.size := List.mem_range'.mpr ⟨i, hi, by omega⟩
      have hne : ((List.range' 0 fev.size).find? (fun j => fev[j]!.1 == fev[i]!.1)).isSome = true :=
        List.find?_isSome.mpr ⟨i, hmem, by simp⟩
      obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hne
      have hj_mem := List.mem_of_find?_eq_some hj
      have hj_p := List.find?_some hj
      obtain ⟨k, hk, rfl⟩ := List.mem_range'.mp hj_mem
      have hk_eq : 0 + 1 * k = k := by omega
      rw [hk_eq] at hj hj_p
      simp only [beq_iff_eq] at hj_p
      have hj_eq : k = i := by
        have hkl : k < fel.size := by rw [← hG.hfev_sz]; exact hk
        apply hG.hge.hfree_nodup k i hkl hhi
        rw [← hG.hfev_slot k hkl, ← hsl, hj_p]
      rw [hj, hj_eq]
    dsimp only [edgeOn]
    rw [hes2, hfind]; rfl
  -- Key bijection: at every damaged cell `cid`, count of ON free edges incident to `cid` = `cv[cid]!.size`!
  have hcount_eq : ∀ (y : Nat) (hy : y < R) (x : Nat) (hx : x < C),
      grid.cells ⟨y, hy⟩ ⟨x, hx⟩ = .damaged →
      let cid := y * C + x
      ((Finset.range fel.size).filter (fun i =>
        (fel[i]!.2.1 == cid || fel[i]!.2.2 == cid) && edgeOn fel[i]!.1)).card = cv[cid]!.size := by
    intro y hy x hx hdam cid
    have hcid_lt : cid < numCells := by dsimp only [cid, R, C, numCells]; nlinarith
    -- Biject S_free_on (indices i) with Finset.range cv[cid]!.size (positions p)!
    have hM_unblk : ∀ v < n, (Array.replicate n false)[v]! = false := by
      intro v hv; rw [getElem!_pos _ v (by simp [hv])]; simp
    have hM_edge : ∀ v < n, 0 ≤ M[v]! ∧ M[v]!.toNat < n ∧ M[v]!.toNat ∈ adj[v]! ∧
        M[M[v]!.toNat]! = (v : Int) := by
      intro v hv
      have hne := hM.2 v hv (hM_unblk v hv)
      rcases hM.1.2 v hv (hM_unblk v hv) with hneg | ⟨hnn, hall, hbck⟩
      · exact absurd hneg hne
      · exact ⟨hnn, hall.2.1, hall.2.2.2.2.1, hbck⟩
    -- Map i ∈ S_on to its matched cell-vertex position p < cv[cid]!.size
    let S_on := (Finset.range fel.size).filter (fun i =>
      (fel[i]!.2.1 == cid || fel[i]!.2.2 == cid) && edgeOn fel[i]!.1)
    have hle1 : S_on.card ≤ (Finset.range cv[cid]!.size).card := by
      have hex_p : ∀ i ∈ S_on, ∃ p < cv[cid]!.size,
          (fel[i]!.2.1 = cid ∧ M[fev[i]!.2.1]! = ((cv[cid]!)[p]! : Int)) ∨
          (fel[i]!.2.2 = cid ∧ M[fev[i]!.2.2]! = ((cv[cid]!)[p]! : Int)) := by
        intro i hi
        simp only [S_on, Finset.mem_filter, Finset.mem_range, Bool.and_eq_true,
          Bool.or_eq_true, beq_iff_eq] at hi
        obtain ⟨hilt, huv, hon⟩ := hi
        have hhi : i < fev.size := by rw [hG.hfev_sz]; exact hilt
        rw [← hG.hfev_slot i hilt, hedgeOn_free i hhi] at hon
        have hmne : M[fev[i]!.2.1]! ≠ (fev[i]!.2.2 : Int) := by
          intro heq; simp [heq] at hon
        have ⟨heu_lt, hev_lt, _⟩ := hG.hfev_lt i hhi
        rcases huv with hu_eq | hv_eq
        · have ⟨hnn, hmlt, hmadj, _⟩ := hM_edge fev[i]!.2.1 heu_lt
          have hiff := (hG.hadj_iff _ heu_lt _ hmlt).mp hmadj
          obtain ⟨j, hj, hcases⟩ := hiff
          have hj_eq : j = i := by
            by_contra hne
            have hnd := hG.hfev_nodup i j hhi hj (Ne.symm hne)
            rcases hcases with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, p, hp, h1⟩ | ⟨h1, _⟩ | ⟨_, p, hp, h1⟩
            · exact hnd.1 h1
            · exact hnd.2.1 h1
            · exact hnd.1 h1
            · have hlt_u := (hG.hge.free_uv_props j (by rw [← hG.hfev_sz]; exact hj)).2.1
              exact (hG.hfev_disj_cv i hhi _ hlt_u p hp).1 h1
            · exact hnd.2.1 h1
            · have hlt_v := (hG.hge.free_uv_props j (by rw [← hG.hfev_sz]; exact hj)).2.2.1
              exact (hG.hfev_disj_cv i hhi _ hlt_v p hp).1 h1
          subst j
          rcases hcases with ⟨_, hb⟩ | ⟨h1, _⟩ | ⟨_, p, hp, hb⟩ | ⟨_, p, hp, h1⟩ | ⟨h1, _⟩ | ⟨_, p, hp, h1⟩
          · exfalso; apply hmne; rw [← hb, Int.toNat_of_nonneg hnn]
          · exact absurd h1 (hG.hfev_lt i hhi).2.2
          · rw [hu_eq] at hp hb
            exact ⟨p, hp, Or.inl ⟨hu_eq, by rw [← hb, Int.toNat_of_nonneg hnn]⟩⟩
          · exact absurd h1 (hG.hfev_disj_cv i hhi _ (hG.hge.free_uv_props i hilt).2.1 p hp).1
          · exact absurd h1 (hG.hfev_lt i hhi).2.2
          · exact absurd h1 (hG.hfev_disj_cv i hhi _ (hG.hge.free_uv_props i hilt).2.2.1 p hp).1
        · have hmne2 : M[fev[i]!.2.2]! ≠ (fev[i]!.2.1 : Int) := by
            intro heq
            have ⟨_, _, _, hbck⟩ := hM_edge fev[i]!.2.2 hev_lt
            rw [heq, Int.toNat_natCast] at hbck
            exact hmne hbck
          have ⟨hnn, hmlt, hmadj, _⟩ := hM_edge fev[i]!.2.2 hev_lt
          have hiff := (hG.hadj_iff _ hev_lt _ hmlt).mp hmadj
          obtain ⟨j, hj, hcases⟩ := hiff
          have hj_eq : j = i := by
            by_contra hne
            have hnd := hG.hfev_nodup i j hhi hj (Ne.symm hne)
            rcases hcases with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, p, hp, h1⟩ | ⟨h1, _⟩ | ⟨_, p, hp, h1⟩
            · exact hnd.2.2.1 h1
            · exact hnd.2.2.2 h1
            · exact hnd.2.2.1 h1
            · have hlt_u := (hG.hge.free_uv_props j (by rw [← hG.hfev_sz]; exact hj)).2.1
              exact (hG.hfev_disj_cv i hhi _ hlt_u p hp).2 h1
            · exact hnd.2.2.2 h1
            · have hlt_v := (hG.hge.free_uv_props j (by rw [← hG.hfev_sz]; exact hj)).2.2.1
              exact (hG.hfev_disj_cv i hhi _ hlt_v p hp).2 h1
          subst j
          rcases hcases with ⟨h1, _⟩ | ⟨_, hb⟩ | ⟨h1, _⟩ | ⟨_, p, hp, h1⟩ | ⟨_, p, hp, hb⟩ | ⟨_, p, hp, h1⟩
          · exact absurd h1.symm (hG.hfev_lt i hhi).2.2
          · exfalso; apply hmne2; rw [← hb, Int.toNat_of_nonneg hnn]
          · exact absurd h1.symm (hG.hfev_lt i hhi).2.2
          · exact absurd h1 (hG.hfev_disj_cv i hhi _ (hG.hge.free_uv_props i hilt).2.1 p hp).2
          · rw [hv_eq] at hp hb
            exact ⟨p, hp, Or.inr ⟨hv_eq, by rw [← hb, Int.toNat_of_nonneg hnn]⟩⟩
          · exact absurd h1 (hG.hfev_disj_cv i hhi _ (hG.hge.free_uv_props i hilt).2.2.1 p hp).2
      let f : Nat → Nat := fun i =>
        if h : i ∈ S_on then Classical.choose (hex_p i h) else 0
      refine Finset.card_le_card_of_injOn f ?_ ?_
      · intro i hi
        rw [Finset.mem_coe] at hi
        dsimp only [f]; rw [dif_pos hi, Finset.mem_coe, Finset.mem_range]
        exact (Classical.choose_spec (hex_p i hi)).1
      · intro i1 hi1 i2 hi2 hfeq
        rw [Finset.mem_coe] at hi1 hi2
        dsimp only [f] at hfeq
        rw [dif_pos hi1, dif_pos hi2] at hfeq
        have hs1 := Classical.choose_spec (hex_p i1 hi1)
        have hs2 := Classical.choose_spec (hex_p i2 hi2)
        have hi1_lt : i1 < fev.size := by
          rw [hG.hfev_sz]; exact Finset.mem_range.mp (Finset.mem_filter.mp hi1).1
        have hi2_lt : i2 < fev.size := by
          rw [hG.hfev_sz]; exact Finset.mem_range.mp (Finset.mem_filter.mp hi2).1
        -- Both endpoints match to the same vertex (cv[cid]!)[p]!, so by symmetry of M they are equal!
        have hp1 := hs1.1
        have hcv_lt := hG.hcv_lt cid hcid_lt _ hp1
        have ⟨_, _, _, hbck⟩ := hM_edge ((cv[cid]!)[Classical.choose (hex_p i1 hi1)]!) hcv_lt
        have heq_end : (if fel[i1]!.2.1 = cid then fev[i1]!.2.1 else fev[i1]!.2.2) =
            (if fel[i2]!.2.1 = cid then fev[i2]!.2.1 else fev[i2]!.2.2) := by
          have get_back : ∀ i (hi : i < fev.size) p (hp : p < cv[cid]!.size),
              ((fel[i]!.2.1 = cid ∧ M[fev[i]!.2.1]! = ((cv[cid]!)[p]! : Int)) ∨
               (fel[i]!.2.2 = cid ∧ M[fev[i]!.2.2]! = ((cv[cid]!)[p]! : Int))) →
              M[(cv[cid]!)[p]!]! = ((if fel[i]!.2.1 = cid then fev[i]!.2.1 else fev[i]!.2.2) : Int) := by
            intro i hi p hp hdisj
            have hne_uv := (hG.hge.free_uv_props i (by rw [← hG.hfev_sz]; exact hi)).2.2.2.1
            rcases hdisj with ⟨hu, hm⟩ | ⟨hv, hm⟩
            · rw [if_pos hu]
              have ⟨_, _, _, hb⟩ := hM_edge fev[i]!.2.1 (hG.hfev_lt i hi).1
              rw [hm, Int.toNat_natCast] at hb; exact hb
            · have hnu : fel[i]!.2.1 ≠ cid := fun h => hne_uv (h.trans hv.symm)
              rw [if_neg hnu]
              have ⟨_, _, _, hb⟩ := hM_edge fev[i]!.2.2 (hG.hfev_lt i hi).2.1
              rw [hm, Int.toNat_natCast] at hb; exact hb
          have hb1 := get_back i1 hi1_lt _ hs1.1 hs1.2
          have hb2 := get_back i2 hi2_lt _ hs2.1 hs2.2
          rw [← hfeq] at hb2
          have hcast : ((if fel[i1]!.2.1 = cid then fev[i1]!.2.1 else fev[i1]!.2.2) : Int) =
              ((if fel[i2]!.2.1 = cid then fev[i2]!.2.1 else fev[i2]!.2.2) : Int) := hb1.symm.trans hb2
          split_ifs at hcast ⊢ <;> exact Int.ofNat.inj hcast
        by_contra hne
        have hnd := hG.hfev_nodup i1 i2 hi1_lt hi2_lt hne
        split_ifs at heq_end
        · exact hnd.1 heq_end
        · exact hnd.2.1 heq_end
        · exact hnd.2.2.1 heq_end
        · exact hnd.2.2.2 heq_end
    have hle2 : (Finset.range cv[cid]!.size).card ≤ S_on.card := by
      have hex_i : ∀ p < cv[cid]!.size, ∃ i ∈ S_on,
          M[(cv[cid]!)[p]!]! = (fev[i]!.2.1 : Int) ∨ M[(cv[cid]!)[p]!]! = (fev[i]!.2.2 : Int) := by
        intro p hp
        have hv_lt := hG.hcv_lt cid hcid_lt p hp
        have ⟨hnn, hmlt, hmadj, hbck⟩ := hM_edge (cv[cid]!)[p]! hv_lt
        obtain ⟨i, hi, hcases⟩ := (hG.hadj_iff _ hv_lt _ hmlt).mp hmadj
        have hilt : i < fel.size := by rw [← hG.hfev_sz]; exact hi
        have huv_lt := hG.hge.free_uv_props i hilt
        rcases hcases with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨hb, p', hp', ha⟩ | ⟨h1, _⟩ | ⟨hb, p', hp', ha⟩
        · exact absurd h1.symm (hG.hfev_disj_cv i hi cid hcid_lt p hp).1
        · exact absurd h1.symm (hG.hfev_disj_cv i hi cid hcid_lt p hp).2
        · exact absurd h1.symm (hG.hfev_disj_cv i hi cid hcid_lt p hp).1
        · have hcid_eq := (hG.hcv_nodup cid fel[i]!.2.1 hcid_lt huv_lt.2.1 p hp p' hp' ha).1
          have hm_eq : M[(cv[cid]!)[p]!]! = (fev[i]!.2.1 : Int) := by rw [← hb, Int.toNat_of_nonneg hnn]
          have hm_back : M[fev[i]!.2.1]! = ((cv[cid]!)[p]! : Int) := by rw [← hb]; exact hbck
          have hne_ev : M[fev[i]!.2.1]! ≠ (fev[i]!.2.2 : Int) := by
            rw [hm_back]; intro heq
            have : (cv[cid]!)[p]! = fev[i]!.2.2 := by omega
            exact (hG.hfev_disj_cv i hi cid hcid_lt p hp).2 this.symm
          have hon : edgeOn fel[i]!.1 = true := by
            rw [← hG.hfev_slot i hilt, hedgeOn_free i hi]
            simp [hne_ev]
          refine ⟨i, ?_, Or.inl hm_eq⟩
          simp only [S_on, Finset.mem_filter, Finset.mem_range, Bool.and_eq_true,
            Bool.or_eq_true, beq_iff_eq]
          exact ⟨hilt, Or.inl hcid_eq.symm, hon⟩
        · exact absurd h1.symm (hG.hfev_disj_cv i hi cid hcid_lt p hp).2
        · have hcid_eq := (hG.hcv_nodup cid fel[i]!.2.2 hcid_lt huv_lt.2.2.1 p hp p' hp' ha).1
          have hm_eq : M[(cv[cid]!)[p]!]! = (fev[i]!.2.2 : Int) := by rw [← hb, Int.toNat_of_nonneg hnn]
          have hm_back : M[fev[i]!.2.2]! = ((cv[cid]!)[p]! : Int) := by rw [← hb]; exact hbck
          have hne_ev : M[fev[i]!.2.1]! ≠ (fev[i]!.2.2 : Int) := by
            intro heq
            have ⟨_, _, _, hb2⟩ := hM_edge fev[i]!.2.1 (hG.hfev_lt i hi).1
            rw [heq, Int.toNat_natCast, hm_back] at hb2
            have : (cv[cid]!)[p]! = fev[i]!.2.1 := by omega
            exact (hG.hfev_disj_cv i hi cid hcid_lt p hp).1 this.symm
          have hon : edgeOn fel[i]!.1 = true := by
            rw [← hG.hfev_slot i hilt, hedgeOn_free i hi]
            simp [hne_ev]
          refine ⟨i, ?_, Or.inr hm_eq⟩
          simp only [S_on, Finset.mem_filter, Finset.mem_range, Bool.and_eq_true,
            Bool.or_eq_true, beq_iff_eq]
          exact ⟨hilt, Or.inr hcid_eq.symm, hon⟩
      let g : Nat → Nat := fun p =>
        if h : p < cv[cid]!.size then Classical.choose (hex_i p h) else 0
      refine Finset.card_le_card_of_injOn g ?_ ?_
      · intro p hp
        rw [Finset.mem_coe, Finset.mem_range] at hp
        dsimp only [g]; rw [dif_pos hp, Finset.mem_coe]
        exact (Classical.choose_spec (hex_i p hp)).1
      · intro p1 hp1 p2 hp2 hgeq
        rw [Finset.mem_coe, Finset.mem_range] at hp1 hp2
        dsimp only [g] at hgeq
        rw [dif_pos hp1, dif_pos hp2] at hgeq
        have hs1 := Classical.choose_spec (hex_i p1 hp1)
        have hs2 := Classical.choose_spec (hex_i p2 hp2)
        set i := Classical.choose (hex_i p1 hp1)
        rw [← hgeq] at hs2
        have hi_lt : i < fev.size := by
          rw [hG.hfev_sz]; exact Finset.mem_range.mp (Finset.mem_filter.mp hs1.1).1
        -- Both (cv[cid]!)[p1]! and (cv[cid]!)[p2]! match to an endpoint of edge i whose cell is cid!
        -- Since u ≠ v, only ONE endpoint of edge i is adjacent to cv[cid]!, so they match the SAME endpoint!
        have honly : ∀ p (hp : p < cv[cid]!.size),
            (M[(cv[cid]!)[p]!]! = (fev[i]!.2.1 : Int) ∨ M[(cv[cid]!)[p]!]! = (fev[i]!.2.2 : Int)) →
            M[(cv[cid]!)[p]!]! = ((if fel[i]!.2.1 = cid then fev[i]!.2.1 else fev[i]!.2.2) : Int) := by
          intro p hp hdisj
          have ⟨_, _, hmadj, _⟩ := hM_edge (cv[cid]!)[p]! (hG.hcv_lt cid hcid_lt p hp)
          have hne_uv := (hG.hge.free_uv_props i (by rw [← hG.hfev_sz]; exact hi_lt)).2.2.2.1
          rcases hdisj with hm1 | hm2
          · have hmadj' : fev[i]!.2.1 ∈ adj[(cv[cid]!)[p]!]! := by rwa [hm1, Int.toNat_natCast] at hmadj
            obtain ⟨j, hj, hcases⟩ := (hG.hadj_iff _ (hG.hcv_lt cid hcid_lt p hp) _ (hG.hfev_lt i hi_lt).1).mp hmadj'
            have hj_eq : j = i := by
              by_contra hne
              have hnd := hG.hfev_nodup i j hi_lt hj (Ne.symm hne)
              rcases hcases with ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
              · exact hnd.2.1 h1
              · exact hnd.1 h1
              · exact (hG.hfev_disj_cv j hj cid hcid_lt p hp).1 h1.symm
              · exact hnd.1 h1
              · exact (hG.hfev_disj_cv j hj cid hcid_lt p hp).2 h1.symm
              · exact hnd.2.1 h1
            subst j
            have hu_eq : fel[i]!.2.1 = cid := by
              rcases hcases with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, p', hp', ha⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
              · exact absurd h1.symm (hG.hfev_disj_cv i hi_lt cid hcid_lt p hp).1
              · exact absurd h1.symm (hG.hfev_disj_cv i hi_lt cid hcid_lt p hp).2
              · exact absurd h1.symm (hG.hfev_disj_cv i hi_lt cid hcid_lt p hp).1
              · exact ((hG.hcv_nodup cid fel[i]!.2.1 hcid_lt (hG.hge.free_uv_props i (by rw [← hG.hfev_sz]; exact hi_lt)).2.1 p hp p' hp' ha).1).symm
              · exact absurd h1.symm (hG.hfev_disj_cv i hi_lt cid hcid_lt p hp).2
              · exact absurd h1 (hG.hfev_lt i hi_lt).2.2
            rw [if_pos hu_eq]; exact hm1
          · have hmadj' : fev[i]!.2.2 ∈ adj[(cv[cid]!)[p]!]! := by rwa [hm2, Int.toNat_natCast] at hmadj
            obtain ⟨j, hj, hcases⟩ := (hG.hadj_iff _ (hG.hcv_lt cid hcid_lt p hp) _ (hG.hfev_lt i hi_lt).2.1).mp hmadj'
            have hj_eq : j = i := by
              by_contra hne
              have hnd := hG.hfev_nodup i j hi_lt hj (Ne.symm hne)
              rcases hcases with ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
              · exact hnd.2.2.2 h1
              · exact hnd.2.2.1 h1
              · exact (hG.hfev_disj_cv j hj cid hcid_lt p hp).1 h1.symm
              · exact hnd.2.2.1 h1
              · exact (hG.hfev_disj_cv j hj cid hcid_lt p hp).2 h1.symm
              · exact hnd.2.2.2 h1
            subst j
            have hv_eq : fel[i]!.2.2 = cid := by
              rcases hcases with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, p', hp', ha⟩
              · exact absurd h1.symm (hG.hfev_disj_cv i hi_lt cid hcid_lt p hp).1
              · exact absurd h1.symm (hG.hfev_disj_cv i hi_lt cid hcid_lt p hp).2
              · exact absurd h1.symm (hG.hfev_disj_cv i hi_lt cid hcid_lt p hp).1
              · exact absurd h1.symm (hG.hfev_lt i hi_lt).2.2
              · exact absurd h1.symm (hG.hfev_disj_cv i hi_lt cid hcid_lt p hp).2
              · exact ((hG.hcv_nodup cid fel[i]!.2.2 hcid_lt (hG.hge.free_uv_props i (by rw [← hG.hfev_sz]; exact hi_lt)).2.2.1 p hp p' hp' ha).1).symm
            have hnu : fel[i]!.2.1 ≠ cid := fun h => hne_uv (h.trans hv_eq.symm)
            rw [if_neg hnu]; exact hm2
        have hm1 := honly p1 hp1 hs1.2
        have hm2 := honly p2 hp2 hs2.2
        have heq_m : M[(cv[cid]!)[p1]!]! = M[(cv[cid]!)[p2]!]! := hm1.trans hm2.symm
        have ⟨_, _, _, hb1⟩ := hM_edge (cv[cid]!)[p1]! (hG.hcv_lt cid hcid_lt p1 hp1)
        have ⟨_, _, _, hb2⟩ := hM_edge (cv[cid]!)[p2]! (hG.hcv_lt cid hcid_lt p2 hp2)
        rw [heq_m] at hb1
        have hcv_eq : (cv[cid]!)[p1]! = (cv[cid]!)[p2]! := by
          have : ((cv[cid]!)[p1]! : Int) = ((cv[cid]!)[p2]! : Int) := hb1.symm.trans hb2
          omega
        exact (hG.hcv_nodup cid cid hcid_lt hcid_lt p1 hp1 p2 hp2 hcv_eq).2
    rw [Finset.card_range] at hle1 hle2
    dsimp only [S_on, cid, R, C, numCells] at hle1 hle2 ⊢
    omega
  -- Construct S from edgeOn!
  let S : Matrix (Fin R) (Fin C) TraceCell := fun y x =>
    if grid.cells y x == .damaged then
      let bUp := if y.val > 0 then edgeOn (numCells + (y.val - 1) * C + x.val) else false
      let bDn := if y.val + 1 < R then edgeOn (numCells + y.val * C + x.val) else false
      let bLt := if x.val > 0 then edgeOn (y.val * C + (x.val - 1)) else false
      let bRt := if x.val + 1 < C then edgeOn (y.val * C + x.val) else false
      pipeFromDirs bUp bDn bLt bRt
    else
      grid.cells y x
  have hS_damaged_deg : ∀ (y : Fin R) (x : Fin C), grid.cells y x = .damaged →
      let bUp := if y.val > 0 then edgeOn (numCells + (y.val - 1) * C + x.val) else false
      let bDn := if y.val + 1 < R then edgeOn (numCells + y.val * C + x.val) else false
      let bLt := if x.val > 0 then edgeOn (y.val * C + (x.val - 1)) else false
      let bRt := if x.val + 1 < C then edgeOn (y.val * C + x.val) else false
      bUp.toNat + bDn.toNat + bLt.toNat + bRt.toNat = 2 := by
    intro y x hdam
    have hfd := hG.hge.hfd_eq y.val y.isLt x.val x.isLt
    have hcnt := count_incident_free_edges hG.hge edgeOn y.val y.isLt x.val x.isLt
    have hcv := hG.hcv_card y.val y.isLt x.val x.isLt
    rw [if_pos hdam] at hcv
    have hce := hcount_eq y.val y.isLt x.val x.isLt hdam
    dsimp only at hfd hcnt hcv hce
    rw [hce, hcv.2] at hcnt
    have hedge_split : ∀ slot, (edgeOn slot).toNat =
        (es[slot]! == 1).toNat + (es[slot]! == 2 && edgeOn slot).toNat := by
      intro slot; dsimp only [edgeOn]
      by_cases h1 : es[slot]! = 1
      · simp [h1]
      · by_cases h2 : es[slot]! = 2
        · simp [h2]
        · have hb1 : (es[slot]! == 1) = false := beq_false_of_ne h1
          have hb2 : (es[slot]! == 2) = false := beq_false_of_ne h2
          simp [hb1, hb2]
    dsimp only [R, C, numCells] at hfd hcnt hcv ⊢
    have hsplit_ite : ∀ (p : Prop) [Decidable p] (slot : Nat),
        (if p then edgeOn slot else false).toNat =
        (if p then (es[slot]! == 1).toNat else 0) + (if p then (es[slot]! == 2 && edgeOn slot).toNat else 0) := by
      intro p _ slot; by_cases hp : p <;> [simp [hp, hedge_split slot]; simp [hp]]
    rw [hsplit_ite, hsplit_ite, hsplit_ite, hsplit_ite]
    omega
  have hS_dirs : ∀ (y : Fin R) (x : Fin C), grid.cells y x = .damaged →
      S y x ≠ .damaged ∧ S y x ≠ .obstruction ∧
      cellDirOn (S y x) .up = (if y.val > 0 then edgeOn (numCells + (y.val - 1) * C + x.val) else false) ∧
      cellDirOn (S y x) .down = (if y.val + 1 < R then edgeOn (numCells + y.val * C + x.val) else false) ∧
      cellDirOn (S y x) .left = (if x.val > 0 then edgeOn (y.val * C + (x.val - 1)) else false) ∧
      cellDirOn (S y x) .right = (if x.val + 1 < C then edgeOn (y.val * C + x.val) else false) := by
    intro y x hdam
    have hdeg := hS_damaged_deg y x hdam
    have hspec := pipeFromDirs_of_deg_two _ _ _ _ hdeg
    dsimp only [S]
    simp only [hdam, beq_self_eq_true, ↓reduceIte]
    exact hspec
  -- Verify `S` is a valid complete solution via `isValidCompleteSolution_iff`!
  have hS_valid : isValidCompleteSolution R C grid.cells S := by
    rw [isValidCompleteSolution_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro y x
      by_cases hdam : grid.cells y x = .damaged
      · have hd := hS_dirs y x hdam
        rw [hdam]; exact ⟨hd.1, hd.2.1⟩
      · have hSe : S y x = grid.cells y x := by dsimp only [S]; simp [hdam]
        rw [hSe]
        refine ⟨hdam, ?_⟩
        cases hc : grid.cells y x <;> simp [hc] at hdam ⊢
    · intro y x
      by_cases hdam : grid.cells y x = .damaged
      · have hd := hS_dirs y x hdam
        refine ⟨fun hy0 => by rw [hd.2.2.1]; simp [hy0],
          fun hy1 => by rw [hd.2.2.2.1]; simp [show ¬(y.val + 1 < R) by omega],
          fun hx0 => by rw [hd.2.2.2.2.1]; simp [hx0],
          fun hx1 => by rw [hd.2.2.2.2.2]; simp [show ¬(x.val + 1 < C) by omega]⟩
      · have hSe : S y x = grid.cells y x := by dsimp only [S]; simp [hdam]
        rw [hSe]
        have h2 := (hpart x y).2
        refine ⟨fun hy0 => ?_, fun hy1 => ?_, fun hx0 => ?_, fun hx1 => ?_⟩
        · cases hc : grid.cells y x <;> rw [hc] at h2 <;> simp [cellDirOn, cellEdgeReq] at h2 ⊢
          all_goals (have : y.val > 0 := h2.1.1; omega)
        · cases hc : grid.cells y x <;> rw [hc] at h2 <;> simp [cellDirOn, cellEdgeReq] at h2 ⊢
          · have : y.val + 1 < R := h2.2.1; omega
          · have : y.val + 1 < R := h2.1.1; omega
          · have : y.val + 1 < R := h2.1.1; omega
        · cases hc : grid.cells y x <;> rw [hc] at h2 <;> simp [cellDirOn, cellEdgeReq] at h2 ⊢
          · have : x.val > 0 := h2.1.1; omega
          · have : x.val > 0 := h2.2.1; omega
          · have : x.val > 0 := h2.2.1; omega
        · cases hc : grid.cells y x <;> rw [hc] at h2 <;> simp [cellDirOn, cellEdgeReq] at h2 ⊢
          all_goals (have : x.val + 1 < C := h2.2.1; omega)
    · intro y x hx hx1
      have hcomb := hG.hge.hhor y.val y.isLt x hx hx1
      have hcell_edge : ∀ (y0 : Fin R) (x0 : Fin C) (d : Direction) (slot : Nat),
          (grid.cells y0 x0 = .damaged → cellDirOn (S y0 x0) d = edgeOn slot) →
          (grid.cells y0 x0 ≠ .damaged → S y0 x0 = grid.cells y0 x0) →
          (cellEdgeReq (grid.cells y0 x0) d = .on → es[slot]! = 1) →
          (cellEdgeReq (grid.cells y0 x0) d = .off → es[slot]! = 0) →
          cellDirOn (S y0 x0) d = edgeOn slot := by
        intro y0 x0 d slot hdam_eq hnd_eq hon hoff
        by_cases hdam : grid.cells y0 x0 = .damaged
        · exact hdam_eq hdam
        · rw [hnd_eq hdam]
          cases hr : cellEdgeReq (grid.cells y0 x0) d
          · have h1 := hon hr; dsimp only [edgeOn]; rw [h1]; simp [cellDirOn, hr]
          · have h0 := hoff hr; dsimp only [edgeOn]; rw [h0]; simp [cellDirOn, hr]
          · cases d <;> cases hc : grid.cells y0 x0 <;> simp [cellEdgeReq, hc] at hr hdam
      have h1 : cellDirOn (S y ⟨x, hx⟩) .right = edgeOn (y.val * C + x) := by
        apply hcell_edge y ⟨x, hx⟩ .right (y.val * C + x)
        · intro hd; rw [(hS_dirs y ⟨x, hx⟩ hd).2.2.2.2.2]; simp [hx1]
        · intro hnd; dsimp only [S]; simp [hnd]
        · intro hr; cases hr2 : cellEdgeReq (grid.cells y ⟨x + 1, hx1⟩) .left <;>
            simp [combineReqSpec, hr, hr2] at hcomb; exact hcomb.symm; exact hcomb.symm
        · intro hr; cases hr2 : cellEdgeReq (grid.cells y ⟨x + 1, hx1⟩) .left <;>
            simp [combineReqSpec, hr, hr2] at hcomb; exact hcomb.symm; exact hcomb.symm
      have h2 : cellDirOn (S y ⟨x + 1, hx1⟩) .left = edgeOn (y.val * C + x) := by
        apply hcell_edge y ⟨x + 1, hx1⟩ .left (y.val * C + x)
        · intro hd; rw [(hS_dirs y ⟨x + 1, hx1⟩ hd).2.2.2.2.1]; simp
        · intro hnd; dsimp only [S]; simp [hnd]
        · intro hr; cases hr1 : cellEdgeReq (grid.cells y ⟨x, hx⟩) .right <;>
            simp [combineReqSpec, hr, hr1] at hcomb; exact hcomb.symm; exact hcomb.symm
        · intro hr; cases hr1 : cellEdgeReq (grid.cells y ⟨x, hx⟩) .right <;>
            simp [combineReqSpec, hr, hr1] at hcomb; exact hcomb.symm; exact hcomb.symm
      exact h1.trans h2.symm
    · intro y hy hy1 x
      have hcomb := hG.hge.hver y hy hy1 x.val x.isLt
      have hcell_edge : ∀ (y0 : Fin R) (x0 : Fin C) (d : Direction) (slot : Nat),
          (grid.cells y0 x0 = .damaged → cellDirOn (S y0 x0) d = edgeOn slot) →
          (grid.cells y0 x0 ≠ .damaged → S y0 x0 = grid.cells y0 x0) →
          (cellEdgeReq (grid.cells y0 x0) d = .on → es[slot]! = 1) →
          (cellEdgeReq (grid.cells y0 x0) d = .off → es[slot]! = 0) →
          cellDirOn (S y0 x0) d = edgeOn slot := by
        intro y0 x0 d slot hdam_eq hnd_eq hon hoff
        by_cases hdam : grid.cells y0 x0 = .damaged
        · exact hdam_eq hdam
        · rw [hnd_eq hdam]
          cases hr : cellEdgeReq (grid.cells y0 x0) d
          · have h1 := hon hr; dsimp only [edgeOn]; rw [h1]; simp [cellDirOn, hr]
          · have h0 := hoff hr; dsimp only [edgeOn]; rw [h0]; simp [cellDirOn, hr]
          · cases d <;> cases hc : grid.cells y0 x0 <;> simp [cellEdgeReq, hc] at hr hdam
      have h1 : cellDirOn (S ⟨y, hy⟩ x) .down = edgeOn (numCells + y * C + x.val) := by
        apply hcell_edge ⟨y, hy⟩ x .down (numCells + y * C + x.val)
        · intro hd; rw [(hS_dirs ⟨y, hy⟩ x hd).2.2.2.1]; simp [hy1]
        · intro hnd; dsimp only [S]; simp [hnd]
        · intro hr; cases hr2 : cellEdgeReq (grid.cells ⟨y + 1, hy1⟩ x) .up <;>
            simp [combineReqSpec, hr, hr2] at hcomb; exact hcomb.symm; exact hcomb.symm
        · intro hr; cases hr2 : cellEdgeReq (grid.cells ⟨y + 1, hy1⟩ x) .up <;>
            simp [combineReqSpec, hr, hr2] at hcomb; exact hcomb.symm; exact hcomb.symm
      have h2 : cellDirOn (S ⟨y + 1, hy1⟩ x) .up = edgeOn (numCells + y * C + x.val) := by
        apply hcell_edge ⟨y + 1, hy1⟩ x .up (numCells + y * C + x.val)
        · intro hd; rw [(hS_dirs ⟨y + 1, hy1⟩ x hd).2.2.1]; simp
        · intro hnd; dsimp only [S]; simp [hnd]
        · intro hr; cases hr1 : cellEdgeReq (grid.cells ⟨y, hy⟩ x) .down <;>
            simp [combineReqSpec, hr, hr1] at hcomb; exact hcomb.symm; exact hcomb.symm
        · intro hr; cases hr1 : cellEdgeReq (grid.cells ⟨y, hy⟩ x) .down <;>
            simp [combineReqSpec, hr, hr1] at hcomb; exact hcomb.symm; exact hcomb.symm
      exact h1.trans h2.symm
  refine ⟨S, hS_valid, ?_⟩
  intro i hi
  have hhi : i < fel.size := by rw [← hG.hfev_sz]; exact hi
  have hsl := hG.hfev_slot i hhi
  rw [← hedgeOn_free i hi, hsl]
  rcases (hG.hge.hfree_valid i hhi).2 with ⟨y, hy, x, hx, hx1, hs, hu, _⟩ | ⟨y, hy, hy1, x, hx, hs, hu, _⟩
  · have hdam : grid.cells ⟨y, hy⟩ ⟨x, hx⟩ = .damaged := by
      have hcomb := hG.hge.hhor y hy x hx hx1
      rw [← hs, (hG.hge.hfree_valid i hhi).1] at hcomb
      exact (combineReqSpec_eq_some_two _ _ _ _ hcomb).1
    rw [hs, solEdgeBit_hor grid S y x hy hx, (hS_dirs ⟨y, hy⟩ ⟨x, hx⟩ hdam).2.2.2.2.2]
    dsimp only [R, C, numCells]; simp [hx1]
  · have hdam : grid.cells ⟨y, hy⟩ ⟨x, hx⟩ = .damaged := by
      have hcomb := hG.hge.hver y hy hy1 x hx
      rw [← hs, (hG.hge.hfree_valid i hhi).1] at hcomb
      exact (combineReqSpec_eq_some_two _ _ _ _ hcomb).1
    rw [hs, solEdgeBit_ver grid S y x hy hx, (hS_dirs ⟨y, hy⟩ ⟨x, hx⟩ hdam).2.2.2.1]
    dsimp only [R, C, numCells]; simp [hy1]

/--
Convert a valid complete solution `S` of `grid` into a perfect matching `M` of `G'`
such that every free edge `(slot, eu, ev)` has `(M[eu]! == ev) = !(solEdgeBit grid S slot)`.
-/
private lemma solToPM {grid es fd fel cv fev n adj}
    (hG : GadgetGraph grid es fd fel cv fev n adj)
    (S : Matrix (Fin grid.rows) (Fin grid.cols) TraceCell)
    (hS : isValidCompleteSolution grid.rows grid.cols grid.cells S) :
    ∃ M : Array Int,
      IsPerfectOnUnblocked n adj (Array.replicate n false) (-1) (-1) M ∧
      (∀ i < fev.size, (M[fev[i]!.2.1]! == (fev[i]!.2.2 : Int)) = !(solEdgeBit grid S fev[i]!.1)) := by
  let R := grid.rows; let C := grid.cols; let numCells := R * C
  have hCpos : 0 < C := Nat.pos_of_ne_zero (NeZero.ne grid.cols)
  -- For each cell `cid`, list the ON free-edge endpoint vertices incident to `cid`!
  let cellOnEndpts (cid : Nat) : List Nat :=
    (List.range' 0 fev.size).filterMap (fun i =>
      let (slot, u, v) := fel[i]!
      let (_, eu, ev) := fev[i]!
      if solEdgeBit grid S slot then
        if u == cid then some eu else if v == cid then some ev else none
      else none)
  -- Exact membership & length of `cellOnEndpts cid`
  have hmem_on : ∀ cid e, e ∈ cellOnEndpts cid ↔
      ∃ i < fev.size, solEdgeBit grid S fel[i]!.1 = true ∧
        ((fel[i]!.2.1 = cid ∧ e = fev[i]!.2.1) ∨ (fel[i]!.2.2 = cid ∧ e = fev[i]!.2.2)) := by
    intro cid e
    simp only [cellOnEndpts, List.mem_filterMap, List.mem_range', Nat.zero_add, Nat.one_mul, exists_eq_right']
    constructor
    · rintro ⟨i, hi, hopt⟩
      have hne_uv := (hG.hge.free_uv_props i (by rw [← hG.hfev_sz]; exact hi)).2.2.2.1
      split_ifs at hopt with hbit hu hv
      · cases hopt; exact ⟨i, hi, hbit, Or.inl ⟨by simpa using hu, rfl⟩⟩
      · cases hopt; exact ⟨i, hi, hbit, Or.inr ⟨by simpa using hv, rfl⟩⟩
    · rintro ⟨i, hi, hbit, ⟨hu, rfl⟩ | ⟨hv, rfl⟩⟩
      · refine ⟨i, hi, ?_⟩; simp [hbit, hu]
      · have hne_uv := (hG.hge.free_uv_props i (by rw [← hG.hfev_sz]; exact hi)).2.2.2.1
        have hnu : fel[i]!.2.1 ≠ cid := fun h => hne_uv (h.trans hv.symm)
        refine ⟨i, hi, ?_⟩; simp [hbit, hnu, hv]
  have hnd_on : ∀ cid, (cellOnEndpts cid).Nodup := by
    intro cid
    -- Prove nodup via `List.Nodup.filterMap`? Prove directly by induction on any Nodup list of indices `< fev.size`!
    have haux : ∀ (l : List Nat), l.Nodup → (∀ i ∈ l, i < fev.size) →
        (l.filterMap (fun i =>
          let (slot, u, v) := fel[i]!
          let (_, eu, ev) := fev[i]!
          if solEdgeBit grid S slot then
            if u == cid then some eu else if v == cid then some ev else none
          else none)).Nodup := by
      intro l hnd hlt
      induction l with
      | nil => simp
      | cons hd tl ih =>
        rw [List.nodup_cons] at hnd
        have ih' := ih hnd.2 (fun i hi => hlt i (by simp [hi]))
        have hhd_lt : hd < fev.size := hlt hd (by simp)
        dsimp only [List.filterMap_cons]
        split_ifs with hbit hu hv
        · rw [List.nodup_cons]
          refine ⟨?_, ih'⟩
          intro hmem
          rw [List.mem_filterMap] at hmem
          obtain ⟨j, hj_mem, hj_opt⟩ := hmem
          have hj_ne : hd ≠ j := fun h => hnd.1 (h ▸ hj_mem)
          have hj_lt : j < fev.size := hlt j (by simp [hj_mem])
          have hfev_nd := hG.hfev_nodup hd j hhd_lt hj_lt hj_ne
          split_ifs at hj_opt
          · exact hfev_nd.1 (Option.some.inj hj_opt).symm
          · exact hfev_nd.2.1 (Option.some.inj hj_opt).symm
        · rw [List.nodup_cons]
          refine ⟨?_, ih'⟩
          intro hmem
          rw [List.mem_filterMap] at hmem
          obtain ⟨j, hj_mem, hj_opt⟩ := hmem
          have hj_ne : hd ≠ j := fun h => hnd.1 (h ▸ hj_mem)
          have hj_lt : j < fev.size := hlt j (by simp [hj_mem])
          have hfev_nd := hG.hfev_nodup hd j hhd_lt hj_lt hj_ne
          split_ifs at hj_opt
          · exact hfev_nd.2.2.1 (Option.some.inj hj_opt).symm
          · exact hfev_nd.2.2.2 (Option.some.inj hj_opt).symm
        · exact ih'
        · exact ih'
    exact haux (List.range' 0 fev.size) List.nodup_range' (fun i hi => by
      simp only [List.mem_range', Nat.zero_add, Nat.one_mul, exists_eq_right'] at hi; exact hi)
  have hlen_on : ∀ cid < numCells, (cellOnEndpts cid).length = cv[cid]!.size := by
    intro cid hcid_lt
    set y := cid / C; set x := cid % C
    have hx : x < C := Nat.mod_lt cid hCpos
    have hy : y < R := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hcid_lt)
    have hcid_eq : cid = y * C + x := by rw [Nat.mul_comm]; exact (Nat.div_add_mod cid C).symm
    -- Length of cellOnEndpts cid = card of filter on Finset.range fel.size!
    have hcard_list : (cellOnEndpts cid).length =
        ((Finset.range fel.size).filter (fun i =>
          (fel[i]!.2.1 == cid || fel[i]!.2.2 == cid) && solEdgeBit grid S fel[i]!.1)).card := by
      have h1 : (cellOnEndpts cid).length = (cellOnEndpts cid).toFinset.card :=
        (List.toFinset_card_of_nodup (hnd_on cid)).symm
      rw [h1]
      refine (Finset.card_bij (fun i _ => if fel[i]!.2.1 = cid then fev[i]!.2.1 else fev[i]!.2.2) ?_ ?_ ?_).symm
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_range, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hi
        rw [List.mem_toFinset, hmem_on]
        have hhi : i < fev.size := by rw [hG.hfev_sz]; exact hi.1
        have hne_uv := (hG.hge.free_uv_props i hi.1).2.2.2.1
        rcases hi.2.1 with hu | hv
        · rw [if_pos hu]; exact ⟨i, hhi, hi.2.2, Or.inl ⟨hu, rfl⟩⟩
        · have hnu : fel[i]!.2.1 ≠ cid := fun h => hne_uv (h.trans hv.symm)
          rw [if_neg hnu]; exact ⟨i, hhi, hi.2.2, Or.inr ⟨hv, rfl⟩⟩
      · intro i1 hi1 i2 hi2 heq
        simp only [Finset.mem_filter, Finset.mem_range] at hi1 hi2
        have h1lt : i1 < fev.size := by rw [hG.hfev_sz]; exact hi1.1
        have h2lt : i2 < fev.size := by rw [hG.hfev_sz]; exact hi2.1
        by_contra hne
        have hnd := hG.hfev_nodup i1 i2 h1lt h2lt hne
        split_ifs at heq
        · exact hnd.1 heq
        · exact hnd.2.1 heq
        · exact hnd.2.2.1 heq
        · exact hnd.2.2.2 heq
      · intro e he
        rw [List.mem_toFinset, hmem_on] at he
        obtain ⟨i, hi, hbit, hdisj⟩ := he
        have hilt : i < fel.size := by rw [← hG.hfev_sz]; exact hi
        have hne_uv := (hG.hge.free_uv_props i hilt).2.2.2.1
        refine ⟨i, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_range, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
          exact ⟨hilt, hdisj.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1), hbit⟩
        · rcases hdisj with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
          · rw [if_pos hu]
          · have hnu : fel[i]!.2.1 ≠ cid := fun h => hne_uv (h.trans hv.symm)
            rw [if_neg hnu]
    rw [hcard_list, hcid_eq]
    rw [count_incident_free_edges hG.hge (solEdgeBit grid S) y hy x hx]
    have hcv := hG.hcv_card y hy x hx
    by_cases hdam : grid.cells ⟨y, hy⟩ ⟨x, hx⟩ = .damaged
    · rw [if_pos hdam] at hcv
      have hsum := hG.hge.forcedDeg_plus_free S hS y hy x hx hdam
      dsimp only [R, C, numCells] at hsum hcv ⊢
      omega
    · rw [if_neg hdam] at hcv
      rw [hcv]
      -- Non-damaged cell has NO incident free edges (since free edges only connect .damaged cells!)
      have hno_free_h : ∀ (y0 : Nat) (hy0 : y0 < R) (x0 : Nat) (hx0 : x0 < C) (hx1 : x0 + 1 < C),
          (grid.cells ⟨y0, hy0⟩ ⟨x0, hx0⟩ ≠ .damaged ∨ grid.cells ⟨y0, hy0⟩ ⟨x0 + 1, hx1⟩ ≠ .damaged) →
          es[y0 * C + x0]! ≠ 2 := by
        intro y0 hy0 x0 hx0 hx1 hnd heq2
        have hcomb := hG.hge.hhor y0 hy0 x0 hx0 hx1
        rw [heq2] at hcomb
        have ⟨h1, h2⟩ := combineReqSpec_eq_some_two _ _ _ _ hcomb
        rcases hnd with hne | hne
        · exact hne h1
        · exact hne h2
      have hno_free_v : ∀ (y0 : Nat) (hy0 : y0 < R) (hy1 : y0 + 1 < R) (x0 : Nat) (hx0 : x0 < C),
          (grid.cells ⟨y0, hy0⟩ ⟨x0, hx0⟩ ≠ .damaged ∨ grid.cells ⟨y0 + 1, hy1⟩ ⟨x0, hx0⟩ ≠ .damaged) →
          es[numCells + y0 * C + x0]! ≠ 2 := by
        intro y0 hy0 hy1 x0 hx0 hnd heq2
        have hcomb := hG.hge.hver y0 hy0 hy1 x0 hx0
        rw [heq2] at hcomb
        have ⟨h1, h2⟩ := combineReqSpec_eq_some_two _ _ _ _ hcomb
        rcases hnd with hne | hne
        · exact hne h1
        · exact hne h2
      have hz1 : (if y > 0 then (es[numCells + (y - 1) * C + x]! == 2 && solEdgeBit grid S (numCells + (y - 1) * C + x)).toNat else 0) = 0 := by
        split_ifs with hpos
        · have hne2 := hno_free_v (y - 1) (by omega) (by omega) x hx (Or.inr (by convert hdam using 2; exact Fin.ext (by dsimp; omega)))
          simp [hne2]
        · rfl
      have hz2 : (if y + 1 < R then (es[numCells + y * C + x]! == 2 && solEdgeBit grid S (numCells + y * C + x)).toNat else 0) = 0 := by
        split_ifs with hlt
        · have hne2 := hno_free_v y hy hlt x hx (Or.inl hdam)
          simp [hne2]
        · rfl
      have hz3 : (if x > 0 then (es[y * C + (x - 1)]! == 2 && solEdgeBit grid S (y * C + (x - 1))).toNat else 0) = 0 := by
        split_ifs with hpos
        · have hne2 := hno_free_h y hy (x - 1) (by omega) (by omega) (Or.inr (by convert hdam using 2; exact Fin.ext (by dsimp; omega)))
          simp [hne2]
        · rfl
      have hz4 : (if x + 1 < C then (es[y * C + x]! == 2 && solEdgeBit grid S (y * C + x)).toNat else 0) = 0 := by
        split_ifs with hlt
        · have hne2 := hno_free_h y hy x hx hlt (Or.inl hdam)
          simp [hne2]
        · rfl
      dsimp only [R, C, numCells] at hz1 hz2 hz3 hz4 ⊢
      omega
  let mateFn (v : Nat) : Nat :=
    if h : v < n then
      if hcv : ∃ cid < numCells, ∃ p < cv[cid]!.size, (cv[cid]!)[p]! = v then
        let cid := Classical.choose hcv
        let hp := Classical.choose_spec hcv
        let p := Classical.choose hp.2
        (cellOnEndpts cid)[p]!
      else
        let hex : ∃ i < fev.size, fev[i]!.2.1 = v ∨ fev[i]!.2.2 = v :=
          (hG.hvert_cov v h).resolve_left hcv
        let i := Classical.choose hex
        let (slot, u, v_cell) := fel[i]!
        let (_, eu, ev) := fev[i]!
        if solEdgeBit grid S slot then
          if eu == v then
            (cv[u]!)[(cellOnEndpts u).idxOf eu]!
          else
            (cv[v_cell]!)[(cellOnEndpts v_cell).idxOf ev]!
        else
          if eu == v then ev else eu
    else 0
  -- Exact evaluation formulas for `mateFn` on cell vertices and edge-endpoint vertices!
  have hmate_cv : ∀ cid (hcid : cid < numCells) p (hp : p < cv[cid]!.size),
      mateFn (cv[cid]!)[p]! = (cellOnEndpts cid)[p]! := by
    intro cid hcid p hp
    have hv_lt := hG.hcv_lt cid hcid p hp
    have hex : ∃ cid' < numCells, ∃ p' < cv[cid']!.size, (cv[cid']!)[p']! = (cv[cid]!)[p]! :=
      ⟨cid, hcid, p, hp, rfl⟩
    dsimp only [mateFn]
    rw [dif_pos hv_lt, dif_pos hex]
    have hsp1 := Classical.choose_spec hex
    have hsp2 := Classical.choose_spec hsp1.2
    have ⟨hc_eq, hp_eq⟩ := hG.hcv_nodup _ cid hsp1.1 hcid _ hsp2.1 p hp hsp2.2
    exact congrArg₂ (fun a b => (cellOnEndpts a)[b]!) hc_eq hp_eq
  have hmate_eu : ∀ i (hi : i < fev.size),
      mateFn fev[i]!.2.1 =
        if solEdgeBit grid S fel[i]!.1 then
          (cv[fel[i]!.2.1]!)[(cellOnEndpts fel[i]!.2.1).idxOf fev[i]!.2.1]!
        else fev[i]!.2.2 := by
    intro i hi
    have hv_lt := (hG.hfev_lt i hi).1
    have hncv : ¬ ∃ cid < numCells, ∃ p < cv[cid]!.size, (cv[cid]!)[p]! = fev[i]!.2.1 := by
      rintro ⟨cid, hcid, p, hp, heq⟩
      exact (hG.hfev_disj_cv i hi cid hcid p hp).1 heq.symm
    dsimp only [mateFn]
    rw [dif_pos hv_lt, dif_neg hncv]
    have hsp := Classical.choose_spec ((hG.hvert_cov fev[i]!.2.1 hv_lt).resolve_left hncv)
    have hj_eq : Classical.choose ((hG.hvert_cov fev[i]!.2.1 hv_lt).resolve_left hncv) = i := by
      by_contra hne
      have hnd := hG.hfev_nodup _ i hsp.1 hi hne
      rcases hsp.2 with h1 | h2
      · exact hnd.1 h1
      · exact hnd.2.2.1 h2
    simp only [hj_eq, beq_self_eq_true, ↓reduceIte]
  have hmate_ev : ∀ i (hi : i < fev.size),
      mateFn fev[i]!.2.2 =
        if solEdgeBit grid S fel[i]!.1 then
          (cv[fel[i]!.2.2]!)[(cellOnEndpts fel[i]!.2.2).idxOf fev[i]!.2.2]!
        else fev[i]!.2.1 := by
    intro i hi
    have hv_lt := (hG.hfev_lt i hi).2.1
    have hne_euv := (hG.hfev_lt i hi).2.2
    have hncv : ¬ ∃ cid < numCells, ∃ p < cv[cid]!.size, (cv[cid]!)[p]! = fev[i]!.2.2 := by
      rintro ⟨cid, hcid, p, hp, heq⟩
      exact (hG.hfev_disj_cv i hi cid hcid p hp).2 heq.symm
    dsimp only [mateFn]
    rw [dif_pos hv_lt, dif_neg hncv]
    have hsp := Classical.choose_spec ((hG.hvert_cov fev[i]!.2.2 hv_lt).resolve_left hncv)
    have hj_eq : Classical.choose ((hG.hvert_cov fev[i]!.2.2 hv_lt).resolve_left hncv) = i := by
      by_contra hne
      have hnd := hG.hfev_nodup _ i hsp.1 hi hne
      rcases hsp.2 with h1 | h2
      · exact hnd.2.1 h1
      · exact hnd.2.2.2 h2
    simp only [hj_eq, beq_iff_eq, hne_euv, ↓reduceIte]
  -- Build M via Array.ofFn and verify IsPerfectOnUnblocked!
  let M : Array Int := Array.ofFn (n := n) (fun v => (mateFn v.val : Int))
  have hM_get : ∀ v < n, M[v]! = (mateFn v : Int) := by
    intro v hv
    dsimp only [M]
    rw [getElem!_pos _ v (by simp [hv]), Array.getElem_ofFn]
  have hM_unblk : ∀ v < n, (Array.replicate n false)[v]! = false := by
    intro v hv; rw [getElem!_pos _ v (by simp [hv])]; simp
  refine ⟨M, ⟨⟨by simp [M], ?_⟩, fun v hv _ => by rw [hM_get v hv]; omega⟩, ?_⟩
  · intro v hv _
    right
    rw [hM_get v hv]
    refine ⟨by omega, ?_, ?_⟩
    · -- Allowed n adj noBlocked (-1) (-1) v (mateFn v) AND symmetry M[mateFn v]! = v
      rw [Int.toNat_natCast]
      rcases hG.hvert_cov v hv with ⟨cid, hcid, p, hp, rfl⟩ | ⟨i, hi, rfl | rfl⟩
      · -- Cell vertex (cv[cid]!)[p]!
        rw [hmate_cv cid hcid p hp]
        have hp_len : p < (cellOnEndpts cid).length := by rw [hlen_on cid hcid]; exact hp
        have he_get : (cellOnEndpts cid)[p]! = (cellOnEndpts cid)[p] := getElem!_pos _ p hp_len
        have he_mem : (cellOnEndpts cid)[p]! ∈ cellOnEndpts cid := by rw [he_get]; exact List.getElem_mem hp_len
        obtain ⟨i, hi, hbit, ⟨hu, heq⟩ | ⟨hv_c, heq⟩⟩ := (hmem_on cid _).mp he_mem
        · have he_lt : (cellOnEndpts cid)[p]! < n := by rw [heq]; exact (hG.hfev_lt i hi).1
          refine ⟨hv, he_lt, hM_unblk _ hv, hM_unblk _ he_lt, ?_, by omega, by omega⟩
          rw [hG.hadj_iff _ hv _ he_lt]
          exact ⟨i, hi, Or.inr (Or.inr (Or.inr (Or.inl ⟨heq, p, by rw [hu]; exact hp, by rw [hu]⟩)))⟩
        · have he_lt : (cellOnEndpts cid)[p]! < n := by rw [heq]; exact (hG.hfev_lt i hi).2.1
          refine ⟨hv, he_lt, hM_unblk _ hv, hM_unblk _ he_lt, ?_, by omega, by omega⟩
          rw [hG.hadj_iff _ hv _ he_lt]
          exact ⟨i, hi, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨heq, p, by rw [hv_c]; exact hp, by rw [hv_c]⟩))))⟩
      · -- Edge endpoint eu = fev[i]!.2.1
        rw [hmate_eu i hi]
        have hilt : i < fel.size := by rw [← hG.hfev_sz]; exact hi
        have hu_lt := (hG.hge.free_uv_props i hilt).2.1
        by_cases hbit : solEdgeBit grid S fel[i]!.1 = true
        · simp only [hbit, ↓reduceIte]
          have hmem : fev[i]!.2.1 ∈ cellOnEndpts fel[i]!.2.1 :=
            (hmem_on _ _).mpr ⟨i, hi, hbit, Or.inl ⟨rfl, rfl⟩⟩
          have hidx_lt : (cellOnEndpts fel[i]!.2.1).idxOf fev[i]!.2.1 < cv[fel[i]!.2.1]!.size := by
            rw [← hlen_on _ hu_lt]; exact List.idxOf_lt_length_of_mem hmem
          have hcv_lt := hG.hcv_lt _ hu_lt _ hidx_lt
          refine ⟨hv, hcv_lt, hM_unblk _ hv, hM_unblk _ hcv_lt, ?_, by omega, by omega⟩
          rw [hG.hadj_iff _ hv _ hcv_lt]
          exact ⟨i, hi, Or.inr (Or.inr (Or.inl ⟨rfl, _, hidx_lt, rfl⟩))⟩
        · simp only [Bool.eq_false_iff.mpr hbit, Bool.false_eq_true, ↓reduceIte]
          have hev_lt := (hG.hfev_lt i hi).2.1
          refine ⟨hv, hev_lt, hM_unblk _ hv, hM_unblk _ hev_lt, ?_, by omega, by omega⟩
          rw [hG.hadj_iff _ hv _ hev_lt]
          exact ⟨i, hi, Or.inl ⟨rfl, rfl⟩⟩
      · -- Edge endpoint ev = fev[i]!.2.2
        rw [hmate_ev i hi]
        have hilt : i < fel.size := by rw [← hG.hfev_sz]; exact hi
        have hv_c_lt := (hG.hge.free_uv_props i hilt).2.2.1
        by_cases hbit : solEdgeBit grid S fel[i]!.1 = true
        · simp only [hbit, ↓reduceIte]
          have hmem : fev[i]!.2.2 ∈ cellOnEndpts fel[i]!.2.2 :=
            (hmem_on _ _).mpr ⟨i, hi, hbit, Or.inr ⟨rfl, rfl⟩⟩
          have hidx_lt : (cellOnEndpts fel[i]!.2.2).idxOf fev[i]!.2.2 < cv[fel[i]!.2.2]!.size := by
            rw [← hlen_on _ hv_c_lt]; exact List.idxOf_lt_length_of_mem hmem
          have hcv_lt := hG.hcv_lt _ hv_c_lt _ hidx_lt
          refine ⟨hv, hcv_lt, hM_unblk _ hv, hM_unblk _ hcv_lt, ?_, by omega, by omega⟩
          rw [hG.hadj_iff _ hv _ hcv_lt]
          exact ⟨i, hi, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, _, hidx_lt, rfl⟩))))⟩
        · simp only [Bool.eq_false_iff.mpr hbit, Bool.false_eq_true, ↓reduceIte]
          have heu_lt := (hG.hfev_lt i hi).1
          refine ⟨hv, heu_lt, hM_unblk _ hv, hM_unblk _ heu_lt, ?_, by omega, by omega⟩
          rw [hG.hadj_iff _ hv _ heu_lt]
          exact ⟨i, hi, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    · -- Symmetry: M[(mateFn v)]! = (v : Int)
      rw [Int.toNat_natCast]
      rcases hG.hvert_cov v hv with ⟨cid, hcid, p, hp, rfl⟩ | ⟨i, hi, rfl | rfl⟩
      · rw [hmate_cv cid hcid p hp]
        have hp_len : p < (cellOnEndpts cid).length := by rw [hlen_on cid hcid]; exact hp
        have he_get : (cellOnEndpts cid)[p]! = (cellOnEndpts cid)[p] := getElem!_pos _ p hp_len
        have he_mem : (cellOnEndpts cid)[p]! ∈ cellOnEndpts cid := by rw [he_get]; exact List.getElem_mem hp_len
        have hidx_eq : (cellOnEndpts cid).idxOf (cellOnEndpts cid)[p]! = p := by
          rw [he_get]; exact (hnd_on cid).idxOf_getElem p hp_len
        obtain ⟨i, hi, hbit, ⟨hu, heq⟩ | ⟨hv_c, heq⟩⟩ := (hmem_on cid _).mp he_mem
        · rw [heq, hM_get _ (hG.hfev_lt i hi).1, hmate_eu i hi, if_pos hbit, hu, ← heq, hidx_eq]
        · rw [heq, hM_get _ (hG.hfev_lt i hi).2.1, hmate_ev i hi, if_pos hbit, hv_c, ← heq, hidx_eq]
      · rw [hmate_eu i hi]
        have hilt : i < fel.size := by rw [← hG.hfev_sz]; exact hi
        have hu_lt := (hG.hge.free_uv_props i hilt).2.1
        by_cases hbit : solEdgeBit grid S fel[i]!.1 = true
        · simp only [hbit, ↓reduceIte]
          have hmem : fev[i]!.2.1 ∈ cellOnEndpts fel[i]!.2.1 :=
            (hmem_on _ _).mpr ⟨i, hi, hbit, Or.inl ⟨rfl, rfl⟩⟩
          have hidx_len : (cellOnEndpts fel[i]!.2.1).idxOf fev[i]!.2.1 < (cellOnEndpts fel[i]!.2.1).length :=
            List.idxOf_lt_length_of_mem hmem
          have hidx_cv : (cellOnEndpts fel[i]!.2.1).idxOf fev[i]!.2.1 < cv[fel[i]!.2.1]!.size := by
            rw [← hlen_on _ hu_lt]; exact hidx_len
          rw [hM_get _ (hG.hcv_lt _ hu_lt _ hidx_cv), hmate_cv _ hu_lt _ hidx_cv,
            getElem!_pos (cellOnEndpts fel[i]!.2.1) _ hidx_len, List.getElem_idxOf hidx_len]
        · simp only [Bool.eq_false_iff.mpr hbit, Bool.false_eq_true, ↓reduceIte]
          rw [hM_get _ (hG.hfev_lt i hi).2.1, hmate_ev i hi, if_neg hbit]
      · rw [hmate_ev i hi]
        have hilt : i < fel.size := by rw [← hG.hfev_sz]; exact hi
        have hv_c_lt := (hG.hge.free_uv_props i hilt).2.2.1
        by_cases hbit : solEdgeBit grid S fel[i]!.1 = true
        · simp only [hbit, ↓reduceIte]
          have hmem : fev[i]!.2.2 ∈ cellOnEndpts fel[i]!.2.2 :=
            (hmem_on _ _).mpr ⟨i, hi, hbit, Or.inr ⟨rfl, rfl⟩⟩
          have hidx_len : (cellOnEndpts fel[i]!.2.2).idxOf fev[i]!.2.2 < (cellOnEndpts fel[i]!.2.2).length :=
            List.idxOf_lt_length_of_mem hmem
          have hidx_cv : (cellOnEndpts fel[i]!.2.2).idxOf fev[i]!.2.2 < cv[fel[i]!.2.2]!.size := by
            rw [← hlen_on _ hv_c_lt]; exact hidx_len
          rw [hM_get _ (hG.hcv_lt _ hv_c_lt _ hidx_cv), hmate_cv _ hv_c_lt _ hidx_cv,
            getElem!_pos (cellOnEndpts fel[i]!.2.2) _ hidx_len, List.getElem_idxOf hidx_len]
        · simp only [Bool.eq_false_iff.mpr hbit, Bool.false_eq_true, ↓reduceIte]
          rw [hM_get _ (hG.hfev_lt i hi).1, hmate_eu i hi, if_neg hbit]
  · intro i hi
    have hilt : i < fel.size := by rw [← hG.hfev_sz]; exact hi
    rw [hM_get _ (hG.hfev_lt i hi).1, hmate_eu i hi, hG.hfev_slot i hilt]
    by_cases hbit : solEdgeBit grid S fel[i]!.1 = true
    · simp only [hbit, ↓reduceIte, Bool.not_true, beq_eq_false_iff_ne]
      have hu_lt := (hG.hge.free_uv_props i hilt).2.1
      have hmem : fev[i]!.2.1 ∈ cellOnEndpts fel[i]!.2.1 :=
        (hmem_on _ _).mpr ⟨i, hi, hbit, Or.inl ⟨rfl, rfl⟩⟩
      have hidx_cv : (cellOnEndpts fel[i]!.2.1).idxOf fev[i]!.2.1 < cv[fel[i]!.2.1]!.size := by
        rw [← hlen_on _ hu_lt]; exact List.idxOf_lt_length_of_mem hmem
      intro heq
      have hnat : (cv[fel[i]!.2.1]!)[(cellOnEndpts fel[i]!.2.1).idxOf fev[i]!.2.1]! = fev[i]!.2.2 := by omega
      exact (hG.hfev_disj_cv i hi _ hu_lt _ hidx_cv).2 hnat.symm
    · have hf : solEdgeBit grid S fel[i]!.1 = false := Bool.eq_false_iff.mpr hbit
      simp [hf]

/--
Parity trick for Phase 7 of `solvePart1`:
If a graph has even number of unblocked vertices (e.g., because some perfect matching exists on
the unblocked vertices, or `n` is even and an even number of vertices are blocked), and
`AugResultOk` augments from `root` when `root` and `other` were the ONLY two unmatched unblocked
vertices, then `m'` MUST match `other` too, so `m'` is a perfect matching on all unblocked vertices!
-/
private lemma augResult_isPerfect_of_two_unmatched
    {n adj matchInit root other blk forbU forbV m'}
    (hg : ValidGraph n adj blk)
    (heven : Even ((Finset.range n).filter (fun v => blk[v]! == false)).card)
    (hother_lt : other < n) (hother_blk : blk[other]! = false)
    (honly : ∀ u < n, blk[u]! = false → u ≠ root → u ≠ other → matchInit[u]! ≠ -1)
    (haug : AugResultOk n adj matchInit root blk forbU forbV m') :
    IsPerfectOnUnblocked n adj blk forbU forbV m' := by
  refine ⟨haug.1, fun u hu hbu => ?_⟩
  by_cases hur : u = root
  · subst hur; exact haug.2.1
  · by_cases huo : u = other
    · subst u
      by_contra hneg
      -- Every unblocked vertex EXCEPT `other` is matched in `m'`, contradicting `heven`!
      set U := (Finset.range n).filter (fun v => blk[v]! == false)
      set U' := U.erase other
      have hmem : other ∈ U := by simp [U, hother_lt, hother_blk]
      have hcard_U : U.card = U'.card + 1 := (Finset.card_erase_add_one hmem).symm
      have heven_U' : Even U'.card := by
        refine even_card_of_invol U'.card U' (fun v => m'[v]!.toNat) rfl (fun v hv => ?_)
        rw [Finset.mem_erase] at hv
        have hv_lt : v < n := Finset.mem_range.mp (Finset.mem_filter.mp hv.2).1
        have hv_blk : blk[v]! = false := by simpa using (Finset.mem_filter.mp hv.2).2
        have hvm_ne : m'[v]! ≠ -1 := by
          by_cases hvr : v = root
          · subst hvr; exact haug.2.1
          · exact haug.2.2.1 v hv_lt hv_blk (honly v hv_lt hv_blk hvr hv.1)
        rcases haug.1.2 v hv_lt hv_blk with h1 | ⟨hnn, hall, hbck⟩
        · exact absurd h1 hvm_ne
        · refine ⟨?_, (hall.ne hg).symm, by rw [hbck, Int.toNat_natCast]⟩
          rw [Finset.mem_erase]
          refine ⟨?_, by simp [U, hall.2.1, hall.2.2.2.1]⟩
          intro heq_o; rw [heq_o, hneg] at hbck; omega
      rcases heven with ⟨k1, hk1⟩
      rcases heven_U' with ⟨k2, hk2⟩
      omega
    · exact haug.2.2.1 u hu hbu (honly u hu hbu hur huo)

private lemma even_unblocked_of_perfect {n adj blk fU fV M}
    (hg : ValidGraph n adj blk) (hM : IsPerfectOnUnblocked n adj blk fU fV M) :
    Even ((Finset.range n).filter (fun v => blk[v]! == false)).card := by
  refine even_card_of_invol _ ((Finset.range n).filter (fun v => blk[v]! == false))
    (fun v => M[v]!.toNat) rfl (fun v hv => ?_)
  simp only [Finset.mem_filter, Finset.mem_range, beq_iff_eq] at hv ⊢
  rcases hM.1.2 v hv.1 hv.2 with hneg | ⟨_, hall, hbck⟩
  · exact absurd hneg (hM.2 v hv.1 hv.2)
  · exact ⟨⟨hall.2.1, hall.2.2.2.1⟩, (hall.ne hg).symm, by rw [hbck, Int.toNat_natCast]⟩

/-! ### 4C: Phase-by-Phase Correctness of `solvePart1` -/

private lemma combineReqSpec_ne_none_of_complete
    {orig1 orig2 c1 c2 : TraceCell} {d1 d2 : Direction}
    (hext1 : match orig1 with | .damaged => c1 ≠ .obstruction | c => c1 = c)
    (hext2 : match orig2 with | .damaged => c2 ≠ .obstruction | c => c2 = c)
    (hnd1 : c1 ≠ .damaged) (hnd2 : c2 ≠ .damaged)
    (hag : cellDirOn c1 d1 = cellDirOn c2 d2) :
    combineReqSpec (cellEdgeReq orig1 d1) (cellEdgeReq orig2 d2) ≠ none := by
  have h1 := cellEdgeReq_agree_complete orig1 c1 d1 hext1 hnd1
  have h2 := cellEdgeReq_agree_complete orig2 c2 d2 hext2 hnd2
  cases hr1 : cellEdgeReq orig1 d1 <;> cases hr2 : cellEdgeReq orig2 d2 <;>
    simp only [combineReqSpec, ne_eq, reduceCtorEq, not_false_eq_true]
  · have ha := h1.1 hr1; have hb := h2.2 hr2; rw [ha, hb] at hag; cases hag
  · have ha := h1.2 hr1; have hb := h2.1 hr2; rw [ha, hb] at hag; cases hag

private lemma solvePart1_phase12_spec (grid : Grid)
    (S0 : Matrix (Fin grid.rows) (Fin grid.cols) TraceCell)
    (hS0 : isValidCompleteSolution grid.rows grid.cols grid.cells S0) :
    let R := grid.rows; let C := grid.cols; let numCells := R * C; let totalEdgeSlots := 2 * numCells
    let P12St := Option Nat × Array UInt8 × Array Nat × Array Nat × Array (Nat × Nat × Nat)
    let init0 : P12St := (none, Array.replicate totalEdgeSlots 0, Array.replicate numCells 0,
      Array.replicate numCells 0, #[])
    let res1 : P12St :=
      forIn (m := Id) (List.range' 0 R) init0 (fun y s =>
        let edgeState := s.2.1; let forcedDeg := s.2.2.1
        let freeCount := s.2.2.2.1; let freeEdgeList := s.2.2.2.2
        let r := forIn (m := Id) (List.range' 0 (C - 1))
          (none, edgeState, forcedDeg, freeCount, freeEdgeList) (fun x is =>
            let es := is.2.1; let fd := is.2.2.1; let fc := is.2.2.2.1; let fel := is.2.2.2.2
            if hy : y < R then if hx : x < C then if hx1 : x + 1 < C then
              let c1 := grid.cells ⟨y, hy⟩ ⟨x, hx⟩
              let c2 := grid.cells ⟨y, hy⟩ ⟨x + 1, hx1⟩
              match combineReqSpec (cellEdgeReq c1 .right) (cellEdgeReq c2 .left) with
              | none => pure (ForInStep.done (some 0, es, fd, fc, fel))
              | some st =>
                let slot := y * C + x; let u := y * C + x; let v := y * C + (x + 1)
                let es' := es.set! slot st
                if st == 1 then
                  let fd1 := fd.set! u (fd[u]! + 1)
                  let fd2 := fd1.set! v (fd1[v]! + 1)
                  pure (ForInStep.yield (none, es', fd2, fc, fel))
                else if st == 2 then
                  let fc1 := fc.set! u (fc[u]! + 1)
                  let fc2 := fc1.set! v (fc1[v]! + 1)
                  pure (ForInStep.yield (none, es', fd, fc2, fel.push (slot, u, v)))
                else pure (ForInStep.yield (none, es', fd, fc, fel))
            else pure (ForInStep.yield (none, es, fd, fc, fel))
            else pure (ForInStep.yield (none, es, fd, fc, fel))
            else pure (ForInStep.yield (none, es, fd, fc, fel)))
        Option.casesOn r.1
          (pure (ForInStep.yield (none, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2)))
          (fun ret => pure (ForInStep.done (some ret, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2))))
    let res2 : P12St :=
      forIn (m := Id) (List.range' 0 (R - 1)) (none, res1.2.1, res1.2.2.1, res1.2.2.2.1, res1.2.2.2.2) (fun y s =>
        let edgeState := s.2.1; let forcedDeg := s.2.2.1
        let freeCount := s.2.2.2.1; let freeEdgeList := s.2.2.2.2
        let r := forIn (m := Id) (List.range' 0 C)
          (none, edgeState, forcedDeg, freeCount, freeEdgeList) (fun x is =>
            let es := is.2.1; let fd := is.2.2.1; let fc := is.2.2.2.1; let fel := is.2.2.2.2
            if hy : y < R then if hy1 : y + 1 < R then if hx : x < C then
              let c1 := grid.cells ⟨y, hy⟩ ⟨x, hx⟩
              let c2 := grid.cells ⟨y + 1, hy1⟩ ⟨x, hx⟩
              match combineReqSpec (cellEdgeReq c1 .down) (cellEdgeReq c2 .up) with
              | none => pure (ForInStep.done (some 0, es, fd, fc, fel))
              | some st =>
                let slot := numCells + y * C + x; let u := y * C + x; let v := (y + 1) * C + x
                let es' := es.set! slot st
                if st == 1 then
                  let fd1 := fd.set! u (fd[u]! + 1)
                  let fd2 := fd1.set! v (fd1[v]! + 1)
                  pure (ForInStep.yield (none, es', fd2, fc, fel))
                else if st == 2 then
                  let fc1 := fc.set! u (fc[u]! + 1)
                  let fc2 := fc1.set! v (fc1[v]! + 1)
                  pure (ForInStep.yield (none, es', fd, fc2, fel.push (slot, u, v)))
                else pure (ForInStep.yield (none, es', fd, fc, fel))
            else pure (ForInStep.yield (none, es, fd, fc, fel))
            else pure (ForInStep.yield (none, es, fd, fc, fel))
            else pure (ForInStep.yield (none, es, fd, fc, fel)))
        Option.casesOn r.1
          (pure (ForInStep.yield (none, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2)))
          (fun ret => pure (ForInStep.done (some ret, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2))))
    res1.1 = none ∧ res2.1 = none ∧ GridEdgeSpec grid res2.2.1 res2.2.2.1 res2.2.2.2.2 := by
  let R := grid.rows; let C := grid.cols; let numCells := R * C; let totalEdgeSlots := 2 * numCells
  let P12St := Option Nat × Array UInt8 × Array Nat × Array Nat × Array (Nat × Nat × Nat)
  have hCpos : 0 < C := Nat.pos_of_ne_zero (NeZero.ne grid.cols)
  have hRpos : 0 < R := Nat.pos_of_ne_zero (NeZero.ne grid.rows)
  have ⟨hcell0, _, hhor0, hver0⟩ := (isValidCompleteSolution_iff _ _ _ _).mp hS0
  have hcell_lt : ∀ y' < R, ∀ x' < C, y' * C + x' < numCells := fun y' hy' x' hx' => by
    dsimp only [numCells]; nlinarith
  have hhor_tot : ∀ y' < R, ∀ x' < C, y' * C + x' < totalEdgeSlots := fun y' hy' x' hx' => by
    have := hcell_lt y' hy' x' hx'; dsimp only [totalEdgeSlots]; omega
  have hver_tot : ∀ y' < R, ∀ x' < C, numCells + y' * C + x' < totalEdgeSlots := fun y' hy' x' hx' => by
    have := hcell_lt y' hy' x' hx'; dsimp only [totalEdgeSlots]; omega
  -- Phase 1 invariant after processing rows < ry, and within row ry after columns < rx:
  let I1 (ry rx : Nat) (s : P12St) : Prop :=
    s.1 = none ∧ s.2.1.size = totalEdgeSlots ∧ s.2.2.1.size = numCells ∧
    (∀ (y : Nat) (hy : y < R) (x : Nat) (hx : x < C) (hx1 : x + 1 < C),
      (y < ry ∨ (y = ry ∧ x < rx)) →
      combineReqSpec (cellEdgeReq (grid.cells ⟨y, hy⟩ ⟨x, hx⟩) .right)
        (cellEdgeReq (grid.cells ⟨y, hy⟩ ⟨x + 1, hx1⟩) .left) = some s.2.1[y * C + x]!) ∧
    (∀ (y : Nat) (hy : y < R) (x : Nat) (hx : x < C),
      s.2.2.1[y * C + x]! =
        (if x > 0 ∧ (y < ry ∨ (y = ry ∧ x - 1 < rx)) then (s.2.1[y * C + (x - 1)]! == 1).toNat else 0) +
        (if x + 1 < C ∧ (y < ry ∨ (y = ry ∧ x < rx)) then (s.2.1[y * C + x]! == 1).toNat else 0)) ∧
    (∀ i j, i < s.2.2.2.2.size → j < s.2.2.2.2.size → s.2.2.2.2[i]!.1 = s.2.2.2.2[j]!.1 → i = j) ∧
    (∀ i < s.2.2.2.2.size,
      s.2.1[s.2.2.2.2[i]!.1]! = 2 ∧
      ∃ (y : Nat) (hy : y < R) (x : Nat) (hx : x < C) (hx1 : x + 1 < C),
        (y < ry ∨ (y = ry ∧ x < rx)) ∧
        s.2.2.2.2[i]! = (y * C + x, y * C + x, y * C + (x + 1))) ∧
    (∀ (y : Nat) (hy : y < R) (x : Nat) (hx : x < C) (hx1 : x + 1 < C),
      (y < ry ∨ (y = ry ∧ x < rx)) → s.2.1[y * C + x]! = 2 →
      ∃ i < s.2.2.2.2.size, s.2.2.2.2[i]! = (y * C + x, y * C + x, y * C + (x + 1)))
  let step1_in (y : Nat) : Nat → P12St → Id (ForInStep P12St) := fun x is =>
    let es := is.2.1; let fd := is.2.2.1; let fc := is.2.2.2.1; let fel := is.2.2.2.2
    if hy : y < R then if hx : x < C then if hx1 : x + 1 < C then
      let c1 := grid.cells ⟨y, hy⟩ ⟨x, hx⟩
      let c2 := grid.cells ⟨y, hy⟩ ⟨x + 1, hx1⟩
      match combineReqSpec (cellEdgeReq c1 .right) (cellEdgeReq c2 .left) with
      | none => pure (ForInStep.done (some 0, es, fd, fc, fel))
      | some st =>
        let slot := y * C + x; let u := y * C + x; let v := y * C + (x + 1)
        let es' := es.set! slot st
        if st == 1 then
          let fd1 := fd.set! u (fd[u]! + 1)
          let fd2 := fd1.set! v (fd1[v]! + 1)
          pure (ForInStep.yield (none, es', fd2, fc, fel))
        else if st == 2 then
          let fc1 := fc.set! u (fc[u]! + 1)
          let fc2 := fc1.set! v (fc1[v]! + 1)
          pure (ForInStep.yield (none, es', fd, fc2, fel.push (slot, u, v)))
        else pure (ForInStep.yield (none, es', fd, fc, fel))
    else pure (ForInStep.yield (none, es, fd, fc, fel))
    else pure (ForInStep.yield (none, es, fd, fc, fel))
    else pure (ForInStep.yield (none, es, fd, fc, fel))
  let step1_out : Nat → P12St → Id (ForInStep P12St) := fun y s =>
    let r := forIn (m := Id) (List.range' 0 (C - 1))
      (none, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2) (step1_in y)
    Option.casesOn r.1
      (pure (ForInStep.yield (none, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2)))
      (fun ret => pure (ForInStep.done (some ret, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2)))
  have h1 := forIn_range'_inv_or_done (fun ry s => I1 ry 0 s) (fun _ => False) R
    (none, Array.replicate totalEdgeSlots 0, Array.replicate numCells 0,
      Array.replicate numCells 0, #[])
    step1_out
    (by
      refine ⟨rfl, by simp [totalEdgeSlots], by simp [numCells],
        fun _ _ _ _ _ h => by omega,
        fun y hy x hx => by
          have hlt : y * C + x < numCells := by dsimp only [numCells]; nlinarith
          rw [getElem!_pos _ _ (by simp [hlt]), Array.getElem_replicate]
          simp [Nat.not_lt_zero],
        fun _ _ h => by simp at h, fun _ h => by simp at h, fun _ _ _ _ _ h => by omega⟩)
    (fun y hy s hs => by
      dsimp only [step1_out]
      have hinner := forIn_range'_inv_or_done (fun rx is => I1 y rx is) (fun _ => False) (C - 1)
        (none, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2) (step1_in y)
        (by
          rcases hs with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
          exact ⟨rfl, h2, h3, h4, h5, h6, h7, h8⟩)
        (fun x hx is ⟨hret, hes_sz, hfd_sz, hhor, hfd, hnd, hval, hcov⟩ => by
          rcases is with ⟨iret, es, fd, fc, fel⟩
          dsimp only [step1_in] at hret hes_sz hfd_sz hhor hfd hnd hval hcov ⊢
          subst iret
          have hxC : x < C := by omega
          have hx1C : x + 1 < C := by omega
          simp only [hy, hxC, hx1C, ↓reduceDIte]
          have hne := combineReqSpec_ne_none_of_complete
            (hcell0 ⟨y, hy⟩ ⟨x, hxC⟩).2 (hcell0 ⟨y, hy⟩ ⟨x + 1, hx1C⟩).2
            (hcell0 ⟨y, hy⟩ ⟨x, hxC⟩).1 (hcell0 ⟨y, hy⟩ ⟨x + 1, hx1C⟩).1
            (hhor0 ⟨y, hy⟩ x hxC hx1C)
          cases hcomb : combineReqSpec (cellEdgeReq (grid.cells ⟨y, hy⟩ ⟨x, hxC⟩) .right)
              (cellEdgeReq (grid.cells ⟨y, hy⟩ ⟨x + 1, hx1C⟩) .left) with
          | none => exact absurd hcomb hne
          | some st =>
            dsimp only
            have hslot_lt : y * C + x < numCells := hcell_lt y hy x hxC
            have hv_lt : y * C + (x + 1) < numCells := hcell_lt y hy (x + 1) hx1C
            have hslot_tot : y * C + x < totalEdgeSlots := hhor_tot y hy x hxC
            have hes'_sz : (es.set! (y * C + x) st).size = totalEdgeSlots := by
              simp [Array.set!_eq_setIfInBounds, hes_sz]
            have hes'_get : ∀ j < totalEdgeSlots, (es.set! (y * C + x) st)[j]! =
                if j = y * C + x then st else es[j]! := by
              intro j hj
              rw [array_getElem!_set! es (y * C + x) j st (by omega) (by omega)]
              by_cases he : j = y * C + x <;> simp [he, eq_comm]
            have hhor' : ∀ (y' : Nat) (hy' : y' < R) (x' : Nat) (hx' : x' < C) (hx1' : x' + 1 < C),
                (y' < y ∨ (y' = y ∧ x' < x + 1)) →
                combineReqSpec (cellEdgeReq (grid.cells ⟨y', hy'⟩ ⟨x', hx'⟩) .right)
                  (cellEdgeReq (grid.cells ⟨y', hy'⟩ ⟨x' + 1, hx1'⟩) .left) =
                  some (es.set! (y * C + x) st)[y' * C + x']! := by
              intro y' hy' x' hx' hx1' hle
              have hjlt : y' * C + x' < totalEdgeSlots := hhor_tot y' hy' x' hx'
              rw [hes'_get _ hjlt]
              by_cases hsame : y' * C + x' = y * C + x
              · have hy_eq : y' = y := by
                  have h1 : (y' * C + x') / C = y' := by rw [Nat.mul_comm, Nat.mul_add_div hCpos, Nat.div_eq_of_lt hx', Nat.add_zero]
                  have h2 : (y * C + x) / C = y := by rw [Nat.mul_comm, Nat.mul_add_div hCpos, Nat.div_eq_of_lt hxC, Nat.add_zero]
                  rw [← h1, hsame, h2]
                have hx_eq : x' = x := by
                  have h1 : (y' * C + x') % C = x' := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hx']
                  have h2 : (y * C + x) % C = x := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hxC]
                  rw [← h1, hsame, h2]
                subst y'; subst x'; simp [hcomb]
              · simp only [hsame, ↓reduceIte]
                apply hhor y' hy' x' hx' hx1'
                rcases hle with h | ⟨rfl, hxle⟩
                · exact Or.inl h
                · exact Or.inr ⟨rfl, by have : x' ≠ x := fun h => hsame (by rw [h]); omega⟩
            have hslot_ne_old : ∀ y' < R, ∀ x' < C, (y' < y ∨ (y' = y ∧ x' < x)) → y' * C + x' ≠ y * C + x := by
              intro y' hy' x' hx' hold heq
              have hy_eq : y' = y := by
                have h1 : (y' * C + x') / C = y' := by rw [Nat.mul_comm, Nat.mul_add_div hCpos, Nat.div_eq_of_lt hx', Nat.add_zero]
                have h2 : (y * C + x) / C = y := by rw [Nat.mul_comm, Nat.mul_add_div hCpos, Nat.div_eq_of_lt hxC, Nat.add_zero]
                rw [← h1, heq, h2]
              have hx_eq : x' = x := by
                have h1 : (y' * C + x') % C = x' := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hx']
                have h2 : (y * C + x) % C = x := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hxC]
                rw [← h1, heq, h2]
              omega
            -- Split on st == 1 vs st == 2 vs st == 0
            by_cases hst1 : (st == 1) = true
            · simp only [hst1, ↓reduceIte]
              have hst1_eq : st = 1 := by simpa using hst1
              have hfd1_sz : (fd.set! (y * C + x) (fd[y * C + x]! + 1)).size = numCells := by
                simp [Array.set!_eq_setIfInBounds, hfd_sz]
              have hfd2_sz : ((fd.set! (y * C + x) (fd[y * C + x]! + 1)).set! (y * C + (x + 1))
                  ((fd.set! (y * C + x) (fd[y * C + x]! + 1))[y * C + (x + 1)]! + 1)).size = numCells := by
                simp [Array.set!_eq_setIfInBounds, hfd_sz]
              refine ⟨rfl, hes'_sz, hfd2_sz, hhor', ?_, hnd, ?_, ?_⟩
              · intro y' hy' x' hx'
                have hjlt : y' * C + x' < numCells := hcell_lt y' hy' x' hx'
                rw [array_getElem!_set! _ (y * C + (x + 1)) _ _ (by rw [hfd1_sz]; omega) (by rw [hfd1_sz]; omega)]
                rw [array_getElem!_set! fd (y * C + x) (y * C + (x + 1)) _ (by omega) (by omega)]
                rw [if_neg (by omega : y * C + x ≠ y * C + (x + 1))]
                rw [array_getElem!_set! fd (y * C + x) (y' * C + x') _ (by omega) (by omega)]
                have hfd_old := hfd y' hy' x' hx'
                -- Case split on whether (y', x') is (y, x), (y, x+1), or neither!
                by_cases heqv : y * C + (x + 1) = y' * C + x'
                · have hy_eq : y' = y := by
                    have h1 : (y' * C + x') / C = y' := by rw [Nat.mul_comm, Nat.mul_add_div hCpos, Nat.div_eq_of_lt hx', Nat.add_zero]
                    have h2 : (y * C + (x + 1)) / C = y := by rw [Nat.mul_comm, Nat.mul_add_div hCpos, Nat.div_eq_of_lt hx1C, Nat.add_zero]
                    rw [← h1, ← heqv, h2]
                  have hx_eq : x' = x + 1 := by
                    have h1 : (y' * C + x') % C = x' := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hx']
                    have h2 : (y * C + (x + 1)) % C = x + 1 := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hx1C]
                    rw [← h1, ← heqv, h2]
                  subst y'; subst x'
                  simp only [↓reduceIte, hfd_old]
                  have hlt1 : y * C + (x + 1 - 1) = y * C + x := by omega
                  rw [hlt1, hes'_get _ hslot_tot, if_pos rfl, hst1_eq]
                  simp [show x + 1 > 0 by omega, show ¬(y < y) by omega,
                    show ¬(x + 1 < x) by omega, show ¬(x + 1 < x + 1) by omega]
                · rw [if_neg heqv]
                  by_cases hequ : y * C + x = y' * C + x'
                  · have hy_eq : y' = y := by
                      have h1 : (y' * C + x') / C = y' := by rw [Nat.mul_comm, Nat.mul_add_div hCpos, Nat.div_eq_of_lt hx', Nat.add_zero]
                      have h2 : (y * C + x) / C = y := by rw [Nat.mul_comm, Nat.mul_add_div hCpos, Nat.div_eq_of_lt hxC, Nat.add_zero]
                      rw [← h1, ← hequ, h2]
                    have hx_eq : x' = x := by
                      have h1 : (y' * C + x') % C = x' := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hx']
                      have h2 : (y * C + x) % C = x := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hxC]
                      rw [← h1, ← hequ, h2]
                    subst y'; subst x'
                    simp only [↓reduceIte, hfd_old]
                    rw [hes'_get _ hslot_tot, if_pos rfl, hst1_eq]
                    have hpre : x > 0 → (es.set! (y * C + x) 1)[y * C + (x - 1)]! = es[y * C + (x - 1)]! := by
                      intro hxpos; rw [← hst1_eq, hes'_get _ (hhor_tot y hy (x - 1) (by omega)), if_neg (by omega)]
                    by_cases hxpos : x > 0
                    · rw [hpre hxpos]; simp [hxpos, hx1C, show x - 1 < x by omega, show x - 1 < x + 1 by omega]
                    · simp [hxpos, hx1C]
                  · rw [if_neg hequ, hfd_old]
                    have hne_pair : ¬(y' = y ∧ x' = x) ∧ ¬(y' = y ∧ x' = x + 1) :=
                      ⟨fun ⟨h1, h2⟩ => hequ (by rw [h1, h2]), fun ⟨h1, h2⟩ => heqv (by rw [h1, h2])⟩
                    have hL : (if x' > 0 ∧ (y' < y ∨ (y' = y ∧ x' - 1 < x)) then (es[y' * C + (x' - 1)]! == 1).toNat else 0) =
                        (if x' > 0 ∧ (y' < y ∨ (y' = y ∧ x' - 1 < x + 1)) then ((es.set! (y * C + x) st)[y' * C + (x' - 1)]! == 1).toNat else 0) := by
                      by_cases hc : x' > 0 ∧ (y' < y ∨ (y' = y ∧ x' - 1 < x))
                      · have hc' : x' > 0 ∧ (y' < y ∨ (y' = y ∧ x' - 1 < x + 1)) :=
                          ⟨hc.1, hc.2.imp id (fun ⟨h1, h2⟩ => ⟨h1, by omega⟩)⟩
                        have hne_s := hslot_ne_old y' hy' (x' - 1) (by omega) hc.2
                        rw [if_pos hc, if_pos hc', hes'_get _ (hhor_tot y' hy' (x' - 1) (by omega)), if_neg hne_s]
                      · have hc' : ¬(x' > 0 ∧ (y' < y ∨ (y' = y ∧ x' - 1 < x + 1))) := by
                          rintro ⟨hp, h | ⟨rfl, hlt⟩⟩
                          · exact hc ⟨hp, Or.inl h⟩
                          · have : x' - 1 < x := by
                              have : x' ≠ x + 1 := fun h => hne_pair.2 ⟨rfl, h⟩
                              omega
                            exact hc ⟨hp, Or.inr ⟨rfl, this⟩⟩
                        rw [if_neg hc, if_neg hc']
                    have hR : (if x' + 1 < C ∧ (y' < y ∨ (y' = y ∧ x' < x)) then (es[y' * C + x']! == 1).toNat else 0) =
                        (if x' + 1 < C ∧ (y' < y ∨ (y' = y ∧ x' < x + 1)) then ((es.set! (y * C + x) st)[y' * C + x']! == 1).toNat else 0) := by
                      by_cases hc : x' + 1 < C ∧ (y' < y ∨ (y' = y ∧ x' < x))
                      · have hc' : x' + 1 < C ∧ (y' < y ∨ (y' = y ∧ x' < x + 1)) :=
                          ⟨hc.1, hc.2.imp id (fun ⟨h1, h2⟩ => ⟨h1, by omega⟩)⟩
                        have hne_s := hslot_ne_old y' hy' x' hx' hc.2
                        rw [if_pos hc, if_pos hc', hes'_get _ (hhor_tot y' hy' x' hx'), if_neg hne_s]
                      · have hc' : ¬(x' + 1 < C ∧ (y' < y ∨ (y' = y ∧ x' < x + 1))) := by
                          rintro ⟨hp, h | ⟨rfl, hlt⟩⟩
                          · exact hc ⟨hp, Or.inl h⟩
                          · have : x' < x := by
                              have : x' ≠ x := fun h => hne_pair.1 ⟨rfl, h⟩
                              omega
                            exact hc ⟨hp, Or.inr ⟨rfl, this⟩⟩
                        rw [if_neg hc, if_neg hc']
                    rw [hL, hR]
              · intro i hi
                obtain ⟨hes2, y', hy', x', hx', hx1', hold, heq⟩ := hval i hi
                have hne_s := hslot_ne_old y' hy' x' hx' hold
                refine ⟨?_, y', hy', x', hx', hx1', hold.imp id (fun ⟨h1, h2⟩ => ⟨h1, by omega⟩), heq⟩
                rw [heq]; dsimp only
                rw [hes'_get _ (hhor_tot y' hy' x' hx'), if_neg hne_s]
                rw [heq] at hes2; exact hes2
              · intro y' hy' x' hx' hx1' hle hes2
                rw [hes'_get _ (hhor_tot y' hy' x' hx')] at hes2
                by_cases hsame : y' * C + x' = y * C + x
                · rw [if_pos hsame, hst1_eq] at hes2; exact absurd hes2 (by decide)
                · rw [if_neg hsame] at hes2
                  apply hcov y' hy' x' hx' hx1' _ hes2
                  rcases hle with h | ⟨rfl, hlt⟩
                  · exact Or.inl h
                  · exact Or.inr ⟨rfl, by have : x' ≠ x := fun h => hsame (by rw [h]); omega⟩
            · have hst1_f : (st == 1) = false := Bool.eq_false_iff.mpr hst1
              have hst1_ne : st ≠ 1 := fun h => by simp [h] at hst1_f
              simp only [hst1_f, Bool.false_eq_true, ↓reduceIte]
              -- Shared fd preservation when st ≠ 1!
              have hfd' : ∀ (y' : Nat) (hy' : y' < R) (x' : Nat) (hx' : x' < C),
                  fd[y' * C + x']! =
                    (if x' > 0 ∧ (y' < y ∨ (y' = y ∧ x' - 1 < x + 1)) then ((es.set! (y * C + x) st)[y' * C + (x' - 1)]! == 1).toNat else 0) +
                    (if x' + 1 < C ∧ (y' < y ∨ (y' = y ∧ x' < x + 1)) then ((es.set! (y * C + x) st)[y' * C + x']! == 1).toNat else 0) := by
                intro y' hy' x' hx'
                rw [hfd y' hy' x' hx']
                have hL : (if x' > 0 ∧ (y' < y ∨ (y' = y ∧ x' - 1 < x)) then (es[y' * C + (x' - 1)]! == 1).toNat else 0) =
                    (if x' > 0 ∧ (y' < y ∨ (y' = y ∧ x' - 1 < x + 1)) then ((es.set! (y * C + x) st)[y' * C + (x' - 1)]! == 1).toNat else 0) := by
                  by_cases hhit : x' > 0 ∧ y' = y ∧ x' - 1 = x
                  · rcases hhit with ⟨hxp, hy_eq, hxm⟩
                    subst y'
                    have h1 : ¬(x' > 0 ∧ (y < y ∨ (y = y ∧ x' - 1 < x))) := by omega
                    have h2 : x' > 0 ∧ (y < y ∨ (y = y ∧ x' - 1 < x + 1)) := ⟨hxp, Or.inr ⟨rfl, by omega⟩⟩
                    rw [if_neg h1, if_pos h2, hxm, hes'_get _ hslot_tot, if_pos rfl, hst1_f]; rfl
                  · by_cases hc : x' > 0 ∧ (y' < y ∨ (y' = y ∧ x' - 1 < x))
                    · have hc' : x' > 0 ∧ (y' < y ∨ (y' = y ∧ x' - 1 < x + 1)) :=
                        ⟨hc.1, hc.2.imp id (fun ⟨h1, h2⟩ => ⟨h1, by omega⟩)⟩
                      have hne_s := hslot_ne_old y' hy' (x' - 1) (by omega) hc.2
                      rw [if_pos hc, if_pos hc', hes'_get _ (hhor_tot y' hy' (x' - 1) (by omega)), if_neg hne_s]
                    · have hc' : ¬(x' > 0 ∧ (y' < y ∨ (y' = y ∧ x' - 1 < x + 1))) := by
                        rintro ⟨hp, h | ⟨rfl, hlt⟩⟩
                        · exact hc ⟨hp, Or.inl h⟩
                        · exact hc ⟨hp, Or.inr ⟨rfl, by have : x' - 1 ≠ x := fun h => hhit ⟨hp, rfl, h⟩; omega⟩⟩
                      rw [if_neg hc, if_neg hc']
                have hR : (if x' + 1 < C ∧ (y' < y ∨ (y' = y ∧ x' < x)) then (es[y' * C + x']! == 1).toNat else 0) =
                    (if x' + 1 < C ∧ (y' < y ∨ (y' = y ∧ x' < x + 1)) then ((es.set! (y * C + x) st)[y' * C + x']! == 1).toNat else 0) := by
                  by_cases hhit : x' + 1 < C ∧ y' = y ∧ x' = x
                  · rcases hhit with ⟨hxp, hy_eq, hx_eq⟩
                    subst y'; subst x'
                    have h1 : ¬(x + 1 < C ∧ (y < y ∨ (y = y ∧ x < x))) := by omega
                    have h2 : x + 1 < C ∧ (y < y ∨ (y = y ∧ x < x + 1)) := ⟨hxp, Or.inr ⟨rfl, by omega⟩⟩
                    rw [if_neg h1, if_pos h2, hes'_get _ hslot_tot, if_pos rfl, hst1_f]; rfl
                  · by_cases hc : x' + 1 < C ∧ (y' < y ∨ (y' = y ∧ x' < x))
                    · have hc' : x' + 1 < C ∧ (y' < y ∨ (y' = y ∧ x' < x + 1)) :=
                        ⟨hc.1, hc.2.imp id (fun ⟨h1, h2⟩ => ⟨h1, by omega⟩)⟩
                      have hne_s := hslot_ne_old y' hy' x' hx' hc.2
                      rw [if_pos hc, if_pos hc', hes'_get _ (hhor_tot y' hy' x' hx'), if_neg hne_s]
                    · have hc' : ¬(x' + 1 < C ∧ (y' < y ∨ (y' = y ∧ x' < x + 1))) := by
                        rintro ⟨hp, h | ⟨rfl, hlt⟩⟩
                        · exact hc ⟨hp, Or.inl h⟩
                        · exact hc ⟨hp, Or.inr ⟨rfl, by have : x' ≠ x := fun h => hhit ⟨hp, rfl, h⟩; omega⟩⟩
                      rw [if_neg hc, if_neg hc']
                rw [hL, hR]
              by_cases hst2 : (st == 2) = true
              · simp only [hst2, ↓reduceIte]
                have hst2_eq : st = 2 := by simpa using hst2
                refine ⟨rfl, hes'_sz, hfd_sz, hhor', hfd', ?_, ?_, ?_⟩
                · intro i1 i2 hi1 hi2 heq
                  simp only [Array.size_push] at hi1 hi2
                  by_cases h1lt : i1 < fel.size <;> by_cases h2lt : i2 < fel.size
                  · rw [array_getElem!_push _ _ _ (by omega), if_pos h1lt,
                      array_getElem!_push _ _ _ (by omega), if_pos h2lt] at heq
                    exact hnd i1 i2 h1lt h2lt heq
                  · have h2eq : i2 = fel.size := by omega
                    subst h2eq
                    rw [array_getElem!_push _ _ _ (by omega), if_pos h1lt,
                      array_getElem!_push _ _ _ (by omega), if_neg (by omega)] at heq
                    obtain ⟨_, y', hy', x', hx', _, hold, hfeq⟩ := hval i1 h1lt
                    rw [hfeq] at heq; exact absurd heq (hslot_ne_old y' hy' x' hx' hold)
                  · have h1eq : i1 = fel.size := by omega
                    subst h1eq
                    rw [array_getElem!_push _ _ _ (by omega), if_neg (by omega),
                      array_getElem!_push _ _ _ (by omega), if_pos h2lt] at heq
                    obtain ⟨_, y', hy', x', hx', _, hold, hfeq⟩ := hval i2 h2lt
                    rw [hfeq] at heq; exact absurd heq.symm (hslot_ne_old y' hy' x' hx' hold)
                  · omega
                · intro i hi
                  simp only [Array.size_push] at hi
                  rw [array_getElem!_push _ _ _ hi]
                  by_cases hilt : i < fel.size
                  · rw [if_pos hilt]
                    obtain ⟨hes2, y', hy', x', hx', hx1', hold, heq⟩ := hval i hilt
                    have hne_s := hslot_ne_old y' hy' x' hx' hold
                    refine ⟨?_, y', hy', x', hx', hx1', hold.imp id (fun ⟨h1, h2⟩ => ⟨h1, by omega⟩), heq⟩
                    rw [heq]; dsimp only
                    rw [hes'_get _ (hhor_tot y' hy' x' hx'), if_neg hne_s]
                    rw [heq] at hes2; exact hes2
                  · rw [if_neg hilt]
                    exact ⟨by rw [hes'_get _ hslot_tot, if_pos rfl, hst2_eq],
                      y, hy, x, hxC, hx1C, Or.inr ⟨rfl, by omega⟩, rfl⟩
                · intro y' hy' x' hx' hx1' hle hes2
                  rw [hes'_get _ (hhor_tot y' hy' x' hx')] at hes2
                  by_cases hsame : y' * C + x' = y * C + x
                  · have hy_eq : y' = y := by
                      have h1 : (y' * C + x') / C = y' := by rw [Nat.mul_comm, Nat.mul_add_div hCpos, Nat.div_eq_of_lt hx', Nat.add_zero]
                      have h2 : (y * C + x) / C = y := by rw [Nat.mul_comm, Nat.mul_add_div hCpos, Nat.div_eq_of_lt hxC, Nat.add_zero]
                      rw [← h1, hsame, h2]
                    have hx_eq : x' = x := by
                      have h1 : (y' * C + x') % C = x' := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hx']
                      have h2 : (y * C + x) % C = x := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hxC]
                      rw [← h1, hsame, h2]
                    subst y'; subst x'
                    exact ⟨fel.size, by simp, by rw [array_getElem!_push _ _ _ (by simp), if_neg (by omega)]⟩
                  · rw [if_neg hsame] at hes2
                    have hold : y' < y ∨ (y' = y ∧ x' < x) := by
                      rcases hle with h | ⟨rfl, hlt⟩
                      · exact Or.inl h
                      · exact Or.inr ⟨rfl, by have : x' ≠ x := fun h => hsame (by rw [h]); omega⟩
                    obtain ⟨i, hi, heq⟩ := hcov y' hy' x' hx' hx1' hold hes2
                    exact ⟨i, by simp; omega, by rw [array_getElem!_push _ _ _ (by simp; omega), if_pos hi, heq]⟩
              · have hst2_f : (st == 2) = false := Bool.eq_false_iff.mpr hst2
                have hst2_ne : st ≠ 2 := fun h => by simp [h] at hst2_f
                simp only [hst2_f, Bool.false_eq_true, ↓reduceIte]
                refine ⟨rfl, hes'_sz, hfd_sz, hhor', hfd', hnd, ?_, ?_⟩
                · intro i hi
                  obtain ⟨hes2, y', hy', x', hx', hx1', hold, heq⟩ := hval i hi
                  have hne_s := hslot_ne_old y' hy' x' hx' hold
                  refine ⟨?_, y', hy', x', hx', hx1', hold.imp id (fun ⟨h1, h2⟩ => ⟨h1, by omega⟩), heq⟩
                  rw [heq]; dsimp only
                  rw [hes'_get _ (hhor_tot y' hy' x' hx'), if_neg hne_s]
                  rw [heq] at hes2; exact hes2
                · intro y' hy' x' hx' hx1' hle hes2
                  rw [hes'_get _ (hhor_tot y' hy' x' hx')] at hes2
                  by_cases hsame : y' * C + x' = y * C + x
                  · rw [if_pos hsame] at hes2; exact absurd hes2 hst2_ne
                  · rw [if_neg hsame] at hes2
                    apply hcov y' hy' x' hx' hx1' _ hes2
                    rcases hle with h | ⟨rfl, hlt⟩
                    · exact Or.inl h
                    · exact Or.inr ⟨rfl, by have : x' ≠ x := fun h => hsame (by rw [h]); omega⟩)
      rcases hinner with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ | hfalse
      · simp only [h1]
        have hstep_le : ∀ y' x', x' + 1 < C → ((y' < y ∨ (y' = y ∧ x' < C - 1)) ↔ (y' < y + 1 ∨ (y' = y + 1 ∧ x' < 0))) := by
          intro y' x' hx1'; omega
        have hstep_le2 : ∀ y' x', x' > 0 → x' < C → ((y' < y ∨ (y' = y ∧ x' - 1 < C - 1)) ↔ (y' < y + 1 ∨ (y' = y + 1 ∧ x' - 1 < 0))) := by
          intro y' x' hxp hx'; omega
        refine ⟨rfl, h2, h3,
          fun y' hy' x' hx' hx1' hle => h4 y' hy' x' hx' hx1' ((hstep_le y' x' hx1').mpr hle),
          fun y' hy' x' hx' => by
            rw [h5 y' hy' x' hx']
            congr 1
            · by_cases hxp : x' > 0
              · simp [hxp, hstep_le2 y' x' hxp hx']
              · simp [hxp]
            · by_cases hx1' : x' + 1 < C
              · simp [hx1', hstep_le y' x' hx1']
              · simp [hx1'],
          h6,
          fun i hi => by
            obtain ⟨a, y', hy', x', hx', hx1', hle, heq⟩ := h7 i hi
            exact ⟨a, y', hy', x', hx', hx1', (hstep_le y' x' hx1').mp hle, heq⟩,
          fun y' hy' x' hx' hx1' hle hes2 => h8 y' hy' x' hx' hx1' ((hstep_le y' x' hx1').mpr hle) hes2⟩
      · cases hfalse)
  rcases h1 with ⟨h1_ret, h1_es_sz, h1_fd_sz, h1_hor, h1_fd, h1_nd, h1_val, h1_cov⟩ | hfalse
  · -- Now Phase 2: vertical edges!
    let I2 (ry rx : Nat) (s : P12St) : Prop :=
      s.1 = none ∧ s.2.1.size = totalEdgeSlots ∧ s.2.2.1.size = numCells ∧
      (∀ (y : Nat) (hy : y < R) (x : Nat) (hx : x < C) (hx1 : x + 1 < C),
        combineReqSpec (cellEdgeReq (grid.cells ⟨y, hy⟩ ⟨x, hx⟩) .right)
          (cellEdgeReq (grid.cells ⟨y, hy⟩ ⟨x + 1, hx1⟩) .left) = some s.2.1[y * C + x]!) ∧
      (∀ (y : Nat) (hy : y < R) (hy1 : y + 1 < R) (x : Nat) (hx : x < C),
        (y < ry ∨ (y = ry ∧ x < rx)) →
        combineReqSpec (cellEdgeReq (grid.cells ⟨y, hy⟩ ⟨x, hx⟩) .down)
          (cellEdgeReq (grid.cells ⟨y + 1, hy1⟩ ⟨x, hx⟩) .up) = some s.2.1[numCells + y * C + x]!) ∧
      (∀ (y : Nat) (hy : y < R) (x : Nat) (hx : x < C),
        s.2.2.1[y * C + x]! =
          (if y > 0 ∧ (y - 1 < ry ∨ (y - 1 = ry ∧ x < rx)) then (s.2.1[numCells + (y - 1) * C + x]! == 1).toNat else 0) +
          (if y + 1 < R ∧ (y < ry ∨ (y = ry ∧ x < rx)) then (s.2.1[numCells + y * C + x]! == 1).toNat else 0) +
          (if x > 0 then (s.2.1[y * C + (x - 1)]! == 1).toNat else 0) +
          (if x + 1 < C then (s.2.1[y * C + x]! == 1).toNat else 0)) ∧
      (∀ i j, i < s.2.2.2.2.size → j < s.2.2.2.2.size → s.2.2.2.2[i]!.1 = s.2.2.2.2[j]!.1 → i = j) ∧
      (∀ i < s.2.2.2.2.size,
        s.2.1[s.2.2.2.2[i]!.1]! = 2 ∧
        ((∃ (y : Nat) (hy : y < R) (x : Nat) (hx : x < C) (hx1 : x + 1 < C),
            s.2.2.2.2[i]! = (y * C + x, y * C + x, y * C + (x + 1))) ∨
         (∃ (y : Nat) (hy : y < R) (hy1 : y + 1 < R) (x : Nat) (hx : x < C),
            (y < ry ∨ (y = ry ∧ x < rx)) ∧
            s.2.2.2.2[i]! = (numCells + y * C + x, y * C + x, (y + 1) * C + x)))) ∧
      (∀ (y : Nat) (hy : y < R) (x : Nat) (hx : x < C) (hx1 : x + 1 < C),
        s.2.1[y * C + x]! = 2 →
        ∃ i < s.2.2.2.2.size, s.2.2.2.2[i]! = (y * C + x, y * C + x, y * C + (x + 1))) ∧
      (∀ (y : Nat) (hy : y < R) (hy1 : y + 1 < R) (x : Nat) (hx : x < C),
        (y < ry ∨ (y = ry ∧ x < rx)) → s.2.1[numCells + y * C + x]! = 2 →
        ∃ i < s.2.2.2.2.size, s.2.2.2.2[i]! = (numCells + y * C + x, y * C + x, (y + 1) * C + x))
    let res1 := forIn (m := Id) (List.range' 0 R)
      (none, Array.replicate totalEdgeSlots 0, Array.replicate numCells 0,
        Array.replicate numCells 0, #[]) step1_out
    let step2_in (y : Nat) : Nat → P12St → Id (ForInStep P12St) := fun x is =>
      let es := is.2.1; let fd := is.2.2.1; let fc := is.2.2.2.1; let fel := is.2.2.2.2
      if hy : y < R then if hy1 : y + 1 < R then if hx : x < C then
        let c1 := grid.cells ⟨y, hy⟩ ⟨x, hx⟩
        let c2 := grid.cells ⟨y + 1, hy1⟩ ⟨x, hx⟩
        match combineReqSpec (cellEdgeReq c1 .down) (cellEdgeReq c2 .up) with
        | none => pure (ForInStep.done (some 0, es, fd, fc, fel))
        | some st =>
          let slot := numCells + y * C + x; let u := y * C + x; let v := (y + 1) * C + x
          let es' := es.set! slot st
          if st == 1 then
            let fd1 := fd.set! u (fd[u]! + 1)
            let fd2 := fd1.set! v (fd1[v]! + 1)
            pure (ForInStep.yield (none, es', fd2, fc, fel))
          else if st == 2 then
            let fc1 := fc.set! u (fc[u]! + 1)
            let fc2 := fc1.set! v (fc1[v]! + 1)
            pure (ForInStep.yield (none, es', fd, fc2, fel.push (slot, u, v)))
          else pure (ForInStep.yield (none, es', fd, fc, fel))
      else pure (ForInStep.yield (none, es, fd, fc, fel))
      else pure (ForInStep.yield (none, es, fd, fc, fel))
      else pure (ForInStep.yield (none, es, fd, fc, fel))
    let step2_out : Nat → P12St → Id (ForInStep P12St) := fun y s =>
      let r := forIn (m := Id) (List.range' 0 C)
        (none, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2) (step2_in y)
      Option.casesOn r.1
        (pure (ForInStep.yield (none, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2)))
        (fun ret => pure (ForInStep.done (some ret, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2)))
    have h2 := forIn_range'_inv_or_done (fun ry s => I2 ry 0 s) (fun _ => False) (R - 1)
      (none, res1.2.1, res1.2.2.1, res1.2.2.2.1, res1.2.2.2.2) step2_out
      (by
        refine ⟨rfl, h1_es_sz, h1_fd_sz,
          fun y hy x hx hx1 => h1_hor y hy x hx hx1 (Or.inl hy),
          fun _ _ _ _ _ h => by omega,
          fun y hy x hx => by
            dsimp only [res1]
            rw [h1_fd y hy x hx]
            simp [hy],
          h1_nd,
          fun i hi => by
            obtain ⟨a, y', hy', x', hx', hx1', _, heq⟩ := h1_val i hi
            exact ⟨a, Or.inl ⟨y', hy', x', hx', hx1', heq⟩⟩,
          fun y hy x hx hx1 hes2 => h1_cov y hy x hx hx1 (Or.inl hy) hes2,
          fun _ _ _ _ _ h => by omega⟩)
      (fun y hy s hs => by
        dsimp only [step2_out]
        have hinner := forIn_range'_inv_or_done (fun rx is => I2 y rx is) (fun _ => False) C
          (none, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2) (step2_in y)
          (by
            rcases hs with ⟨_, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
            exact ⟨rfl, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩)
          (fun x hx is ⟨hret, hes_sz, hfd_sz, hhor, hver, hfd, hnd, hval, hcov_h, hcov_v⟩ => by
            rcases is with ⟨iret, es, fd, fc, fel⟩
            dsimp only [step2_in] at hret hes_sz hfd_sz hhor hver hfd hnd hval hcov_h hcov_v ⊢
            subst iret
            have hyR : y < R := by omega
            have hy1R : y + 1 < R := by omega
            simp only [hyR, hy1R, hx, ↓reduceDIte]
            have hne := combineReqSpec_ne_none_of_complete
              (hcell0 ⟨y, hyR⟩ ⟨x, hx⟩).2 (hcell0 ⟨y + 1, hy1R⟩ ⟨x, hx⟩).2
              (hcell0 ⟨y, hyR⟩ ⟨x, hx⟩).1 (hcell0 ⟨y + 1, hy1R⟩ ⟨x, hx⟩).1
              (hver0 y hyR hy1R ⟨x, hx⟩)
            cases hcomb : combineReqSpec (cellEdgeReq (grid.cells ⟨y, hyR⟩ ⟨x, hx⟩) .down)
                (cellEdgeReq (grid.cells ⟨y + 1, hy1R⟩ ⟨x, hx⟩) .up) with
            | none => exact absurd hcomb hne
            | some st =>
              dsimp only
              have hu_lt : y * C + x < numCells := hcell_lt y hyR x hx
              have hv_lt : (y + 1) * C + x < numCells := hcell_lt (y + 1) hy1R x hx
              have hslot_tot : numCells + y * C + x < totalEdgeSlots := hver_tot y hyR x hx
              have hes'_sz : (es.set! (numCells + y * C + x) st).size = totalEdgeSlots := by
                simp [Array.set!_eq_setIfInBounds, hes_sz]
              have hes'_get : ∀ j < totalEdgeSlots, (es.set! (numCells + y * C + x) st)[j]! =
                  if j = numCells + y * C + x then st else es[j]! := by
                intro j hj
                rw [array_getElem!_set! es (numCells + y * C + x) j st (by omega) (by omega)]
                by_cases he : j = numCells + y * C + x <;> simp [he, eq_comm]
              have hes'_hor : ∀ (y' : Nat) (hy' : y' < R) (x' : Nat) (hx' : x' < C),
                  (es.set! (numCells + y * C + x) st)[y' * C + x']! = es[y' * C + x']! := by
                intro y' hy' x' hx'
                have hjlt : y' * C + x' < numCells := hcell_lt y' hy' x' hx'
                rw [hes'_get _ (hhor_tot y' hy' x' hx'), if_neg (by omega)]
              have hhor' : ∀ (y' : Nat) (hy' : y' < R) (x' : Nat) (hx' : x' < C) (hx1' : x' + 1 < C),
                  combineReqSpec (cellEdgeReq (grid.cells ⟨y', hy'⟩ ⟨x', hx'⟩) .right)
                    (cellEdgeReq (grid.cells ⟨y', hy'⟩ ⟨x' + 1, hx1'⟩) .left) =
                    some (es.set! (numCells + y * C + x) st)[y' * C + x']! := by
                intro y' hy' x' hx' hx1'; rw [hes'_hor y' hy' x' hx']; exact hhor y' hy' x' hx' hx1'
              have hslot_ne_old : ∀ y' < R, ∀ x' < C, (y' < y ∨ (y' = y ∧ x' < x)) →
                  numCells + y' * C + x' ≠ numCells + y * C + x := by
                intro y' hy' x' hx' hold heq
                have hsub : y' * C + x' = y * C + x := by omega
                have hy_eq : y' = y := by
                  have h1 : (y' * C + x') / C = y' := by rw [Nat.mul_comm, Nat.mul_add_div hCpos, Nat.div_eq_of_lt hx', Nat.add_zero]
                  have h2 : (y * C + x) / C = y := by rw [Nat.mul_comm, Nat.mul_add_div hCpos, Nat.div_eq_of_lt hx, Nat.add_zero]
                  rw [← h1, hsub, h2]
                have hx_eq : x' = x := by
                  have h1 : (y' * C + x') % C = x' := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hx']
                  have h2 : (y * C + x) % C = x := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hx]
                  rw [← h1, hsub, h2]
                omega
              have hver' : ∀ (y' : Nat) (hy' : y' < R) (hy1' : y' + 1 < R) (x' : Nat) (hx' : x' < C),
                  (y' < y ∨ (y' = y ∧ x' < x + 1)) →
                  combineReqSpec (cellEdgeReq (grid.cells ⟨y', hy'⟩ ⟨x', hx'⟩) .down)
                    (cellEdgeReq (grid.cells ⟨y' + 1, hy1'⟩ ⟨x', hx'⟩) .up) =
                    some (es.set! (numCells + y * C + x) st)[numCells + y' * C + x']! := by
                intro y' hy' hy1' x' hx' hle
                have hjlt : numCells + y' * C + x' < totalEdgeSlots := hver_tot y' hy' x' hx'
                rw [hes'_get _ hjlt]
                by_cases hsame : numCells + y' * C + x' = numCells + y * C + x
                · have hsub : y' * C + x' = y * C + x := by omega
                  have hy_eq : y' = y := by
                    have h1 : (y' * C + x') / C = y' := by rw [Nat.mul_comm, Nat.mul_add_div hCpos, Nat.div_eq_of_lt hx', Nat.add_zero]
                    have h2 : (y * C + x) / C = y := by rw [Nat.mul_comm, Nat.mul_add_div hCpos, Nat.div_eq_of_lt hx, Nat.add_zero]
                    rw [← h1, hsub, h2]
                  have hx_eq : x' = x := by
                    have h1 : (y' * C + x') % C = x' := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hx']
                    have h2 : (y * C + x) % C = x := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hx]
                    rw [← h1, hsub, h2]
                  subst y'; subst x'; simp [hcomb]
                · simp only [hsame, ↓reduceIte]
                  apply hver y' hy' hy1' x' hx'
                  rcases hle with h | ⟨rfl, hxle⟩
                  · exact Or.inl h
                  · exact Or.inr ⟨rfl, by have : x' ≠ x := fun h => hsame (by rw [h]); omega⟩
              have hval_old : ∀ i < fel.size,
                  (es.set! (numCells + y * C + x) st)[fel[i]!.1]! = 2 ∧
                  ((∃ (y' : Nat) (hy' : y' < R) (x' : Nat) (hx' : x' < C) (hx1' : x' + 1 < C),
                      fel[i]! = (y' * C + x', y' * C + x', y' * C + (x' + 1))) ∨
                   (∃ (y' : Nat) (hy' : y' < R) (hy1' : y' + 1 < R) (x' : Nat) (hx' : x' < C),
                      (y' < y ∨ (y' = y ∧ x' < x + 1)) ∧
                      fel[i]! = (numCells + y' * C + x', y' * C + x', (y' + 1) * C + x'))) := by
                intro i hi
                obtain ⟨hes2, hdisj⟩ := hval i hi
                rcases hdisj with ⟨y', hy', x', hx', hx1', heq⟩ | ⟨y', hy', hy1', x', hx', hold, heq⟩
                · refine ⟨?_, Or.inl ⟨y', hy', x', hx', hx1', heq⟩⟩
                  rw [heq]; dsimp only; rw [hes'_hor y' hy' x' hx']; rw [heq] at hes2; exact hes2
                · have hne_s := hslot_ne_old y' hy' x' hx' hold
                  refine ⟨?_, Or.inr ⟨y', hy', hy1', x', hx', hold.imp id (fun ⟨h1, h2⟩ => ⟨h1, by omega⟩), heq⟩⟩
                  rw [heq]; dsimp only
                  rw [hes'_get _ (hver_tot y' hy' x' hx'), if_neg hne_s]
                  rw [heq] at hes2; exact hes2
              by_cases hst1 : (st == 1) = true
              · simp only [hst1, ↓reduceIte]
                have hst1_eq : st = 1 := by simpa using hst1
                have hfd1_sz : (fd.set! (y * C + x) (fd[y * C + x]! + 1)).size = numCells := by
                  simp [Array.set!_eq_setIfInBounds, hfd_sz]
                have hfd2_sz : ((fd.set! (y * C + x) (fd[y * C + x]! + 1)).set! ((y + 1) * C + x)
                    ((fd.set! (y * C + x) (fd[y * C + x]! + 1))[(y + 1) * C + x]! + 1)).size = numCells := by
                  simp [Array.set!_eq_setIfInBounds, hfd_sz]
                refine ⟨rfl, hes'_sz, hfd2_sz, hhor', hver', ?_, hnd, hval_old,
                  fun y' hy' x' hx' hx1' hes2 => hcov_h y' hy' x' hx' hx1' (by rwa [hes'_hor y' hy' x' hx'] at hes2), ?_⟩
                · intro y' hy' x' hx'
                  have hjlt : y' * C + x' < numCells := hcell_lt y' hy' x' hx'
                  have hne_uv : y * C + x ≠ (y + 1) * C + x := by rw [Nat.succ_mul]; omega
                  rw [array_getElem!_set! _ ((y + 1) * C + x) _ _ (by rw [hfd1_sz]; omega) (by rw [hfd1_sz]; omega)]
                  rw [array_getElem!_set! fd (y * C + x) ((y + 1) * C + x) _ (by omega) (by omega), if_neg hne_uv]
                  rw [array_getElem!_set! fd (y * C + x) (y' * C + x') _ (by omega) (by omega)]
                  have hfd_old := hfd y' hy' x' hx'
                  -- Rewrite horizontal terms via hes'_hor
                  have hH1 : (if x' > 0 then ((es.set! (numCells + y * C + x) st)[y' * C + (x' - 1)]! == 1).toNat else 0) =
                      (if x' > 0 then (es[y' * C + (x' - 1)]! == 1).toNat else 0) := by
                    split_ifs with hxp; rw [hes'_hor y' hy' (x' - 1) (by omega)]; rfl
                  have hH2 : (if x' + 1 < C then ((es.set! (numCells + y * C + x) st)[y' * C + x']! == 1).toNat else 0) =
                      (if x' + 1 < C then (es[y' * C + x']! == 1).toNat else 0) := by
                    split_ifs with hx1; rw [hes'_hor y' hy' x' hx']; rfl
                  rw [hH1, hH2]
                  by_cases heqv : (y + 1) * C + x = y' * C + x'
                  · have hy_eq : y' = y + 1 := by
                      have h1 : (y' * C + x') / C = y' := by rw [Nat.mul_comm, Nat.mul_add_div hCpos, Nat.div_eq_of_lt hx', Nat.add_zero]
                      have h2 : ((y + 1) * C + x) / C = y + 1 := by rw [Nat.mul_comm, Nat.mul_add_div hCpos, Nat.div_eq_of_lt hx, Nat.add_zero]
                      rw [← h1, ← heqv, h2]
                    have hx_eq : x' = x := by
                      have h1 : (y' * C + x') % C = x' := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hx']
                      have h2 : ((y + 1) * C + x) % C = x := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hx]
                      rw [← h1, ← heqv, h2]
                    subst y'; subst x'
                    simp only [↓reduceIte, hfd_old]
                    have hsub1 : y + 1 - 1 = y := by omega
                    rw [hsub1, hes'_get _ hslot_tot, if_pos rfl, hst1_eq]
                    simp [show ¬(y + 1 < y) by omega, show ¬(y + 1 = y) by omega, show ¬(x < x) by omega]
                    omega
                  · rw [if_neg heqv]
                    by_cases hequ : y * C + x = y' * C + x'
                    · have hy_eq : y' = y := by
                        have h1 : (y' * C + x') / C = y' := by rw [Nat.mul_comm, Nat.mul_add_div hCpos, Nat.div_eq_of_lt hx', Nat.add_zero]
                        have h2 : (y * C + x) / C = y := by rw [Nat.mul_comm, Nat.mul_add_div hCpos, Nat.div_eq_of_lt hx, Nat.add_zero]
                        rw [← h1, ← hequ, h2]
                      have hx_eq : x' = x := by
                        have h1 : (y' * C + x') % C = x' := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hx']
                        have h2 : (y * C + x) % C = x := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hx]
                        rw [← h1, ← hequ, h2]
                      subst y'; subst x'
                      simp only [↓reduceIte, hfd_old]
                      rw [hes'_get _ hslot_tot, if_pos rfl, hst1_eq]
                      have hup : y > 0 → (es.set! (numCells + y * C + x) 1)[numCells + (y - 1) * C + x]! =
                          es[numCells + (y - 1) * C + x]! := by
                        intro hyp
                        rw [← hst1_eq, hes'_get _ (hver_tot (y - 1) (by omega) x hx),
                          if_neg (hslot_ne_old (y - 1) (by omega) x hx (Or.inl (by omega)))]
                      by_cases hyp : y > 0
                      · rw [hup hyp]; simp [hyp, hy1R, show y - 1 < y by omega]; omega
                      · simp [hyp, hy1R]; omega
                    · rw [if_neg hequ, hfd_old]
                      have hne_pair : ¬(y' = y ∧ x' = x) ∧ ¬(y' = y + 1 ∧ x' = x) :=
                        ⟨fun ⟨h1, h2⟩ => hequ (by rw [h1, h2]), fun ⟨h1, h2⟩ => heqv (by rw [h1, h2])⟩
                      have hU : (if y' > 0 ∧ (y' - 1 < y ∨ (y' - 1 = y ∧ x' < x)) then (es[numCells + (y' - 1) * C + x']! == 1).toNat else 0) =
                          (if y' > 0 ∧ (y' - 1 < y ∨ (y' - 1 = y ∧ x' < x + 1)) then ((es.set! (numCells + y * C + x) st)[numCells + (y' - 1) * C + x']! == 1).toNat else 0) := by
                        by_cases hc : y' > 0 ∧ (y' - 1 < y ∨ (y' - 1 = y ∧ x' < x))
                        · have hc' : y' > 0 ∧ (y' - 1 < y ∨ (y' - 1 = y ∧ x' < x + 1)) :=
                            ⟨hc.1, hc.2.imp id (fun ⟨h1, h2⟩ => ⟨h1, by omega⟩)⟩
                          have hne_s := hslot_ne_old (y' - 1) (by omega) x' hx' hc.2
                          rw [if_pos hc, if_pos hc', hes'_get _ (hver_tot (y' - 1) (by omega) x' hx'), if_neg hne_s]
                        · have hc' : ¬(y' > 0 ∧ (y' - 1 < y ∨ (y' - 1 = y ∧ x' < x + 1))) := by
                            rintro ⟨hp, h | ⟨he, hlt⟩⟩
                            · exact hc ⟨hp, Or.inl h⟩
                            · have : x' < x := by
                                have : x' ≠ x := fun hx_e => hne_pair.2 ⟨by omega, hx_e⟩
                                omega
                              exact hc ⟨hp, Or.inr ⟨he, this⟩⟩
                          rw [if_neg hc, if_neg hc']
                      have hD : (if y' + 1 < R ∧ (y' < y ∨ (y' = y ∧ x' < x)) then (es[numCells + y' * C + x']! == 1).toNat else 0) =
                          (if y' + 1 < R ∧ (y' < y ∨ (y' = y ∧ x' < x + 1)) then ((es.set! (numCells + y * C + x) st)[numCells + y' * C + x']! == 1).toNat else 0) := by
                        by_cases hc : y' + 1 < R ∧ (y' < y ∨ (y' = y ∧ x' < x))
                        · have hc' : y' + 1 < R ∧ (y' < y ∨ (y' = y ∧ x' < x + 1)) :=
                            ⟨hc.1, hc.2.imp id (fun ⟨h1, h2⟩ => ⟨h1, by omega⟩)⟩
                          have hne_s := hslot_ne_old y' hy' x' hx' hc.2
                          rw [if_pos hc, if_pos hc', hes'_get _ (hver_tot y' hy' x' hx'), if_neg hne_s]
                        · have hc' : ¬(y' + 1 < R ∧ (y' < y ∨ (y' = y ∧ x' < x + 1))) := by
                            rintro ⟨hp, h | ⟨rfl, hlt⟩⟩
                            · exact hc ⟨hp, Or.inl h⟩
                            · have : x' < x := by
                                have : x' ≠ x := fun hx_e => hne_pair.1 ⟨rfl, hx_e⟩
                                omega
                              exact hc ⟨hp, Or.inr ⟨rfl, this⟩⟩
                          rw [if_neg hc, if_neg hc']
                      rw [hU, hD]
                · intro y' hy' hy1' x' hx' hle hes2
                  rw [hes'_get _ (hver_tot y' hy' x' hx')] at hes2
                  by_cases hsame : numCells + y' * C + x' = numCells + y * C + x
                  · rw [if_pos hsame, hst1_eq] at hes2; exact absurd hes2 (by decide)
                  · rw [if_neg hsame] at hes2
                    apply hcov_v y' hy' hy1' x' hx' _ hes2
                    rcases hle with h | ⟨rfl, hlt⟩
                    · exact Or.inl h
                    · exact Or.inr ⟨rfl, by have : x' ≠ x := fun h => hsame (by rw [h]); omega⟩
              · have hst1_f : (st == 1) = false := Bool.eq_false_iff.mpr hst1
                have hst1_ne : st ≠ 1 := fun h => by simp [h] at hst1_f
                simp only [hst1_f, Bool.false_eq_true, ↓reduceIte]
                have hfd' : ∀ (y' : Nat) (hy' : y' < R) (x' : Nat) (hx' : x' < C),
                    fd[y' * C + x']! =
                      (if y' > 0 ∧ (y' - 1 < y ∨ (y' - 1 = y ∧ x' < x + 1)) then ((es.set! (numCells + y * C + x) st)[numCells + (y' - 1) * C + x']! == 1).toNat else 0) +
                      (if y' + 1 < R ∧ (y' < y ∨ (y' = y ∧ x' < x + 1)) then ((es.set! (numCells + y * C + x) st)[numCells + y' * C + x']! == 1).toNat else 0) +
                      (if x' > 0 then ((es.set! (numCells + y * C + x) st)[y' * C + (x' - 1)]! == 1).toNat else 0) +
                      (if x' + 1 < C then ((es.set! (numCells + y * C + x) st)[y' * C + x']! == 1).toNat else 0) := by
                  intro y' hy' x' hx'
                  rw [hfd y' hy' x' hx']
                  have hH1 : (if x' > 0 then ((es.set! (numCells + y * C + x) st)[y' * C + (x' - 1)]! == 1).toNat else 0) =
                      (if x' > 0 then (es[y' * C + (x' - 1)]! == 1).toNat else 0) := by
                    split_ifs with hxp; rw [hes'_hor y' hy' (x' - 1) (by omega)]; rfl
                  have hH2 : (if x' + 1 < C then ((es.set! (numCells + y * C + x) st)[y' * C + x']! == 1).toNat else 0) =
                      (if x' + 1 < C then (es[y' * C + x']! == 1).toNat else 0) := by
                    split_ifs with hx1; rw [hes'_hor y' hy' x' hx']; rfl
                  rw [hH1, hH2]
                  have hU : (if y' > 0 ∧ (y' - 1 < y ∨ (y' - 1 = y ∧ x' < x)) then (es[numCells + (y' - 1) * C + x']! == 1).toNat else 0) =
                      (if y' > 0 ∧ (y' - 1 < y ∨ (y' - 1 = y ∧ x' < x + 1)) then ((es.set! (numCells + y * C + x) st)[numCells + (y' - 1) * C + x']! == 1).toNat else 0) := by
                    by_cases hhit : y' > 0 ∧ y' - 1 = y ∧ x' = x
                    · rcases hhit with ⟨hyp, hym, hx_eq⟩
                      subst x'
                      have h1 : ¬(y' > 0 ∧ (y' - 1 < y ∨ (y' - 1 = y ∧ x < x))) := by omega
                      have h2 : y' > 0 ∧ (y' - 1 < y ∨ (y' - 1 = y ∧ x < x + 1)) := ⟨hyp, Or.inr ⟨hym, by omega⟩⟩
                      rw [if_neg h1, if_pos h2, hym, hes'_get _ hslot_tot, if_pos rfl, hst1_f]; rfl
                    · by_cases hc : y' > 0 ∧ (y' - 1 < y ∨ (y' - 1 = y ∧ x' < x))
                      · have hc' : y' > 0 ∧ (y' - 1 < y ∨ (y' - 1 = y ∧ x' < x + 1)) :=
                          ⟨hc.1, hc.2.imp id (fun ⟨h1, h2⟩ => ⟨h1, by omega⟩)⟩
                        have hne_s := hslot_ne_old (y' - 1) (by omega) x' hx' hc.2
                        rw [if_pos hc, if_pos hc', hes'_get _ (hver_tot (y' - 1) (by omega) x' hx'), if_neg hne_s]
                      · have hc' : ¬(y' > 0 ∧ (y' - 1 < y ∨ (y' - 1 = y ∧ x' < x + 1))) := by
                          rintro ⟨hp, h | ⟨he, hlt⟩⟩
                          · exact hc ⟨hp, Or.inl h⟩
                          · exact hc ⟨hp, Or.inr ⟨he, by have : x' ≠ x := fun hxe => hhit ⟨hp, he, hxe⟩; omega⟩⟩
                        rw [if_neg hc, if_neg hc']
                  have hD : (if y' + 1 < R ∧ (y' < y ∨ (y' = y ∧ x' < x)) then (es[numCells + y' * C + x']! == 1).toNat else 0) =
                      (if y' + 1 < R ∧ (y' < y ∨ (y' = y ∧ x' < x + 1)) then ((es.set! (numCells + y * C + x) st)[numCells + y' * C + x']! == 1).toNat else 0) := by
                    by_cases hhit : y' + 1 < R ∧ y' = y ∧ x' = x
                    · rcases hhit with ⟨hyp, hy_eq, hx_eq⟩
                      subst y'; subst x'
                      have h1 : ¬(y + 1 < R ∧ (y < y ∨ (y = y ∧ x < x))) := by omega
                      have h2 : y + 1 < R ∧ (y < y ∨ (y = y ∧ x < x + 1)) := ⟨hyp, Or.inr ⟨rfl, by omega⟩⟩
                      rw [if_neg h1, if_pos h2, hes'_get _ hslot_tot, if_pos rfl, hst1_f]; rfl
                    · by_cases hc : y' + 1 < R ∧ (y' < y ∨ (y' = y ∧ x' < x))
                      · have hc' : y' + 1 < R ∧ (y' < y ∨ (y' = y ∧ x' < x + 1)) :=
                          ⟨hc.1, hc.2.imp id (fun ⟨h1, h2⟩ => ⟨h1, by omega⟩)⟩
                        have hne_s := hslot_ne_old y' hy' x' hx' hc.2
                        rw [if_pos hc, if_pos hc', hes'_get _ (hver_tot y' hy' x' hx'), if_neg hne_s]
                      · have hc' : ¬(y' + 1 < R ∧ (y' < y ∨ (y' = y ∧ x' < x + 1))) := by
                          rintro ⟨hp, h | ⟨rfl, hlt⟩⟩
                          · exact hc ⟨hp, Or.inl h⟩
                          · exact hc ⟨hp, Or.inr ⟨rfl, by have : x' ≠ x := fun hxe => hhit ⟨hp, rfl, hxe⟩; omega⟩⟩
                        rw [if_neg hc, if_neg hc']
                  rw [hU, hD]
                by_cases hst2 : (st == 2) = true
                · simp only [hst2, ↓reduceIte]
                  have hst2_eq : st = 2 := by simpa using hst2
                  refine ⟨rfl, hes'_sz, hfd_sz, hhor', hver', hfd', ?_, ?_, ?_, ?_⟩
                  · intro i1 i2 hi1 hi2 heq
                    simp only [Array.size_push] at hi1 hi2
                    have hne_new : ∀ i < fel.size, fel[i]!.1 ≠ numCells + y * C + x := by
                      intro i hi
                      rcases (hval i hi).2 with ⟨y', hy', x', hx', _, hfeq⟩ | ⟨y', hy', _, x', hx', hold, hfeq⟩
                      · rw [hfeq]; dsimp only; have := hcell_lt y' hy' x' hx'; omega
                      · rw [hfeq]; exact hslot_ne_old y' hy' x' hx' hold
                    by_cases h1lt : i1 < fel.size <;> by_cases h2lt : i2 < fel.size
                    · rw [array_getElem!_push _ _ _ (by omega), if_pos h1lt,
                        array_getElem!_push _ _ _ (by omega), if_pos h2lt] at heq
                      exact hnd i1 i2 h1lt h2lt heq
                    · have h2eq : i2 = fel.size := by omega
                      subst h2eq
                      rw [array_getElem!_push _ _ _ (by omega), if_pos h1lt,
                        array_getElem!_push _ _ _ (by omega), if_neg (by omega)] at heq
                      exact absurd heq (hne_new i1 h1lt)
                    · have h1eq : i1 = fel.size := by omega
                      subst h1eq
                      rw [array_getElem!_push _ _ _ (by omega), if_neg (by omega),
                        array_getElem!_push _ _ _ (by omega), if_pos h2lt] at heq
                      exact absurd heq.symm (hne_new i2 h2lt)
                    · omega
                  · intro i hi
                    simp only [Array.size_push] at hi
                    rw [array_getElem!_push _ _ _ hi]
                    by_cases hilt : i < fel.size
                    · rw [if_pos hilt]; exact hval_old i hilt
                    · rw [if_neg hilt]
                      exact ⟨by rw [hes'_get _ hslot_tot, if_pos rfl, hst2_eq],
                        Or.inr ⟨y, hyR, hy1R, x, hx, Or.inr ⟨rfl, by omega⟩, rfl⟩⟩
                  · intro y' hy' x' hx' hx1' hes2
                    obtain ⟨i, hi, heq⟩ := hcov_h y' hy' x' hx' hx1' (by rwa [hes'_hor y' hy' x' hx'] at hes2)
                    exact ⟨i, by simp; omega, by rw [array_getElem!_push _ _ _ (by simp; omega), if_pos hi, heq]⟩
                  · intro y' hy' hy1' x' hx' hle hes2
                    rw [hes'_get _ (hver_tot y' hy' x' hx')] at hes2
                    by_cases hsame : numCells + y' * C + x' = numCells + y * C + x
                    · have hsub : y' * C + x' = y * C + x := by omega
                      have hy_eq : y' = y := by
                        have h1 : (y' * C + x') / C = y' := by rw [Nat.mul_comm, Nat.mul_add_div hCpos, Nat.div_eq_of_lt hx', Nat.add_zero]
                        have h2 : (y * C + x) / C = y := by rw [Nat.mul_comm, Nat.mul_add_div hCpos, Nat.div_eq_of_lt hx, Nat.add_zero]
                        rw [← h1, hsub, h2]
                      have hx_eq : x' = x := by
                        have h1 : (y' * C + x') % C = x' := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hx']
                        have h2 : (y * C + x) % C = x := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hx]
                        rw [← h1, hsub, h2]
                      subst y'; subst x'
                      exact ⟨fel.size, by simp, by rw [array_getElem!_push _ _ _ (by simp), if_neg (by omega)]⟩
                    · rw [if_neg hsame] at hes2
                      have hold : y' < y ∨ (y' = y ∧ x' < x) := by
                        rcases hle with h | ⟨rfl, hlt⟩
                        · exact Or.inl h
                        · exact Or.inr ⟨rfl, by have : x' ≠ x := fun h => hsame (by rw [h]); omega⟩
                      obtain ⟨i, hi, heq⟩ := hcov_v y' hy' hy1' x' hx' hold hes2
                      exact ⟨i, by simp; omega, by rw [array_getElem!_push _ _ _ (by simp; omega), if_pos hi, heq]⟩
                · have hst2_f : (st == 2) = false := Bool.eq_false_iff.mpr hst2
                  have hst2_ne : st ≠ 2 := fun h => by simp [h] at hst2_f
                  simp only [hst2_f, Bool.false_eq_true, ↓reduceIte]
                  refine ⟨rfl, hes'_sz, hfd_sz, hhor', hver', hfd', hnd, hval_old,
                    fun y' hy' x' hx' hx1' hes2 => hcov_h y' hy' x' hx' hx1' (by rwa [hes'_hor y' hy' x' hx'] at hes2), ?_⟩
                  intro y' hy' hy1' x' hx' hle hes2
                  rw [hes'_get _ (hver_tot y' hy' x' hx')] at hes2
                  by_cases hsame : numCells + y' * C + x' = numCells + y * C + x
                  · rw [if_pos hsame] at hes2; exact absurd hes2 hst2_ne
                  · rw [if_neg hsame] at hes2
                    apply hcov_v y' hy' hy1' x' hx' _ hes2
                    rcases hle with h | ⟨rfl, hlt⟩
                    · exact Or.inl h
                    · exact Or.inr ⟨rfl, by have : x' ≠ x := fun h => hsame (by rw [h]); omega⟩)
        rcases hinner with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ | hfalse
        · simp only [h1]
          have hstep : ∀ y' x', x' < C → ((y' < y ∨ (y' = y ∧ x' < C)) ↔ (y' < y + 1 ∨ (y' = y + 1 ∧ x' < 0))) := by
            intro y' x' hx'; omega
          refine ⟨rfl, h2, h3, h4,
            fun y' hy' hy1' x' hx' hle => h5 y' hy' hy1' x' hx' ((hstep y' x' hx').mpr hle),
            fun y' hy' x' hx' => by
              rw [h6 y' hy' x' hx']
              congr 2; congr 1
              · by_cases hyp : y' > 0
                · simp [hyp, hstep (y' - 1) x' hx']
                · simp [hyp]
              · by_cases hy1' : y' + 1 < R
                · simp [hy1', hstep y' x' hx']
                · simp [hy1'],
            h7,
            fun i hi => by
              obtain ⟨a, hdisj⟩ := h8 i hi
              refine ⟨a, hdisj.imp id ?_⟩
              rintro ⟨y', hy', hy1', x', hx', hle, heq⟩
              exact ⟨y', hy', hy1', x', hx', (hstep y' x' hx').mp hle, heq⟩,
            h9,
            fun y' hy' hy1' x' hx' hle hes2 => h10 y' hy' hy1' x' hx' ((hstep y' x' hx').mpr hle) hes2⟩
        · cases hfalse)
    rcases h2 with ⟨h2_ret, h2_es_sz, h2_fd_sz, h2_hor, h2_ver, h2_fd, h2_nd, h2_val, h2_cov_h, h2_cov_v⟩ | hfalse
    · refine ⟨h1_ret, h2_ret,
        { hes_sz := h2_es_sz
          hfd_sz := h2_fd_sz
          hhor := h2_hor
          hver := fun y hy hy1 x hx => h2_ver y hy hy1 x hx (Or.inl (by omega))
          hfd_eq := fun y hy x hx => by
            dsimp only
            exact (h2_fd y hy x hx).trans (by
              congr 2; congr 1
              · by_cases hyp : y > 0
                · rw [if_pos ⟨hyp, Or.inl (by omega)⟩, if_pos hyp]
                · rw [if_neg (fun h => hyp h.1), if_neg hyp]
              · by_cases hy1 : y + 1 < R
                · rw [if_pos ⟨hy1, Or.inl (by omega)⟩, if_pos hy1]
                · rw [if_neg (fun h => hy1 h.1), if_neg hy1])
          hfree_nodup := h2_nd
          hfree_valid := fun i hi => by
            obtain ⟨a, hdisj⟩ := h2_val i hi
            refine ⟨a, ?_⟩
            rcases hdisj with ⟨y, hy, x, hx, hx1, heq⟩ | ⟨y, hy, hy1, x, hx, _, heq⟩
            · left; exact ⟨y, hy, x, hx, hx1, by rw [heq], by rw [heq], by rw [heq]⟩
            · right; exact ⟨y, hy, hy1, x, hx, by rw [heq], by rw [heq], by rw [heq]⟩
          hfree_cov_hor := h2_cov_h
          hfree_cov_ver := fun y hy hy1 x hx hes2 => h2_cov_v y hy hy1 x hx (Or.inl (by omega)) hes2 }⟩
    · cases hfalse
  · cases hfalse

private lemma solvePart1_phase3_spec (grid : Grid)
    (es : Array UInt8) (fd : Array Nat) (fel : Array (Nat × Nat × Nat))
    (hge : GridEdgeSpec grid es fd fel)
    (S0 : Matrix (Fin grid.rows) (Fin grid.cols) TraceCell)
    (hS0 : isValidCompleteSolution grid.rows grid.cols grid.cells S0) :
    let R := grid.rows; let C := grid.cols; let numCells := R * C
    let P3St := Option Nat × Array (Array Nat) × Nat × Array (Array Nat)
    let addVert := fun (a : Array (Array Nat)) => (a.size, a.push #[])
    let res3 : P3St :=
      forIn (m := Id) (List.range' 0 R) (none, Array.replicate numCells #[], 0, #[]) (fun y s =>
        let r := forIn (m := Id) (List.range' 0 C) (none, s.2.1, s.2.2.1, s.2.2.2) (fun x is =>
          let cellVerts := is.2.1; let nVerts := is.2.2.1; let adj := is.2.2.2
          if hy : y < R then if hx : x < C then
            if grid.cells ⟨y, hy⟩ ⟨x, hx⟩ == .damaged then
              let cid := y * C + x; let k := fd[cid]!
              if k == 0 then
                let (v1, adj1) := addVert adj
                let (v2, adj2) := addVert adj1
                pure (ForInStep.yield (none, cellVerts.set! cid #[v1, v2], adj2.size, adj2))
              else if k == 1 then
                let (v1, adj1) := addVert adj
                pure (ForInStep.yield (none, cellVerts.set! cid #[v1], adj1.size, adj1))
              else if k == 2 then
                pure (ForInStep.yield (none, cellVerts, nVerts, adj))
              else
                pure (ForInStep.done (some 0, cellVerts, nVerts, adj))
            else pure (ForInStep.yield (none, cellVerts, nVerts, adj))
          else pure (ForInStep.yield (none, cellVerts, nVerts, adj))
          else pure (ForInStep.yield (none, cellVerts, nVerts, adj)))
        Option.casesOn r.1
          (pure (ForInStep.yield (none, r.2.1, r.2.2.1, r.2.2.2)))
          (fun ret => pure (ForInStep.done (some ret, r.2.1, r.2.2.1, r.2.2.2))))
    let cv := res3.2.1; let n0 := res3.2.2.1; let adj0 := res3.2.2.2
    res3.1 = none ∧ cv.size = numCells ∧ adj0.size = n0 ∧
    (∀ v < n0, adj0[v]! = #[]) ∧
    (∀ (y : Nat) (hy : y < R) (x : Nat) (hx : x < C),
      if grid.cells ⟨y, hy⟩ ⟨x, hx⟩ = .damaged then
        fd[y * C + x]! ≤ 2 ∧ cv[y * C + x]!.size = 2 - fd[y * C + x]!
      else cv[y * C + x]!.size = 0) ∧
    (∀ cid < numCells, ∀ p < cv[cid]!.size, (cv[cid]!)[p]! < n0) ∧
    (∀ cid1 cid2, cid1 < numCells → cid2 < numCells →
      ∀ p1 < cv[cid1]!.size, ∀ p2 < cv[cid2]!.size,
        (cv[cid1]!)[p1]! = (cv[cid2]!)[p2]! → cid1 = cid2 ∧ p1 = p2) ∧
    (∀ v < n0, ∃ cid < numCells, ∃ p < cv[cid]!.size, (cv[cid]!)[p]! = v) := by
  let R := grid.rows; let C := grid.cols; let numCells := R * C
  let P3St := Option Nat × Array (Array Nat) × Nat × Array (Array Nat)
  have hCpos : 0 < C := Nat.pos_of_ne_zero (NeZero.ne grid.cols)
  let I3 (ry rx : Nat) (s : P3St) : Prop :=
    let cv := s.2.1; let n0 := s.2.2.1; let adj0 := s.2.2.2
    s.1 = none ∧ cv.size = numCells ∧ adj0.size = n0 ∧
    (∀ v < n0, adj0[v]! = #[]) ∧
    (∀ (y : Nat) (hy : y < R) (x : Nat) (hx : x < C),
      if y < ry ∨ (y = ry ∧ x < rx) then
        if grid.cells ⟨y, hy⟩ ⟨x, hx⟩ = .damaged then
          fd[y * C + x]! ≤ 2 ∧ cv[y * C + x]!.size = 2 - fd[y * C + x]!
        else cv[y * C + x]!.size = 0
      else cv[y * C + x]!.size = 0) ∧
    (∀ cid < numCells, ∀ p < cv[cid]!.size, (cv[cid]!)[p]! < n0) ∧
    (∀ cid1 cid2, cid1 < numCells → cid2 < numCells →
      ∀ p1 < cv[cid1]!.size, ∀ p2 < cv[cid2]!.size,
        (cv[cid1]!)[p1]! = (cv[cid2]!)[p2]! → cid1 = cid2 ∧ p1 = p2) ∧
    (∀ v < n0, ∃ cid < numCells, ∃ p < cv[cid]!.size, (cv[cid]!)[p]! = v)
  let addVert := fun (a : Array (Array Nat)) => (a.size, a.push #[])
  let step3_in (y : Nat) : Nat → P3St → Id (ForInStep P3St) := fun x is =>
    let cellVerts := is.2.1; let nVerts := is.2.2.1; let adj := is.2.2.2
    if hy : y < R then if hx : x < C then
      if grid.cells ⟨y, hy⟩ ⟨x, hx⟩ == .damaged then
        let cid := y * C + x; let k := fd[cid]!
        if k == 0 then
          let (v1, adj1) := addVert adj
          let (v2, adj2) := addVert adj1
          pure (ForInStep.yield (none, cellVerts.set! cid #[v1, v2], adj2.size, adj2))
        else if k == 1 then
          let (v1, adj1) := addVert adj
          pure (ForInStep.yield (none, cellVerts.set! cid #[v1], adj1.size, adj1))
        else if k == 2 then
          pure (ForInStep.yield (none, cellVerts, nVerts, adj))
        else
          pure (ForInStep.done (some 0, cellVerts, nVerts, adj))
      else pure (ForInStep.yield (none, cellVerts, nVerts, adj))
    else pure (ForInStep.yield (none, cellVerts, nVerts, adj))
    else pure (ForInStep.yield (none, cellVerts, nVerts, adj))
  let step3_out : Nat → P3St → Id (ForInStep P3St) := fun y s =>
    let r := forIn (m := Id) (List.range' 0 C) (none, s.2.1, s.2.2.1, s.2.2.2) (step3_in y)
    Option.casesOn r.1
      (pure (ForInStep.yield (none, r.2.1, r.2.2.1, r.2.2.2)))
      (fun ret => pure (ForInStep.done (some ret, r.2.1, r.2.2.1, r.2.2.2)))
  have h3 := forIn_range'_inv_or_done (fun ry s => I3 ry 0 s) (fun _ => False) R
    (none, Array.replicate numCells #[], 0, #[]) step3_out
    (by
      refine ⟨rfl, by simp [numCells], by simp, fun _ h => by dsimp only at h; omega,
        fun y hy x hx => by
          have hlt : y * C + x < numCells := by dsimp only [numCells]; nlinarith
          dsimp only
          rw [if_neg (by omega), getElem!_pos _ _ (by simp [hlt]), Array.getElem_replicate]
          rfl,
        fun cid hcid p hp => by dsimp only at hp; rw [getElem!_pos _ _ (by simp [hcid]), Array.getElem_replicate] at hp; simp at hp,
        fun cid1 _ h1 _ p1 hp1 => by dsimp only at hp1; rw [getElem!_pos _ _ (by simp [h1]), Array.getElem_replicate] at hp1; simp at hp1,
        fun _ h => by dsimp only at h; omega⟩)
    (fun y hy s hs => by
      dsimp only [step3_out]
      have hinner := forIn_range'_inv_or_done (fun rx is => I3 y rx is) (fun _ => False) C
        (none, s.2.1, s.2.2.1, s.2.2.2) (step3_in y)
        (by rcases hs with ⟨_, h2, h3, h4, h5, h6, h7, h8⟩; exact ⟨rfl, h2, h3, h4, h5, h6, h7, h8⟩)
        (fun x hx is ⟨hret, hcv_sz, hadj_sz, hadj_e, hcard, hlt, hnd, hcov⟩ => by
          rcases is with ⟨iret, cv, n0, adj0⟩
          dsimp only [step3_in, addVert] at hret hcv_sz hadj_sz hadj_e hcard hlt hnd hcov ⊢
          subst iret
          simp only [hy, hx, ↓reduceDIte]
          have hcid_lt : y * C + x < numCells := by dsimp only [numCells]; nlinarith
          have hcv_cur_zero : cv[y * C + x]!.size = 0 := by
            have := hcard y hy x hx; simp at this; simp [this]
          by_cases hdam : (grid.cells ⟨y, hy⟩ ⟨x, hx⟩ == .damaged) = true
          · simp only [hdam, ↓reduceIte]
            have hdam_eq : grid.cells ⟨y, hy⟩ ⟨x, hx⟩ = .damaged := by simpa using hdam
            have hfd_le2 : fd[y * C + x]! ≤ 2 := by
              have hsum := hge.forcedDeg_plus_free S0 hS0 y hy x hx hdam_eq
              dsimp only [R, C, numCells] at hsum ⊢; omega
            have hsame_xy : ∀ y' < R, ∀ x' < C, y' * C + x' = y * C + x ↔ (y' = y ∧ x' = x) := by
              intro y' hy' x' hx'; constructor
              · intro heq
                have hy_eq : y' = y := by
                  have h1 : (y' * C + x') / C = y' := by rw [Nat.mul_comm, Nat.mul_add_div hCpos, Nat.div_eq_of_lt hx', Nat.add_zero]
                  have h2 : (y * C + x) / C = y := by rw [Nat.mul_comm, Nat.mul_add_div hCpos, Nat.div_eq_of_lt hx, Nat.add_zero]
                  rw [← h1, heq, h2]
                have hx_eq : x' = x := by
                  have h1 : (y' * C + x') % C = x' := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hx']
                  have h2 : (y * C + x) % C = x := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hx]
                  rw [← h1, heq, h2]
                exact ⟨hy_eq, hx_eq⟩
              · rintro ⟨rfl, rfl⟩; rfl
            by_cases hk0 : fd[y * C + x]! = 0
            · simp only [hk0, beq_self_eq_true, ↓reduceIte]
              have hadj2_sz : ((adj0.push #[]).push #[]).size = n0 + 2 := by simp [hadj_sz]
              have hadj2_e : ∀ v < n0 + 2, ((adj0.push #[]).push #[])[v]! = #[] := by
                intro v hv
                rw [array_getElem!_push _ _ _ (by simp [hadj_sz]; omega)]
                by_cases hv1 : v < (adj0.push #[]).size
                · rw [if_pos hv1, array_getElem!_push _ _ _ (by simpa using hv1)]
                  by_cases hv0 : v < adj0.size
                  · rw [if_pos hv0]; exact hadj_e v (by omega)
                  · rw [if_neg hv0]
                · rw [if_neg hv1]
              refine ⟨rfl, by simp [Array.set!_eq_setIfInBounds, hcv_sz], rfl,
                fun v hv => hadj2_e v (by rw [hadj2_sz] at hv; exact hv), ?_, ?_, ?_, ?_⟩
              · intro y' hy' x' hx'
                have hjlt : y' * C + x' < numCells := by dsimp only [numCells]; nlinarith
                rw [array_getElem!_set! cv (y * C + x) (y' * C + x') _ (by omega) (by omega)]
                by_cases hxy : y' = y ∧ x' = x
                · rcases hxy with ⟨rfl, rfl⟩
                  simp [hdam_eq, hk0]
                · have hne : y * C + x ≠ y' * C + x' := fun h => hxy ((hsame_xy y' hy' x' hx').mp h.symm)
                  rw [if_neg hne]
                  have hequiv : (y' < y ∨ (y' = y ∧ x' < x + 1)) ↔ (y' < y ∨ (y' = y ∧ x' < x)) := by
                    constructor
                    · rintro (h | ⟨rfl, hlt⟩)
                      · exact Or.inl h
                      · exact Or.inr ⟨rfl, by have : x' ≠ x := fun h => hxy ⟨rfl, h⟩; omega⟩
                    · rintro (h | ⟨rfl, hlt⟩)
                      · exact Or.inl h
                      · exact Or.inr ⟨rfl, by omega⟩
                  rw [if_congr hequiv rfl rfl]
                  exact hcard y' hy' x' hx'
              · intro cid hcid p hp
                rw [array_getElem!_set! cv (y * C + x) cid _ (by omega) (by omega)] at hp ⊢
                by_cases hc : y * C + x = cid
                · rw [if_pos hc] at hp ⊢
                  simp at hp
                  match p with
                  | 0 => simp [hadj2_sz, hadj_sz]
                  | 1 => simp [hadj2_sz, hadj_sz]
                  | p + 2 => omega
                · rw [if_neg hc] at hp ⊢
                  have := hlt cid hcid p hp; dsimp only; rw [hadj2_sz]; omega
              · intro cid1 cid2 h1 h2 p1 hp1 p2 hp2 heq
                rw [array_getElem!_set! cv (y * C + x) cid1 _ (by omega) (by omega)] at hp1 heq
                rw [array_getElem!_set! cv (y * C + x) cid2 _ (by omega) (by omega)] at hp2 heq
                by_cases hc1 : y * C + x = cid1 <;> by_cases hc2 : y * C + x = cid2
                · rw [if_pos hc1] at hp1 heq; rw [if_pos hc2] at hp2 heq
                  refine ⟨hc1.symm.trans hc2, ?_⟩
                  match p1, p2 with
                  | 0, 0 => rfl
                  | 1, 1 => rfl
                  | 0, 1 => simp [hadj_sz] at heq
                  | 1, 0 => simp [hadj_sz] at heq
                  | p1 + 2, _ => simp at hp1
                  | _, p2 + 2 => simp at hp2
                · rw [if_pos hc1] at hp1 heq; rw [if_neg hc2] at hp2 heq
                  have hlt2 := hlt cid2 h2 p2 hp2
                  match p1 with
                  | 0 => simp [hadj_sz] at heq; omega
                  | 1 => simp [hadj_sz] at heq; omega
                  | p1 + 2 => simp at hp1
                · rw [if_neg hc1] at hp1 heq; rw [if_pos hc2] at hp2 heq
                  have hlt1 := hlt cid1 h1 p1 hp1
                  match p2 with
                  | 0 => simp [hadj_sz] at heq; omega
                  | 1 => simp [hadj_sz] at heq; omega
                  | p2 + 2 => simp at hp2
                · rw [if_neg hc1] at hp1 heq; rw [if_neg hc2] at hp2 heq
                  exact hnd cid1 cid2 h1 h2 p1 hp1 p2 hp2 heq
              · intro v hv
                dsimp only at hv
                rw [hadj2_sz] at hv
                by_cases hv0 : v < n0
                · obtain ⟨cid, hcid, p, hp, hpeq⟩ := hcov v hv0
                  have hne : y * C + x ≠ cid := fun h => by rw [← h, hcv_cur_zero] at hp; omega
                  refine ⟨cid, hcid, p, ?_, ?_⟩ <;>
                    rw [array_getElem!_set! cv (y * C + x) cid _ (by omega) (by omega), if_neg hne] <;> assumption
                · by_cases hv1 : v = n0
                  · subst hv1
                    refine ⟨y * C + x, hcid_lt, 0, ?_, ?_⟩ <;>
                      rw [array_getElem!_set! cv (y * C + x) (y * C + x) _ (by omega) (by omega), if_pos rfl] <;>
                      simp [hadj_sz]
                  · have hv2 : v = n0 + 1 := by omega
                    subst hv2
                    refine ⟨y * C + x, hcid_lt, 1, ?_, ?_⟩ <;>
                      rw [array_getElem!_set! cv (y * C + x) (y * C + x) _ (by omega) (by omega), if_pos rfl] <;>
                      simp [hadj_sz]
            · have hk0_f : (fd[y * C + x]! == 0) = false := beq_false_of_ne hk0
              simp only [hk0_f, Bool.false_eq_true, ↓reduceIte]
              by_cases hk1 : fd[y * C + x]! = 1
              · simp only [hk1, beq_self_eq_true, ↓reduceIte]
                have hadj1_sz : (adj0.push #[]).size = n0 + 1 := by simp [hadj_sz]
                have hadj1_e : ∀ v < n0 + 1, (adj0.push #[])[v]! = #[] := by
                  intro v hv
                  rw [array_getElem!_push _ _ _ (by omega)]
                  by_cases hv0 : v < adj0.size
                  · rw [if_pos hv0]; exact hadj_e v (by omega)
                  · rw [if_neg hv0]
                refine ⟨rfl, by simp [Array.set!_eq_setIfInBounds, hcv_sz], rfl,
                  fun v hv => hadj1_e v (by rw [hadj1_sz] at hv; exact hv), ?_, ?_, ?_, ?_⟩
                · intro y' hy' x' hx'
                  have hjlt : y' * C + x' < numCells := by dsimp only [numCells]; nlinarith
                  rw [array_getElem!_set! cv (y * C + x) (y' * C + x') _ (by omega) (by omega)]
                  by_cases hxy : y' = y ∧ x' = x
                  · rcases hxy with ⟨rfl, rfl⟩
                    simp [hdam_eq, hk1]
                  · have hne : y * C + x ≠ y' * C + x' := fun h => hxy ((hsame_xy y' hy' x' hx').mp h.symm)
                    rw [if_neg hne]
                    have hequiv : (y' < y ∨ (y' = y ∧ x' < x + 1)) ↔ (y' < y ∨ (y' = y ∧ x' < x)) := by
                      constructor
                      · rintro (h | ⟨rfl, hlt⟩)
                        · exact Or.inl h
                        · exact Or.inr ⟨rfl, by have : x' ≠ x := fun h => hxy ⟨rfl, h⟩; omega⟩
                      · rintro (h | ⟨rfl, hlt⟩)
                        · exact Or.inl h
                        · exact Or.inr ⟨rfl, by omega⟩
                    rw [if_congr hequiv rfl rfl]
                    exact hcard y' hy' x' hx'
                · intro cid hcid p hp
                  rw [array_getElem!_set! cv (y * C + x) cid _ (by omega) (by omega)] at hp ⊢
                  by_cases hc : y * C + x = cid
                  · rw [if_pos hc] at hp ⊢
                    simp at hp
                    match p with
                    | 0 => simp [hadj1_sz, hadj_sz]
                    | p + 1 => omega
                  · rw [if_neg hc] at hp ⊢
                    have := hlt cid hcid p hp; dsimp only; rw [hadj1_sz]; omega
                · intro cid1 cid2 h1 h2 p1 hp1 p2 hp2 heq
                  rw [array_getElem!_set! cv (y * C + x) cid1 _ (by omega) (by omega)] at hp1 heq
                  rw [array_getElem!_set! cv (y * C + x) cid2 _ (by omega) (by omega)] at hp2 heq
                  by_cases hc1 : y * C + x = cid1 <;> by_cases hc2 : y * C + x = cid2
                  · rw [if_pos hc1] at hp1 heq; rw [if_pos hc2] at hp2 heq
                    refine ⟨hc1.symm.trans hc2, ?_⟩
                    simp at hp1 hp2; omega
                  · rw [if_pos hc1] at hp1 heq; rw [if_neg hc2] at hp2 heq
                    have hlt2 := hlt cid2 h2 p2 hp2
                    match p1 with
                    | 0 => simp [hadj_sz] at heq; omega
                    | p1 + 1 => simp at hp1
                  · rw [if_neg hc1] at hp1 heq; rw [if_pos hc2] at hp2 heq
                    have hlt1 := hlt cid1 h1 p1 hp1
                    match p2 with
                    | 0 => simp [hadj_sz] at heq; omega
                    | p2 + 1 => simp at hp2
                  · rw [if_neg hc1] at hp1 heq; rw [if_neg hc2] at hp2 heq
                    exact hnd cid1 cid2 h1 h2 p1 hp1 p2 hp2 heq
                · intro v hv
                  dsimp only at hv
                  rw [hadj1_sz] at hv
                  by_cases hv0 : v < n0
                  · obtain ⟨cid, hcid, p, hp, hpeq⟩ := hcov v hv0
                    have hne : y * C + x ≠ cid := fun h => by rw [← h, hcv_cur_zero] at hp; omega
                    refine ⟨cid, hcid, p, ?_, ?_⟩ <;>
                      rw [array_getElem!_set! cv (y * C + x) cid _ (by omega) (by omega), if_neg hne] <;> assumption
                  · have hv1 : v = n0 := by omega
                    subst hv1
                    refine ⟨y * C + x, hcid_lt, 0, ?_, ?_⟩ <;>
                      rw [array_getElem!_set! cv (y * C + x) (y * C + x) _ (by omega) (by omega), if_pos rfl] <;>
                      simp [hadj_sz]
              · have hk2 : fd[y * C + x]! = 2 := by omega
                have hk1_f : (fd[y * C + x]! == 1) = false := beq_false_of_ne hk1
                simp only [hk1_f, Bool.false_eq_true, ↓reduceIte, hk2, beq_self_eq_true]
                refine ⟨rfl, hcv_sz, hadj_sz, hadj_e, ?_, hlt, hnd, hcov⟩
                intro y' hy' x' hx'
                by_cases hxy : y' = y ∧ x' = x
                · rcases hxy with ⟨rfl, rfl⟩
                  simp [hdam_eq, hk2, hcv_cur_zero]
                · have hequiv : (y' < y ∨ (y' = y ∧ x' < x + 1)) ↔ (y' < y ∨ (y' = y ∧ x' < x)) := by
                    constructor
                    · rintro (h | ⟨rfl, hlt⟩)
                      · exact Or.inl h
                      · exact Or.inr ⟨rfl, by have : x' ≠ x := fun h => hxy ⟨rfl, h⟩; omega⟩
                    · rintro (h | ⟨rfl, hlt⟩)
                      · exact Or.inl h
                      · exact Or.inr ⟨rfl, by omega⟩
                  rw [if_congr hequiv rfl rfl]
                  exact hcard y' hy' x' hx'
          · have hdam_f : (grid.cells ⟨y, hy⟩ ⟨x, hx⟩ == .damaged) = false := Bool.eq_false_iff.mpr hdam
            have hdam_ne : grid.cells ⟨y, hy⟩ ⟨x, hx⟩ ≠ .damaged := fun h => by simp [h] at hdam_f
            simp only [hdam_f, Bool.false_eq_true, ↓reduceIte]
            refine ⟨rfl, hcv_sz, hadj_sz, hadj_e, ?_, hlt, hnd, hcov⟩
            intro y' hy' x' hx'
            by_cases hxy : y' = y ∧ x' = x
            · rcases hxy with ⟨rfl, rfl⟩
              simp [hdam_ne, hcv_cur_zero]
            · have hequiv : (y' < y ∨ (y' = y ∧ x' < x + 1)) ↔ (y' < y ∨ (y' = y ∧ x' < x)) := by
                constructor
                · rintro (h | ⟨rfl, hlt⟩)
                  · exact Or.inl h
                  · exact Or.inr ⟨rfl, by have : x' ≠ x := fun h => hxy ⟨rfl, h⟩; omega⟩
                · rintro (h | ⟨rfl, hlt⟩)
                  · exact Or.inl h
                  · exact Or.inr ⟨rfl, by omega⟩
              rw [if_congr hequiv rfl rfl]
              exact hcard y' hy' x' hx')
      rcases hinner with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ | hfalse
      · simp only [h1]
        refine ⟨rfl, h2, h3, h4, ?_, h6, h7, h8⟩
        intro y' hy' x' hx'
        have heq : (y' < y + 1 ∨ (y' = y + 1 ∧ x' < 0)) ↔ (y' < y ∨ (y' = y ∧ x' < C)) := by omega
        rw [if_congr heq rfl rfl]
        exact h5 y' hy' x' hx'
      · cases hfalse)
  rcases h3 with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ | hfalse
  · refine ⟨h1, h2, h3, h4, fun y hy x hx => ?_, h6, h7, h8⟩
    have := h5 y hy x hx
    rw [if_pos (Or.inl hy)] at this
    by_cases hd : grid.cells ⟨y, hy⟩ ⟨x, hx⟩ = .damaged
    · rw [if_pos hd] at this ⊢; exact this
    · rw [if_neg hd] at this ⊢; rw [this]
  · cases hfalse

private lemma addEdge_props (n : Nat) (adj : Array (Array Nat)) (hsz : adj.size = n)
    (u v : Nat) (hu : u < n) (hv : v < n) (hne : u ≠ v) :
    let adj' := (adj.set! u (adj[u]!.push v)).set! v ((adj.set! u (adj[u]!.push v))[v]!.push u)
    adj'.size = n ∧
    (∀ a < n, ∀ b, b ∈ adj'[a]! ↔ b ∈ adj[a]! ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u)) := by
  have hsz1 : (adj.set! u (adj[u]!.push v)).size = n := by simp [Array.set!_eq_setIfInBounds, hsz]
  have hget1 : (adj.set! u (adj[u]!.push v))[v]! = adj[v]! := by
    rw [array_getElem!_set! adj u v _ (by omega) (by omega), if_neg hne]
  refine ⟨by simp [Array.set!_eq_setIfInBounds, hsz], ?_⟩
  intro a ha b
  rw [array_getElem!_set! _ v a _ (by omega) (by omega)]
  by_cases hva : v = a
  · subst hva
    rw [if_pos rfl, hget1, Array.mem_push]
    constructor
    · rintro (h | rfl); exact Or.inl h; exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · rintro (h | ⟨h1, _⟩ | ⟨_, rfl⟩); exact Or.inl h; exact absurd h1.symm hne; exact Or.inr rfl
  · rw [if_neg hva, array_getElem!_set! adj u a _ (by omega) (by omega)]
    by_cases hua : u = a
    · subst hua
      rw [if_pos rfl, Array.mem_push]
      constructor
      · rintro (h | rfl); exact Or.inl h; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · rintro (h | ⟨_, rfl⟩ | ⟨h1, _⟩); exact Or.inl h; exact Or.inr rfl; exact absurd h1.symm hva
    · rw [if_neg hua]
      constructor
      · exact Or.inl
      · rintro (h | ⟨h1, _⟩ | ⟨h1, _⟩); exact h; exact absurd h1.symm hua; exact absurd h1.symm hva

private lemma addEdgeLoop_props (n : Nat) (e : Nat) (he : e < n)
    (gvs : Array Nat) (hgvs_lt : ∀ p < gvs.size, gvs[p]! < n ∧ gvs[p]! ≠ e)
    (adj0 : Array (Array Nat)) (hsz0 : adj0.size = n) :
    let addEdge := fun (a : Array (Array Nat)) (u v : Nat) =>
      let a := a.set! u (a[u]!.push v); a.set! v (a[v]!.push u)
    let adj' : Array (Array Nat) := forIn (m := Id) gvs adj0 (fun gv s => pure (ForInStep.yield (addEdge s e gv)))
    adj'.size = n ∧
    (∀ a < n, ∀ b, b ∈ adj'[a]! ↔
      b ∈ adj0[a]! ∨
      (a = e ∧ ∃ p < gvs.size, b = gvs[p]!) ∨
      (b = e ∧ ∃ p < gvs.size, a = gvs[p]!)) := by
  let addEdge := fun (a : Array (Array Nat)) (u v : Nat) =>
    let a := a.set! u (a[u]!.push v); a.set! v (a[v]!.push u)
  dsimp only
  rw [← Array.forIn_toList]
  have hgen : ∀ (l : List Nat) (adjC : Array (Array Nat)), adjC.size = n →
      (∀ x ∈ l, x < n ∧ x ≠ e) →
      let res : Array (Array Nat) := forIn (m := Id) l adjC (fun gv s => pure (ForInStep.yield (addEdge s e gv)))
      res.size = n ∧
      (∀ a < n, ∀ b, b ∈ res[a]! ↔ b ∈ adjC[a]! ∨ (a = e ∧ b ∈ l) ∨ (b = e ∧ a ∈ l)) := by
    intro l
    induction l with
    | nil => intro adjC hsz _; simp [pure, hsz]
    | cons hd tl ih =>
      intro adjC hsz hlt
      have ⟨hhd_lt, hhd_ne⟩ := hlt hd (by simp)
      have ⟨hsz1, hmem1⟩ := addEdge_props n adjC hsz e hd he hhd_lt hhd_ne.symm
      have ⟨hsz2, hmem2⟩ := ih (addEdge adjC e hd) hsz1 (fun x hx => hlt x (by simp [hx]))
      have hstep : forIn (m := Id) (hd :: tl) adjC (fun gv s => pure (ForInStep.yield (addEdge s e gv))) =
          forIn (m := Id) tl (addEdge adjC e hd) (fun gv s => pure (ForInStep.yield (addEdge s e gv))) := by
        rw [List.forIn_cons]; rfl
      dsimp only
      rw [hstep]
      refine ⟨hsz2, fun a ha b => ?_⟩
      rw [hmem2 a ha b, hmem1 a ha b]
      simp only [List.mem_cons]
      tauto
  have ⟨hsz', hmem'⟩ := hgen gvs.toList adj0 hsz0 (fun x hx => by
    obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.mp hx
    have hp' : p < gvs.size := by simpa using hp
    have := hgvs_lt p hp'
    rwa [getElem!_pos gvs p hp'] at this)
  refine ⟨hsz', fun a ha b => ?_⟩
  rw [hmem' a ha b]
  have hmem_iff : ∀ x, x ∈ gvs.toList ↔ ∃ p < gvs.size, x = gvs[p]! := by
    intro x; rw [List.mem_iff_getElem]; constructor
    · rintro ⟨p, hp, rfl⟩
      have hp' : p < gvs.size := by simpa using hp
      exact ⟨p, hp', by rw [getElem!_pos gvs p hp']; rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, by simpa using hp, by rw [getElem!_pos gvs p hp]; rfl⟩
  rw [hmem_iff b, hmem_iff a]

private lemma solvePart1_phase4_spec (grid : Grid)
    (es : Array UInt8) (fd : Array Nat) (fel : Array (Nat × Nat × Nat))
    (hge : GridEdgeSpec grid es fd fel)
    (cv : Array (Array Nat)) (n0 : Nat) (adj0 : Array (Array Nat))
    (hcv_sz : cv.size = grid.rows * grid.cols) (hadj0_sz : adj0.size = n0)
    (hadj0_e : ∀ v < n0, adj0[v]! = #[])
    (hcv_card : ∀ (y : Nat) (hy : y < grid.rows) (x : Nat) (hx : x < grid.cols),
      if grid.cells ⟨y, hy⟩ ⟨x, hx⟩ = .damaged then
        fd[y * grid.cols + x]! ≤ 2 ∧ cv[y * grid.cols + x]!.size = 2 - fd[y * grid.cols + x]!
      else cv[y * grid.cols + x]!.size = 0)
    (hcv_lt : ∀ cid < grid.rows * grid.cols, ∀ p < cv[cid]!.size, (cv[cid]!)[p]! < n0)
    (hcv_nodup : ∀ cid1 cid2, cid1 < grid.rows * grid.cols → cid2 < grid.rows * grid.cols →
      ∀ p1 < cv[cid1]!.size, ∀ p2 < cv[cid2]!.size,
        (cv[cid1]!)[p1]! = (cv[cid2]!)[p2]! → cid1 = cid2 ∧ p1 = p2)
    (hcv_cov : ∀ v < n0, ∃ cid < grid.rows * grid.cols, ∃ p < cv[cid]!.size, (cv[cid]!)[p]! = v) :
    let addVert := fun (a : Array (Array Nat)) => (a.size, a.push #[])
    let addEdge := fun (a : Array (Array Nat)) (u v : Nat) =>
      let a := a.set! u (a[u]!.push v); a.set! v (a[v]!.push u)
    let res4 := forIn (m := Id) (List.range' 0 fel.size) (n0, adj0, (#[] : Array (Nat × Nat × Nat))) (fun idx s =>
      let adj := s.2.1; let fev := s.2.2
      let (slot, u, v) := fel[idx]!
      let (eu, adj1) := addVert adj
      let (ev, adj2) := addVert adj1
      let adjCur := addEdge adj2 eu ev
      let adjCur := forIn (m := Id) cv[u]! adjCur (fun gv a => pure (ForInStep.yield (addEdge a eu gv)))
      let adjCur := forIn (m := Id) cv[v]! adjCur (fun gv a => pure (ForInStep.yield (addEdge a ev gv)))
      pure (ForInStep.yield (adjCur.size, adjCur, fev.push (slot, eu, ev))))
    GadgetGraph grid es fd fel cv res4.2.2 res4.1 res4.2.1 := by
  let numCells := grid.rows * grid.cols
  let addVert := fun (a : Array (Array Nat)) => (a.size, a.push #[])
  let addEdge := fun (a : Array (Array Nat)) (u v : Nat) =>
    let a := a.set! u (a[u]!.push v); a.set! v (a[v]!.push u)
  let I4 (k : Nat) (s : Nat × Array (Array Nat) × Array (Nat × Nat × Nat)) : Prop :=
    let nv := s.1; let adj := s.2.1; let fev := s.2.2
    nv = n0 + 2 * k ∧ adj.size = nv ∧ fev.size = k ∧
    (∀ i < k, fev[i]! = (fel[i]!.1, n0 + 2 * i, n0 + 2 * i + 1)) ∧
    (∀ a < nv, ∀ b, b ∈ adj[a]! → b < nv ∧ b ≠ a) ∧
    (∀ a < nv, ∀ b < nv,
      b ∈ adj[a]! ↔
        (∃ i < k,
          (a = n0 + 2 * i ∧ b = n0 + 2 * i + 1) ∨
          (a = n0 + 2 * i + 1 ∧ b = n0 + 2 * i) ∨
          (a = n0 + 2 * i ∧ ∃ p < cv[fel[i]!.2.1]!.size, b = (cv[fel[i]!.2.1]!)[p]!) ∨
          (b = n0 + 2 * i ∧ ∃ p < cv[fel[i]!.2.1]!.size, a = (cv[fel[i]!.2.1]!)[p]!) ∨
          (a = n0 + 2 * i + 1 ∧ ∃ p < cv[fel[i]!.2.2]!.size, b = (cv[fel[i]!.2.2]!)[p]!) ∨
          (b = n0 + 2 * i + 1 ∧ ∃ p < cv[fel[i]!.2.2]!.size, a = (cv[fel[i]!.2.2]!)[p]!)))
  let step4 : Nat → (Nat × Array (Array Nat) × Array (Nat × Nat × Nat)) →
      Id (ForInStep (Nat × Array (Array Nat) × Array (Nat × Nat × Nat))) := fun idx s =>
    let adj := s.2.1; let fev := s.2.2
    let (slot, u, v) := fel[idx]!
    let (eu, adj1) := addVert adj
    let (ev, adj2) := addVert adj1
    let adjCur := addEdge adj2 eu ev
    let adjCur := forIn (m := Id) cv[u]! adjCur (fun gv a => pure (ForInStep.yield (addEdge a eu gv)))
    let adjCur := forIn (m := Id) cv[v]! adjCur (fun gv a => pure (ForInStep.yield (addEdge a ev gv)))
    pure (ForInStep.yield (adjCur.size, adjCur, fev.push (slot, eu, ev)))
  have h4 := forIn_range'_inv_or_done I4 (fun _ => False) fel.size (n0, adj0, #[]) step4
    (by
      refine ⟨by omega, hadj0_sz, by simp, fun _ h => by omega,
        fun a ha b hb => by rw [hadj0_e a ha] at hb; simp at hb,
        fun a ha b hb => by
          rw [hadj0_e a ha]
          constructor <;> intro h
          · simp at h
          · obtain ⟨_, hi, _⟩ := h; omega⟩)
    (fun k hk s ⟨hnv, hadj_sz, hfev_sz, hfev_eq, hval, hadj_iff⟩ => by
      rcases s with ⟨nv, adj, fev⟩
      dsimp only [step4, addVert] at hnv hadj_sz hfev_sz hfev_eq hval hadj_iff ⊢
      have hu_lt : fel[k]!.2.1 < numCells := (hge.free_uv_props k hk).2.1
      have hv_lt : fel[k]!.2.2 < numCells := (hge.free_uv_props k hk).2.2.1
      set eu := adj.size
      set ev := (adj.push #[]).size
      have heu_eq : eu = n0 + 2 * k := by dsimp only [eu]; omega
      have hev_eq : ev = n0 + 2 * k + 1 := by simp [ev, eu, hadj_sz, hnv]
      set adj2 := (adj.push #[]).push #[]
      have hadj2_sz : adj2.size = n0 + 2 * (k + 1) := by simp [adj2, hadj_sz, hnv]; omega
      have hadj2_get : ∀ a < n0 + 2 * (k + 1), adj2[a]! = if a < nv then adj[a]! else #[] := by
        intro a ha
        dsimp only [adj2]
        rw [array_getElem!_push _ _ _ (by simp [hadj_sz, hnv]; omega)]
        by_cases ha1 : a < (adj.push #[]).size
        · rw [if_pos ha1, array_getElem!_push _ _ _ (by simpa using ha1)]
          by_cases ha0 : a < adj.size
          · rw [if_pos ha0, if_pos (by omega)]
          · rw [if_neg ha0, if_neg (by omega)]
        · rw [if_neg ha1, if_neg (by omega)]
      let adjA := addEdge adj2 eu ev
      let adjB : Array (Array Nat) :=
        forIn (m := Id) cv[fel[k]!.2.1]! adjA (fun gv a => pure (ForInStep.yield (addEdge a eu gv)))
      let adjC : Array (Array Nat) :=
        forIn (m := Id) cv[fel[k]!.2.2]! adjB (fun gv a => pure (ForInStep.yield (addEdge a ev gv)))
      have ⟨hszA, hmemA⟩ := addEdge_props (n0 + 2 * (k + 1)) adj2 hadj2_sz eu ev (by omega) (by omega) (by omega)
      have ⟨hszB, hmemB⟩ := addEdgeLoop_props (n0 + 2 * (k + 1)) eu (by omega) cv[fel[k]!.2.1]!
        (fun p hp => by have := hcv_lt _ hu_lt p hp; omega) _ hszA
      have ⟨hszC, hmemC⟩ := addEdgeLoop_props (n0 + 2 * (k + 1)) ev (by omega) cv[fel[k]!.2.2]!
        (fun p hp => by have := hcv_lt _ hv_lt p hp; omega) _ hszB
      have hszC' : adjC.size = n0 + 2 * (k + 1) := hszC
      have hmemA' : ∀ a < n0 + 2 * (k + 1), ∀ b, b ∈ adjA[a]! ↔ b ∈ adj2[a]! ∨ (a = eu ∧ b = ev) ∨ (a = ev ∧ b = eu) := hmemA
      have hmemB' : ∀ a < n0 + 2 * (k + 1), ∀ b, b ∈ adjB[a]! ↔ b ∈ adjA[a]! ∨
          (a = eu ∧ ∃ p < cv[fel[k]!.2.1]!.size, b = (cv[fel[k]!.2.1]!)[p]!) ∨
          (b = eu ∧ ∃ p < cv[fel[k]!.2.1]!.size, a = (cv[fel[k]!.2.1]!)[p]!) := hmemB
      have hmemC' : ∀ a < n0 + 2 * (k + 1), ∀ b, b ∈ adjC[a]! ↔ b ∈ adjB[a]! ∨
          (a = ev ∧ ∃ p < cv[fel[k]!.2.2]!.size, b = (cv[fel[k]!.2.2]!)[p]!) ∨
          (b = ev ∧ ∃ p < cv[fel[k]!.2.2]!.size, a = (cv[fel[k]!.2.2]!)[p]!) := hmemC
      change (adjC.size = n0 + 2 * (k + 1) ∧ adjC.size = adjC.size ∧ (fev.push (fel[k]!.1, eu, ev)).size = k + 1 ∧
        (∀ i < k + 1, (fev.push (fel[k]!.1, eu, ev))[i]! = (fel[i]!.1, n0 + 2 * i, n0 + 2 * i + 1)) ∧
        (∀ a < adjC.size, ∀ b, b ∈ adjC[a]! → b < adjC.size ∧ b ≠ a) ∧
        (∀ a < adjC.size, ∀ b < adjC.size,
          b ∈ adjC[a]! ↔
            (∃ i < k + 1,
              (a = n0 + 2 * i ∧ b = n0 + 2 * i + 1) ∨
              (a = n0 + 2 * i + 1 ∧ b = n0 + 2 * i) ∨
              (a = n0 + 2 * i ∧ ∃ p < cv[fel[i]!.2.1]!.size, b = (cv[fel[i]!.2.1]!)[p]!) ∨
              (b = n0 + 2 * i ∧ ∃ p < cv[fel[i]!.2.1]!.size, a = (cv[fel[i]!.2.1]!)[p]!) ∨
              (a = n0 + 2 * i + 1 ∧ ∃ p < cv[fel[i]!.2.2]!.size, b = (cv[fel[i]!.2.2]!)[p]!) ∨
              (b = n0 + 2 * i + 1 ∧ ∃ p < cv[fel[i]!.2.2]!.size, a = (cv[fel[i]!.2.2]!)[p]!))))
      refine ⟨hszC', rfl, by simp [hfev_sz], ?_, ?_, ?_⟩
      · intro i hi
        rw [array_getElem!_push _ _ _ (by simp [hfev_sz]; omega)]
        by_cases hik : i < fev.size
        · rw [if_pos hik]; exact hfev_eq i (by omega)
        · rw [if_neg hik]
          have hik_eq : i = k := by omega
          subst hik_eq
          simp [heu_eq, hev_eq]
      · intro a ha b hb
        rw [hszC'] at ha
        rw [hmemC' a ha b, hmemB' a ha b, hmemA' a ha b, hadj2_get a ha] at hb
        rcases hb with (((h0 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, p, hp, rfl⟩ | ⟨rfl, p, hp, rfl⟩) | ⟨rfl, p, hp, rfl⟩ | ⟨rfl, p, hp, rfl⟩)
        · split_ifs at h0 with hanv
          · have ⟨h1, h2⟩ := hval a hanv b h0; exact ⟨by rw [hszC']; omega, h2⟩
          · simp at h0
        · rw [hszC']; omega
        · rw [hszC']; omega
        · have := hcv_lt _ hu_lt p hp; rw [hszC']; omega
        · have := hcv_lt _ hu_lt p hp; rw [hszC']; omega
        · have := hcv_lt _ hv_lt p hp; rw [hszC']; omega
        · have := hcv_lt _ hv_lt p hp; rw [hszC']; omega
      · intro a ha b hb
        rw [hszC'] at ha hb
        rw [hmemC' a ha b, hmemB' a ha b, hmemA' a ha b, hadj2_get a ha]
        rw [heu_eq, hev_eq]
        constructor
        · intro h
          rcases h with (((h0 | h1 | h2) | h3 | h4) | h5 | h6)
          · split_ifs at h0 with hanv
            · have hbnv : b < nv := (hval a hanv b h0).1
              obtain ⟨i, hi, hc⟩ := (hadj_iff a hanv b hbnv).mp h0
              exact ⟨i, by omega, hc⟩
            · simp at h0
          · exact ⟨k, by omega, Or.inl h1⟩
          · exact ⟨k, by omega, Or.inr (Or.inl h2)⟩
          · exact ⟨k, by omega, Or.inr (Or.inr (Or.inl h3))⟩
          · exact ⟨k, by omega, Or.inr (Or.inr (Or.inr (Or.inl h4)))⟩
          · exact ⟨k, by omega, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5))))⟩
          · exact ⟨k, by omega, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h6))))⟩
        · rintro ⟨i, hi, hc⟩
          by_cases hik : i < k
          · left; left; left
            have hanv : a < nv := by
              rcases hc with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, p, hp, rfl⟩ | ⟨rfl, _⟩ | ⟨_, p, hp, rfl⟩
              all_goals first | omega | (have := hcv_lt _ (hge.free_uv_props i (by omega)).2.1 p hp; omega) | (have := hcv_lt _ (hge.free_uv_props i (by omega)).2.2.1 p hp; omega)
            have hbnv : b < nv := by
              rcases hc with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, p, hp, rfl⟩ | ⟨rfl, _⟩ | ⟨_, p, hp, rfl⟩ | ⟨rfl, _⟩
              all_goals first | omega | (have := hcv_lt _ (hge.free_uv_props i (by omega)).2.1 p hp; omega) | (have := hcv_lt _ (hge.free_uv_props i (by omega)).2.2.1 p hp; omega)
            rw [if_pos hanv]
            exact (hadj_iff a hanv b hbnv).mpr ⟨i, hik, hc⟩
          · have hik_eq : i = k := by omega
            subst hik_eq
            rcases hc with h1 | h2 | h3 | h4 | h5 | h6
            · left; left; right; left; exact h1
            · left; left; right; right; exact h2
            · left; right; left; exact h3
            · left; right; right; exact h4
            · right; left; exact h5
            · right; right; exact h6)
  rcases h4 with ⟨hnv, hadj_sz, hfev_sz, hfev_eq, hval, hadj_iff⟩ | hfalse
  · dsimp only at hnv hadj_sz hfev_sz hfev_eq hval hadj_iff ⊢
    refine
      { hge := hge
        hcv_sz := hcv_sz
        hfev_sz := hfev_sz
        hfev_slot := fun i hi => by rw [hfev_eq i hi]
        hcv_card := hcv_card
        hcv_lt := fun cid hcid p hp => by have := hcv_lt cid hcid p hp; rw [hnv]; omega
        hcv_nodup := hcv_nodup
        hfev_lt := fun i hi => by
          have hi' : i < fel.size := by rw [← hfev_sz]; exact hi
          rw [hfev_eq i hi', hnv]; dsimp only; omega
        hfev_disj_cv := fun i hi cid hcid p hp => by
          have hi' : i < fel.size := by rw [← hfev_sz]; exact hi
          have := hcv_lt cid hcid p hp
          rw [hfev_eq i hi']; dsimp only; omega
        hfev_nodup := fun i j hi hj hne => by
          have hi' : i < fel.size := by rw [← hfev_sz]; exact hi
          have hj' : j < fel.size := by rw [← hfev_sz]; exact hj
          rw [hfev_eq i hi', hfev_eq j hj']; dsimp only; omega
        hvert_cov := fun v hv => by
          rw [hnv] at hv
          by_cases hv0 : v < n0
          · left; exact hcv_cov v hv0
          · right
            refine ⟨(v - n0) / 2, by rw [hfev_sz]; omega, ?_⟩
            rw [hfev_eq ((v - n0) / 2) (by omega)]; dsimp only; omega
        hvalid := ⟨hadj_sz, by simp, fun u hu v hv => by
          have ⟨hv_lt, hne⟩ := hval u hu v hv
          refine ⟨hv_lt, hne, ?_⟩
          rw [hadj_iff v hv_lt u hu]
          obtain ⟨i, hi, hc⟩ := (hadj_iff u hu v hv_lt).mp hv
          refine ⟨i, hi, ?_⟩
          rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h3 | h4 | h5 | h6
          · exact Or.inr (Or.inl ⟨h2, h1⟩)
          · exact Or.inl ⟨h2, h1⟩
          · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
          · exact Or.inr (Or.inr (Or.inl h4))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h5))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6))))⟩
        hadj_iff := fun a ha b hb => by
          rw [hadj_iff a ha b hb]
          constructor <;> rintro ⟨i, hi, hc⟩
          · refine ⟨i, by rw [hfev_sz]; exact hi, ?_⟩; rw [hfev_eq i hi]; exact hc
          · have hi' : i < fel.size := by rw [← hfev_sz]; exact hi
            refine ⟨i, hi', ?_⟩; rw [hfev_eq i hi'] at hc; exact hc }
  · cases hfalse

private lemma solvePart1_phase5_spec (n : Nat) (adj : Array (Array Nat))
    (hg : ValidGraph n adj (Array.replicate n false)) :
    let noBlocked := Array.replicate n false
    let res5 : Array Int :=
      forIn (m := Id) (List.range' 0 n) (Array.replicate n (-1)) (fun u m =>
        if m[u]! == -1 then
          let m' := forIn (m := Id) adj[u]! m (fun (v : Nat) mc =>
            if mc[v]! == -1 then
              pure (ForInStep.done ((mc.set! u (v : Int)).set! v (u : Int)))
            else pure (ForInStep.yield mc))
          pure (ForInStep.yield m')
        else pure (ForInStep.yield m))
    IsMatching n adj noBlocked (-1) (-1) res5 := by
  let noBlocked := Array.replicate n false
  have hnb : ∀ v < n, noBlocked[v]! = false := by
    intro v hv; dsimp only [noBlocked]; rw [getElem!_pos _ _ (by simp [hv]), Array.getElem_replicate]
  let step5 : Nat → Array Int → Id (ForInStep (Array Int)) := fun u m =>
    if m[u]! == -1 then
      let m' := forIn (m := Id) adj[u]! m (fun (v : Nat) mc =>
        if mc[v]! == -1 then
          pure (ForInStep.done ((mc.set! u (v : Int)).set! v (u : Int)))
        else pure (ForInStep.yield mc))
      pure (ForInStep.yield m')
    else pure (ForInStep.yield m)
  have h5 := forIn_range'_inv_or_done (fun _ m => IsMatching n adj noBlocked (-1) (-1) m)
    (fun _ => False) n (Array.replicate n (-1)) step5
    ⟨by simp, fun v hv _ => Or.inl (by rw [getElem!_pos _ _ (by simp [hv]), Array.getElem_replicate])⟩
    (fun u hu m hm => by
      dsimp only [step5]
      by_cases hmu : (m[u]! == -1) = true
      · simp only [hmu, ↓reduceIte]
        have hmu_eq : m[u]! = -1 := by simpa using hmu
        rw [← Array.forIn_toList]
        have hinner : ∀ (l : List Nat), (∀ v ∈ l, v ∈ adj[u]!) →
            IsMatching n adj noBlocked (-1) (-1)
              (forIn (m := Id) l m (fun (v : Nat) mc =>
                if mc[v]! == -1 then
                  pure (ForInStep.done ((mc.set! u (v : Int)).set! v (u : Int)))
                else pure (ForInStep.yield mc))) := by
          intro l hl
          induction l with
          | nil => exact hm
          | cons v tl ih =>
            simp only [List.forIn_cons, bind, pure]
            by_cases hmv : (m[v]! == -1) = true
            · simp only [hmv, ↓reduceIte]
              have hmv_eq : m[v]! = -1 := by simpa using hmv
              have hv_mem : v ∈ adj[u]! := hl v (by simp)
              have ⟨hv_lt, hne, hu_mem⟩ := hg.2.2 u hu v hv_mem
              have hsz1 : (m.set! u (v : Int)).size = n := by simp [Array.set!_eq_setIfInBounds, hm.1]
              have hsz2 : ((m.set! u (v : Int)).set! v (u : Int)).size = n := by
                simp [Array.set!_eq_setIfInBounds, hm.1]
              have hget : ∀ w < n, ((m.set! u (v : Int)).set! v (u : Int))[w]! =
                  if w = v then (u : Int) else if w = u then (v : Int) else m[w]! := by
                intro w hw
                rw [array_getElem!_set! _ v w _ (by omega) (by omega)]
                by_cases hwv : v = w
                · simp [hwv]
                · rw [if_neg hwv, if_neg (Ne.symm hwv), array_getElem!_set! m u w _ (by rw [hm.1]; omega) (by rw [hm.1]; omega)]
                  by_cases hwu : u = w
                  · subst w; simp
                  · rw [if_neg hwu, if_neg (Ne.symm hwu)]
              refine ⟨hsz2, fun w hw hbw => ?_⟩
              rw [hget w hw]
              by_cases hwv : w = v
              · subst w; simp only [↓reduceIte]; right
                refine ⟨by omega, ?_, by rw [Int.toNat_natCast, hget u hu, if_neg hne.symm, if_pos rfl]⟩
                exact ⟨hv_lt, hu, hnb v hv_lt, hnb u hu, hu_mem, by omega, by omega⟩
              · by_cases hwu : w = u
                · subst w; simp only [hwv, ↓reduceIte]; right
                  refine ⟨by omega, ?_, by rw [Int.toNat_natCast, hget v hv_lt, if_pos rfl]⟩
                  exact ⟨hu, hv_lt, hnb u hu, hnb v hv_lt, hv_mem, by omega, by omega⟩
                · simp only [hwv, hwu, ↓reduceIte]
                  rcases hm.2 w hw hbw with hneg | ⟨hnn, hall, hbck⟩
                  · exact Or.inl hneg
                  · right
                    have hm_ne_u : m[w]!.toNat ≠ u := fun h => by rw [h, hmu_eq] at hbck; omega
                    have hm_ne_v : m[w]!.toNat ≠ v := fun h => by rw [h, hmv_eq] at hbck; omega
                    refine ⟨hnn, hall, ?_⟩
                    rw [hget _ hall.2.1, if_neg hm_ne_v, if_neg hm_ne_u, hbck]
            · simp only [Bool.eq_false_iff.mpr hmv, Bool.false_eq_true, ↓reduceIte]
              exact ih (fun x hx => hl x (by simp [hx]))
        exact hinner adj[u]!.toList (fun v hv => by simpa using hv)
      · simp only [Bool.eq_false_iff.mpr hmu, Bool.false_eq_true, ↓reduceIte]
        exact hm)
  rcases h5 with hok | hfalse
  · exact hok
  · cases hfalse

private lemma solvePart1_phase6_spec {grid es fd fel cv fev n adj}
    (hG : GadgetGraph grid es fd fel cv fev n adj)
    (S0 : Matrix (Fin grid.rows) (Fin grid.cols) TraceCell)
    (hS0 : isValidCompleteSolution grid.rows grid.cols grid.cells S0)
    (mInit : Array Int) (hmInit : IsMatching n adj (Array.replicate n false) (-1) (-1) mInit) :
    let noBlocked := Array.replicate n false
    let res6 : Option Nat × Array Int :=
      forIn (m := Id) (List.range' 0 n) (none, mInit) (fun u s =>
        let m := s.2
        if m[u]! == -1 then
          match edmondsAugment n adj m u noBlocked with
          | none => pure (ForInStep.done (some 0, m))
          | some m' => pure (ForInStep.yield (none, m'))
        else pure (ForInStep.yield (none, m)))
    res6.1 = none ∧ IsPerfectOnUnblocked n adj noBlocked (-1) (-1) res6.2 := by
  let noBlocked := Array.replicate n false
  have hnb : ∀ v < n, noBlocked[v]! = false := by
    intro v hv; dsimp only [noBlocked]; rw [getElem!_pos _ _ (by simp [hv]), Array.getElem_replicate]
  obtain ⟨M0, hM0, _⟩ := solToPM hG S0 hS0
  let step6 : Nat → Option Nat × Array Int → Id (ForInStep (Option Nat × Array Int)) := fun u s =>
    let m := s.2
    if m[u]! == -1 then
      match edmondsAugment n adj m u noBlocked with
      | none => pure (ForInStep.done (some 0, m))
      | some m' => pure (ForInStep.yield (none, m'))
    else pure (ForInStep.yield (none, m))
  let I6 (k : Nat) (s : Option Nat × Array Int) : Prop :=
    s.1 = none ∧ IsMatching n adj noBlocked (-1) (-1) s.2 ∧ ∀ u < k, s.2[u]! ≠ -1
  have h6 := forIn_range'_inv_or_done I6 (fun _ => False) n (none, mInit) step6
    ⟨rfl, hmInit, fun _ h => by omega⟩
    (fun u hu s ⟨hret, hm, hcov⟩ => by
      rcases s with ⟨ret, m⟩
      dsimp only [step6] at hret hm hcov ⊢
      subst ret
      by_cases hmu : (m[u]! == -1) = true
      · simp only [hmu, ↓reduceIte]
        have hmu_eq : m[u]! = -1 := by simpa using hmu
        have hspec := edmondsAugment_spec n adj m u noBlocked (-1) (-1) hG.hvalid hm hu (hnb u hu) hmu_eq
        cases hed : edmondsAugment n adj m u noBlocked (-1) (-1) with
        | none =>
          rw [hed] at hspec
          exact absurd ⟨M0, hM0⟩ hspec
        | some m' =>
          rw [hed] at hspec
          refine ⟨rfl, hspec.1, fun w hw => ?_⟩
          by_cases hwu : w = u
          · subst hwu; exact hspec.2.1
          · exact hspec.2.2.1 w (by omega) (hnb w (by omega)) (hcov w (by omega))
      · have hmu_f : (m[u]! == -1) = false := Bool.eq_false_iff.mpr hmu
        have hmu_ne : m[u]! ≠ -1 := fun h => by simp [h] at hmu_f
        simp only [hmu_f, Bool.false_eq_true, ↓reduceIte]
        refine ⟨rfl, hm, fun w hw => ?_⟩
        by_cases hwu : w = u
        · subst hwu; exact hmu_ne
        · exact hcov w (by omega))
  rcases h6 with ⟨h1, h2, h3⟩ | hfalse
  · exact ⟨h1, h2, fun u hu _ => h3 u hu⟩
  · cases hfalse

private def AmbigEdge (grid : Grid) (slot : Nat) : Prop :=
  ∃ S1 S2 : Matrix (Fin grid.rows) (Fin grid.cols) TraceCell,
    isValidCompleteSolution grid.rows grid.cols grid.cells S1 ∧
    isValidCompleteSolution grid.rows grid.cols grid.cells S2 ∧
    solEdgeBit grid S1 slot ≠ solEdgeBit grid S2 slot

private lemma solvePart1_phase7_spec {grid es fd fel cv fev n adj}
    (hpart : isValidPartialSolution grid.rows grid.cols grid.cells grid.cells)
    (hG : GadgetGraph grid es fd fel cv fev n adj)
    (matchOf : Array Int) (hM : IsPerfectOnUnblocked n adj (Array.replicate n false) (-1) (-1) matchOf) :
    let R := grid.rows; let C := grid.cols; let numCells := R * C; let totalEdgeSlots := 2 * numCells
    let noBlocked := Array.replicate n false
    let markAmb (mAlt : Array Int) (amb0 : Array Bool) : Array Bool :=
      forIn (m := Id) (List.range' 0 fev.size) amb0 (fun j amb =>
        let (s2, u2, v2) := fev[j]!
        if !amb[s2]! then
          let off1 := matchOf[u2]! == (v2 : Int)
          let off2 := mAlt[u2]! == (v2 : Int)
          if off1 != off2 then pure (ForInStep.yield (amb.set! s2 true))
          else pure (ForInStep.yield amb)
        else pure (ForInStep.yield amb))
    let res7 : Array Bool × Array UInt8 :=
      forIn (m := Id) (List.range' 0 fev.size) (Array.replicate totalEdgeSlots false, es) (fun idx s =>
        let amb := s.1; let fe := s.2
        let (slot, eu, ev) := fev[idx]!
        if amb[slot]! then
          pure (ForInStep.yield (amb, fe.set! slot 2))
        else if matchOf[eu]! == (ev : Int) then
          let mTest := (matchOf.set! eu (-1)).set! ev (-1)
          match edmondsAugment n adj mTest eu noBlocked (eu : Int) (ev : Int) with
          | none => pure (ForInStep.yield (amb, fe.set! slot 0))
          | some mAlt =>
            let fe' := fe.set! slot 2
            let amb' := markAmb mAlt (amb.set! slot true)
            pure (ForInStep.yield (amb', fe'))
        else
          let mu := matchOf[eu]!.toNat
          let mv := matchOf[ev]!.toNat
          let mTest := (((matchOf.set! eu (ev : Int)).set! ev (eu : Int)).set! mu (-1)).set! mv (-1)
          let blk := (noBlocked.set! eu true).set! ev true
          match edmondsAugment n adj mTest mu blk with
          | none => pure (ForInStep.yield (amb, fe.set! slot 1))
          | some mAlt =>
            let fe' := fe.set! slot 2
            let amb' := markAmb mAlt (amb.set! slot true)
            pure (ForInStep.yield (amb', fe')))
    let finalEdge := res7.2
    finalEdge.size = totalEdgeSlots ∧
    (∀ (y : Nat) (hy : y < R) (x : Nat) (hx : x < C) (hx1 : x + 1 < C),
      let slot := y * C + x
      (finalEdge[slot]! = 0 ∧ ∀ S, isValidCompleteSolution R C grid.cells S → solEdgeBit grid S slot = false) ∨
      (finalEdge[slot]! = 1 ∧ ∀ S, isValidCompleteSolution R C grid.cells S → solEdgeBit grid S slot = true) ∨
      (finalEdge[slot]! = 2 ∧ AmbigEdge grid slot)) ∧
    (∀ (y : Nat) (hy : y < R) (hy1 : y + 1 < R) (x : Nat) (hx : x < C),
      let slot := numCells + y * C + x
      (finalEdge[slot]! = 0 ∧ ∀ S, isValidCompleteSolution R C grid.cells S → solEdgeBit grid S slot = false) ∨
      (finalEdge[slot]! = 1 ∧ ∀ S, isValidCompleteSolution R C grid.cells S → solEdgeBit grid S slot = true) ∨
      (finalEdge[slot]! = 2 ∧ AmbigEdge grid slot)) := by
  let R := grid.rows; let C := grid.cols; let numCells := R * C; let totalEdgeSlots := 2 * numCells
  let noBlocked := Array.replicate n false
  have hnb : ∀ v < n, noBlocked[v]! = false := by
    intro v hv; dsimp only [noBlocked]; rw [getElem!_pos _ _ (by simp [hv]), Array.getElem_replicate]
  obtain ⟨S_base, hS_base, hS_base_bits⟩ := pmToSol hpart hG matchOf hM
  have heven_all : Even ((Finset.range n).filter (fun v => noBlocked[v]! == false)).card :=
    even_unblocked_of_perfect hG.hvalid hM
  have hfev_slot_lt : ∀ i < fev.size, fev[i]!.1 < totalEdgeSlots := by
    intro i hi
    have hi' : i < fel.size := by rw [← hG.hfev_sz]; exact hi
    rw [hG.hfev_slot i hi']
    exact (hG.hge.free_uv_props i hi').1
  let markAmb (mAlt : Array Int) (amb0 : Array Bool) : Array Bool :=
    forIn (m := Id) (List.range' 0 fev.size) amb0 (fun j amb =>
      let (s2, u2, v2) := fev[j]!
      if !amb[s2]! then
        let off1 := matchOf[u2]! == (v2 : Int)
        let off2 := mAlt[u2]! == (v2 : Int)
        if off1 != off2 then pure (ForInStep.yield (amb.set! s2 true))
        else pure (ForInStep.yield amb)
      else pure (ForInStep.yield amb))
  have hmarkAmb_ok : ∀ (mAlt : Array Int) (amb0 : Array Bool),
      IsPerfectOnUnblocked n adj noBlocked (-1) (-1) mAlt →
      amb0.size = totalEdgeSlots →
      (∀ sl < totalEdgeSlots, amb0[sl]! = true → AmbigEdge grid sl) →
      (markAmb mAlt amb0).size = totalEdgeSlots ∧
      (∀ sl < totalEdgeSlots, (markAmb mAlt amb0)[sl]! = true → AmbigEdge grid sl) := by
    intro mAlt amb0 hmAlt hamb0_sz hamb0_ok
    obtain ⟨S_alt, hS_alt, hS_alt_bits⟩ := pmToSol hpart hG mAlt hmAlt
    let Im (k : Nat) (amb : Array Bool) : Prop :=
      amb.size = totalEdgeSlots ∧ ∀ sl < totalEdgeSlots, amb[sl]! = true → AmbigEdge grid sl
    let stepM : Nat → Array Bool → Id (ForInStep (Array Bool)) := fun j amb =>
      let (s2, u2, v2) := fev[j]!
      if !amb[s2]! then
        let off1 := matchOf[u2]! == (v2 : Int)
        let off2 := mAlt[u2]! == (v2 : Int)
        if off1 != off2 then pure (ForInStep.yield (amb.set! s2 true))
        else pure (ForInStep.yield amb)
      else pure (ForInStep.yield amb)
    have hm := forIn_range'_inv_or_done Im (fun _ => False) fev.size amb0 stepM
      ⟨hamb0_sz, hamb0_ok⟩
      (fun j hj amb ⟨hsz, hok⟩ => by
        dsimp only [stepM]
        by_cases hna : (!amb[fev[j]!.1]!) = true
        · simp only [hna, ↓reduceIte]
          by_cases hdiff : ((matchOf[fev[j]!.2.1]! == (fev[j]!.2.2 : Int)) !=
              (mAlt[fev[j]!.2.1]! == (fev[j]!.2.2 : Int))) = true
          · simp only [hdiff, ↓reduceIte]
            have hne_off : (matchOf[fev[j]!.2.1]! == (fev[j]!.2.2 : Int)) ≠
                (mAlt[fev[j]!.2.1]! == (fev[j]!.2.2 : Int)) := by simpa using hdiff
            have hs2_lt := hfev_slot_lt j hj
            refine ⟨by simp [Array.set!_eq_setIfInBounds, hsz], fun sl hsl htr => ?_⟩
            rw [array_getElem!_set! amb fev[j]!.1 sl true (by omega) (by omega)] at htr
            by_cases heq : fev[j]!.1 = sl
            · subst heq
              refine ⟨S_base, S_alt, hS_base, hS_alt, ?_⟩
              rw [hS_base_bits j hj, hS_alt_bits j hj]
              intro hnot; exact hne_off (by cases h1 : (matchOf[fev[j]!.2.1]! == (fev[j]!.2.2 : Int)) <;>
                cases h2 : (mAlt[fev[j]!.2.1]! == (fev[j]!.2.2 : Int)) <;> simp [h1, h2] at hnot ⊢)
            · rw [if_neg heq] at htr; exact hok sl hsl htr
          · simp only [Bool.eq_false_iff.mpr hdiff, Bool.false_eq_true, ↓reduceIte]
            exact ⟨hsz, hok⟩
        · simp only [Bool.eq_false_iff.mpr hna, Bool.false_eq_true, ↓reduceIte]
          exact ⟨hsz, hok⟩)
    rcases hm with hres | hfalse
    · exact hres
    · cases hfalse
  let I7 (k : Nat) (s : Array Bool × Array UInt8) : Prop :=
    let amb := s.1; let fe := s.2
    amb.size = totalEdgeSlots ∧ fe.size = totalEdgeSlots ∧
    (∀ sl < totalEdgeSlots, amb[sl]! = true → AmbigEdge grid sl) ∧
    (∀ sl < totalEdgeSlots, (∀ i < k, fev[i]!.1 ≠ sl) → fe[sl]! = es[sl]!) ∧
    (∀ i < k,
      let sl := fev[i]!.1
      (fe[sl]! = 0 ∧ ∀ S, isValidCompleteSolution R C grid.cells S → solEdgeBit grid S sl = false) ∨
      (fe[sl]! = 1 ∧ ∀ S, isValidCompleteSolution R C grid.cells S → solEdgeBit grid S sl = true) ∨
      (fe[sl]! = 2 ∧ AmbigEdge grid sl))
  let step7 : Nat → Array Bool × Array UInt8 → Id (ForInStep (Array Bool × Array UInt8)) := fun idx s =>
    let amb := s.1; let fe := s.2
    let (slot, eu, ev) := fev[idx]!
    if amb[slot]! then
      pure (ForInStep.yield (amb, fe.set! slot 2))
    else if matchOf[eu]! == (ev : Int) then
      let mTest := (matchOf.set! eu (-1)).set! ev (-1)
      match edmondsAugment n adj mTest eu noBlocked (eu : Int) (ev : Int) with
      | none => pure (ForInStep.yield (amb, fe.set! slot 0))
      | some mAlt =>
        let fe' := fe.set! slot 2
        let amb' := markAmb mAlt (amb.set! slot true)
        pure (ForInStep.yield (amb', fe'))
    else
      let mu := matchOf[eu]!.toNat
      let mv := matchOf[ev]!.toNat
      let mTest := (((matchOf.set! eu (ev : Int)).set! ev (eu : Int)).set! mu (-1)).set! mv (-1)
      let blk := (noBlocked.set! eu true).set! ev true
      match edmondsAugment n adj mTest mu blk with
      | none => pure (ForInStep.yield (amb, fe.set! slot 1))
      | some mAlt =>
        let fe' := fe.set! slot 2
        let amb' := markAmb mAlt (amb.set! slot true)
        pure (ForInStep.yield (amb', fe'))
  have h7 := forIn_range'_inv_or_done I7 (fun _ => False) fev.size
    (Array.replicate totalEdgeSlots false, es) step7
    (by
      refine ⟨by simp, hG.hge.hes_sz, ?_, ?_, ?_⟩
      · intro sl hsl h; dsimp only at h
        rw [getElem!_pos _ _ (by simp [hsl]), Array.getElem_replicate] at h; cases h
      · intro _ _ _; rfl
      · intro _ h; omega)
    (fun idx hidx s ⟨hamb_sz, hfe_sz, hamb_ok, hfe_untouch, hfe_done⟩ => by
      rcases s with ⟨amb, fe⟩
      dsimp only [step7] at hamb_sz hfe_sz hamb_ok hfe_untouch hfe_done ⊢
      set slot := fev[idx]!.1
      set eu := fev[idx]!.2.1
      set ev := fev[idx]!.2.2
      have hidx_fel : idx < fel.size := by rw [← hG.hfev_sz]; exact hidx
      have hslot_fel : slot = fel[idx]!.1 := hG.hfev_slot idx hidx_fel
      have hslot_lt : slot < totalEdgeSlots := hfev_slot_lt idx hidx
      have ⟨heu_lt, hev_lt, heuv_ne⟩ := hG.hfev_lt idx hidx
      have hslot_ne_prev : ∀ i < idx, fev[i]!.1 ≠ slot := by
        intro i hi heq
        have hi' : i < fel.size := by rw [← hG.hfev_sz]; omega
        have heq' : fel[i]!.1 = fel[idx]!.1 := by
          rw [← hG.hfev_slot i hi', ← hG.hfev_slot idx hidx_fel]; exact heq
        have := hG.hge.hfree_nodup i idx hi' hidx_fel heq'
        omega
      -- Helper to update fe at `slot` while keeping all i < idx intact
      have hfe_upd : ∀ (val : UInt8),
          (fe.set! slot val).size = totalEdgeSlots ∧
          (fe.set! slot val)[slot]! = val ∧
          (∀ sl < totalEdgeSlots, (∀ i < idx + 1, fev[i]!.1 ≠ sl) → (fe.set! slot val)[sl]! = es[sl]!) ∧
          (∀ i < idx, (fe.set! slot val)[fev[i]!.1]! = fe[fev[i]!.1]!) := by
        intro val
        refine ⟨by simp [Array.set!_eq_setIfInBounds, hfe_sz],
          by rw [array_getElem!_set! fe slot slot val (by omega) (by omega), if_pos rfl],
          fun sl hsl hne => by
            rw [array_getElem!_set! fe slot sl val (by omega) (by omega), if_neg (hne idx (by omega))]
            exact hfe_untouch sl hsl (fun i hi => hne i (by omega)),
          fun i hi => by
            rw [array_getElem!_set! fe slot fev[i]!.1 val (by omega) (by have := hfev_slot_lt i (by omega); omega),
              if_neg (Ne.symm (hslot_ne_prev i hi))]⟩
      by_cases hamb_s : amb[slot]! = true
      · simp only [hamb_s, ↓reduceIte]
        have ⟨hu1, hu2, hu3, hu4⟩ := hfe_upd 2
        refine ⟨hamb_sz, hu1, hamb_ok, hu3, fun i hi => ?_⟩
        dsimp only
        by_cases hlt : i < idx
        · rw [hu4 i hlt]; exact hfe_done i hlt
        · have hi_eq : i = idx := by omega
          subst i; right; right; exact ⟨hu2, hamb_ok slot hslot_lt hamb_s⟩
      · have hamb_f : amb[slot]! = false := Bool.eq_false_iff.mpr hamb_s
        simp only [hamb_f, Bool.false_eq_true, ↓reduceIte]
        by_cases hoff : (matchOf[eu]! == (ev : Int)) = true
        · simp only [hoff, ↓reduceIte]
          have hmeu : matchOf[eu]! = (ev : Int) := by simpa using hoff
          have hmev : matchOf[ev]! = (eu : Int) := by
            rcases hM.1.2 eu heu_lt (hnb eu heu_lt) with hneg | ⟨_, _, hbck⟩
            · exact absurd hneg (hM.2 eu heu_lt (hnb eu heu_lt))
            · rw [hmeu, Int.toNat_natCast] at hbck; exact hbck
          set mTest := (matchOf.set! eu (-1)).set! ev (-1)
          have hmT_sz : mTest.size = n := by
            dsimp only [mTest]; simp [Array.set!_eq_setIfInBounds, hM.1.1]
          have hmT_get : ∀ w < n, mTest[w]! = if w = ev ∨ w = eu then -1 else matchOf[w]! := by
            intro w hw
            dsimp only [mTest]
            rw [array_getElem!_set! _ ev w (-1) (by simp [Array.set!_eq_setIfInBounds, hM.1.1]; omega) (by simp [Array.set!_eq_setIfInBounds, hM.1.1]; omega)]
            by_cases hwv : ev = w
            · subst hwv; simp
            · rw [if_neg hwv, array_getElem!_set! matchOf eu w (-1) (by rw [hM.1.1]; omega) (by rw [hM.1.1]; omega)]
              by_cases hwu : eu = w
              · subst hwu; simp
              · rw [if_neg hwu]; simp [Ne.symm hwv, Ne.symm hwu]
          have hmT_match : IsMatching n adj noBlocked (eu : Int) (ev : Int) mTest := by
            refine ⟨hmT_sz, fun w hw hbw => ?_⟩
            rw [hmT_get w hw]
            by_cases hwe : w = ev ∨ w = eu
            · rw [if_pos hwe]; exact Or.inl rfl
            · rw [if_neg hwe]
              push_neg at hwe
              rcases hM.1.2 w hw hbw with hneg | ⟨hnn, hall, hbck⟩
              · exact Or.inl hneg
              · right
                have hmw_ne_ev : matchOf[w]!.toNat ≠ ev := fun h => by rw [h, hmev] at hbck; omega
                have hmw_ne_eu : matchOf[w]!.toNat ≠ eu := fun h => by rw [h, hmeu] at hbck; omega
                refine ⟨hnn, ⟨hall.1, hall.2.1, hall.2.2.1, hall.2.2.2.1, hall.2.2.2.2.1,
                  fun ⟨h1, _⟩ => hwe.2 (by omega), fun ⟨h1, _⟩ => hwe.1 (by omega)⟩, ?_⟩
                rw [hmT_get _ hall.2.1, if_neg (by tauto), hbck]
          have hspec := edmondsAugment_spec n adj mTest eu noBlocked (eu : Int) (ev : Int)
            hG.hvalid hmT_match heu_lt (hnb eu heu_lt) (by rw [hmT_get eu heu_lt, if_pos (Or.inr rfl)])
          cases hed : edmondsAugment n adj mTest eu noBlocked (eu : Int) (ev : Int) with
          | none =>
            rw [hed] at hspec
            have ⟨hu1, hu2, hu3, hu4⟩ := hfe_upd 0
            refine ⟨hamb_sz, hu1, hamb_ok, hu3, fun i hi => ?_⟩
            dsimp only
            by_cases hlt : i < idx
            · rw [hu4 i hlt]; exact hfe_done i hlt
            · have hi_eq : i = idx := by omega
              subst i; left
              refine ⟨hu2, fun S hS => ?_⟩
              by_contra hne_f
              have hbit_t : solEdgeBit grid S slot = true := Bool.eq_true_of_not_eq_false hne_f
              obtain ⟨M', hM', hM'_bits⟩ := solToPM hG S hS
              have hM'_ne : M'[eu]! ≠ (ev : Int) := by
                have := hM'_bits idx hidx
                rw [hbit_t] at this; simpa using this
              have hM'_forb : IsPerfectOnUnblocked n adj noBlocked (eu : Int) (ev : Int) M' := by
                refine ⟨⟨hM'.1.1, fun w hw hbw => ?_⟩, hM'.2⟩
                rcases hM'.1.2 w hw hbw with hneg | ⟨hnn, hall, hbck⟩
                · exact Or.inl hneg
                · right
                  refine ⟨hnn, ⟨hall.1, hall.2.1, hall.2.2.1, hall.2.2.2.1, hall.2.2.2.2.1, ?_, ?_⟩, hbck⟩
                  · rintro ⟨h1, h2⟩
                    have hw_eu : w = eu := by omega
                    have hm_ev : M'[w]!.toNat = ev := by omega
                    apply hM'_ne; rw [← hw_eu, ← Int.toNat_of_nonneg hnn, hm_ev]
                  · rintro ⟨h1, h2⟩
                    have hw_ev : w = ev := by omega
                    have hm_eu : M'[w]!.toNat = eu := by omega
                    rw [hm_eu, hw_ev] at hbck
                    exact hM'_ne hbck
              exact hspec ⟨M', hM'_forb⟩
          | some mAlt =>
            rw [hed] at hspec
            have hmAlt_perf_forb : IsPerfectOnUnblocked n adj noBlocked (eu : Int) (ev : Int) mAlt :=
              augResult_isPerfect_of_two_unmatched hG.hvalid heven_all hev_lt (hnb ev hev_lt)
                (fun u hu hbu hne1 hne2 => by
                  rw [hmT_get u hu, if_neg (by tauto)]
                  exact hM.2 u hu hbu) hspec
            have hmAlt_perf : IsPerfectOnUnblocked n adj noBlocked (-1) (-1) mAlt := by
              refine ⟨⟨hmAlt_perf_forb.1.1, fun w hw hbw => ?_⟩, hmAlt_perf_forb.2⟩
              rcases hmAlt_perf_forb.1.2 w hw hbw with hneg | ⟨hnn, hall, hbck⟩
              · exact Or.inl hneg
              · exact Or.inr ⟨hnn, ⟨hall.1, hall.2.1, hall.2.2.1, hall.2.2.2.1, hall.2.2.2.2.1, by omega, by omega⟩, hbck⟩
            have hmAlt_ne : mAlt[eu]! ≠ (ev : Int) := by
              rcases hmAlt_perf_forb.1.2 eu heu_lt (hnb eu heu_lt) with hneg | ⟨hnn, hall, _⟩
              · exact absurd hneg (hmAlt_perf_forb.2 eu heu_lt (hnb eu heu_lt))
              · intro heq; apply hall.2.2.2.2.2.1; exact ⟨rfl, by rw [heq, Int.toNat_natCast]⟩
            obtain ⟨S_alt, hS_alt, hS_alt_bits⟩ := pmToSol hpart hG mAlt hmAlt_perf
            have hamb_slot : AmbigEdge grid slot := by
              refine ⟨S_base, S_alt, hS_base, hS_alt, ?_⟩
              rw [hS_base_bits idx hidx, hS_alt_bits idx hidx]
              dsimp only [eu, ev] at hmeu hmAlt_ne
              simp [hmeu, beq_false_of_ne hmAlt_ne]
            have hamb1_ok : (amb.set! slot true).size = totalEdgeSlots ∧
                ∀ sl < totalEdgeSlots, (amb.set! slot true)[sl]! = true → AmbigEdge grid sl := by
              refine ⟨by simp [Array.set!_eq_setIfInBounds, hamb_sz], fun sl hsl htr => ?_⟩
              rw [array_getElem!_set! amb slot sl true (by omega) (by omega)] at htr
              by_cases heq : slot = sl
              · subst heq; exact hamb_slot
              · rw [if_neg heq] at htr; exact hamb_ok sl hsl htr
            have ⟨hamb'_sz, hamb'_ok⟩ := hmarkAmb_ok mAlt (amb.set! slot true) hmAlt_perf hamb1_ok.1 hamb1_ok.2
            have ⟨hu1, hu2, hu3, hu4⟩ := hfe_upd 2
            refine ⟨hamb'_sz, hu1, hamb'_ok, hu3, fun i hi => ?_⟩
            dsimp only
            by_cases hlt : i < idx
            · rw [hu4 i hlt]; exact hfe_done i hlt
            · have hi_eq : i = idx := by omega
              subst i; right; right; exact ⟨hu2, hamb_slot⟩
        · have hoff_f : (matchOf[eu]! == (ev : Int)) = false := Bool.eq_false_iff.mpr hoff
          have hmeu_ne : matchOf[eu]! ≠ (ev : Int) := fun h => by simp [h] at hoff_f
          simp only [hoff_f, Bool.false_eq_true, ↓reduceIte]
          -- Currently ON in matchOf: mu = matchOf[eu], mv = matchOf[ev]!
          have hmev_ne : matchOf[ev]! ≠ (eu : Int) := by
            intro heq
            rcases hM.1.2 ev hev_lt (hnb ev hev_lt) with hneg | ⟨_, _, hbck⟩
            · exact absurd hneg (hM.2 ev hev_lt (hnb ev hev_lt))
            · rw [heq, Int.toNat_natCast] at hbck; exact hmeu_ne hbck
          have ⟨hnn_eu, hall_eu, hbck_eu⟩ : 0 ≤ matchOf[eu]! ∧ Allowed n adj noBlocked (-1) (-1) eu matchOf[eu]!.toNat ∧
              matchOf[matchOf[eu]!.toNat]! = (eu : Int) := by
            rcases hM.1.2 eu heu_lt (hnb eu heu_lt) with hneg | h
            · exact absurd hneg (hM.2 eu heu_lt (hnb eu heu_lt))
            · exact h
          have ⟨hnn_ev, hall_ev, hbck_ev⟩ : 0 ≤ matchOf[ev]! ∧ Allowed n adj noBlocked (-1) (-1) ev matchOf[ev]!.toNat ∧
              matchOf[matchOf[ev]!.toNat]! = (ev : Int) := by
            rcases hM.1.2 ev hev_lt (hnb ev hev_lt) with hneg | h
            · exact absurd hneg (hM.2 ev hev_lt (hnb ev hev_lt))
            · exact h
          set mu := matchOf[eu]!.toNat
          set mv := matchOf[ev]!.toNat
          have hmu_lt : mu < n := hall_eu.2.1
          have hmv_lt : mv < n := hall_ev.2.1
          have hmu_ne_eu : mu ≠ eu := (hall_eu.ne hG.hvalid).symm
          have hmv_ne_ev : mv ≠ ev := (hall_ev.ne hG.hvalid).symm
          have hmu_ne_ev : mu ≠ ev := fun h => hmeu_ne (by dsimp only [mu] at h; rw [← Int.toNat_of_nonneg hnn_eu, h])
          have hmv_ne_eu : mv ≠ eu := fun h => hmev_ne (by dsimp only [mv] at h; rw [← Int.toNat_of_nonneg hnn_ev, h])
          have hmu_ne_mv : mu ≠ mv := fun h => by
            rw [h] at hbck_eu; have : (eu : Int) = (ev : Int) := hbck_eu.symm.trans hbck_ev; omega
          set blk := (noBlocked.set! eu true).set! ev true
          have hblk_sz : blk.size = n := by
            dsimp only [blk, noBlocked]; simp [Array.set!_eq_setIfInBounds]
          have hblk_get : ∀ w < n, blk[w]! = decide (w = eu ∨ w = ev) := by
            intro w hw
            dsimp only [blk]
            rw [array_getElem!_set! _ ev w true (by simp [noBlocked, Array.set!_eq_setIfInBounds]; omega) (by simp [noBlocked, Array.set!_eq_setIfInBounds]; omega)]
            by_cases hwv : ev = w
            · subst hwv; simp
            · rw [if_neg hwv, array_getElem!_set! noBlocked eu w true (by simp [noBlocked]; omega) (by simp [noBlocked]; omega)]
              by_cases hwu : eu = w
              · subst hwu; simp
              · rw [if_neg hwu, hnb w hw]; simp [Ne.symm hwv, Ne.symm hwu]
          have hblk_mu : blk[mu]! = false := by rw [hblk_get mu hmu_lt]; simp [hmu_ne_eu, hmu_ne_ev]
          have hblk_mv : blk[mv]! = false := by rw [hblk_get mv hmv_lt]; simp [hmv_ne_eu, hmv_ne_ev]
          have hblk_eu : blk[eu]! = true := by rw [hblk_get eu heu_lt]; simp
          have hblk_ev : blk[ev]! = true := by rw [hblk_get ev hev_lt]; simp
          have heven_blk : Even ((Finset.range n).filter (fun v => blk[v]! == false)).card := by
            let U0 := (Finset.range n).filter (fun v => noBlocked[v]! == false)
            let U1 := (Finset.range n).filter (fun v => blk[v]! == false)
            have hU1_eq : U1 = (U0.erase eu).erase ev := by
              ext w
              simp only [U1, U0, Finset.mem_erase, Finset.mem_filter, Finset.mem_range, beq_iff_eq]
              constructor
              · rintro ⟨hw, hbw⟩
                rw [hblk_get w hw] at hbw
                have hne : ¬(w = eu ∨ w = ev) := by simpa using hbw
                exact ⟨fun h => hne (Or.inr h), fun h => hne (Or.inl h), hw, hnb w hw⟩
              · rintro ⟨hne1, hne2, hw, _⟩
                exact ⟨hw, by rw [hblk_get w hw]; simp [hne1, hne2]⟩
            have heu_in : eu ∈ U0 := by simp [U0, hnb eu heu_lt]; exact heu_lt
            have hev_in : ev ∈ U0.erase eu := by simp [U0, hnb ev hev_lt]; exact ⟨heuv_ne.symm, hev_lt⟩
            have hc1 : U0.card = (U0.erase eu).card + 1 := (Finset.card_erase_add_one heu_in).symm
            have hc2 : (U0.erase eu).card = U1.card + 1 := by rw [hU1_eq]; exact (Finset.card_erase_add_one hev_in).symm
            rcases heven_all with ⟨k, hk⟩
            exact ⟨k - 1, by dsimp only [U0, U1] at hc1 hc2; omega⟩
          set mTest := (((matchOf.set! eu (ev : Int)).set! ev (eu : Int)).set! mu (-1)).set! mv (-1)
          have hmT_sz : mTest.size = n := by
            dsimp only [mTest]; simp [Array.set!_eq_setIfInBounds, hM.1.1]
          have hmT_get : ∀ w < n, mTest[w]! =
              if w = mv ∨ w = mu then -1 else if w = ev then (eu : Int) else if w = eu then (ev : Int) else matchOf[w]! := by
            intro w hw
            dsimp only [mTest]
            have hsz1 : (matchOf.set! eu (ev : Int)).size = n := by simp [Array.set!_eq_setIfInBounds, hM.1.1]
            have hsz2 : ((matchOf.set! eu (ev : Int)).set! ev (eu : Int)).size = n := by simp [Array.set!_eq_setIfInBounds, hM.1.1]
            have hsz3 : (((matchOf.set! eu (ev : Int)).set! ev (eu : Int)).set! mu (-1)).size = n := by simp [Array.set!_eq_setIfInBounds, hM.1.1]
            rw [array_getElem!_set! _ mv w (-1) (by omega) (by omega)]
            by_cases hwmv : mv = w
            · subst hwmv; simp
            · rw [if_neg hwmv, array_getElem!_set! _ mu w (-1) (by omega) (by omega)]
              by_cases hwmu : mu = w
              · subst hwmu; simp
              · rw [if_neg hwmu, if_neg (by intro h; rcases h with rfl | rfl; exact hwmv rfl; exact hwmu rfl)]
                rw [array_getElem!_set! _ ev w (eu : Int) (by omega) (by omega)]
                by_cases hwev : ev = w
                · subst hwev; simp
                · rw [if_neg hwev, if_neg (Ne.symm hwev), array_getElem!_set! matchOf eu w (ev : Int) (by rw [hM.1.1]; omega) (by rw [hM.1.1]; omega)]
                  by_cases hweu : w = eu <;> simp [hweu, eq_comm]
          have hmT_match : IsMatching n adj blk (-1) (-1) mTest := by
            refine ⟨hmT_sz, fun w hw hbw => ?_⟩
            rw [hblk_get w hw] at hbw
            have hne_e : w ≠ eu ∧ w ≠ ev := by
              have hne : ¬(w = eu ∨ w = ev) := by simpa using hbw
              exact ⟨fun h => hne (Or.inl h), fun h => hne (Or.inr h)⟩
            rw [hmT_get w hw]
            by_cases hwm : w = mv ∨ w = mu
            · rw [if_pos hwm]; exact Or.inl rfl
            · rw [if_neg hwm, if_neg hne_e.2, if_neg hne_e.1]
              have hwm1 : w ≠ mv := fun h => hwm (Or.inl h)
              have hwm2 : w ≠ mu := fun h => hwm (Or.inr h)
              rcases hM.1.2 w hw (hnb w hw) with hneg | ⟨hnn, hall, hbck⟩
              · exact Or.inl hneg
              · right
                have hmw_ne_eu : matchOf[w]!.toNat ≠ eu := fun h => by
                  rw [h] at hbck
                  have h1 : (mu : Int) = (w : Int) := by dsimp only [mu]; rw [Int.toNat_of_nonneg hnn_eu, hbck]
                  exact hwm2 (by omega)
                have hmw_ne_ev : matchOf[w]!.toNat ≠ ev := fun h => by
                  rw [h] at hbck
                  have h1 : (mv : Int) = (w : Int) := by dsimp only [mv]; rw [Int.toNat_of_nonneg hnn_ev, hbck]
                  exact hwm1 (by omega)
                have hmw_ne_mu : matchOf[w]!.toNat ≠ mu := fun h => by
                  rw [h, hbck_eu] at hbck; exact hne_e.1 (by omega)
                have hmw_ne_mv : matchOf[w]!.toNat ≠ mv := fun h => by
                  rw [h, hbck_ev] at hbck; exact hne_e.2 (by omega)
                have hmw_blk : blk[matchOf[w]!.toNat]! = false := by
                  rw [hblk_get _ hall.2.1]; simp [hmw_ne_eu, hmw_ne_ev]
                refine ⟨hnn, ⟨hall.1, hall.2.1, by rw [hblk_get w hw]; simp [hne_e.1, hne_e.2], hmw_blk,
                  hall.2.2.2.2.1, by omega, by omega⟩, ?_⟩
                rw [hmT_get _ hall.2.1, if_neg (fun h => h.elim hmw_ne_mv hmw_ne_mu), if_neg hmw_ne_ev, if_neg hmw_ne_eu, hbck]
          have hg_blk := hG.valid_with_blk blk hblk_sz
          have hspec := edmondsAugment_spec n adj mTest mu blk (-1) (-1)
            hg_blk hmT_match hmu_lt hblk_mu (by rw [hmT_get mu hmu_lt, if_pos (Or.inr rfl)])
          cases hed : edmondsAugment n adj mTest mu blk (-1) (-1) with
          | none =>
            rw [hed] at hspec
            have ⟨hu1, hu2, hu3, hu4⟩ := hfe_upd 1
            refine ⟨hamb_sz, hu1, hamb_ok, hu3, fun i hi => ?_⟩
            dsimp only
            by_cases hlt : i < idx
            · rw [hu4 i hlt]; exact hfe_done i hlt
            · have hi_eq : i = idx := by omega
              subst i; right; left
              refine ⟨hu2, fun S hS => ?_⟩
              by_contra hne_t
              have hbit_f : solEdgeBit grid S slot = false := Bool.eq_false_iff.mpr hne_t
              obtain ⟨M', hM', hM'_bits⟩ := solToPM hG S hS
              have hM'_eu : M'[eu]! = (ev : Int) := by
                have := hM'_bits idx hidx
                rw [hbit_f] at this; simpa using this
              have hM'_ev : M'[ev]! = (eu : Int) := by
                rcases hM'.1.2 eu heu_lt (hnb eu heu_lt) with hneg | ⟨_, _, hbck⟩
                · exact absurd hneg (hM'.2 eu heu_lt (hnb eu heu_lt))
                · rw [hM'_eu, Int.toNat_natCast] at hbck; exact hbck
              have hM'_blk : IsPerfectOnUnblocked n adj blk (-1) (-1) M' := by
                refine ⟨⟨hM'.1.1, fun w hw hbw => ?_⟩, fun w hw _ => hM'.2 w hw (hnb w hw)⟩
                rw [hblk_get w hw] at hbw
                have hne_e : w ≠ eu ∧ w ≠ ev := by
                  have hne : ¬(w = eu ∨ w = ev) := by simpa using hbw
                  exact ⟨fun h => hne (Or.inl h), fun h => hne (Or.inr h)⟩
                rcases hM'.1.2 w hw (hnb w hw) with hneg | ⟨hnn, hall, hbck⟩
                · exact Or.inl hneg
                · right
                  have hmw_ne_eu : M'[w]!.toNat ≠ eu := fun h => by rw [h, hM'_eu] at hbck; omega
                  have hmw_ne_ev : M'[w]!.toNat ≠ ev := fun h => by rw [h, hM'_ev] at hbck; omega
                  exact ⟨hnn, ⟨hall.1, hall.2.1, by rw [hblk_get w hw]; simp [hne_e.1, hne_e.2],
                    by rw [hblk_get _ hall.2.1]; simp [hmw_ne_eu, hmw_ne_ev],
                    hall.2.2.2.2.1, by omega, by omega⟩, hbck⟩
              exact hspec ⟨M', hM'_blk⟩
          | some mAlt =>
            rw [hed] at hspec
            have hmAlt_perf_blk : IsPerfectOnUnblocked n adj blk (-1) (-1) mAlt :=
              augResult_isPerfect_of_two_unmatched hg_blk heven_blk hmv_lt hblk_mv
                (fun u hu hbu hne1 hne2 => by
                  rw [hblk_get u hu] at hbu
                  have hne_e : u ≠ eu ∧ u ≠ ev := by
                    have hne : ¬(u = eu ∨ u = ev) := by simpa using hbu
                    exact ⟨fun h => hne (Or.inl h), fun h => hne (Or.inr h)⟩
                  rw [hmT_get u hu, if_neg (fun h => h.elim hne2 hne1), if_neg hne_e.2, if_neg hne_e.1]
                  exact hM.2 u hu (hnb u hu)) hspec
            have hmAlt_eu : mAlt[eu]! = (ev : Int) := by
              rw [hspec.2.2.2 eu heu_lt hblk_eu, hmT_get eu heu_lt,
                if_neg (fun h => h.elim hmv_ne_eu.symm hmu_ne_eu.symm), if_neg heuv_ne, if_pos rfl]
            have hmAlt_ev : mAlt[ev]! = (eu : Int) := by
              rw [hspec.2.2.2 ev hev_lt hblk_ev, hmT_get ev hev_lt,
                if_neg (fun h => h.elim hmv_ne_ev.symm hmu_ne_ev.symm), if_pos rfl]
            have hev_in_eu : ev ∈ adj[eu]! := (hG.hadj_iff eu heu_lt ev hev_lt).mpr ⟨idx, hidx, Or.inl ⟨rfl, rfl⟩⟩
            have heu_in_ev : eu ∈ adj[ev]! := (hG.hadj_iff ev hev_lt eu heu_lt).mpr ⟨idx, hidx, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
            have hmAlt_perf : IsPerfectOnUnblocked n adj noBlocked (-1) (-1) mAlt := by
              refine ⟨⟨hmAlt_perf_blk.1.1, fun w hw hbw => ?_⟩, fun w hw _ => ?_⟩
              · by_cases hweu : w = eu
                · subst hweu; right; rw [hmAlt_eu, Int.toNat_natCast]
                  exact ⟨by omega, ⟨heu_lt, hev_lt, hnb eu heu_lt, hnb ev hev_lt, hev_in_eu, by omega, by omega⟩, hmAlt_ev⟩
                · by_cases hwev : w = ev
                  · subst hwev; right; rw [hmAlt_ev, Int.toNat_natCast]
                    exact ⟨by omega, ⟨hev_lt, heu_lt, hnb ev hev_lt, hnb eu heu_lt, heu_in_ev, by omega, by omega⟩, hmAlt_eu⟩
                  · have hbw' : blk[w]! = false := by rw [hblk_get w hw]; simp [hweu, hwev]
                    rcases hmAlt_perf_blk.1.2 w hw hbw' with hneg | ⟨hnn, hall, hbck⟩
                    · exact Or.inl hneg
                    · exact Or.inr ⟨hnn, ⟨hall.1, hall.2.1, hnb w hw, hnb _ hall.2.1, hall.2.2.2.2.1, by omega, by omega⟩, hbck⟩
              · by_cases hweu : w = eu
                · subst hweu; rw [hmAlt_eu]; omega
                · by_cases hwev : w = ev
                  · subst hwev; rw [hmAlt_ev]; omega
                  · exact hmAlt_perf_blk.2 w hw (by rw [hblk_get w hw]; simp [hweu, hwev])
            obtain ⟨S_alt, hS_alt, hS_alt_bits⟩ := pmToSol hpart hG mAlt hmAlt_perf
            have hamb_slot : AmbigEdge grid slot := by
              refine ⟨S_base, S_alt, hS_base, hS_alt, ?_⟩
              rw [hS_base_bits idx hidx, hS_alt_bits idx hidx]
              dsimp only [eu, ev] at hmeu_ne hmAlt_eu
              simp [beq_false_of_ne hmeu_ne, hmAlt_eu]
            have hamb1_ok : (amb.set! slot true).size = totalEdgeSlots ∧
                ∀ sl < totalEdgeSlots, (amb.set! slot true)[sl]! = true → AmbigEdge grid sl := by
              refine ⟨by simp [Array.set!_eq_setIfInBounds, hamb_sz], fun sl hsl htr => ?_⟩
              rw [array_getElem!_set! amb slot sl true (by omega) (by omega)] at htr
              by_cases heq : slot = sl
              · subst heq; exact hamb_slot
              · rw [if_neg heq] at htr; exact hamb_ok sl hsl htr
            have ⟨hamb'_sz, hamb'_ok⟩ := hmarkAmb_ok mAlt (amb.set! slot true) hmAlt_perf hamb1_ok.1 hamb1_ok.2
            have ⟨hu1, hu2, hu3, hu4⟩ := hfe_upd 2
            refine ⟨hamb'_sz, hu1, hamb'_ok, hu3, fun i hi => ?_⟩
            dsimp only
            by_cases hlt : i < idx
            · rw [hu4 i hlt]; exact hfe_done i hlt
            · have hi_eq : i = idx := by omega
              subst i; right; right; exact ⟨hu2, hamb_slot⟩)
  rcases h7 with ⟨_, hfe_sz, _, hfe_untouch, hfe_done⟩ | hfalse
  · have ⟨hval_h, hval_v⟩ := hG.hge.edgeState_vals
    refine ⟨hfe_sz, ?_, ?_⟩
    · intro y hy x hx hx1
      have hslot_lt : y * C + x < totalEdgeSlots := by dsimp only [totalEdgeSlots, numCells]; nlinarith
      rcases hval_h y hy x hx hx1 with h0 | h1 | h2
      · left
        have hne : ∀ i < fev.size, fev[i]!.1 ≠ y * C + x := by
          intro i hi heq
          have hi' : i < fel.size := by rw [← hG.hfev_sz]; exact hi
          have h2' := (hG.hge.hfree_valid i hi').1
          rw [← hG.hfev_slot i hi', heq, h0] at h2'; exact absurd h2' (by decide)
        rw [hfe_untouch _ hslot_lt hne, h0]
        exact ⟨rfl, fun S hS => (hG.hge.edge_forced_complete S hS).1 y hy x hx hx1 |>.1 h0⟩
      · right; left
        have hne : ∀ i < fev.size, fev[i]!.1 ≠ y * C + x := by
          intro i hi heq
          have hi' : i < fel.size := by rw [← hG.hfev_sz]; exact hi
          have h2' := (hG.hge.hfree_valid i hi').1
          rw [← hG.hfev_slot i hi', heq, h1] at h2'; exact absurd h2' (by decide)
        rw [hfe_untouch _ hslot_lt hne, h1]
        exact ⟨rfl, fun S hS => (hG.hge.edge_forced_complete S hS).1 y hy x hx hx1 |>.2 h1⟩
      · obtain ⟨i, hi, hieq⟩ := hG.hge.hfree_cov_hor y hy x hx hx1 h2
        have hhi : i < fev.size := by rw [hG.hfev_sz]; exact hi
        have hsl : fev[i]!.1 = y * C + x := by rw [hG.hfev_slot i hi, hieq]
        have hd := hfe_done i hhi
        rw [hsl] at hd; exact hd
    · intro y hy hy1 x hx
      have hslot_lt : numCells + y * C + x < totalEdgeSlots := by dsimp only [totalEdgeSlots, numCells]; nlinarith
      rcases hval_v y hy hy1 x hx with h0 | h1 | h2
      · left
        have hne : ∀ i < fev.size, fev[i]!.1 ≠ numCells + y * C + x := by
          intro i hi heq
          have hi' : i < fel.size := by rw [← hG.hfev_sz]; exact hi
          have h2' := (hG.hge.hfree_valid i hi').1
          rw [← hG.hfev_slot i hi', heq, h0] at h2'; exact absurd h2' (by decide)
        rw [hfe_untouch _ hslot_lt hne, h0]
        exact ⟨rfl, fun S hS => (hG.hge.edge_forced_complete S hS).2 y hy hy1 x hx |>.1 h0⟩
      · right; left
        have hne : ∀ i < fev.size, fev[i]!.1 ≠ numCells + y * C + x := by
          intro i hi heq
          have hi' : i < fel.size := by rw [← hG.hfev_sz]; exact hi
          have h2' := (hG.hge.hfree_valid i hi').1
          rw [← hG.hfev_slot i hi', heq, h1] at h2'; exact absurd h2' (by decide)
        rw [hfe_untouch _ hslot_lt hne, h1]
        exact ⟨rfl, fun S hS => (hG.hge.edge_forced_complete S hS).2 y hy hy1 x hx |>.2 h1⟩
      · obtain ⟨i, hi, hieq⟩ := hG.hge.hfree_cov_ver y hy hy1 x hx h2
        have hhi : i < fev.size := by rw [hG.hfev_sz]; exact hi
        have hsl : fev[i]!.1 = numCells + y * C + x := by rw [hG.hfev_slot i hi, hieq]
        have hd := hfe_done i hhi
        rw [hsl] at hd; exact hd
  · cases hfalse

private def traceCellFinEquiv : TraceCell ≃ Fin 8 where
  toFun
    | .obstruction => 0 | .damaged => 1 | .vertical => 2 | .horizontal => 3
    | .down_and_right => 4 | .down_and_left => 5 | .up_and_right => 6 | .up_and_left => 7
  invFun
    | 0 => .obstruction | 1 => .damaged | 2 => .vertical | 3 => .horizontal
    | 4 => .down_and_right | 5 => .down_and_left | 6 => .up_and_right | 7 => .up_and_left
  left_inv c := by cases c <;> rfl
  right_inv i := by
    match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ => rfl

private lemma matrix_set_eq_of_natCard_eq (R C : Nat)
    (s t : Set (Matrix (Fin R) (Fin C) TraceCell)) (hsub : s ⊆ t)
    (hcard : Nat.card s = Nat.card t) : s = t := by
  have : Finite TraceCell := Finite.of_equiv (Fin 8) traceCellFinEquiv.symm
  have : Finite (Matrix (Fin R) (Fin C) TraceCell) := inferInstanceAs (Finite (Fin R → Fin C → TraceCell))
  have hs : s.Finite := Set.toFinite s
  have ht : t.Finite := Set.toFinite t
  have hfs : hs.toFinset ⊆ ht.toFinset := by
    intro x hx; rw [Set.Finite.mem_toFinset] at hx ⊢; exact hsub hx
  have hc : hs.toFinset.card = ht.toFinset.card := by
    have h1 : hs.toFinset.card = Nat.card s := by
      have : Fintype s := hs.fintype
      rw [Nat.card_eq_fintype_card, ← Set.Finite.card_toFinset hs]
    have h2 : ht.toFinset.card = Nat.card t := by
      have : Fintype t := ht.fintype
      rw [Nat.card_eq_fintype_card, ← Set.Finite.card_toFinset ht]
    omega
  have heq : hs.toFinset = ht.toFinset := Finset.eq_of_subset_of_card_le hfs hc.ge
  ext x
  have := congrArg (x ∈ ·) heq
  simpa [Set.Finite.mem_toFinset] using this

private lemma solvePart1_phase8_spec (grid : Grid)
    (hpart : isValidPartialSolution grid.rows grid.cols grid.cells grid.cells)
    (S0 : Matrix (Fin grid.rows) (Fin grid.cols) TraceCell)
    (hS0 : isValidCompleteSolution grid.rows grid.cols grid.cells S0)
    (finalEdge : Array UInt8)
    (hhor : ∀ (y : Nat) (hy : y < grid.rows) (x : Nat) (hx : x < grid.cols) (hx1 : x + 1 < grid.cols),
      let slot := y * grid.cols + x
      (finalEdge[slot]! = 0 ∧ ∀ S, isValidCompleteSolution grid.rows grid.cols grid.cells S → solEdgeBit grid S slot = false) ∨
      (finalEdge[slot]! = 1 ∧ ∀ S, isValidCompleteSolution grid.rows grid.cols grid.cells S → solEdgeBit grid S slot = true) ∨
      (finalEdge[slot]! = 2 ∧ AmbigEdge grid slot))
    (hver : ∀ (y : Nat) (hy : y < grid.rows) (hy1 : y + 1 < grid.rows) (x : Nat) (hx : x < grid.cols),
      let slot := grid.rows * grid.cols + y * grid.cols + x
      (finalEdge[slot]! = 0 ∧ ∀ S, isValidCompleteSolution grid.rows grid.cols grid.cells S → solEdgeBit grid S slot = false) ∨
      (finalEdge[slot]! = 1 ∧ ∀ S, isValidCompleteSolution grid.rows grid.cols grid.cells S → solEdgeBit grid S slot = true) ∨
      (finalEdge[slot]! = 2 ∧ AmbigEdge grid slot)) :
    let R := grid.rows; let C := grid.cols; let numCells := R * C
    let totalCost : Nat :=
      forIn (m := Id) (List.range' 0 R) 0 (fun y tc =>
        let tc' := forIn (m := Id) (List.range' 0 C) tc (fun x t =>
          if hy : y < R then if hx : x < C then
            let orig := grid.cells ⟨y, hy⟩ ⟨x, hx⟩
            let cell :=
              if orig == .damaged then
                let sUp    : UInt8 := if y > 0     then finalEdge[numCells + (y - 1) * C + x]! else 0
                let sDown  : UInt8 := if y + 1 < R then finalEdge[numCells + y * C + x]!       else 0
                let sLeft  : UInt8 := if x > 0     then finalEdge[y * C + (x - 1)]!            else 0
                let sRight : UInt8 := if x + 1 < C then finalEdge[y * C + x]!                  else 0
                if sUp != 2 && sDown != 2 && sLeft != 2 && sRight != 2 then
                  pipeFromDirs (sUp == 1) (sDown == 1) (sLeft == 1) (sRight == 1)
                else .damaged
              else orig
            pure (ForInStep.yield (t + (1 + y + 1000 * x) * cellWeight cell))
          else pure (ForInStep.yield t)
          else pure (ForInStep.yield t))
        pure (ForInStep.yield tc'))
    specPart1 grid totalCost := by
  let R := grid.rows; let C := grid.cols; let numCells := R * C
  let sol : Matrix (Fin R) (Fin C) TraceCell := fun y x =>
    let orig := grid.cells y x
    if orig == .damaged then
      let sUp    : UInt8 := if y.val > 0     then finalEdge[numCells + (y.val - 1) * C + x.val]! else 0
      let sDown  : UInt8 := if y.val + 1 < R then finalEdge[numCells + y.val * C + x.val]!       else 0
      let sLeft  : UInt8 := if x.val > 0     then finalEdge[y.val * C + (x.val - 1)]!            else 0
      let sRight : UInt8 := if x.val + 1 < C then finalEdge[y.val * C + x.val]!                  else 0
      if sUp != 2 && sDown != 2 && sLeft != 2 && sRight != 2 then
        pipeFromDirs (sUp == 1) (sDown == 1) (sLeft == 1) (sRight == 1)
      else .damaged
    else orig
  -- Helper: when a damaged cell has all 4 incident finalEdge values ≠ 2, pipeFromDirs equals S y x
  have hpipe_eq_S : ∀ (S : Matrix (Fin R) (Fin C) TraceCell),
      isValidCompleteSolution R C grid.cells S →
      ∀ (y : Fin R) (x : Fin C), grid.cells y x = .damaged →
      let sUp : UInt8 := if y.val > 0 then finalEdge[numCells + (y.val - 1) * C + x.val]! else 0
      let sDn : UInt8 := if y.val + 1 < R then finalEdge[numCells + y.val * C + x.val]! else 0
      let sLt : UInt8 := if x.val > 0 then finalEdge[y.val * C + (x.val - 1)]! else 0
      let sRt : UInt8 := if x.val + 1 < C then finalEdge[y.val * C + x.val]! else 0
      sUp ≠ 2 → sDn ≠ 2 → sLt ≠ 2 → sRt ≠ 2 →
      S y x = pipeFromDirs (sUp == 1) (sDn == 1) (sLt == 1) (sRt == 1) := by
    intro S hS y x hdam sUp sDn sLt sRt hneU hneD hneL hneR
    have ⟨hcell, hbdy, hhorS, hverS⟩ := (isValidCompleteSolution_iff _ _ _ _).mp hS
    have hup : (sUp == 1) = cellDirOn (S y x) .up := by
      dsimp only [sUp]
      by_cases hyp : y.val > 0
      · simp only [hyp, ↓reduceIte]
        have hbit : solEdgeBit grid S (numCells + (y.val - 1) * C + x.val) = cellDirOn (S y x) .up := by
          rw [solEdgeBit_ver grid S (y.val - 1) x.val (by omega) x.isLt]
          have heq := hverS (y.val - 1) (by omega) (by omega) x
          have hfin : (⟨y.val - 1 + 1, by omega⟩ : Fin R) = y := Fin.ext (by dsimp; omega)
          rw [hfin] at heq; exact heq
        rcases hver (y.val - 1) (by omega) (by omega) x.val x.isLt with ⟨h0, hf⟩ | ⟨h1, ht⟩ | ⟨h2, _⟩
        · have hbf := hf S hS; rw [hbit] at hbf; rw [h0, hbf]; rfl
        · have hbt := ht S hS; rw [hbit] at hbt; rw [h1, hbt]; rfl
        · exfalso; apply hneU; dsimp only [sUp]; simp only [hyp, ↓reduceIte]; exact h2
      · simp only [hyp, ↓reduceIte]
        rw [(hbdy y x).1 (by omega)]; rfl
    have hdn : (sDn == 1) = cellDirOn (S y x) .down := by
      dsimp only [sDn]
      by_cases hy1 : y.val + 1 < R
      · simp only [hy1, ↓reduceIte]
        have hbit : solEdgeBit grid S (numCells + y.val * C + x.val) = cellDirOn (S y x) .down :=
          solEdgeBit_ver grid S y.val x.val y.isLt x.isLt
        rcases hver y.val y.isLt hy1 x.val x.isLt with ⟨h0, hf⟩ | ⟨h1, ht⟩ | ⟨h2, _⟩
        · have hbf := hf S hS; rw [hbit] at hbf; rw [h0, hbf]; rfl
        · have hbt := ht S hS; rw [hbit] at hbt; rw [h1, hbt]; rfl
        · exfalso; apply hneD; dsimp only [sDn]; simp only [hy1, ↓reduceIte]; exact h2
      · simp only [hy1, ↓reduceIte]
        rw [(hbdy y x).2.1 (by omega)]; rfl
    have hlt : (sLt == 1) = cellDirOn (S y x) .left := by
      dsimp only [sLt]
      by_cases hxp : x.val > 0
      · simp only [hxp, ↓reduceIte]
        have hbit : solEdgeBit grid S (y.val * C + (x.val - 1)) = cellDirOn (S y x) .left := by
          rw [solEdgeBit_hor grid S y.val (x.val - 1) y.isLt (by omega)]
          have heq := hhorS y (x.val - 1) (by omega) (by omega)
          have hfin : (⟨x.val - 1 + 1, by omega⟩ : Fin C) = x := Fin.ext (by dsimp; omega)
          rw [hfin] at heq; exact heq
        rcases hhor y.val y.isLt (x.val - 1) (by omega) (by omega) with ⟨h0, hf⟩ | ⟨h1, ht⟩ | ⟨h2, _⟩
        · have hbf := hf S hS; rw [hbit] at hbf; rw [h0, hbf]; rfl
        · have hbt := ht S hS; rw [hbit] at hbt; rw [h1, hbt]; rfl
        · exfalso; apply hneL; dsimp only [sLt]; simp only [hxp, ↓reduceIte]; exact h2
      · simp only [hxp, ↓reduceIte]
        rw [(hbdy y x).2.2.1 (by omega)]; rfl
    have hrt : (sRt == 1) = cellDirOn (S y x) .right := by
      dsimp only [sRt]
      by_cases hx1 : x.val + 1 < C
      · simp only [hx1, ↓reduceIte]
        have hbit : solEdgeBit grid S (y.val * C + x.val) = cellDirOn (S y x) .right :=
          solEdgeBit_hor grid S y.val x.val y.isLt x.isLt
        rcases hhor y.val y.isLt x.val x.isLt hx1 with ⟨h0, hf⟩ | ⟨h1, ht⟩ | ⟨h2, _⟩
        · have hbf := hf S hS; rw [hbit] at hbf; rw [h0, hbf]; rfl
        · have hbt := ht S hS; rw [hbit] at hbt; rw [h1, hbt]; rfl
        · exfalso; apply hneR; dsimp only [sRt]; simp only [hx1, ↓reduceIte]; exact h2
      · simp only [hx1, ↓reduceIte]
        rw [(hbdy y x).2.2.2 (by omega)]; rfl
    rw [hup, hdn, hlt, hrt]
    have ⟨hnd, hno⟩ := hcell y x
    rw [hdam] at hno
    exact (cell_deg_two_of_pipe (S y x) hnd hno).2.symm
  -- Key property 1: For EVERY complete solution S, if sol y x ≠ .damaged then S y x = sol y x!
  have hsol_agree : ∀ (S : Matrix (Fin R) (Fin C) TraceCell),
      isValidCompleteSolution R C grid.cells S →
      ∀ (y : Fin R) (x : Fin C), sol y x ≠ .damaged → S y x = sol y x := by
    intro S hS y x hne
    have ⟨hcell, _, _, _⟩ := (isValidCompleteSolution_iff _ _ _ _).mp hS
    dsimp only [sol] at hne ⊢
    by_cases hdam : grid.cells y x = .damaged
    · simp only [hdam, beq_self_eq_true, ↓reduceIte] at hne ⊢
      set sUp : UInt8 := if y.val > 0 then finalEdge[numCells + (y.val - 1) * C + x.val]! else 0
      set sDn : UInt8 := if y.val + 1 < R then finalEdge[numCells + y.val * C + x.val]! else 0
      set sLt : UInt8 := if x.val > 0 then finalEdge[y.val * C + (x.val - 1)]! else 0
      set sRt : UInt8 := if x.val + 1 < C then finalEdge[y.val * C + x.val]! else 0
      have hall : (sUp != 2 && sDn != 2 && sLt != 2 && sRt != 2) = true := by
        by_contra hf; simp [Bool.eq_false_iff.mpr hf] at hne
      simp only [hall, ↓reduceIte]
      have hne2 : sUp ≠ 2 ∧ sDn ≠ 2 ∧ sLt ≠ 2 ∧ sRt ≠ 2 := by
        simp only [Bool.and_eq_true, bne_iff_ne] at hall; exact ⟨hall.1.1.1, hall.1.1.2, hall.1.2, hall.2⟩
      exact hpipe_eq_S S hS y x hdam hne2.1 hne2.2.1 hne2.2.2.1 hne2.2.2.2
    · have hf : (grid.cells y x == .damaged) = false := beq_false_of_ne hdam
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      have h2 := (hcell y x).2
      cases hc : grid.cells y x <;> rw [hc] at h2 hdam <;> first | exact absurd rfl hdam | exact h2
  -- Key property 2: If sol y x = .damaged, then there exist S1, S2 with S1 y x ≠ S2 y x!
  have hsol_ambig : ∀ (y : Fin R) (x : Fin C), sol y x = .damaged →
      ∃ S1 S2 : Matrix (Fin R) (Fin C) TraceCell,
        isValidCompleteSolution R C grid.cells S1 ∧
        isValidCompleteSolution R C grid.cells S2 ∧
        S1 y x ≠ S2 y x := by
    intro y x hdam_s
    have hdam_g : grid.cells y x = .damaged := by
      by_contra hne
      have hf : (grid.cells y x == .damaged) = false := beq_false_of_ne hne
      dsimp only [sol] at hdam_s; rw [if_neg (by simp [hf])] at hdam_s; exact hne hdam_s
    dsimp only [sol] at hdam_s
    simp only [hdam_g, beq_self_eq_true, ↓reduceIte] at hdam_s
    set sUp : UInt8 := if y.val > 0 then finalEdge[numCells + (y.val - 1) * C + x.val]! else 0
    set sDn : UInt8 := if y.val + 1 < R then finalEdge[numCells + y.val * C + x.val]! else 0
    set sLt : UInt8 := if x.val > 0 then finalEdge[y.val * C + (x.val - 1)]! else 0
    set sRt : UInt8 := if x.val + 1 < C then finalEdge[y.val * C + x.val]! else 0
    have hex2 : sUp = 2 ∨ sDn = 2 ∨ sLt = 2 ∨ sRt = 2 := by
      by_contra hno
      push_neg at hno
      have hall : (sUp != 2 && sDn != 2 && sLt != 2 && sRt != 2) = true := by
        simp [Bool.and_eq_true, bne_iff_ne, hno]
      rw [if_pos hall] at hdam_s
      have h0_eq := hpipe_eq_S S0 hS0 y x hdam_g hno.1 hno.2.1 hno.2.2.1 hno.2.2.2
      have h0_nd := (((isValidCompleteSolution_iff _ _ _ _).mp hS0).1 y x).1
      exact h0_nd (h0_eq.trans hdam_s)
    rcases hex2 with h2 | h2 | h2 | h2
    · have hyp : y.val > 0 := by by_contra h0; dsimp only [sUp] at h2; rw [if_neg h0] at h2; exact absurd h2 (by decide)
      dsimp only [sUp] at h2; rw [if_pos hyp] at h2
      rcases hver (y.val - 1) (by omega) (by omega) x.val x.isLt with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨_, S1, S2, hS1, hS2, hdiff⟩
      · rw [h0] at h2; exact absurd h2 (by decide)
      · rw [h1] at h2; exact absurd h2 (by decide)
      · refine ⟨S1, S2, hS1, hS2, fun heq => hdiff ?_⟩
        rw [solEdgeBit_ver grid S1 (y.val - 1) x.val (by omega) x.isLt,
          solEdgeBit_ver grid S2 (y.val - 1) x.val (by omega) x.isLt]
        have h1 := ((isValidCompleteSolution_iff _ _ _ _).mp hS1).2.2.2 (y.val - 1) (by omega) (by omega) x
        have h2 := ((isValidCompleteSolution_iff _ _ _ _).mp hS2).2.2.2 (y.val - 1) (by omega) (by omega) x
        have hfin : (⟨y.val - 1 + 1, by omega⟩ : Fin R) = y := Fin.ext (by dsimp; omega)
        rw [hfin] at h1 h2; rw [h1, h2, heq]
    · have hy1 : y.val + 1 < R := by by_contra h0; dsimp only [sDn] at h2; rw [if_neg h0] at h2; exact absurd h2 (by decide)
      dsimp only [sDn] at h2; rw [if_pos hy1] at h2
      rcases hver y.val y.isLt hy1 x.val x.isLt with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨_, S1, S2, hS1, hS2, hdiff⟩
      · rw [h0] at h2; exact absurd h2 (by decide)
      · rw [h1] at h2; exact absurd h2 (by decide)
      · refine ⟨S1, S2, hS1, hS2, fun heq => hdiff ?_⟩
        rw [solEdgeBit_ver grid S1 y.val x.val y.isLt x.isLt,
          solEdgeBit_ver grid S2 y.val x.val y.isLt x.isLt, heq]
    · have hxp : x.val > 0 := by by_contra h0; dsimp only [sLt] at h2; rw [if_neg h0] at h2; exact absurd h2 (by decide)
      dsimp only [sLt] at h2; rw [if_pos hxp] at h2
      rcases hhor y.val y.isLt (x.val - 1) (by omega) (by omega) with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨_, S1, S2, hS1, hS2, hdiff⟩
      · rw [h0] at h2; exact absurd h2 (by decide)
      · rw [h1] at h2; exact absurd h2 (by decide)
      · refine ⟨S1, S2, hS1, hS2, fun heq => hdiff ?_⟩
        rw [solEdgeBit_hor grid S1 y.val (x.val - 1) y.isLt (by omega),
          solEdgeBit_hor grid S2 y.val (x.val - 1) y.isLt (by omega)]
        have h1 := ((isValidCompleteSolution_iff _ _ _ _).mp hS1).2.2.1 y (x.val - 1) (by omega) (by omega)
        have h2 := ((isValidCompleteSolution_iff _ _ _ _).mp hS2).2.2.1 y (x.val - 1) (by omega) (by omega)
        have hfin : (⟨x.val - 1 + 1, by omega⟩ : Fin C) = x := Fin.ext (by dsimp; omega)
        rw [hfin] at h1 h2; rw [h1, h2, heq]
    · have hx1 : x.val + 1 < C := by by_contra h0; dsimp only [sRt] at h2; rw [if_neg h0] at h2; exact absurd h2 (by decide)
      dsimp only [sRt] at h2; rw [if_pos hx1] at h2
      rcases hhor y.val y.isLt x.val x.isLt hx1 with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨_, S1, S2, hS1, hS2, hdiff⟩
      · rw [h0] at h2; exact absurd h2 (by decide)
      · rw [h1] at h2; exact absurd h2 (by decide)
      · refine ⟨S1, S2, hS1, hS2, fun heq => hdiff ?_⟩
        rw [solEdgeBit_hor grid S1 y.val x.val y.isLt x.isLt,
          solEdgeBit_hor grid S2 y.val x.val y.isLt x.isLt, heq]
  -- Now prove all 4 clauses of `specPart1` with witness `sol`!
  refine ⟨sol, ?_, ?_, ?_, ?_⟩
  · -- Clause 1: isValidPartialSolution R C grid.cells sol
    intro x y
    constructor
    · by_cases hdam : grid.cells y x = .damaged
      · rw [hdam]
        by_cases hsd : sol y x = .damaged
        · rw [hsd]; decide
        · rw [← hsol_agree S0 hS0 y x hsd]
          have := (hS0 x y).1; rw [hdam] at this; exact this
      · have hse : sol y x = grid.cells y x := by
          dsimp only [sol]; rw [if_neg (by simp [beq_false_of_ne hdam])]
        rw [hse]
        cases hc : grid.cells y x <;> simp [hc] at hdam ⊢
    · by_cases hsd : sol y x = .damaged
      · rw [hsd]
      · have heq0 : sol y x = S0 y x := (hsol_agree S0 hS0 y x hsd).symm
        have h2 := (hS0 x y).2
        have hup_mono : isUpValid R C false x y S0 → isUpValid R C true x y sol := by
          rintro ⟨hgt, hm⟩; refine ⟨hgt, ?_⟩
          by_cases hd : sol (y - 1) x = .damaged
          · rw [hd]
          · rw [← hsol_agree S0 hS0 (y - 1) x hd]
            cases hc : S0 (y - 1) x <;> rw [hc] at hm <;> simp at hm ⊢
        have hdn_mono : isDownValid R C false x y S0 → isDownValid R C true x y sol := by
          rintro ⟨hlt, hm⟩; refine ⟨hlt, ?_⟩
          by_cases hd : sol (y + 1) x = .damaged
          · rw [hd]
          · rw [← hsol_agree S0 hS0 (y + 1) x hd]
            cases hc : S0 (y + 1) x <;> rw [hc] at hm <;> simp at hm ⊢
        have hlt_mono : isLeftValid R C false x y S0 → isLeftValid R C true x y sol := by
          rintro ⟨hgt, hm⟩; refine ⟨hgt, ?_⟩
          by_cases hd : sol y (x - 1) = .damaged
          · rw [hd]
          · rw [← hsol_agree S0 hS0 y (x - 1) hd]
            cases hc : S0 y (x - 1) <;> rw [hc] at hm <;> simp at hm ⊢
        have hrt_mono : isRightValid R C false x y S0 → isRightValid R C true x y sol := by
          rintro ⟨hlt, hm⟩; refine ⟨hlt, ?_⟩
          by_cases hd : sol y (x + 1) = .damaged
          · rw [hd]
          · rw [← hsol_agree S0 hS0 y (x + 1) hd]
            cases hc : S0 y (x + 1) <;> rw [hc] at hm <;> simp at hm ⊢
        rw [heq0]
        cases hc : S0 y x with
        | obstruction => trivial
        | damaged => exact absurd (heq0.trans hc) hsd
        | vertical => rw [hc] at h2; dsimp only at h2 ⊢; exact ⟨hup_mono h2.1, hdn_mono h2.2⟩
        | horizontal => rw [hc] at h2; dsimp only at h2 ⊢; exact ⟨hlt_mono h2.1, hrt_mono h2.2⟩
        | down_and_right => rw [hc] at h2; dsimp only at h2 ⊢; exact ⟨hdn_mono h2.1, hrt_mono h2.2⟩
        | down_and_left => rw [hc] at h2; dsimp only at h2 ⊢; exact ⟨hdn_mono h2.1, hlt_mono h2.2⟩
        | up_and_right => rw [hc] at h2; dsimp only at h2 ⊢; exact ⟨hup_mono h2.1, hrt_mono h2.2⟩
        | up_and_left => rw [hc] at h2; dsimp only at h2 ⊢; exact ⟨hup_mono h2.1, hlt_mono h2.2⟩
  · -- Clause 2: totalCost = printingCost R C sol
    rw [← printingCost_eq_nested_forIn R C sol]
    congr 1; funext y tc
    dsimp only; congr 1; congr 1; congr 1; funext x t
    dsimp only [R, C, numCells, sol]
    by_cases hy : y < grid.rows
    · by_cases hx : x < grid.cols
      · simp only [hy, hx, ↓reduceDIte]
      · simp only [hy, hx, ↓reduceDIte, Nat.add_zero]
    · simp only [hy, ↓reduceDIte, Nat.add_zero]
  · -- Clause 3: Nat.card equality via Set equality!
    have hset : completeSolutions R C grid.cells sol = completeSolutions R C grid.cells grid.cells := by
      ext S
      simp only [completeSolutions, Set.mem_setOf_eq]
      constructor
      · intro ⟨h1, _⟩; exact ⟨h1, h1⟩
      · intro ⟨h1, _⟩
        refine ⟨h1, fun x y => ⟨?_, (h1 x y).2⟩⟩
        by_cases hsd : sol y x = .damaged
        · rw [hsd]
          have hnd := ((isValidCompleteSolution_iff _ _ _ _).mp h1).1 y x
          by_cases hdg : grid.cells y x = .damaged
          · rw [hdg] at hnd; exact hnd.2
          · have : sol y x = grid.cells y x := by dsimp only [sol]; rw [if_neg (by simp [beq_false_of_ne hdg])]
            exact absurd (this.symm.trans hsd) hdg
        · have hagree := hsol_agree S h1 y x hsd
          cases hc : sol y x <;> rw [hc] at hsd hagree <;> first | exact absurd rfl hsd | exact hagree
    rw [hset]
  · -- Clause 4: damagedCount sol ≤ damagedCount possibleSolution!
    intro poss hposs hcard
    have hsub : completeSolutions R C grid.cells poss ⊆ completeSolutions R C grid.cells grid.cells :=
      fun S ⟨h1, _⟩ => ⟨h1, h1⟩
    have hset_eq : completeSolutions R C grid.cells poss = completeSolutions R C grid.cells grid.cells :=
      matrix_set_eq_of_natCard_eq R C _ _ hsub hcard
    unfold damagedCount Matrix.count
    apply Finset.card_le_card
    intro ij hij
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, beq_iff_eq] at hij ⊢
    obtain ⟨S1, S2, hS1, hS2, hne⟩ := hsol_ambig ij.1 ij.2 hij
    have hS1_in : S1 ∈ completeSolutions R C grid.cells poss := by
      rw [hset_eq]; exact ⟨hS1, hS1⟩
    have hS2_in : S2 ∈ completeSolutions R C grid.cells poss := by
      rw [hset_eq]; exact ⟨hS2, hS2⟩
    by_contra hpd
    have h1 := (hS1_in.2 ij.2 ij.1).1
    have h2 := (hS2_in.2 ij.2 ij.1).1
    cases hc : poss ij.1 ij.2 <;> rw [hc] at hpd h1 h2
    all_goals first | exact hpd rfl | exact hne (h1.trans h2.symm)

private lemma solvePart1_eq_totalCost (grid : Grid)
    (res1 : Option Nat × Array UInt8 × Array Nat × Array Nat × Array (Nat × Nat × Nat))
    (res2 : Option Nat × Array UInt8 × Array Nat × Array Nat × Array (Nat × Nat × Nat))
    (res3 : Option Nat × Array (Array Nat) × Nat × Array (Array Nat))
    (res4 : Nat × Array (Array Nat) × Array (Nat × Nat × Nat))
    (res5 : Array Int)
    (res6 : Option Nat × Array Int)
    (res7 : Array Bool × Array UInt8)
    (totalCost : Nat)
    (heq1 : res1 =
      let R := grid.rows; let C := grid.cols; let numCells := R * C; let totalEdgeSlots := 2 * numCells
      forIn (m := Id) (List.range' 0 R)
        (none, Array.replicate totalEdgeSlots 0, Array.replicate numCells 0, Array.replicate numCells 0, #[]) (fun y s =>
        let edgeState := s.2.1; let forcedDeg := s.2.2.1
        let freeCount := s.2.2.2.1; let freeEdgeList := s.2.2.2.2
        let r := forIn (m := Id) (List.range' 0 (C - 1))
          (none, edgeState, forcedDeg, freeCount, freeEdgeList) (fun x is =>
            let es := is.2.1; let fd := is.2.2.1; let fc := is.2.2.2.1; let fel := is.2.2.2.2
            if hy : y < R then if hx : x < C then if hx1 : x + 1 < C then
              let c1 := grid.cells ⟨y, hy⟩ ⟨x, hx⟩
              let c2 := grid.cells ⟨y, hy⟩ ⟨x + 1, hx1⟩
              match combineReqSpec (cellEdgeReq c1 .right) (cellEdgeReq c2 .left) with
              | none => pure (ForInStep.done (some 0, es, fd, fc, fel))
              | some st =>
                let slot := y * C + x; let u := y * C + x; let v := y * C + (x + 1)
                let es' := es.set! slot st
                if st == 1 then
                  let fd1 := fd.set! u (fd[u]! + 1)
                  let fd2 := fd1.set! v (fd1[v]! + 1)
                  pure (ForInStep.yield (none, es', fd2, fc, fel))
                else if st == 2 then
                  let fc1 := fc.set! u (fc[u]! + 1)
                  let fc2 := fc1.set! v (fc1[v]! + 1)
                  pure (ForInStep.yield (none, es', fd, fc2, fel.push (slot, u, v)))
                else pure (ForInStep.yield (none, es', fd, fc, fel))
            else pure (ForInStep.yield (none, es, fd, fc, fel))
            else pure (ForInStep.yield (none, es, fd, fc, fel))
            else pure (ForInStep.yield (none, es, fd, fc, fel)))
        Option.casesOn r.1
          (pure (ForInStep.yield (none, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2)))
          (fun ret => pure (ForInStep.done (some ret, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2)))))
    (heq2 : res2 =
      let R := grid.rows; let C := grid.cols; let numCells := R * C
      forIn (m := Id) (List.range' 0 (R - 1)) (none, res1.2.1, res1.2.2.1, res1.2.2.2.1, res1.2.2.2.2) (fun y s =>
        let edgeState := s.2.1; let forcedDeg := s.2.2.1
        let freeCount := s.2.2.2.1; let freeEdgeList := s.2.2.2.2
        let r := forIn (m := Id) (List.range' 0 C)
          (none, edgeState, forcedDeg, freeCount, freeEdgeList) (fun x is =>
            let es := is.2.1; let fd := is.2.2.1; let fc := is.2.2.2.1; let fel := is.2.2.2.2
            if hy : y < R then if hy1 : y + 1 < R then if hx : x < C then
              let c1 := grid.cells ⟨y, hy⟩ ⟨x, hx⟩
              let c2 := grid.cells ⟨y + 1, hy1⟩ ⟨x, hx⟩
              match combineReqSpec (cellEdgeReq c1 .down) (cellEdgeReq c2 .up) with
              | none => pure (ForInStep.done (some 0, es, fd, fc, fel))
              | some st =>
                let slot := numCells + y * C + x; let u := y * C + x; let v := (y + 1) * C + x
                let es' := es.set! slot st
                if st == 1 then
                  let fd1 := fd.set! u (fd[u]! + 1)
                  let fd2 := fd1.set! v (fd1[v]! + 1)
                  pure (ForInStep.yield (none, es', fd2, fc, fel))
                else if st == 2 then
                  let fc1 := fc.set! u (fc[u]! + 1)
                  let fc2 := fc1.set! v (fc1[v]! + 1)
                  pure (ForInStep.yield (none, es', fd, fc2, fel.push (slot, u, v)))
                else pure (ForInStep.yield (none, es', fd, fc, fel))
            else pure (ForInStep.yield (none, es, fd, fc, fel))
            else pure (ForInStep.yield (none, es, fd, fc, fel))
            else pure (ForInStep.yield (none, es, fd, fc, fel)))
        Option.casesOn r.1
          (pure (ForInStep.yield (none, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2)))
          (fun ret => pure (ForInStep.done (some ret, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2)))))
    (heq3 : res3 =
      let R := grid.rows; let C := grid.cols; let numCells := R * C; let fd := res2.2.2.1
      let addVert := fun (a : Array (Array Nat)) => (a.size, a.push #[])
      forIn (m := Id) (List.range' 0 R) (none, Array.replicate numCells #[], 0, #[]) (fun y s =>
        let r := forIn (m := Id) (List.range' 0 C) (none, s.2.1, s.2.2.1, s.2.2.2) (fun x is =>
          let cellVerts := is.2.1; let nVerts := is.2.2.1; let adj := is.2.2.2
          if hy : y < R then if hx : x < C then
            if grid.cells ⟨y, hy⟩ ⟨x, hx⟩ == .damaged then
              let cid := y * C + x; let k := fd[cid]!
              if k == 0 then
                let (v1, adj1) := addVert adj
                let (v2, adj2) := addVert adj1
                pure (ForInStep.yield (none, cellVerts.set! cid #[v1, v2], adj2.size, adj2))
              else if k == 1 then
                let (v1, adj1) := addVert adj
                pure (ForInStep.yield (none, cellVerts.set! cid #[v1], adj1.size, adj1))
              else if k == 2 then
                pure (ForInStep.yield (none, cellVerts, nVerts, adj))
              else
                pure (ForInStep.done (some 0, cellVerts, nVerts, adj))
            else pure (ForInStep.yield (none, cellVerts, nVerts, adj))
          else pure (ForInStep.yield (none, cellVerts, nVerts, adj))
          else pure (ForInStep.yield (none, cellVerts, nVerts, adj)))
        Option.casesOn r.1
          (pure (ForInStep.yield (none, r.2.1, r.2.2.1, r.2.2.2)))
          (fun ret => pure (ForInStep.done (some ret, r.2.1, r.2.2.1, r.2.2.2)))))
    (heq4 : res4 =
      let fel := res2.2.2.2.2; let cv := res3.2.1; let n0 := res3.2.2.1; let adj0 := res3.2.2.2
      let addVert := fun (a : Array (Array Nat)) => (a.size, a.push #[])
      let addEdge := fun (a : Array (Array Nat)) (u v : Nat) =>
        let a := a.set! u (a[u]!.push v); a.set! v (a[v]!.push u)
      forIn (m := Id) (List.range' 0 fel.size) (n0, adj0, (#[] : Array (Nat × Nat × Nat))) (fun idx s =>
        let adj := s.2.1; let fev := s.2.2
        let (slot, u, v) := fel[idx]!
        let (eu, adj1) := addVert adj
        let (ev, adj2) := addVert adj1
        let adjCur := addEdge adj2 eu ev
        let adjCur := forIn (m := Id) cv[u]! adjCur (fun gv a => pure (ForInStep.yield (addEdge a eu gv)))
        let adjCur := forIn (m := Id) cv[v]! adjCur (fun gv a => pure (ForInStep.yield (addEdge a ev gv)))
        pure (ForInStep.yield (adjCur.size, adjCur, fev.push (slot, eu, ev)))))
    (heq5 : res5 =
      let nVerts := res4.1; let adj := res4.2.1
      forIn (m := Id) (List.range' 0 nVerts) (Array.replicate nVerts (-1)) (fun u m =>
        if m[u]! == -1 then
          let m' := forIn (m := Id) adj[u]! m (fun (v : Nat) mc =>
            if mc[v]! == -1 then
              pure (ForInStep.done ((mc.set! u (v : Int)).set! v (u : Int)))
            else pure (ForInStep.yield mc))
          pure (ForInStep.yield m')
        else pure (ForInStep.yield m)))
    (heq6 : res6 =
      let nVerts := res4.1; let adj := res4.2.1; let noBlocked := Array.replicate nVerts false
      forIn (m := Id) (List.range' 0 nVerts) (none, res5) (fun u s =>
        let m := s.2
        if m[u]! == -1 then
          match edmondsAugment nVerts adj m u noBlocked with
          | none => pure (ForInStep.done (some 0, m))
          | some m' => pure (ForInStep.yield (none, m'))
        else pure (ForInStep.yield (none, m))))
    (heq7 : res7 =
      let totalEdgeSlots := 2 * (grid.rows * grid.cols); let es := res2.2.1
      let nVerts := res4.1; let adj := res4.2.1; let fev := res4.2.2
      let noBlocked := Array.replicate nVerts false; let matchOf := res6.2
      let markAmb (mAlt : Array Int) (amb0 : Array Bool) : Array Bool :=
        forIn (m := Id) (List.range' 0 fev.size) amb0 (fun j amb =>
          let (s2, u2, v2) := fev[j]!
          if !amb[s2]! then
            let off1 := matchOf[u2]! == (v2 : Int)
            let off2 := mAlt[u2]! == (v2 : Int)
            if off1 != off2 then pure (ForInStep.yield (amb.set! s2 true))
            else pure (ForInStep.yield amb)
          else pure (ForInStep.yield amb))
      forIn (m := Id) (List.range' 0 fev.size) (Array.replicate totalEdgeSlots false, es) (fun idx s =>
        let amb := s.1; let fe := s.2
        let (slot, eu, ev) := fev[idx]!
        if amb[slot]! then
          pure (ForInStep.yield (amb, fe.set! slot 2))
        else if matchOf[eu]! == (ev : Int) then
          let mTest := (matchOf.set! eu (-1)).set! ev (-1)
          match edmondsAugment nVerts adj mTest eu noBlocked (eu : Int) (ev : Int) with
          | none => pure (ForInStep.yield (amb, fe.set! slot 0))
          | some mAlt =>
            let fe' := fe.set! slot 2
            let amb' := markAmb mAlt (amb.set! slot true)
            pure (ForInStep.yield (amb', fe'))
        else
          let mu := matchOf[eu]!.toNat
          let mv := matchOf[ev]!.toNat
          let mTest := (((matchOf.set! eu (ev : Int)).set! ev (eu : Int)).set! mu (-1)).set! mv (-1)
          let blk := (noBlocked.set! eu true).set! ev true
          match edmondsAugment nVerts adj mTest mu blk with
          | none => pure (ForInStep.yield (amb, fe.set! slot 1))
          | some mAlt =>
            let fe' := fe.set! slot 2
            let amb' := markAmb mAlt (amb.set! slot true)
            pure (ForInStep.yield (amb', fe'))))
    (heq8 : totalCost =
      let R := grid.rows; let C := grid.cols; let numCells := R * C; let finalEdge := res7.2
      forIn (m := Id) (List.range' 0 R) 0 (fun y tc =>
        let tc' := forIn (m := Id) (List.range' 0 C) tc (fun x t =>
          if hy : y < R then if hx : x < C then
            let orig := grid.cells ⟨y, hy⟩ ⟨x, hx⟩
            let cell :=
              if orig == .damaged then
                let sUp    : UInt8 := if y > 0     then finalEdge[numCells + (y - 1) * C + x]! else 0
                let sDown  : UInt8 := if y + 1 < R then finalEdge[numCells + y * C + x]!       else 0
                let sLeft  : UInt8 := if x > 0     then finalEdge[y * C + (x - 1)]!            else 0
                let sRight : UInt8 := if x + 1 < C then finalEdge[y * C + x]!                  else 0
                if sUp != 2 && sDown != 2 && sLeft != 2 && sRight != 2 then
                  pipeFromDirs (sUp == 1) (sDown == 1) (sLeft == 1) (sRight == 1)
                else .damaged
              else orig
            pure (ForInStep.yield (t + (1 + y + 1000 * x) * cellWeight cell))
          else pure (ForInStep.yield t)
          else pure (ForInStep.yield t))
        pure (ForInStep.yield tc')))
    (hr1 : res1.1 = none) (hr2 : res2.1 = none) (hr3 : res3.1 = none) (hr6 : res6.1 = none) :
    solvePart1 grid = totalCost := by
  have id_run_bind_eq : ∀ {α β : Type} {a : Id α} {b : α} {f : α → Id β},
      Id.run a = b → Id.run (a >>= f) = Id.run (f b) := fun h => by rw [← h]; rfl
  unfold solvePart1
  -- Phase 1
  refine (id_run_bind_eq (b := res1) ?_).trans ?_
  · rw [heq1]
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
      Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
    dsimp only [Id.run, pure, bind]
    set_option linter.auxLemma false in
    unfold Break.runK.match_1
    rfl
  rw [hr1]
  -- Phase 2
  refine (id_run_bind_eq (b := res2) ?_).trans ?_
  · rw [heq2]
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
      Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
    dsimp only [Id.run, pure, bind]
    set_option linter.auxLemma false in
    unfold Break.runK.match_1
    rfl
  rw [hr2]
  -- Phase 3
  refine (id_run_bind_eq (b := res3) ?_).trans ?_
  · rw [heq3]
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
      Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
    dsimp only [Id.run, pure, bind]
    set_option linter.auxLemma false in
    unfold Break.runK.match_1
    rfl
  rw [hr3]
  -- Phase 4
  refine (id_run_bind_eq (b := res4) ?_).trans ?_
  · rw [heq4]
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
      Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
    dsimp only [Id.run, pure, bind]
    rfl
  -- Phase 5
  refine (id_run_bind_eq (b := res5) ?_).trans ?_
  · rw [heq5]
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
      Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
    dsimp only [Id.run, pure, bind]
  -- Phase 6
  refine (id_run_bind_eq (b := res6) ?_).trans ?_
  · rw [heq6]
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
      Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
    dsimp only [Id.run, pure, bind]
    rfl
  rw [hr6]
  -- Phase 7
  refine (id_run_bind_eq (b := res7) ?_).trans ?_
  · rw [heq7]
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
      Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
    dsimp only [Id.run, pure, bind]
    rfl
  -- Phase 8
  refine (id_run_bind_eq (b := totalCost) ?_).trans rfl
  rw [heq8]
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  dsimp only [Id.run, pure, bind]
  rfl

private lemma part1_correct_proof (grid : Grid)
    (hpart : isValidPartialSolution grid.rows grid.cols grid.cells grid.cells)
    (hsol : (completeSolutions grid.rows grid.cols grid.cells grid.cells).Nonempty) :
    specPart1 grid (solvePart1 grid) := by
  obtain ⟨S0, hS0, _⟩ := hsol
  -- Abstract each phase result as a free variable so kernel checking is strictly O(1) per phase!
  have h12 := solvePart1_phase12_spec grid S0 hS0
  dsimp only at h12
  generalize heq1 : (forIn (m := Id) (List.range' 0 grid.rows) _ _) = res1 at h12
  generalize heq2 : (forIn (m := Id) (List.range' 0 (grid.rows - 1)) _ _) = res2 at h12
  rcases h12 with ⟨hr1, hr2, hge⟩
  have h3 := solvePart1_phase3_spec grid res2.2.1 res2.2.2.1 res2.2.2.2.2 hge S0 hS0
  dsimp only at h3
  generalize heq3 : (forIn (m := Id) (List.range' 0 grid.rows) _ _) = res3 at h3
  rcases h3 with ⟨hr3, hcv_sz, hadj0_sz, hadj0_e, hcv_card, hcv_lt, hcv_nodup, hcv_cov⟩
  have hG := solvePart1_phase4_spec grid res2.2.1 res2.2.2.1 res2.2.2.2.2 hge
    res3.2.1 res3.2.2.1 res3.2.2.2 hcv_sz hadj0_sz hadj0_e hcv_card hcv_lt hcv_nodup hcv_cov
  dsimp only at hG
  generalize heq4 : (forIn (m := Id) (List.range' 0 res2.2.2.2.2.size) _ _) = res4 at hG
  have hm5 := solvePart1_phase5_spec res4.1 res4.2.1 hG.hvalid
  dsimp only at hm5
  generalize heq5 : (forIn (m := Id) (List.range' 0 res4.1) _ _) = res5 at hm5
  have h6 := solvePart1_phase6_spec hG S0 hS0 res5 hm5
  dsimp only at h6
  generalize heq6 : (forIn (m := Id) (List.range' 0 res4.1) _ _) = res6 at h6
  rcases h6 with ⟨hr6, hM6⟩
  have h7 := solvePart1_phase7_spec hpart hG res6.2 hM6
  dsimp only at h7
  generalize heq7 : (forIn (m := Id) (List.range' 0 res4.2.2.size) _ _) = res7 at h7
  rcases h7 with ⟨_, hhor7, hver7⟩
  have h8 := solvePart1_phase8_spec grid hpart S0 hS0 res7.2 hhor7 hver7
  dsimp only at h8
  generalize heq8 : (forIn (m := Id) (List.range' 0 grid.rows) 0 _) = totalCost at h8
  rw [solvePart1_eq_totalCost grid res1 res2 res3 res4 res5 res6 res7 totalCost
    heq1.symm heq2.symm heq3.symm heq4.symm heq5.symm heq6.symm heq7.symm heq8.symm hr1 hr2 hr3 hr6]
  exact h8

/-! ## Section 5A: `p2VerifySolution` Soundness & Completeness -/

private def p2Mat (R C : Nat) (sol : Array TraceCell) : Matrix (Fin R) (Fin C) TraceCell :=
  fun y x => sol[y.val * C + x.val]!

private lemma p2_div_lt {R C u : Nat} (hu : u < R * C) : u / C < R := by
  have hC : 0 < C := by
    by_contra h
    have : C = 0 := by omega
    subst this; simp at hu
  exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hu)

private lemma p2_mod_lt {R C u : Nat} (hu : u < R * C) : u % C < C := by
  have hC : 0 < C := by
    by_contra h
    have : C = 0 := by omega
    subst this; simp at hu
  exact Nat.mod_lt u hC

private lemma p2_coord_lt {R C y x : Nat} (hy : y < R) (hx : x < C) : y * C + x < R * C := by
  have h1 : (y + 1) * C ≤ R * C := Nat.mul_le_mul_right C hy
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

private lemma p2_pipeAdj_symm {R C : Nat} [NeZero R] [NeZero C]
    {S : Matrix (Fin R) (Fin C) TraceCell} {p1 p2 : Fin R × Fin C}
    (h : pipeAdj R C S p1 p2) : pipeAdj R C S p2 p1 := by
  rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · exact Or.inr (Or.inl ⟨h1, h2.symm, h4, h3⟩)
  · exact Or.inl ⟨h1, h2.symm, h4, h3⟩
  · exact Or.inr (Or.inr (Or.inr ⟨h1.symm, h2, h4, h3⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨h1.symm, h2, h4, h3⟩))

private lemma p2_cellEdgeReq_on_ne {c : TraceCell} {d : Direction}
    (h : cellEdgeReq c d = .on) : c ≠ .obstruction ∧ c ≠ .damaged := by
  cases c <;> cases d <;> simp [cellEdgeReq] at h <;> decide

private lemma p2_pipeAdj_ne_obs_dam {R C : Nat} [NeZero R] [NeZero C]
    {S : Matrix (Fin R) (Fin C) TraceCell} {p1 p2 : Fin R × Fin C}
    (h : pipeAdj R C S p1 p2) :
    S p2.1 p2.2 ≠ .obstruction ∧ S p2.1 p2.2 ≠ .damaged := by
  rcases h with ⟨_, _, _, h4⟩ | ⟨_, _, _, h4⟩ | ⟨_, _, _, h4⟩ | ⟨_, _, _, h4⟩ <;>
    exact p2_cellEdgeReq_on_ne h4

private lemma p2_pipeAdj_reflTransGen_symm {R C : Nat} [NeZero R] [NeZero C]
    {S : Matrix (Fin R) (Fin C) TraceCell} {p1 p2 : Fin R × Fin C}
    (h : Relation.ReflTransGen (pipeAdj R C S) p1 p2) :
    Relation.ReflTransGen (pipeAdj R C S) p2 p1 := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single (p2_pipeAdj_symm hstep)) ih

private lemma p2_cellEdgeReq_down_on_iff {c : TraceCell} :
    cellEdgeReq c .down = .on ↔
      match c with
      | .vertical | .down_and_right | .down_and_left => True
      | _ => False := by
  cases c <;> simp [cellEdgeReq]

private lemma p2_cellEdgeReq_up_on_iff {c : TraceCell} :
    cellEdgeReq c .up = .on ↔
      match c with
      | .vertical | .up_and_right | .up_and_left => True
      | _ => False := by
  cases c <;> simp [cellEdgeReq]

private lemma p2_cellEdgeReq_right_on_iff {c : TraceCell} :
    cellEdgeReq c .right = .on ↔
      match c with
      | .horizontal | .down_and_right | .up_and_right => True
      | _ => False := by
  cases c <;> simp [cellEdgeReq]

private lemma p2_cellEdgeReq_left_on_iff {c : TraceCell} :
    cellEdgeReq c .left = .on ↔
      match c with
      | .horizontal | .down_and_left | .up_and_left => True
      | _ => False := by
  cases c <;> simp [cellEdgeReq]

private lemma p2_arr_get!_set! {α : Type} [Inhabited α] (a : Array α) (i j : Nat) (v : α)
    (hi : i < a.size) :
    (a.set! i v)[j]! = if j = i then v else a[j]! := by
  rw [Array.set!_eq_setIfInBounds, Array.setIfInBounds, dif_pos hi]
  by_cases hji : j = i
  · subst hji
    have hj' : j < (a.set j v hi).size := by simp [hi]
    rw [if_pos rfl, getElem!_pos _ j hj']
    simp
  · rw [if_neg hji]
    by_cases hj : j < a.size
    · have hj' : j < (a.set i v hi).size := by simp [hj]
      rw [getElem!_pos _ j hj', getElem!_pos _ j hj]
      simp [Array.getElem_set, Ne.symm hji]
    · have hj' : ¬ j < (a.set i v hi).size := by simp [hj]
      rw [getElem!_neg _ j hj', getElem!_neg _ j hj]

private lemma p2_arr_get!_push {α : Type} [Inhabited α] (a : Array α) (i : Nat) (v : α)
    (hi : i < (a.push v).size) :
    (a.push v)[i]! = if i < a.size then a[i]! else v := by
  rw [getElem!_pos (a.push v) i hi]
  by_cases hia : i < a.size
  · rw [if_pos hia, getElem!_pos a i hia, Array.getElem_push_lt hia]
  · rw [if_neg hia]
    have hieq : i = a.size := by rw [Array.size_push] at hi; omega
    subst hieq
    exact Array.getElem_push_eq

private lemma p2_fin_sub_one_val {n : Nat} [NeZero n] (i : Fin n) (hi : i > 0) :
    (i - 1).val = i.val - 1 := by
  have hi0 : 0 < i.val := hi
  have hn : 1 < n := by omega
  have h1 : (1 : Fin n).val = 1 := Nat.mod_eq_of_lt hn
  rw [Fin.val_sub, h1]
  have hadd : n - 1 + i.val = (i.val - 1) + n := by omega
  rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma p2_fin_add_one_val {n : Nat} [NeZero n] (i : Fin n) (hi : i.val + 1 < n) :
    (i + 1).val = i.val + 1 := by
  have hn : 1 < n := by omega
  have h1 : (1 : Fin n).val = 1 := Nat.mod_eq_of_lt hn
  rw [Fin.val_add, h1, Nat.mod_eq_of_lt hi]

private lemma p2VerifyCell_iff (grid : Grid) (sol : Array TraceCell)
    (y : Fin grid.rows) (x : Fin grid.cols) :
    p2VerifyCell grid sol (y.val * grid.cols + x.val) = true ↔
      (match grid.cells y x with
        | .damaged => p2Mat grid.rows grid.cols sol y x ≠ .obstruction
        | c => p2Mat grid.rows grid.cols sol y x = c) ∧
      (match p2Mat grid.rows grid.cols sol y x with
        | .obstruction => True
        | .damaged => False
        | .vertical =>
            isUpValid grid.rows grid.cols false x y (p2Mat grid.rows grid.cols sol) ∧
            isDownValid grid.rows grid.cols false x y (p2Mat grid.rows grid.cols sol)
        | .horizontal =>
            isLeftValid grid.rows grid.cols false x y (p2Mat grid.rows grid.cols sol) ∧
            isRightValid grid.rows grid.cols false x y (p2Mat grid.rows grid.cols sol)
        | .down_and_right =>
            isDownValid grid.rows grid.cols false x y (p2Mat grid.rows grid.cols sol) ∧
            isRightValid grid.rows grid.cols false x y (p2Mat grid.rows grid.cols sol)
        | .down_and_left =>
            isDownValid grid.rows grid.cols false x y (p2Mat grid.rows grid.cols sol) ∧
            isLeftValid grid.rows grid.cols false x y (p2Mat grid.rows grid.cols sol)
        | .up_and_right =>
            isUpValid grid.rows grid.cols false x y (p2Mat grid.rows grid.cols sol) ∧
            isRightValid grid.rows grid.cols false x y (p2Mat grid.rows grid.cols sol)
        | .up_and_left =>
            isUpValid grid.rows grid.cols false x y (p2Mat grid.rows grid.cols sol) ∧
            isLeftValid grid.rows grid.cols false x y (p2Mat grid.rows grid.cols sol)) := by
  have hC : 0 < grid.cols := Nat.pos_of_ne_zero (NeZero.ne grid.cols)
  have hdiv : (y.val * grid.cols + x.val) / grid.cols = y.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hC, Nat.div_eq_of_lt x.isLt, Nat.add_zero]
  have hmod : (y.val * grid.cols + x.val) % grid.cols = x.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt x.isLt]
  unfold p2VerifyCell
  simp only [hdiv, hmod, y.isLt, x.isLt, ↓reduceDIte]
  have hfinY : (⟨y.val, y.isLt⟩ : Fin grid.rows) = y := rfl
  have hfinX : (⟨x.val, x.isLt⟩ : Fin grid.cols) = x := rfl
  rw [hfinY, hfinX]
  have hup_iff : (y.val > 0 ∧ cellEdgeReq sol[(y.val - 1) * grid.cols + x.val]! .down = .on) ↔
      isUpValid grid.rows grid.cols false x y (p2Mat grid.rows grid.cols sol) := by
    unfold isUpValid p2Mat
    constructor
    · rintro ⟨hy, hreq⟩
      have hy' : y > 0 := hy
      refine ⟨hy', ?_⟩
      rw [p2_fin_sub_one_val y hy']
      have := p2_cellEdgeReq_down_on_iff.mp hreq
      cases hc : sol[(y.val - 1) * grid.cols + x.val]! <;> simp [hc] at this ⊢
    · rintro ⟨hy, hmatch⟩
      have hy' : y.val > 0 := hy
      refine ⟨hy', ?_⟩
      rw [p2_fin_sub_one_val y hy] at hmatch
      rw [p2_cellEdgeReq_down_on_iff]
      cases hc : sol[(y.val - 1) * grid.cols + x.val]! <;> simp [hc] at hmatch ⊢
  have hdown_iff : (y.val + 1 < grid.rows ∧ cellEdgeReq sol[(y.val + 1) * grid.cols + x.val]! .up = .on) ↔
      isDownValid grid.rows grid.cols false x y (p2Mat grid.rows grid.cols sol) := by
    unfold isDownValid p2Mat
    constructor
    · rintro ⟨hy, hreq⟩
      refine ⟨hy, ?_⟩
      rw [p2_fin_add_one_val y hy]
      have := p2_cellEdgeReq_up_on_iff.mp hreq
      cases hc : sol[(y.val + 1) * grid.cols + x.val]! <;> simp [hc] at this ⊢
    · rintro ⟨hy, hmatch⟩
      refine ⟨hy, ?_⟩
      rw [p2_fin_add_one_val y hy] at hmatch
      rw [p2_cellEdgeReq_up_on_iff]
      cases hc : sol[(y.val + 1) * grid.cols + x.val]! <;> simp [hc] at hmatch ⊢
  have hleft_iff : (x.val > 0 ∧ cellEdgeReq sol[y.val * grid.cols + (x.val - 1)]! .right = .on) ↔
      isLeftValid grid.rows grid.cols false x y (p2Mat grid.rows grid.cols sol) := by
    unfold isLeftValid p2Mat
    constructor
    · rintro ⟨hx, hreq⟩
      have hx' : x > 0 := hx
      refine ⟨hx', ?_⟩
      rw [p2_fin_sub_one_val x hx']
      have := p2_cellEdgeReq_right_on_iff.mp hreq
      cases hc : sol[y.val * grid.cols + (x.val - 1)]! <;> simp [hc] at this ⊢
    · rintro ⟨hx, hmatch⟩
      have hx' : x.val > 0 := hx
      refine ⟨hx', ?_⟩
      rw [p2_fin_sub_one_val x hx] at hmatch
      rw [p2_cellEdgeReq_right_on_iff]
      cases hc : sol[y.val * grid.cols + (x.val - 1)]! <;> simp [hc] at hmatch ⊢
  have hright_iff : (x.val + 1 < grid.cols ∧ cellEdgeReq sol[y.val * grid.cols + (x.val + 1)]! .left = .on) ↔
      isRightValid grid.rows grid.cols false x y (p2Mat grid.rows grid.cols sol) := by
    unfold isRightValid p2Mat
    constructor
    · rintro ⟨hx, hreq⟩
      refine ⟨hx, ?_⟩
      rw [p2_fin_add_one_val x hx]
      have := p2_cellEdgeReq_left_on_iff.mp hreq
      cases hc : sol[y.val * grid.cols + (x.val + 1)]! <;> simp [hc] at this ⊢
    · rintro ⟨hx, hmatch⟩
      refine ⟨hx, ?_⟩
      rw [p2_fin_add_one_val x hx] at hmatch
      rw [p2_cellEdgeReq_left_on_iff]
      cases hc : sol[y.val * grid.cols + (x.val + 1)]! <;> simp [hc] at hmatch ⊢
  have hext_iff : (match grid.cells y x with
      | .damaged => sol[y.val * grid.cols + x.val]! != .obstruction
      | orig => sol[y.val * grid.cols + x.val]! == orig) = true ↔
      (match grid.cells y x with
        | .damaged => p2Mat grid.rows grid.cols sol y x ≠ .obstruction
        | c => p2Mat grid.rows grid.cols sol y x = c) := by
    unfold p2Mat
    cases grid.cells y x <;> simp
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, beq_iff_eq, bne_iff_ne]
  have hpipe_iff :
      (sol[y.val * grid.cols + x.val]! ≠ .damaged ∧
       ((cellEdgeReq sol[y.val * grid.cols + x.val]! .up == .on) = false ∨
         y.val > 0 ∧ cellEdgeReq sol[(y.val - 1) * grid.cols + x.val]! .down = .on) ∧
       ((cellEdgeReq sol[y.val * grid.cols + x.val]! .down == .on) = false ∨
         y.val + 1 < grid.rows ∧ cellEdgeReq sol[(y.val + 1) * grid.cols + x.val]! .up = .on) ∧
       ((cellEdgeReq sol[y.val * grid.cols + x.val]! .left == .on) = false ∨
         x.val > 0 ∧ cellEdgeReq sol[y.val * grid.cols + (x.val - 1)]! .right = .on) ∧
       ((cellEdgeReq sol[y.val * grid.cols + x.val]! .right == .on) = false ∨
         x.val + 1 < grid.cols ∧ cellEdgeReq sol[y.val * grid.cols + (x.val + 1)]! .left = .on)) ↔
      (match p2Mat grid.rows grid.cols sol y x with
        | .obstruction => True
        | .damaged => False
        | .vertical =>
            isUpValid grid.rows grid.cols false x y (p2Mat grid.rows grid.cols sol) ∧
            isDownValid grid.rows grid.cols false x y (p2Mat grid.rows grid.cols sol)
        | .horizontal =>
            isLeftValid grid.rows grid.cols false x y (p2Mat grid.rows grid.cols sol) ∧
            isRightValid grid.rows grid.cols false x y (p2Mat grid.rows grid.cols sol)
        | .down_and_right =>
            isDownValid grid.rows grid.cols false x y (p2Mat grid.rows grid.cols sol) ∧
            isRightValid grid.rows grid.cols false x y (p2Mat grid.rows grid.cols sol)
        | .down_and_left =>
            isDownValid grid.rows grid.cols false x y (p2Mat grid.rows grid.cols sol) ∧
            isLeftValid grid.rows grid.cols false x y (p2Mat grid.rows grid.cols sol)
        | .up_and_right =>
            isUpValid grid.rows grid.cols false x y (p2Mat grid.rows grid.cols sol) ∧
            isRightValid grid.rows grid.cols false x y (p2Mat grid.rows grid.cols sol)
        | .up_and_left =>
            isUpValid grid.rows grid.cols false x y (p2Mat grid.rows grid.cols sol) ∧
            isLeftValid grid.rows grid.cols false x y (p2Mat grid.rows grid.cols sol)) := by
    rw [hup_iff, hdown_iff, hleft_iff, hright_iff]
    change _ ↔ match sol[y.val * grid.cols + x.val]! with
      | .obstruction => True | .damaged => False
      | .vertical => _ | .horizontal => _ | .down_and_right => _
      | .down_and_left => _ | .up_and_right => _ | .up_and_left => _
    cases hc : sol[y.val * grid.cols + x.val]! <;> simp [cellEdgeReq]
  constructor
  · rintro ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
    exact ⟨hext_iff.mp h1, hpipe_iff.mp ⟨h2, h3, h4, h5, h6⟩⟩
  · rintro ⟨h1, h2⟩
    rcases hpipe_iff.mpr h2 with ⟨h2a, h2b, h2c, h2d, h2e⟩
    exact ⟨⟨⟨⟨⟨hext_iff.mpr h1, h2a⟩, h2b⟩, h2c⟩, h2d⟩, h2e⟩

private lemma p2VerifyCellsLoop_iff_aux (grid : Grid) (sol : Array TraceCell) :
    ∀ fuel u, p2VerifyCellsLoop grid sol u fuel = true ↔
      ∀ k, u ≤ k → k < u + fuel → p2VerifyCell grid sol k = true
  | 0, u => by
    simp only [p2VerifyCellsLoop, Nat.add_zero]
    exact ⟨fun _ k h1 h2 => by omega, fun _ => trivial⟩
  | fuel + 1, u => by
    simp only [p2VerifyCellsLoop]
    rw [show (if p2VerifyCell grid sol u = true then p2VerifyCellsLoop grid sol (u + 1) fuel else false) = true ↔
        p2VerifyCell grid sol u = true ∧ p2VerifyCellsLoop grid sol (u + 1) fuel = true by
      cases p2VerifyCell grid sol u <;> simp]
    rw [p2VerifyCellsLoop_iff_aux grid sol fuel (u + 1)]
    constructor
    · rintro ⟨hu, hrest⟩ k h1 h2
      by_cases hk : k = u
      · subst hk; exact hu
      · exact hrest k (by omega) (by omega)
    · intro h
      exact ⟨h u (le_refl u) (by omega), fun k h1 h2 => h k (by omega) (by omega)⟩

private lemma p2VerifyCellsLoop_iff (grid : Grid) (sol : Array TraceCell) :
    p2VerifyCellsLoop grid sol 0 (grid.rows * grid.cols) = true ↔
      isValidCompleteSolution grid.rows grid.cols grid.cells (p2Mat grid.rows grid.cols sol) := by
  rw [p2VerifyCellsLoop_iff_aux]
  unfold isValidCompleteSolution isValidSolution
  constructor
  · intro h x y
    have hk := h (y.val * grid.cols + x.val) (Nat.zero_le _) (by simpa using p2_coord_lt y.isLt x.isLt)
    have hiff := (p2VerifyCell_iff grid sol y x).mp hk
    refine ⟨hiff.1, ?_⟩
    cases hc : p2Mat grid.rows grid.cols sol y x <;> rw [hc] at hiff <;> simpa using hiff.2
  · intro h k _ hk
    have hy : k / grid.cols < grid.rows := p2_div_lt (by simpa using hk)
    have hx : k % grid.cols < grid.cols := p2_mod_lt (by simpa using hk)
    have heq : (k / grid.cols) * grid.cols + (k % grid.cols) = k := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod k grid.cols
    rw [← heq]
    have hcell := h ⟨k % grid.cols, hx⟩ ⟨k / grid.cols, hy⟩
    refine (p2VerifyCell_iff grid sol ⟨k / grid.cols, hy⟩ ⟨k % grid.cols, hx⟩).mpr ⟨hcell.1, ?_⟩
    cases hc : p2Mat grid.rows grid.cols sol ⟨k / grid.cols, hy⟩ ⟨k % grid.cols, hx⟩ <;>
      rw [hc] at hcell <;> simpa using hcell.2

private def p2NonObsSet (N : Nat) (sol : Array TraceCell) : Finset (Fin N) :=
  Finset.univ.filter (fun i => sol[i.val]! != .obstruction)

private lemma p2FindStartLoop_spec (N : Nat) (sol : Array TraceCell) :
    ∀ fuel u first? cnt, u + fuel ≤ N →
      (∀ s, first? = some s → s < N ∧ sol[s]! ≠ .obstruction) →
      let res := p2FindStartLoop sol u first? cnt fuel
      res.2 = cnt + ((Finset.univ : Finset (Fin N)).filter
        (fun i => u ≤ i.val ∧ i.val < u + fuel ∧ sol[i.val]! != .obstruction)).card ∧
      (res.1 = none ↔ first? = none ∧
        ∀ i : Fin N, u ≤ i.val → i.val < u + fuel → sol[i.val]! = .obstruction) ∧
      (∀ s, res.1 = some s → s < N ∧ sol[s]! ≠ .obstruction)
  | 0, u, first?, cnt, _, hfirst => by
    simp only [p2FindStartLoop, Nat.add_zero]
    have hemp : ((Finset.univ : Finset (Fin N)).filter
        (fun i => u ≤ i.val ∧ i.val < u ∧ sol[i.val]! != .obstruction)) = ∅ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      omega
    rw [hemp, Finset.card_empty, Nat.add_zero]
    refine ⟨rfl, ⟨fun h => ⟨h, fun i h1 h2 => by omega⟩, fun h => h.1⟩, hfirst⟩
  | fuel + 1, u, first?, cnt, hle, hfirst => by
    simp only [p2FindStartLoop]
    have huN : u < N := by omega
    have hsplit : ((Finset.univ : Finset (Fin N)).filter
        (fun i => u ≤ i.val ∧ i.val < u + (fuel + 1) ∧ sol[i.val]! != .obstruction)) =
      (if sol[u]! != .obstruction then {⟨u, huN⟩} else ∅) ∪
      ((Finset.univ : Finset (Fin N)).filter
        (fun i => u + 1 ≤ i.val ∧ i.val < u + 1 + fuel ∧ sol[i.val]! != .obstruction)) := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hne : sol[u]! != .obstruction
      · rw [if_pos hne, Finset.mem_singleton]
        constructor
        · rintro ⟨h1, h2, h3⟩
          by_cases hiu : i.val = u
          · exact Or.inl (Fin.ext hiu)
          · exact Or.inr ⟨by omega, by omega, h3⟩
        · rintro (rfl | ⟨h1, h2, h3⟩)
          · exact ⟨le_refl _, by dsimp; omega, hne⟩
          · exact ⟨by omega, by omega, h3⟩
      · rw [if_neg hne]
        simp only [Finset.notMem_empty, false_or]
        constructor
        · rintro ⟨h1, h2, h3⟩
          have hiu : i.val ≠ u := by
            intro heq; rw [heq] at h3; exact hne h3
          exact ⟨by omega, by omega, h3⟩
        · rintro ⟨h1, h2, h3⟩
          exact ⟨by omega, by omega, h3⟩
    by_cases hne : sol[u]! != .obstruction
    · rw [if_pos hne]
      have hne' : sol[u]! ≠ .obstruction := by simpa using hne
      have hdisj : Disjoint ({⟨u, huN⟩} : Finset (Fin N))
          ((Finset.univ : Finset (Fin N)).filter
            (fun i => u + 1 ≤ i.val ∧ i.val < u + 1 + fuel ∧ sol[i.val]! != .obstruction)) := by
        rw [Finset.disjoint_singleton_left]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      rw [hsplit, if_pos hne, Finset.card_union_of_disjoint hdisj, Finset.card_singleton]
      cases first? with
      | none =>
        dsimp only
        have ih := p2FindStartLoop_spec N sol fuel (u + 1) (some u) (cnt + 1) (by omega)
          (fun s hs => by injection hs with h; subst h; exact ⟨huN, hne'⟩)
        rcases ih with ⟨hcnt, hnone, hsome⟩
        refine ⟨by omega, ?_, hsome⟩
        constructor
        · intro h0; have := (hnone.mp h0).1; simp at this
        · rintro ⟨_, hall⟩; exact absurd (hall ⟨u, huN⟩ (le_refl _) (by dsimp; omega)) hne'
      | some s0 =>
        dsimp only
        have ih := p2FindStartLoop_spec N sol fuel (u + 1) (some s0) (cnt + 1) (by omega) hfirst
        rcases ih with ⟨hcnt, hnone, hsome⟩
        refine ⟨by omega, ?_, hsome⟩
        constructor
        · intro h0; have := (hnone.mp h0).1; simp at this
        · rintro ⟨h1, _⟩; simp at h1
    · rw [if_neg hne]
      have heqObs : sol[u]! = .obstruction := by simpa using hne
      have ih := p2FindStartLoop_spec N sol fuel (u + 1) first? cnt (by omega) hfirst
      rcases ih with ⟨hcnt, hnone, hsome⟩
      rw [hsplit, if_neg hne, Finset.empty_union]
      refine ⟨hcnt, ?_, hsome⟩
      rw [hnone]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, fun i hi1 hi2 => ?_⟩
        by_cases hiu : i.val = u
        · rw [hiu]; exact heqObs
        · exact h2 i (by omega) (by omega)
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun i hi1 hi2 => h2 i (by omega) (by omega)⟩

private def p2Coord (R C : Nat) (u : Nat) (hu : u < R * C) : Fin R × Fin C :=
  (⟨u / C, p2_div_lt hu⟩, ⟨u % C, p2_mod_lt hu⟩)

private structure p2BfsInv (R C : Nat) [NeZero R] [NeZero C] (sol : Array TraceCell)
    (start : Nat) (hstart : start < R * C)
    (visited : Array Bool) (q : Array Nat) (qh visCount : Nat) : Prop where
  hvis_sz : visited.size = R * C
  hstart_vis : visited[start]! = true
  hvis_reach : ∀ u (hu : u < R * C), visited[u]! = true →
    sol[u]! ≠ .obstruction ∧ sol[u]! ≠ .damaged ∧
    Relation.ReflTransGen (pipeAdj R C (p2Mat R C sol))
      (p2Coord R C start hstart) (p2Coord R C u hu)
  hcnt : visCount = ((Finset.univ : Finset (Fin (R * C))).filter
    (fun i => visited[i.val]! = true)).card
  hq_sz : q.size = visCount
  hqh_le : qh ≤ q.size
  hq_mem : ∀ i, i < q.size → ∃ hu : q[i]! < R * C, visited[q[i]!]! = true
  hq_inj : ∀ i j, i < q.size → j < q.size → q[i]! = q[j]! → i = j
  hq_done : ∀ i, i < qh → ∀ (hqi : q[i]! < R * C) v (hv : v < R * C),
    pipeAdj R C (p2Mat R C sol) (p2Coord R C q[i]! hqi) (p2Coord R C v hv) →
    visited[v]! = true

private lemma p2BfsInv_q_le_N {R C : Nat} [NeZero R] [NeZero C] {sol : Array TraceCell}
    {start : Nat} {hstart : start < R * C} {visited : Array Bool} {q : Array Nat}
    {qh visCount : Nat} (hinv : p2BfsInv R C sol start hstart visited q qh visCount) :
    q.size ≤ R * C := by
  rw [hinv.hq_sz, hinv.hcnt]
  calc ((Finset.univ : Finset (Fin (R * C))).filter (fun i => visited[i.val]! = true)).card
      ≤ (Finset.univ : Finset (Fin (R * C))).card := Finset.card_filter_le _ _
    _ = R * C := by simp

private lemma p2BfsInv_visited_in_q {R C : Nat} [NeZero R] [NeZero C] {sol : Array TraceCell}
    {start : Nat} {hstart : start < R * C} {visited : Array Bool} {q : Array Nat}
    {qh visCount : Nat} (hinv : p2BfsInv R C sol start hstart visited q qh visCount)
    {u : Nat} (hu : u < R * C) (hvis : visited[u]! = true) :
    ∃ i < q.size, q[i]! = u := by
  let S : Finset (Fin (R * C)) :=
    Finset.univ.filter (fun i => visited[i.val]! = true)
  let f : Fin q.size → Fin (R * C) := fun i => ⟨q[i.val]!, (hinv.hq_mem i.val i.isLt).1⟩
  have hfinj : Function.Injective f := by
    intro i j hij
    have hval : q[i.val]! = q[j.val]! := congrArg Fin.val hij
    exact Fin.ext (hinv.hq_inj i.val j.val i.isLt j.isLt hval)
  have hsub : Finset.univ.image f ⊆ S := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, f]
    exact (hinv.hq_mem i.val i.isLt).2
  have hcard : S.card ≤ (Finset.univ.image f).card := by
    rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
    rw [hinv.hq_sz, hinv.hcnt]
  have heq : Finset.univ.image f = S := Finset.eq_of_subset_of_card_le hsub hcard
  have hmem : (⟨u, hu⟩ : Fin (R * C)) ∈ Finset.univ.image f := by
    rw [heq]; simp [S, hvis]
  rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
  exact ⟨i.val, i.isLt, congrArg Fin.val hi⟩

private lemma p2BfsVisit_preserves {R C : Nat} [NeZero R] [NeZero C] {sol : Array TraceCell}
    {start : Nat} {hstart : start < R * C}
    {visited : Array Bool} {q : Array Nat} {qh visCount : Nat}
    (hinv : p2BfsInv R C sol start hstart visited q qh visCount)
    {u v : Nat} (hu : u < R * C) (hv : v < R * C)
    (hvisU : visited[u]! = true)
    (hadj : pipeAdj R C (p2Mat R C sol) (p2Coord R C u hu) (p2Coord R C v hv)) :
    let res := p2BfsVisit visited q visCount v
    p2BfsInv R C sol start hstart res.1 res.2.1 qh res.2.2 ∧
    res.1[v]! = true ∧
    (∀ w : Nat, visited[w]! = true → res.1[w]! = true) ∧
    (∀ i, i < q.size → res.2.1[i]! = q[i]!) := by
  dsimp only [p2BfsVisit]
  by_cases hvv : visited[v]! = true
  · rw [if_pos hvv]
    exact ⟨hinv, hvv, fun _ hw => hw, fun _ _ => rfl⟩
  · have hvvf : visited[v]! = false := Bool.eq_false_iff.mpr hvv
    rw [if_neg hvv]
    have hv_sz : v < visited.size := by rw [hinv.hvis_sz]; exact hv
    have hget_set : ∀ w : Nat, (visited.set! v true)[w]! = if w = v then true else visited[w]! :=
      fun w => p2_arr_get!_set! visited v w true hv_sz
    have hq_push_get : ∀ i : Nat, i < (q.push v).size →
        (q.push v)[i]! = if i < q.size then q[i]! else v :=
      fun i hi => p2_arr_get!_push q i v hi
    have hmono : ∀ w : Nat, visited[w]! = true → (visited.set! v true)[w]! = true := by
      intro w hw; rw [hget_set]; split_ifs <;> first | rfl | exact hw
    have hreachV : sol[v]! ≠ .obstruction ∧ sol[v]! ≠ .damaged ∧
        Relation.ReflTransGen (pipeAdj R C (p2Mat R C sol))
          (p2Coord R C start hstart) (p2Coord R C v hv) := by
      have hne := p2_pipeAdj_ne_obs_dam hadj
      have hdiv_mod : (v / C) * C + v % C = v := by rw [Nat.mul_comm]; exact Nat.div_add_mod v C
      simp only [p2Coord, p2Mat, hdiv_mod] at hne
      exact ⟨hne.1, hne.2, Relation.ReflTransGen.tail (hinv.hvis_reach u hu hvisU).2.2 hadj⟩
    have hfilt_eq :
        ((Finset.univ : Finset (Fin (R * C))).filter (fun i => (visited.set! v true)[i.val]! = true)) =
        insert ⟨v, hv⟩ ((Finset.univ : Finset (Fin (R * C))).filter (fun i => visited[i.val]! = true)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hget_set]
      constructor
      · intro h
        by_cases hiv : i.val = v
        · exact Or.inl (Fin.ext hiv)
        · rw [if_neg hiv] at h; exact Or.inr h
      · rintro (rfl | h)
        · simp
        · split_ifs <;> first | rfl | exact h
    have hv_notmem : (⟨v, hv⟩ : Fin (R * C)) ∉
        ((Finset.univ : Finset (Fin (R * C))).filter (fun i => visited[i.val]! = true)) := by
      simp [hvvf]
    refine ⟨?_, by rw [hget_set, if_pos rfl], hmono, fun i hi => by
      rw [hq_push_get i (by rw [Array.size_push]; omega), if_pos hi]⟩
    refine {
      hvis_sz := by rw [Array.size_set!]; exact hinv.hvis_sz
      hstart_vis := hmono start hinv.hstart_vis
      hvis_reach := fun w hw hvw => by
        rw [hget_set] at hvw
        by_cases hwv : w = v
        · subst hwv; exact hreachV
        · rw [if_neg hwv] at hvw; exact hinv.hvis_reach w hw hvw
      hcnt := by
        rw [hfilt_eq, Finset.card_insert_of_notMem hv_notmem, ← hinv.hcnt]
      hq_sz := by rw [Array.size_push, hinv.hq_sz]
      hqh_le := by rw [Array.size_push]; exact Nat.le_succ_of_le hinv.hqh_le
      hq_mem := fun i hi => by
        rw [hq_push_get i hi]
        by_cases hiq : i < q.size
        · rw [if_pos hiq]
          rcases hinv.hq_mem i hiq with ⟨hlt, hvis⟩
          exact ⟨hlt, hmono _ hvis⟩
        · rw [if_neg hiq]
          exact ⟨hv, by rw [hget_set, if_pos rfl]⟩
      hq_inj := fun i j hi hj heq => by
        rw [hq_push_get i hi, hq_push_get j hj] at heq
        rw [Array.size_push] at hi hj
        by_cases hiq : i < q.size <;> by_cases hjq : j < q.size
        · rw [if_pos hiq, if_pos hjq] at heq; exact hinv.hq_inj i j hiq hjq heq
        · rw [if_pos hiq, if_neg hjq] at heq
          have := (hinv.hq_mem i hiq).2
          rw [heq] at this; exact absurd this hvv
        · rw [if_neg hiq, if_pos hjq] at heq
          have := (hinv.hq_mem j hjq).2
          rw [← heq] at this; exact absurd this hvv
        · omega
      hq_done := fun i hi hqi w hw hadj' => by
        have hiq : i < q.size := lt_of_lt_of_le hi hinv.hqh_le
        have hqeq : (q.push v)[i]! = q[i]! := by
          rw [hq_push_get i (by rw [Array.size_push]; omega), if_pos hiq]
        have hqi' : q[i]! < R * C := by rwa [← hqeq]
        have hcoord : p2Coord R C (q.push v)[i]! hqi = p2Coord R C q[i]! hqi' :=
          Prod.ext (Fin.ext (by simp [p2Coord, hqeq])) (Fin.ext (by simp [p2Coord, hqeq]))
        have hadj'' : pipeAdj R C (p2Mat R C sol) (p2Coord R C q[i]! hqi') (p2Coord R C w hw) := by
          rwa [← hcoord]
        exact hmono w (hinv.hq_done i hi hqi' w hw hadj'')
    }

private lemma p2BfsLoop_spec {R C : Nat} [NeZero R] [NeZero C] (sol : Array TraceCell)
    (start : Nat) (hstart : start < R * C) :
    ∀ fuel visited q qh visCount,
      p2BfsInv R C sol start hstart visited q qh visCount →
      R * C ≤ qh + fuel →
      ∃ visited' q' qh' visCount',
        p2BfsLoop R C sol fuel visited q qh visCount = visCount' ∧
        p2BfsInv R C sol start hstart visited' q' qh' visCount' ∧
        qh' = q'.size
  | 0, visited, q, qh, visCount, hinv, hfuel => by
    have hqle := p2BfsInv_q_le_N hinv
    have hqh_eq : qh = q.size := by have := hinv.hqh_le; omega
    exact ⟨visited, q, qh, visCount, rfl, hinv, hqh_eq⟩
  | fuel + 1, visited, q, qh, visCount, hinv, hfuel => by
    unfold p2BfsLoop
    by_cases hq : qh < q.size
    · rw [dif_pos hq]
      set u := q[qh] with hu_def
      have hu_eq : u = q[qh]! := by
        rw [hu_def, getElem!_pos q qh hq]
      have hu_lt : u < R * C := by rw [hu_eq]; exact (hinv.hq_mem qh hq).1
      have hvisU : visited[u]! = true := by rw [hu_eq]; exact (hinv.hq_mem qh hq).2
      have hdiv_mod : (u / C) * C + u % C = u := by rw [Nat.mul_comm]; exact Nat.div_add_mod u C
      have hy_lt : u / C < R := p2_div_lt hu_lt
      have hx_lt : u % C < C := p2_mod_lt hu_lt
      have hCpos : 0 < C := Nat.pos_of_ne_zero (NeZero.ne C)
      -- Step 1: up
      set st1 :=
        if u / C > 0 && cellEdgeReq sol[u]! .up == .on &&
            cellEdgeReq sol[(u / C - 1) * C + u % C]! .down == .on then
          p2BfsVisit visited q visCount ((u / C - 1) * C + u % C)
        else (visited, q, visCount)
      have hst1 : p2BfsInv R C sol start hstart st1.1 st1.2.1 qh st1.2.2 ∧
          (∀ w : Nat, visited[w]! = true → st1.1[w]! = true) ∧
          (∀ i, i < q.size → st1.2.1[i]! = q[i]!) ∧
          (u / C > 0 → cellEdgeReq sol[u]! .up = .on →
            cellEdgeReq sol[(u / C - 1) * C + u % C]! .down = .on →
            st1.1[(u / C - 1) * C + u % C]! = true) := by
        dsimp only [st1]
        by_cases hc : (u / C > 0 && cellEdgeReq sol[u]! .up == .on &&
            cellEdgeReq sol[(u / C - 1) * C + u % C]! .down == .on) = true
        · rw [if_pos hc]
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
          rcases hc with ⟨⟨hypos, hup⟩, hdn⟩
          have hv : (u / C - 1) * C + u % C < R * C := p2_coord_lt (by omega) hx_lt
          have hadj : pipeAdj R C (p2Mat R C sol) (p2Coord R C u hu_lt) (p2Coord R C _ hv) := by
            left
            have hvdiv : ((u / C - 1) * C + u % C) / C = u / C - 1 := by
              rw [Nat.mul_comm, Nat.mul_add_div hCpos, Nat.div_eq_of_lt hx_lt, Nat.add_zero]
            have hvmod : ((u / C - 1) * C + u % C) % C = u % C := by
              rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hx_lt]
            refine ⟨by simp [p2Coord, hvdiv]; omega, Fin.ext (by simp [p2Coord, hvmod]), ?_, ?_⟩
            · simpa [p2Coord, p2Mat, hdiv_mod] using hup
            · simpa [p2Coord, p2Mat, hvdiv, hvmod] using hdn
          have hp := p2BfsVisit_preserves hinv hu_lt hv hvisU hadj
          exact ⟨hp.1, hp.2.2.1, hp.2.2.2, fun _ _ _ => hp.2.1⟩
        · rw [if_neg hc]
          refine ⟨hinv, fun _ hw => hw, fun _ _ => rfl, fun hypos hup hdn => ?_⟩
          exfalso; apply hc
          simp [hypos, hup, hdn]
      -- Step 2: down
      set st2 :=
        if u / C + 1 < R && cellEdgeReq sol[u]! .down == .on &&
            cellEdgeReq sol[(u / C + 1) * C + u % C]! .up == .on then
          p2BfsVisit st1.1 st1.2.1 st1.2.2 ((u / C + 1) * C + u % C)
        else st1
      have hst2 : p2BfsInv R C sol start hstart st2.1 st2.2.1 qh st2.2.2 ∧
          (∀ w : Nat, st1.1[w]! = true → st2.1[w]! = true) ∧
          (∀ i, i < st1.2.1.size → st2.2.1[i]! = st1.2.1[i]!) ∧
          (u / C + 1 < R → cellEdgeReq sol[u]! .down = .on →
            cellEdgeReq sol[(u / C + 1) * C + u % C]! .up = .on →
            st2.1[(u / C + 1) * C + u % C]! = true) := by
        dsimp only [st2]
        by_cases hc : (u / C + 1 < R && cellEdgeReq sol[u]! .down == .on &&
            cellEdgeReq sol[(u / C + 1) * C + u % C]! .up == .on) = true
        · rw [if_pos hc]
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
          rcases hc with ⟨⟨hydn, hdn⟩, hup⟩
          have hv : (u / C + 1) * C + u % C < R * C := p2_coord_lt hydn hx_lt
          have hadj : pipeAdj R C (p2Mat R C sol) (p2Coord R C u hu_lt) (p2Coord R C _ hv) := by
            right; left
            have hvdiv : ((u / C + 1) * C + u % C) / C = u / C + 1 := by
              rw [Nat.mul_comm, Nat.mul_add_div hCpos, Nat.div_eq_of_lt hx_lt, Nat.add_zero]
            have hvmod : ((u / C + 1) * C + u % C) % C = u % C := by
              rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hx_lt]
            refine ⟨by simp [p2Coord, hvdiv], Fin.ext (by simp [p2Coord, hvmod]), ?_, ?_⟩
            · simpa [p2Coord, p2Mat, hdiv_mod] using hdn
            · simpa [p2Coord, p2Mat, hvdiv, hvmod] using hup
          have hp := p2BfsVisit_preserves hst1.1 hu_lt hv (hst1.2.1 u hvisU) hadj
          exact ⟨hp.1, hp.2.2.1, hp.2.2.2, fun _ _ _ => hp.2.1⟩
        · rw [if_neg hc]
          refine ⟨hst1.1, fun _ hw => hw, fun _ _ => rfl, fun hydn hdn hup => ?_⟩
          exfalso; apply hc; simp [hydn, hdn, hup]
      -- Step 3: left
      set st3 :=
        if u % C > 0 && cellEdgeReq sol[u]! .left == .on &&
            cellEdgeReq sol[u / C * C + (u % C - 1)]! .right == .on then
          p2BfsVisit st2.1 st2.2.1 st2.2.2 (u / C * C + (u % C - 1))
        else st2
      have hst3 : p2BfsInv R C sol start hstart st3.1 st3.2.1 qh st3.2.2 ∧
          (∀ w : Nat, st2.1[w]! = true → st3.1[w]! = true) ∧
          (∀ i, i < st2.2.1.size → st3.2.1[i]! = st2.2.1[i]!) ∧
          (u % C > 0 → cellEdgeReq sol[u]! .left = .on →
            cellEdgeReq sol[u / C * C + (u % C - 1)]! .right = .on →
            st3.1[u / C * C + (u % C - 1)]! = true) := by
        dsimp only [st3]
        by_cases hc : (u % C > 0 && cellEdgeReq sol[u]! .left == .on &&
            cellEdgeReq sol[u / C * C + (u % C - 1)]! .right == .on) = true
        · rw [if_pos hc]
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
          rcases hc with ⟨⟨hxpos, hl⟩, hr⟩
          have hv : u / C * C + (u % C - 1) < R * C := p2_coord_lt hy_lt (by omega)
          have hadj : pipeAdj R C (p2Mat R C sol) (p2Coord R C u hu_lt) (p2Coord R C _ hv) := by
            right; right; left
            have hvdiv : (u / C * C + (u % C - 1)) / C = u / C := by
              calc (u / C * C + (u % C - 1)) / C
                  = (C * (u / C) + (u % C - 1)) / C := by rw [Nat.mul_comm (u / C) C]
                _ = u / C + (u % C - 1) / C := Nat.mul_add_div hCpos _ _
                _ = u / C + 0 := by rw [Nat.div_eq_of_lt (a := u % C - 1) (by omega)]
                _ = u / C := Nat.add_zero _
            have hvmod : (u / C * C + (u % C - 1)) % C = u % C - 1 := by
              calc (u / C * C + (u % C - 1)) % C
                  = (C * (u / C) + (u % C - 1)) % C := by rw [Nat.mul_comm (u / C) C]
                _ = (u % C - 1) % C := Nat.mul_add_mod _ _ _
                _ = u % C - 1 := Nat.mod_eq_of_lt (by omega)
            refine ⟨Fin.ext (by simp [p2Coord, hvdiv]), by simp [p2Coord, hvmod]; omega, ?_, ?_⟩
            · simpa [p2Coord, p2Mat, hdiv_mod] using hl
            · simpa [p2Coord, p2Mat, hvdiv, hvmod] using hr
          have hp := p2BfsVisit_preserves hst2.1 hu_lt hv (hst2.2.1 u (hst1.2.1 u hvisU)) hadj
          exact ⟨hp.1, hp.2.2.1, hp.2.2.2, fun _ _ _ => hp.2.1⟩
        · rw [if_neg hc]
          refine ⟨hst2.1, fun _ hw => hw, fun _ _ => rfl, fun hxpos hl hr => ?_⟩
          exfalso; apply hc; simp [hxpos, hl, hr]
      -- Step 4: right
      set st4 :=
        if u % C + 1 < C && cellEdgeReq sol[u]! .right == .on &&
            cellEdgeReq sol[u / C * C + (u % C + 1)]! .left == .on then
          p2BfsVisit st3.1 st3.2.1 st3.2.2 (u / C * C + (u % C + 1))
        else st3
      have hst4 : p2BfsInv R C sol start hstart st4.1 st4.2.1 qh st4.2.2 ∧
          (∀ w : Nat, st3.1[w]! = true → st4.1[w]! = true) ∧
          (∀ i, i < st3.2.1.size → st4.2.1[i]! = st3.2.1[i]!) ∧
          (u % C + 1 < C → cellEdgeReq sol[u]! .right = .on →
            cellEdgeReq sol[u / C * C + (u % C + 1)]! .left = .on →
            st4.1[u / C * C + (u % C + 1)]! = true) := by
        dsimp only [st4]
        by_cases hc : (u % C + 1 < C && cellEdgeReq sol[u]! .right == .on &&
            cellEdgeReq sol[u / C * C + (u % C + 1)]! .left == .on) = true
        · rw [if_pos hc]
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
          rcases hc with ⟨⟨hxr, hr⟩, hl⟩
          have hv : u / C * C + (u % C + 1) < R * C := p2_coord_lt hy_lt hxr
          have hadj : pipeAdj R C (p2Mat R C sol) (p2Coord R C u hu_lt) (p2Coord R C _ hv) := by
            right; right; right
            have hvdiv : (u / C * C + (u % C + 1)) / C = u / C := by
              calc (u / C * C + (u % C + 1)) / C
                  = (C * (u / C) + (u % C + 1)) / C := by rw [Nat.mul_comm (u / C) C]
                _ = u / C + (u % C + 1) / C := Nat.mul_add_div hCpos _ _
                _ = u / C + 0 := by rw [Nat.div_eq_of_lt hxr]
                _ = u / C := Nat.add_zero _
            have hvmod : (u / C * C + (u % C + 1)) % C = u % C + 1 := by
              calc (u / C * C + (u % C + 1)) % C
                  = (C * (u / C) + (u % C + 1)) % C := by rw [Nat.mul_comm (u / C) C]
                _ = (u % C + 1) % C := Nat.mul_add_mod _ _ _
                _ = u % C + 1 := Nat.mod_eq_of_lt hxr
            refine ⟨Fin.ext (by simp [p2Coord, hvdiv]), by simp [p2Coord, hvmod], ?_, ?_⟩
            · simpa [p2Coord, p2Mat, hdiv_mod] using hr
            · simpa [p2Coord, p2Mat, hvdiv, hvmod] using hl
          have hp := p2BfsVisit_preserves hst3.1 hu_lt hv
            (hst3.2.1 u (hst2.2.1 u (hst1.2.1 u hvisU))) hadj
          exact ⟨hp.1, hp.2.2.1, hp.2.2.2, fun _ _ _ => hp.2.1⟩
        · rw [if_neg hc]
          refine ⟨hst3.1, fun _ hw => hw, fun _ _ => rfl, fun hxr hr hl => ?_⟩
          exfalso; apply hc; simp [hxr, hr, hl]
      -- Queue sizes only grow
      have hq_le1 : q.size ≤ st1.2.1.size := by
        dsimp only [st1]; split_ifs
        · unfold p2BfsVisit; split_ifs <;> simp [Array.size_push]
        · exact le_refl _
      have hq_le2 : st1.2.1.size ≤ st2.2.1.size := by
        dsimp only [st2]; split_ifs
        · unfold p2BfsVisit; split_ifs <;> simp [Array.size_push]
        · exact le_refl _
      have hq_le3 : st2.2.1.size ≤ st3.2.1.size := by
        dsimp only [st3]; split_ifs
        · unfold p2BfsVisit; split_ifs <;> simp [Array.size_push]
        · exact le_refl _
      have hq_le4 : st3.2.1.size ≤ st4.2.1.size := by
        dsimp only [st4]; split_ifs
        · unfold p2BfsVisit; split_ifs <;> simp [Array.size_push]
        · exact le_refl _
      have hq4_qh : st4.2.1[qh]! = u := by
        rw [hst4.2.2.1 qh (by omega), hst3.2.2.1 qh (by omega),
            hst2.2.2.1 qh (by omega), hst1.2.2.1 qh hq, ← hu_eq]
      have hinv4 : p2BfsInv R C sol start hstart st4.1 st4.2.1 (qh + 1) st4.2.2 := {
        hvis_sz := hst4.1.hvis_sz
        hstart_vis := hst4.1.hstart_vis
        hvis_reach := hst4.1.hvis_reach
        hcnt := hst4.1.hcnt
        hq_sz := hst4.1.hq_sz
        hqh_le := by omega
        hq_mem := hst4.1.hq_mem
        hq_inj := hst4.1.hq_inj
        hq_done := fun i hi hqi v hv hadj => by
          by_cases hiqh : i < qh
          · exact hst4.1.hq_done i hiqh hqi v hv hadj
          · have hieq : i = qh := by omega
            subst i
            have hcoord_eq : p2Coord R C st4.2.1[qh]! hqi = p2Coord R C u hu_lt := by
              refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> simp [p2Coord, hq4_qh]
            have hadj' : pipeAdj R C (p2Mat R C sol) (p2Coord R C u hu_lt) (p2Coord R C v hv) := by
              rwa [← hcoord_eq]
            have hv_dm : (v / C) * C + v % C = v := by rw [Nat.mul_comm]; exact Nat.div_add_mod v C
            have hv_y : v / C < R := p2_div_lt hv
            have hv_x : v % C < C := p2_mod_lt hv
            rcases hadj' with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
            · simp only [p2Coord, p2Mat, hdiv_mod, hv_dm] at h1 h2 h3 h4
              have h1' : v / C + 1 = u / C := h1
              have h2' : v % C = u % C := congrArg Fin.val h2
              have hvy : v / C = u / C - 1 := Nat.eq_sub_of_add_eq h1'
              have hveq : v = (u / C - 1) * C + u % C := by rw [← hv_dm, h2', hvy]
              rw [hveq] at h4 ⊢
              exact hst4.2.1 _ (hst3.2.1 _ (hst2.2.1 _ (hst1.2.2.2 (by rw [← h1']; exact Nat.succ_pos _) h3 h4)))
            · simp only [p2Coord, p2Mat, hdiv_mod, hv_dm] at h1 h2 h3 h4
              have h1' : u / C + 1 = v / C := h1
              have h2' : v % C = u % C := congrArg Fin.val h2
              have hveq : v = (u / C + 1) * C + u % C := by
                rw [← hv_dm, h2', h1']
              rw [hveq] at h4 ⊢
              exact hst4.2.1 _ (hst3.2.1 _ (hst2.2.2.2 (by omega) h3 h4))
            · simp only [p2Coord, p2Mat, hdiv_mod, hv_dm] at h1 h2 h3 h4
              have h1' : u / C = v / C := congrArg Fin.val h1
              have h2' : v % C + 1 = u % C := h2
              have hvx : v % C = u % C - 1 := by omega
              have hveq : v = u / C * C + (u % C - 1) := by rw [← hv_dm, ← h1', hvx]
              rw [hveq] at h4 ⊢
              exact hst4.2.1 _ (hst3.2.2.2 (by omega) h3 h4)
            · simp only [p2Coord, p2Mat, hdiv_mod, hv_dm] at h1 h2 h3 h4
              have h1' : u / C = v / C := congrArg Fin.val h1
              have h2' : u % C + 1 = v % C := h2
              have hveq : v = u / C * C + (u % C + 1) := by
                rw [← hv_dm, ← h1', h2']
              rw [hveq] at h4 ⊢
              exact hst4.2.2.2 (by omega) h3 h4
      }
      exact p2BfsLoop_spec sol start hstart fuel st4.1 st4.2.1 (qh + 1) st4.2.2 hinv4 (by omega)
    · rw [dif_neg hq]
      have hqh_eq : qh = q.size := by have := hinv.hqh_le; omega
      exact ⟨visited, q, qh, visCount, rfl, hinv, hqh_eq⟩

private lemma p2VerifySolution_iff (grid : Grid) (sol : Array TraceCell) :
    p2VerifySolution grid sol = true ↔
      sol.size = grid.rows * grid.cols ∧
      isValidCompleteSolution grid.rows grid.cols grid.cells (p2Mat grid.rows grid.cols sol) ∧
      isSingleLoop grid.rows grid.cols (p2Mat grid.rows grid.cols sol) := by
  simp only [p2VerifySolution]
  set R := grid.rows
  set C := grid.cols
  set N := R * C
  by_cases hsz : sol.size = N
  · have hszb : (sol.size != N) = false := bne_eq_false_iff_eq.mpr hsz
    rw [hszb, if_neg Bool.false_ne_true]
    by_cases hcells : p2VerifyCellsLoop grid sol 0 N = true
    · rw [hcells]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hvalid := (p2VerifyCellsLoop_iff grid sol).mp hcells
      have hfs := p2FindStartLoop_spec N sol N 0 none 0 (by omega) (fun _ h => by simp at h)
      rcases hfs with ⟨hcnt_eq, hnone_iff, hsome_spec⟩
      simp only [Nat.zero_add, Nat.zero_le, true_and] at hcnt_eq hnone_iff
      have hfilt_nonObs : ((Finset.univ : Finset (Fin N)).filter
          (fun i => i.val < N ∧ sol[i.val]! != .obstruction)) = p2NonObsSet N sol := by
        ext i; simp [p2NonObsSet, i.isLt]
      rw [hfilt_nonObs] at hcnt_eq
      cases hres : p2FindStartLoop sol 0 none 0 N with
      | mk first? totalNonObs =>
        rw [hres] at hcnt_eq hnone_iff hsome_spec
        dsimp only at hcnt_eq hnone_iff hsome_spec ⊢
        cases first? with
        | none =>
          simp only [hsz, hvalid, true_and, true_iff]
          have hallObs : ∀ i : Fin N, sol[i.val]! = .obstruction := fun i =>
            (hnone_iff.mp rfl) i trivial i.isLt
          intro p1 p2 h1 _ _ _
          have hlt := p2_coord_lt p1.1.isLt p1.2.isLt
          exact absurd (hallObs ⟨p1.1.val * C + p1.2.val, hlt⟩) h1
        | some start =>
          rcases hsome_spec start rfl with ⟨hstart, hstart_ne⟩
          have hstart_dam : sol[start]! ≠ .damaged := by
            have hy : start / C < R := p2_div_lt hstart
            have hx : start % C < C := p2_mod_lt hstart
            have hcell := (hvalid ⟨start % C, hx⟩ ⟨start / C, hy⟩).2
            have hdm : (start / C) * grid.cols + start % C = start := by
              rw [Nat.mul_comm]; exact Nat.div_add_mod start C
            intro hd
            simp only [p2Mat, hdm, hd] at hcell
            exact Bool.false_ne_true hcell
          have hinit_inv : p2BfsInv R C sol start hstart
              ((Array.replicate N false).set! start true) #[start] 0 1 := by
            have hget : ∀ w : Nat, ((Array.replicate N false).set! start true)[w]! =
                if w = start then true else false := by
              intro w
              rw [p2_arr_get!_set! _ start w true (by rw [Array.size_replicate]; exact hstart)]
              by_cases hws : w = start
              · simp [hws]
              · rw [if_neg hws, if_neg hws]
                by_cases hwN : w < N
                · rw [getElem!_pos (Array.replicate N false) w (by rw [Array.size_replicate]; exact hwN),
                    Array.getElem_replicate]
                · rw [getElem!_neg (Array.replicate N false) w (by rw [Array.size_replicate]; exact hwN)]; rfl
            have hfilt : ((Finset.univ : Finset (Fin N)).filter
                (fun i => ((Array.replicate N false).set! start true)[i.val]! = true)) =
                {⟨start, hstart⟩} := by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                hget, Fin.ext_iff]
              by_cases his : i.val = start <;> simp [his]
            exact {
              hvis_sz := by simp [N]
              hstart_vis := by rw [hget]; simp
              hvis_reach := fun u hu hvu => by
                rw [hget] at hvu
                have hus : u = start := by by_contra h; rw [if_neg h] at hvu; exact absurd hvu (by decide)
                subst hus; exact ⟨hstart_ne, hstart_dam, Relation.ReflTransGen.refl⟩
              hcnt := by rw [hfilt, Finset.card_singleton]
              hq_sz := rfl
              hqh_le := by simp
              hq_mem := fun i hi => by
                have hi0 : i = 0 := by simp at hi; omega
                subst hi0; exact ⟨hstart, by rw [show (#[start] : Array Nat)[0]! = start from rfl, hget]; simp⟩
              hq_inj := fun i j hi hj _ => by simp at hi hj; omega
              hq_done := fun i hi => by omega
            }
          obtain ⟨visited', q', qh', visCount', hbfs_eq, hinv', hqh_eq⟩ :=
            p2BfsLoop_spec sol start hstart N
              ((Array.replicate N false).set! start true) #[start] 0 1 hinit_inv (by omega)
          dsimp only
          rw [show p2BfsLoop grid.rows grid.cols sol N ((Array.replicate N false).set! start true) #[start] 0 1 =
            visCount' from hbfs_eq]
          simp only [beq_iff_eq, hsz, hvalid, true_and]
          let Vset : Finset (Fin N) :=
            Finset.univ.filter (fun i => visited'[i.val]! = true)
          have hVsub : Vset ⊆ p2NonObsSet N sol := by
            intro i hi
            simp only [Vset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            simp only [p2NonObsSet, Finset.mem_filter, Finset.mem_univ, true_and, bne_iff_ne]
            exact (hinv'.hvis_reach i.val i.isLt hi).1
          constructor
          · intro hcard_eq
            have hVeq : Vset = p2NonObsSet N sol :=
              Finset.eq_of_subset_of_card_le hVsub (by rw [← hcnt_eq, ← hcard_eq, hinv'.hcnt])
            intro p1 p2 h1 _ h2 _
            have hlt1 := p2_coord_lt p1.1.isLt p1.2.isLt
            have hlt2 := p2_coord_lt p2.1.isLt p2.2.isLt
            have hmem1 : (⟨p1.1.val * C + p1.2.val, hlt1⟩ : Fin N) ∈ Vset := by
              rw [hVeq]; simp [p2NonObsSet, p2Mat] at h1 ⊢; exact h1
            have hmem2 : (⟨p2.1.val * C + p2.2.val, hlt2⟩ : Fin N) ∈ Vset := by
              rw [hVeq]; simp [p2NonObsSet, p2Mat] at h2 ⊢; exact h2
            simp only [Vset, Finset.mem_filter, Finset.mem_univ, true_and] at hmem1 hmem2
            have hr1 := (hinv'.hvis_reach _ hlt1 hmem1).2.2
            have hr2 := (hinv'.hvis_reach _ hlt2 hmem2).2.2
            have hCpos : 0 < C := Nat.pos_of_ne_zero (NeZero.ne C)
            have hc1 : p2Coord R C (p1.1.val * C + p1.2.val) hlt1 = p1 := by
              refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
              · simp only [p2Coord]
                rw [Nat.mul_comm, Nat.mul_add_div hCpos, Nat.div_eq_of_lt p1.2.isLt, Nat.add_zero]
              · simp only [p2Coord]
                rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p1.2.isLt]
            have hc2 : p2Coord R C (p2.1.val * C + p2.2.val) hlt2 = p2 := by
              refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
              · simp only [p2Coord]
                rw [Nat.mul_comm, Nat.mul_add_div hCpos, Nat.div_eq_of_lt p2.2.isLt, Nat.add_zero]
              · simp only [p2Coord]
                rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p2.2.isLt]
            rw [hc1] at hr1; rw [hc2] at hr2
            exact Relation.ReflTransGen.trans (p2_pipeAdj_reflTransGen_symm hr1) hr2
          · intro hloop
            have hCpos : 0 < C := Nat.pos_of_ne_zero (NeZero.ne C)
            have hreach_vis : ∀ p : Fin R × Fin C,
                Relation.ReflTransGen (pipeAdj R C (p2Mat R C sol))
                  (p2Coord R C start hstart) p →
                visited'[p.1.val * C + p.2.val]! = true := by
              intro p hreach
              induction hreach with
              | refl =>
                have hdm : (start / C) * C + start % C = start := by
                  rw [Nat.mul_comm]; exact Nat.div_add_mod start C
                simpa [p2Coord, hdm] using hinv'.hstart_vis
              | @tail b c _ hstep ih =>
                have hb_lt := p2_coord_lt b.1.isLt b.2.isLt
                have hc_lt := p2_coord_lt c.1.isLt c.2.isLt
                obtain ⟨idx, hidx_lt, hidx_eq⟩ := p2BfsInv_visited_in_q hinv' hb_lt ih
                have hidx_qh : idx < qh' := by omega
                have hqidx_lt : q'[idx]! < N := by rw [hidx_eq]; exact hb_lt
                have hcoord_b : p2Coord R C q'[idx]! hqidx_lt = b := by
                  refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
                  · simp only [p2Coord, hidx_eq]
                    rw [Nat.mul_comm, Nat.mul_add_div hCpos, Nat.div_eq_of_lt b.2.isLt, Nat.add_zero]
                  · simp only [p2Coord, hidx_eq]
                    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.2.isLt]
                have hcoord_c : p2Coord R C (c.1.val * C + c.2.val) hc_lt = c := by
                  refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
                  · simp only [p2Coord]
                    rw [Nat.mul_comm, Nat.mul_add_div hCpos, Nat.div_eq_of_lt c.2.isLt, Nat.add_zero]
                  · simp only [p2Coord]
                    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt c.2.isLt]
                have hstep' : pipeAdj R C (p2Mat R C sol)
                    (p2Coord R C q'[idx]! hqidx_lt)
                    (p2Coord R C (c.1.val * C + c.2.val) hc_lt) := by
                  rwa [hcoord_b, hcoord_c]
                exact hinv'.hq_done idx hidx_qh hqidx_lt (c.1.val * C + c.2.val) hc_lt hstep'
            have hsub2 : p2NonObsSet N sol ⊆ Vset := by
              intro i hi
              simp only [p2NonObsSet, Finset.mem_filter, Finset.mem_univ, true_and, bne_iff_ne] at hi
              simp only [Vset, Finset.mem_filter, Finset.mem_univ, true_and]
              have hi_dam : sol[i.val]! ≠ .damaged := by
                have hy := p2_div_lt i.isLt
                have hx := p2_mod_lt i.isLt
                have hdm : (i.val / C) * grid.cols + i.val % C = i.val := by
                  rw [Nat.mul_comm]; exact Nat.div_add_mod i.val C
                have hcell := (hvalid ⟨i.val % C, hx⟩ ⟨i.val / C, hy⟩).2
                intro hd
                simp only [p2Mat, hdm, hd] at hcell
                exact Bool.false_ne_true hcell
              have hstart_dm : (start / C) * grid.cols + start % C = start := by
                rw [Nat.mul_comm]; exact Nat.div_add_mod start C
              have hi_dm : (i.val / C) * grid.cols + i.val % C = i.val := by
                rw [Nat.mul_comm]; exact Nat.div_add_mod i.val C
              have hreach := hloop (p2Coord R C start hstart) (p2Coord R C i.val i.isLt)
                (by simpa [p2Coord, p2Mat, hstart_dm] using hstart_ne)
                (by simpa [p2Coord, p2Mat, hstart_dm] using hstart_dam)
                (by simpa [p2Coord, p2Mat, hi_dm] using hi)
                (by simpa [p2Coord, p2Mat, hi_dm] using hi_dam)
              have hvis := hreach_vis (p2Coord R C i.val i.isLt) hreach
              have hi_dm' : (i.val / C) * C + i.val % C = i.val := hi_dm
              simpa [p2Coord, hi_dm'] using hvis
            have hVeq : Vset = p2NonObsSet N sol := Finset.Subset.antisymm hVsub hsub2
            rw [hinv'.hcnt, hcnt_eq, ← hVeq]
    · have hcf : p2VerifyCellsLoop grid sol 0 N = false :=
        Bool.eq_false_iff.mpr hcells
      rw [hcf, Bool.not_false, if_pos rfl]
      simp only [Bool.false_eq_true, false_iff, not_and]
      intro _ hv _
      exact hcells ((p2VerifyCellsLoop_iff grid sol).mpr hv)
  · have hne : (sol.size != N) = true := bne_iff_ne.mpr hsz
    rw [hne, if_pos rfl]
    simp [hsz]

private lemma p2Search_sound (grid : Grid) (totalNonObs : Nat) :
    ∀ fuel st sol, p2Search grid totalNonObs fuel st = some sol →
      sol.size = grid.rows * grid.cols ∧
      isValidCompleteSolution grid.rows grid.cols grid.cells (p2Mat grid.rows grid.cols sol) ∧
      isSingleLoop grid.rows grid.cols (p2Mat grid.rows grid.cols sol)
  | 0, st, sol, h => by
    simp only [p2Search] at h
    split at h
    · simp at h
    · split at h
      · split at h
        · injection h with hsol; subst hsol
          exact (p2VerifySolution_iff grid _).mp ‹_›
        · simp at h
      · simp at h
  | fuel + 1, st, sol, h => by
    simp only [p2Search] at h
    split at h
    · simp at h
    · split at h
      · split at h
        · injection h with hsol; subst hsol
          exact (p2VerifySolution_iff grid _).mp ‹_›
        · simp at h
      · split at h
        · rename_i sol0 hrec
          injection h with hsol; subst hsol
          exact p2Search_sound grid totalNonObs fuel _ sol0 hrec
        · exact p2Search_sound grid totalNonObs fuel _ sol h

/-! ## Section 5B: Propagation Invariants & `p2Search` Completeness -/

private def p2IsGridEdge (R C slot u v : Nat) : Prop :=
  (slot < R * C ∧ slot % C + 1 < C ∧
    ((u = slot ∧ v = slot + 1) ∨ (u = slot + 1 ∧ v = slot))) ∨
  (R * C ≤ slot ∧ slot < 2 * (R * C) ∧ (slot - R * C) / C + 1 < R ∧
    ((u = slot - R * C ∧ v = slot - R * C + C) ∨ (u = slot - R * C + C ∧ v = slot - R * C)))

private lemma p2IsGridEdge_symm {R C slot u v : Nat}
    (h : p2IsGridEdge R C slot u v) : p2IsGridEdge R C slot v u := by
  rcases h with ⟨h1, h2, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨h1, h2, h3, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact Or.inl ⟨h1, h2, Or.inr ⟨rfl, rfl⟩⟩
  · exact Or.inl ⟨h1, h2, Or.inl ⟨rfl, rfl⟩⟩
  · exact Or.inr ⟨h1, h2, h3, Or.inr ⟨rfl, rfl⟩⟩
  · exact Or.inr ⟨h1, h2, h3, Or.inl ⟨rfl, rfl⟩⟩

private lemma p2IsGridEdge_bounds {R C slot u v : Nat}
    (h : p2IsGridEdge R C slot u v) :
    slot < 2 * (R * C) ∧ u < R * C ∧ v < R * C ∧ u ≠ v := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩
  · have hCpos : 0 < C := by omega
    have hdm : (slot / C) * C + slot % C = slot := by rw [Nat.mul_comm]; exact Nat.div_add_mod slot C
    have hy : slot / C < R := p2_div_lt h1
    have hlt1 : slot + 1 < R * C := by
      have := p2_coord_lt hy h2
      omega
    rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨by omega, by omega, by omega, by omega⟩
  · set k := slot - R * C
    have hk : k < R * C := by omega
    have hCpos : 0 < C := Nat.pos_of_ne_zero (fun h0 => by subst h0; simp at hk)
    have hdm : (k / C) * C + k % C = k := by rw [Nat.mul_comm]; exact Nat.div_add_mod k C
    have hx : k % C < C := p2_mod_lt hk
    have hlt2 : k + C < R * C := by
      have := p2_coord_lt h3 hx
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨h2, by omega, by omega, by omega⟩

private lemma p2IsGridEdge_slot_eq_hor {R C slot y x : Nat} (hy : y < R) (hx1 : x + 1 < C)
    (h : p2IsGridEdge R C slot (y * C + x) (y * C + (x + 1))) :
    slot = y * C + x := by
  have hCpos : 0 < C := by omega
  rcases h with ⟨h1, h2, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩ | ⟨h1, h2, h3, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
  · omega
  · omega
  · have : C = 1 := by omega
    omega
  · omega

private lemma p2IsGridEdge_slot_eq_ver {R C slot y x : Nat} (hy1 : y + 1 < R) (hx : x < C)
    (h : p2IsGridEdge R C slot (y * C + x) ((y + 1) * C + x)) :
    slot = R * C + y * C + x := by
  have hCpos : 0 < C := by omega
  rcases h with ⟨h1, h2, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩ | ⟨h1, h2, h3, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
  · rw [Nat.add_mul, Nat.one_mul] at hv
    have : C = 1 := by omega
    omega
  · rw [Nat.add_mul, Nat.one_mul] at hv
    omega
  · omega
  · rw [Nat.add_mul, Nat.one_mul] at hv
    omega

private lemma gridEdgeSlot?_eq_some_iff {R C u v slot : Nat} :
    gridEdgeSlot? R C u v = some slot ↔ p2IsGridEdge R C slot u v := by
  unfold gridEdgeSlot?
  constructor
  · intro h
    by_cases hlt : (u < R * C && v < R * C) = true
    · rw [if_pos hlt] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hlt
      rcases hlt with ⟨hu, hv⟩
      have hCpos : 0 < C := Nat.pos_of_ne_zero (fun h0 => by subst h0; simp at hu)
      have hudm : u / C * C + u % C = u := by rw [Nat.mul_comm]; exact Nat.div_add_mod u C
      have hvdm : v / C * C + v % C = v := by rw [Nat.mul_comm]; exact Nat.div_add_mod v C
      have huy : u / C < R := p2_div_lt hu
      have hux : u % C < C := p2_mod_lt hu
      have hvy : v / C < R := p2_div_lt hv
      have hvx : v % C < C := p2_mod_lt hv
      by_cases hy : (u / C == v / C) = true
      · rw [if_pos hy] at h
        have hyeq : u / C = v / C := beq_iff_eq.mp hy
        by_cases hx1 : (u % C + 1 == v % C) = true
        · rw [if_pos hx1] at h
          have hx1' : u % C + 1 = v % C := beq_iff_eq.mp hx1
          injection h with hs; subst hs
          left
          have hs_eq : u / C * C + u % C = u := hudm
          rw [hs_eq]
          refine ⟨hu, by omega, Or.inl ⟨rfl, by
            have : v = u + 1 := by rw [← hvdm, ← hyeq, ← hx1']; omega
            exact this⟩⟩
        · rw [if_neg hx1] at h
          by_cases hx2 : (v % C + 1 == u % C) = true
          · rw [if_pos hx2] at h
            have hx2' : v % C + 1 = u % C := beq_iff_eq.mp hx2
            injection h with hs; subst hs
            left
            rw [hvdm]
            refine ⟨hv, by omega, Or.inr ⟨by
              have : u = v + 1 := by rw [← hudm, hyeq, ← hx2']; omega
              exact this, rfl⟩⟩
          · rw [if_neg hx2] at h; simp at h
      · rw [if_neg hy] at h
        by_cases hx : (u % C == v % C) = true
        · rw [if_pos hx] at h
          have hxeq : u % C = v % C := beq_iff_eq.mp hx
          by_cases hy1 : (u / C + 1 == v / C) = true
          · rw [if_pos hy1] at h
            have hy1' : u / C + 1 = v / C := beq_iff_eq.mp hy1
            injection h with hs; subst hs
            right
            have hs_eq : R * C + u / C * C + u % C = R * C + u := by omega
            rw [hs_eq]
            refine ⟨by omega, by omega, by simp [Nat.add_sub_cancel_left]; omega,
              Or.inl ⟨by omega, ?_⟩⟩
            rw [Nat.add_sub_cancel_left, ← hvdm, ← hy1', ← hxeq, Nat.add_mul, Nat.one_mul]; omega
          · rw [if_neg hy1] at h
            by_cases hy2 : (v / C + 1 == u / C) = true
            · rw [if_pos hy2] at h
              have hy2' : v / C + 1 = u / C := beq_iff_eq.mp hy2
              injection h with hs; subst hs
              right
              have hs_eq : R * C + v / C * C + v % C = R * C + v := by omega
              rw [hs_eq]
              refine ⟨by omega, by omega, by simp [Nat.add_sub_cancel_left]; omega,
                Or.inr ⟨?_, by omega⟩⟩
              rw [Nat.add_sub_cancel_left, ← hudm, ← hy2', hxeq, Nat.add_mul, Nat.one_mul]; omega
            · rw [if_neg hy2] at h; simp at h
        · rw [if_neg hx] at h; simp at h
    · rw [if_neg hlt] at h; simp at h
  · intro h
    rcases p2IsGridEdge_bounds h with ⟨hsl, hu, hv, hne⟩
    have hlt : (u < R * C && v < R * C) = true := by simp [hu, hv]
    rw [if_pos hlt]
    have hCpos : 0 < C := Nat.pos_of_ne_zero (fun h0 => by subst h0; simp at hu)
    rcases h with ⟨h1, h2, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨h1, h2, h3, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · have hdm : (u / C) * C + u % C = u := by rw [Nat.mul_comm]; exact Nat.div_add_mod u C
      have hdv : (u + 1) / C = u / C := by
        calc (u + 1) / C = (C * (u / C) + (u % C + 1)) / C := by rw [Nat.mul_comm C, ← Nat.add_assoc, hdm]
          _ = u / C + (u % C + 1) / C := Nat.mul_add_div hCpos _ _
          _ = u / C + 0 := by rw [Nat.div_eq_of_lt (a := u % C + 1) h2]
          _ = u / C := Nat.add_zero _
      have hmv : (u + 1) % C = u % C + 1 := by
        calc (u + 1) % C = (C * (u / C) + (u % C + 1)) % C := by rw [Nat.mul_comm C, ← Nat.add_assoc, hdm]
          _ = (u % C + 1) % C := Nat.mul_add_mod _ _ _
          _ = u % C + 1 := Nat.mod_eq_of_lt h2
      simp [hdv, hmv, hdm]
    · have hdm : (v / C) * C + v % C = v := by rw [Nat.mul_comm]; exact Nat.div_add_mod v C
      have hdv : (v + 1) / C = v / C := by
        calc (v + 1) / C = (C * (v / C) + (v % C + 1)) / C := by rw [Nat.mul_comm C, ← Nat.add_assoc, hdm]
          _ = v / C + (v % C + 1) / C := Nat.mul_add_div hCpos _ _
          _ = v / C + 0 := by rw [Nat.div_eq_of_lt (a := v % C + 1) h2]
          _ = v / C := Nat.add_zero _
      have hmv : (v + 1) % C = v % C + 1 := by
        calc (v + 1) % C = (C * (v / C) + (v % C + 1)) % C := by rw [Nat.mul_comm C, ← Nat.add_assoc, hdm]
          _ = (v % C + 1) % C := Nat.mul_add_mod _ _ _
          _ = v % C + 1 := Nat.mod_eq_of_lt h2
      have hne_x : (v % C + 1 + 1 == v % C) = false := beq_false_of_ne (by omega)
      simp [hdv, hmv, hdm, hne_x]
    · set k := slot - R * C
      have hdm : (k / C) * C + k % C = k := by rw [Nat.mul_comm]; exact Nat.div_add_mod k C
      have hdv : (k + C) / C = k / C + 1 := Nat.add_div_right k hCpos
      have hmv : (k + C) % C = k % C := Nat.add_mod_right k C
      have hne_y : (k / C == k / C + 1) = false := beq_false_of_ne (by omega)
      simp only [hdv, hmv, hne_y, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
      congr 1; omega
    · set k := slot - R * C
      have hdm : (k / C) * C + k % C = k := by rw [Nat.mul_comm]; exact Nat.div_add_mod k C
      have hdv : (k + C) / C = k / C + 1 := Nat.add_div_right k hCpos
      have hmv : (k + C) % C = k % C := Nat.add_mod_right k C
      have hne_y : (k / C + 1 == k / C) = false := beq_false_of_ne (by omega)
      have hne_y2 : (k / C + 1 + 1 == k / C) = false := beq_false_of_ne (by omega)
      simp only [hdv, hmv, hne_y, hne_y2, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
      congr 1; omega

private def p2EdgeValInSol (R C : Nat) (S : Matrix (Fin R) (Fin C) TraceCell) (slot : Nat) : Bool :=
  if slot < R * C then
    let y := slot / C; let x := slot % C
    if hy : y < R then
      if hx : x < C then
        if _hx1 : x + 1 < C then
          cellEdgeReq (S ⟨y, hy⟩ ⟨x, hx⟩) .right == .on
        else false
      else false
    else false
  else if slot < 2 * (R * C) then
    let k := slot - R * C; let y := k / C; let x := k % C
    if hy : y < R then
      if _hy1 : y + 1 < R then
        if hx : x < C then
          cellEdgeReq (S ⟨y, hy⟩ ⟨x, hx⟩) .down == .on
        else false
      else false
    else false
  else false

private def p2CellDeg (R C u : Nat) (P : Nat → Bool) : Nat :=
  let y := u / C; let x := u % C
  (if y > 0 && P (R * C + (y - 1) * C + x) then 1 else 0) +
  (if y + 1 < R && P (R * C + y * C + x) then 1 else 0) +
  (if x > 0 && P (y * C + (x - 1)) then 1 else 0) +
  (if x + 1 < C && P (y * C + x) then 1 else 0)

private lemma p2_sol_hor_compat {R C : Nat} [NeZero R] [NeZero C]
    {inp S : Matrix (Fin R) (Fin C) TraceCell}
    (hS : isValidCompleteSolution R C inp S)
    (y : Fin R) (x : Nat) (hx : x < C) (hx1 : x + 1 < C) :
    cellEdgeReq (S y ⟨x, hx⟩) .right = .on ↔
      cellEdgeReq (S y ⟨x + 1, hx1⟩) .left = .on := by
  have h1 := (hS ⟨x, hx⟩ y).2
  have h2 := (hS ⟨x + 1, hx1⟩ y).2
  have hadd : (⟨x, hx⟩ : Fin C) + 1 = ⟨x + 1, hx1⟩ :=
    Fin.ext (p2_fin_add_one_val ⟨x, hx⟩ hx1)
  have hsub : (⟨x + 1, hx1⟩ : Fin C) - 1 = ⟨x, hx⟩ :=
    Fin.ext (by rw [p2_fin_sub_one_val ⟨x + 1, hx1⟩ (Nat.succ_pos x)]; simp)
  constructor
  · intro hr
    have hrv : isRightValid R C false ⟨x, hx⟩ y S := by
      cases hc : S y ⟨x, hx⟩ <;> rw [hc] at hr h1 <;> simp [cellEdgeReq] at hr
      all_goals exact h1.2
    rcases hrv with ⟨_, hm⟩
    rw [hadd] at hm
    cases hc2 : S y ⟨x + 1, hx1⟩ <;> rw [hc2] at hm <;> simp [cellEdgeReq] at hm ⊢
  · intro hl
    have hlv : isLeftValid R C false ⟨x + 1, hx1⟩ y S := by
      cases hc : S y ⟨x + 1, hx1⟩ <;> rw [hc] at hl h2 <;> simp [cellEdgeReq] at hl
      · exact h2.1
      · exact h2.2
      · exact h2.2
    rcases hlv with ⟨_, hm⟩
    rw [hsub] at hm
    cases hc1 : S y ⟨x, hx⟩ <;> rw [hc1] at hm <;> simp [cellEdgeReq] at hm ⊢

private lemma p2_sol_ver_compat {R C : Nat} [NeZero R] [NeZero C]
    {inp S : Matrix (Fin R) (Fin C) TraceCell}
    (hS : isValidCompleteSolution R C inp S)
    (y : Nat) (hy : y < R) (hy1 : y + 1 < R) (x : Fin C) :
    cellEdgeReq (S ⟨y, hy⟩ x) .down = .on ↔
      cellEdgeReq (S ⟨y + 1, hy1⟩ x) .up = .on := by
  have h1 := (hS x ⟨y, hy⟩).2
  have h2 := (hS x ⟨y + 1, hy1⟩).2
  have hadd : (⟨y, hy⟩ : Fin R) + 1 = ⟨y + 1, hy1⟩ :=
    Fin.ext (p2_fin_add_one_val ⟨y, hy⟩ hy1)
  have hsub : (⟨y + 1, hy1⟩ : Fin R) - 1 = ⟨y, hy⟩ :=
    Fin.ext (by rw [p2_fin_sub_one_val ⟨y + 1, hy1⟩ (Nat.succ_pos y)]; simp)
  constructor
  · intro hd
    have hdv : isDownValid R C false x ⟨y, hy⟩ S := by
      cases hc : S ⟨y, hy⟩ x <;> rw [hc] at hd h1 <;> simp [cellEdgeReq] at hd
      · exact h1.2
      · exact h1.1
      · exact h1.1
    rcases hdv with ⟨_, hm⟩
    rw [hadd] at hm
    cases hc2 : S ⟨y + 1, hy1⟩ x <;> rw [hc2] at hm <;> simp [cellEdgeReq] at hm ⊢
  · intro hu
    have huv : isUpValid R C false x ⟨y + 1, hy1⟩ S := by
      cases hc : S ⟨y + 1, hy1⟩ x <;> rw [hc] at hu h2 <;> simp [cellEdgeReq] at hu
      all_goals exact h2.1
    rcases huv with ⟨_, hm⟩
    rw [hsub] at hm
    cases hc1 : S ⟨y, hy⟩ x <;> rw [hc1] at hm <;> simp [cellEdgeReq] at hm ⊢

private lemma p2EdgeValInSol_hor {R C : Nat} [NeZero R] [NeZero C]
    (S : Matrix (Fin R) (Fin C) TraceCell)
    (y x : Nat) (hy : y < R) (hx : x < C) (hx1 : x + 1 < C) :
    p2EdgeValInSol R C S (y * C + x) = (cellEdgeReq (S ⟨y, hy⟩ ⟨x, hx⟩) .right == .on) := by
  have hCpos : 0 < C := by omega
  have hlt : y * C + x < R * C := p2_coord_lt hy hx
  have hdiv : (y * C + x) / C = y := by
    rw [Nat.mul_comm, Nat.mul_add_div hCpos, Nat.div_eq_of_lt hx, Nat.add_zero]
  have hmod : (y * C + x) % C = x := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hx]
  unfold p2EdgeValInSol
  simp only [hlt, ↓reduceIte, hdiv, hmod, hy, hx, hx1, ↓reduceDIte]

private lemma p2EdgeValInSol_ver {R C : Nat} [NeZero R] [NeZero C]
    (S : Matrix (Fin R) (Fin C) TraceCell)
    (y x : Nat) (hy : y < R) (hy1 : y + 1 < R) (hx : x < C) :
    p2EdgeValInSol R C S (R * C + y * C + x) = (cellEdgeReq (S ⟨y, hy⟩ ⟨x, hx⟩) .down == .on) := by
  have hCpos : 0 < C := by omega
  have hlt : y * C + x < R * C := p2_coord_lt hy hx
  have hge : ¬ (R * C + y * C + x < R * C) := by omega
  have hlt2 : R * C + y * C + x < 2 * (R * C) := by omega
  have hsub : R * C + y * C + x - R * C = y * C + x := by omega
  have hdiv : (y * C + x) / C = y := by
    rw [Nat.mul_comm, Nat.mul_add_div hCpos, Nat.div_eq_of_lt hx, Nat.add_zero]
  have hmod : (y * C + x) % C = x := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hx]
  unfold p2EdgeValInSol
  simp only [hge, hlt2, hsub, ↓reduceIte, hdiv, hmod, hy, hy1, hx, ↓reduceDIte]

private lemma p2EdgeValInSol_iff_pipeAdj {R C : Nat} [NeZero R] [NeZero C]
    {inp S : Matrix (Fin R) (Fin C) TraceCell}
    (hS : isValidCompleteSolution R C inp S)
    {slot u v : Nat} (he : p2IsGridEdge R C slot u v)
    (hu : u < R * C) (hv : v < R * C) :
    p2EdgeValInSol R C S slot = true ↔
      pipeAdj R C S (p2Coord R C u hu) (p2Coord R C v hv) := by
  have hCpos : 0 < C := Nat.pos_of_ne_zero (NeZero.ne C)
  rcases he with ⟨h1, h2, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨h1, h2, h3, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · have hy : u / C < R := p2_div_lt hu
    have hx : u % C < C := p2_mod_lt hu
    have hdm : u / C * C + u % C = u := by rw [Nat.mul_comm]; exact Nat.div_add_mod u C
    have hdv : (u + 1) / C = u / C := by
      calc (u + 1) / C = (C * (u / C) + (u % C + 1)) / C := by rw [Nat.mul_comm C, ← Nat.add_assoc, hdm]
        _ = u / C + (u % C + 1) / C := Nat.mul_add_div hCpos _ _
        _ = u / C + 0 := by rw [Nat.div_eq_of_lt (a := u % C + 1) h2]
        _ = u / C := Nat.add_zero _
    have hmv : (u + 1) % C = u % C + 1 := by
      calc (u + 1) % C = (C * (u / C) + (u % C + 1)) % C := by rw [Nat.mul_comm C, ← Nat.add_assoc, hdm]
        _ = (u % C + 1) % C := Nat.mul_add_mod _ _ _
        _ = u % C + 1 := Nat.mod_eq_of_lt h2
    have hval : p2EdgeValInSol R C S u = (cellEdgeReq (S ⟨u / C, hy⟩ ⟨u % C, hx⟩) .right == .on) := by
      have h0 := p2EdgeValInSol_hor S (u / C) (u % C) hy hx h2
      rwa [hdm] at h0
    rw [hval, beq_iff_eq]
    have hcomp := p2_sol_hor_compat hS ⟨u / C, hy⟩ (u % C) hx h2
    constructor
    · intro hr
      right; right; right
      refine ⟨Fin.ext (by simp [p2Coord, hdv]), by simp [p2Coord, hmv], ?_, ?_⟩
      · simpa [p2Coord] using hr
      · have hl := hcomp.mp hr
        convert hl using 2 <;> simp [p2Coord, hdv, hmv]
    · intro hadj
      rcases hadj with ⟨h, _, _, _⟩ | ⟨h, _, _, _⟩ | ⟨_, h, _, _⟩ | ⟨_, _, hr, _⟩
      · simp [p2Coord, hdv] at h
      · simp [p2Coord, hdv] at h
      · simp [p2Coord, hmv] at h; omega
      · simpa [p2Coord] using hr
  · have hy : v / C < R := p2_div_lt hv
    have hx : v % C < C := p2_mod_lt hv
    have hdm : v / C * C + v % C = v := by rw [Nat.mul_comm]; exact Nat.div_add_mod v C
    have hdv : (v + 1) / C = v / C := by
      calc (v + 1) / C = (C * (v / C) + (v % C + 1)) / C := by rw [Nat.mul_comm C, ← Nat.add_assoc, hdm]
        _ = v / C + (v % C + 1) / C := Nat.mul_add_div hCpos _ _
        _ = v / C + 0 := by rw [Nat.div_eq_of_lt (a := v % C + 1) h2]
        _ = v / C := Nat.add_zero _
    have hmv : (v + 1) % C = v % C + 1 := by
      calc (v + 1) % C = (C * (v / C) + (v % C + 1)) % C := by rw [Nat.mul_comm C, ← Nat.add_assoc, hdm]
        _ = (v % C + 1) % C := Nat.mul_add_mod _ _ _
        _ = v % C + 1 := Nat.mod_eq_of_lt h2
    have hval : p2EdgeValInSol R C S v = (cellEdgeReq (S ⟨v / C, hy⟩ ⟨v % C, hx⟩) .right == .on) := by
      have h0 := p2EdgeValInSol_hor S (v / C) (v % C) hy hx h2
      rwa [hdm] at h0
    rw [hval, beq_iff_eq]
    have hcomp := p2_sol_hor_compat hS ⟨v / C, hy⟩ (v % C) hx h2
    constructor
    · intro hr
      right; right; left
      refine ⟨Fin.ext (by simp [p2Coord, hdv]), by simp [p2Coord, hmv], ?_, ?_⟩
      · have hl := hcomp.mp hr
        convert hl using 2 <;> simp [p2Coord, hdv, hmv]
      · simpa [p2Coord] using hr
    · intro hadj
      rcases hadj with ⟨h, _, _, _⟩ | ⟨h, _, _, _⟩ | ⟨_, _, _, hr⟩ | ⟨_, h, _, _⟩
      · simp [p2Coord, hdv] at h
      · simp [p2Coord, hdv] at h
      · simpa [p2Coord] using hr
      · simp [p2Coord, hmv] at h; omega
  · have hy : (slot - R * C) / C < R := p2_div_lt hu
    have hx : (slot - R * C) % C < C := p2_mod_lt hu
    have hdm : (slot - R * C) / C * C + (slot - R * C) % C = slot - R * C := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod _ C
    have hdv : (slot - R * C + C) / C = (slot - R * C) / C + 1 := Nat.add_div_right _ hCpos
    have hmv : (slot - R * C + C) % C = (slot - R * C) % C := Nat.add_mod_right _ C
    have hsl : slot = R * C + (slot - R * C) / C * C + (slot - R * C) % C := by omega
    have hval : p2EdgeValInSol R C S slot =
        (cellEdgeReq (S ⟨(slot - R * C) / C, hy⟩ ⟨(slot - R * C) % C, hx⟩) .down == .on) := by
      have h0 := p2EdgeValInSol_ver S ((slot - R * C) / C) ((slot - R * C) % C) hy h3 hx
      rwa [← hsl] at h0
    rw [hval, beq_iff_eq]
    have hcomp := p2_sol_ver_compat hS ((slot - R * C) / C) hy h3 ⟨(slot - R * C) % C, hx⟩
    constructor
    · intro hd
      right; left
      refine ⟨by simp [p2Coord, hdv], Fin.ext (by simp [p2Coord, hmv]), ?_, ?_⟩
      · simpa [p2Coord] using hd
      · have hup := hcomp.mp hd
        convert hup using 2 <;> simp [p2Coord, hdv, hmv]
    · intro hadj
      rcases hadj with ⟨h, _, _, _⟩ | ⟨_, _, hd, _⟩ | ⟨h, _, _, _⟩ | ⟨h, _, _, _⟩
      · simp [p2Coord, hdv] at h; omega
      · simpa [p2Coord] using hd
      · have := congrArg Fin.val h; simp [p2Coord, hdv] at this
      · have := congrArg Fin.val h; simp [p2Coord, hdv] at this
  · have hy : (slot - R * C) / C < R := p2_div_lt hv
    have hx : (slot - R * C) % C < C := p2_mod_lt hv
    have hdm : (slot - R * C) / C * C + (slot - R * C) % C = slot - R * C := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod _ C
    have hdv : (slot - R * C + C) / C = (slot - R * C) / C + 1 := Nat.add_div_right _ hCpos
    have hmv : (slot - R * C + C) % C = (slot - R * C) % C := Nat.add_mod_right _ C
    have hsl : slot = R * C + (slot - R * C) / C * C + (slot - R * C) % C := by omega
    have hval : p2EdgeValInSol R C S slot =
        (cellEdgeReq (S ⟨(slot - R * C) / C, hy⟩ ⟨(slot - R * C) % C, hx⟩) .down == .on) := by
      have h0 := p2EdgeValInSol_ver S ((slot - R * C) / C) ((slot - R * C) % C) hy h3 hx
      rwa [← hsl] at h0
    rw [hval, beq_iff_eq]
    have hcomp := p2_sol_ver_compat hS ((slot - R * C) / C) hy h3 ⟨(slot - R * C) % C, hx⟩
    constructor
    · intro hd
      left
      refine ⟨by simp [p2Coord, hdv], Fin.ext (by simp [p2Coord, hmv]), ?_, ?_⟩
      · have hup := hcomp.mp hd
        convert hup using 2 <;> simp [p2Coord, hdv, hmv]
      · simpa [p2Coord] using hd
    · intro hadj
      rcases hadj with ⟨_, _, _, hd⟩ | ⟨h, _, _, _⟩ | ⟨h, _, _, _⟩ | ⟨h, _, _, _⟩
      · simpa [p2Coord] using hd
      · simp [p2Coord, hdv] at h; omega
      · have := congrArg Fin.val h; simp [p2Coord, hdv] at this
      · have := congrArg Fin.val h; simp [p2Coord, hdv] at this

private lemma p2CellDeg_sol {R C : Nat} [NeZero R] [NeZero C]
    {inp S : Matrix (Fin R) (Fin C) TraceCell}
    (hS : isValidCompleteSolution R C inp S)
    {u : Nat} (hu : u < R * C) :
    p2CellDeg R C u (p2EdgeValInSol R C S) =
      if S ⟨u / C, p2_div_lt hu⟩ ⟨u % C, p2_mod_lt hu⟩ == .obstruction then 0 else 2 := by
  set y := u / C
  set x := u % C
  have hy : y < R := p2_div_lt hu
  have hx : x < C := p2_mod_lt hu
  have hcell := (hS ⟨x, hx⟩ ⟨y, hy⟩).2
  unfold p2CellDeg
  have hup : (decide (y > 0) && p2EdgeValInSol R C S (R * C + (y - 1) * C + x)) =
      (cellEdgeReq (S ⟨y, hy⟩ ⟨x, hx⟩) .up == .on) := by
    by_cases hy0 : y > 0
    · have hy1 : y - 1 < R := by omega
      have hy1' : y - 1 + 1 < R := by omega
      rw [decide_eq_true hy0, Bool.true_and, p2EdgeValInSol_ver S (y - 1) x hy1 hy1' hx]
      have hcomp := p2_sol_ver_compat hS (y - 1) hy1 hy1' ⟨x, hx⟩
      have hfin : (⟨y - 1 + 1, hy1'⟩ : Fin R) = ⟨y, hy⟩ := Fin.ext (by dsimp; omega)
      rw [hfin] at hcomp
      exact Bool.eq_iff_iff.mpr (by simpa [beq_iff_eq] using hcomp)
    · rw [decide_eq_false hy0, Bool.false_and]
      symm; rw [beq_eq_false_iff_ne]
      intro hreq
      have hupv : isUpValid R C false ⟨x, hx⟩ ⟨y, hy⟩ S := by
        cases hc : S ⟨y, hy⟩ ⟨x, hx⟩ <;> rw [hc] at hreq hcell <;> simp [cellEdgeReq] at hreq
        all_goals exact hcell.1
      have : y > 0 := hupv.1
      exact hy0 this
  have hdn : (decide (y + 1 < R) && p2EdgeValInSol R C S (R * C + y * C + x)) =
      (cellEdgeReq (S ⟨y, hy⟩ ⟨x, hx⟩) .down == .on) := by
    by_cases hy1 : y + 1 < R
    · rw [decide_eq_true hy1, Bool.true_and, p2EdgeValInSol_ver S y x hy hy1 hx]
    · rw [decide_eq_false hy1, Bool.false_and]
      symm; rw [beq_eq_false_iff_ne]
      intro hreq
      have hdnv : isDownValid R C false ⟨x, hx⟩ ⟨y, hy⟩ S := by
        cases hc : S ⟨y, hy⟩ ⟨x, hx⟩ <;> rw [hc] at hreq hcell <;> simp [cellEdgeReq] at hreq
        · exact hcell.2
        · exact hcell.1
        · exact hcell.1
      exact hy1 hdnv.1
  have hlt : (decide (x > 0) && p2EdgeValInSol R C S (y * C + (x - 1))) =
      (cellEdgeReq (S ⟨y, hy⟩ ⟨x, hx⟩) .left == .on) := by
    by_cases hx0 : x > 0
    · have hx1 : x - 1 < C := by omega
      have hx1' : x - 1 + 1 < C := by omega
      rw [decide_eq_true hx0, Bool.true_and, p2EdgeValInSol_hor S y (x - 1) hy hx1 hx1']
      have hcomp := p2_sol_hor_compat hS ⟨y, hy⟩ (x - 1) hx1 hx1'
      have hfin : (⟨x - 1 + 1, hx1'⟩ : Fin C) = ⟨x, hx⟩ := Fin.ext (by dsimp; omega)
      rw [hfin] at hcomp
      exact Bool.eq_iff_iff.mpr (by simpa [beq_iff_eq] using hcomp)
    · rw [decide_eq_false hx0, Bool.false_and]
      symm; rw [beq_eq_false_iff_ne]
      intro hreq
      have hlv : isLeftValid R C false ⟨x, hx⟩ ⟨y, hy⟩ S := by
        cases hc : S ⟨y, hy⟩ ⟨x, hx⟩ <;> rw [hc] at hreq hcell <;> simp [cellEdgeReq] at hreq
        · exact hcell.1
        · exact hcell.2
        · exact hcell.2
      have : x > 0 := hlv.1
      exact hx0 this
  have hrt : (decide (x + 1 < C) && p2EdgeValInSol R C S (y * C + x)) =
      (cellEdgeReq (S ⟨y, hy⟩ ⟨x, hx⟩) .right == .on) := by
    by_cases hx1 : x + 1 < C
    · rw [decide_eq_true hx1, Bool.true_and, p2EdgeValInSol_hor S y x hy hx hx1]
    · rw [decide_eq_false hx1, Bool.false_and]
      symm; rw [beq_eq_false_iff_ne]
      intro hreq
      have hrv : isRightValid R C false ⟨x, hx⟩ ⟨y, hy⟩ S := by
        cases hc : S ⟨y, hy⟩ ⟨x, hx⟩ <;> rw [hc] at hreq hcell <;> simp [cellEdgeReq] at hreq
        all_goals exact hcell.2
      exact hx1 hrv.1
  change (if (decide (y > 0) && p2EdgeValInSol R C S (R * C + (y - 1) * C + x)) = true then 1 else 0) +
      (if (decide (y + 1 < R) && p2EdgeValInSol R C S (R * C + y * C + x)) = true then 1 else 0) +
      (if (decide (x > 0) && p2EdgeValInSol R C S (y * C + (x - 1))) = true then 1 else 0) +
      (if (decide (x + 1 < C) && p2EdgeValInSol R C S (y * C + x)) = true then 1 else 0) = _
  rw [hup, hdn, hlt, hrt]
  cases hc : S ⟨y, hy⟩ ⟨x, hx⟩
  · simp [cellEdgeReq]
  · rw [hc] at hcell; exact False.elim (Bool.false_ne_true hcell)
  · simp [cellEdgeReq]
  · simp [cellEdgeReq]
  · simp [cellEdgeReq]
  · simp [cellEdgeReq]
  · simp [cellEdgeReq]
  · simp [cellEdgeReq]

/-- Updating a single grid edge `(slot, u, v)` changes `p2CellDeg` at `u` and `v` by `+1`/`-1`
    and leaves all other cells `w` unchanged. -/
private lemma p2CellDeg_update_slot {R C slot u v w : Nat}
    (he : p2IsGridEdge R C slot u v) (hw : w < R * C)
    (P Q : Nat → Bool)
    (hother : ∀ s, s ≠ slot → Q s = P s) :
    p2CellDeg R C w Q + (if (w = u ∨ w = v) ∧ P slot = true then 1 else 0) =
      p2CellDeg R C w P + (if (w = u ∨ w = v) ∧ Q slot = true then 1 else 0) := by
  have hCpos : 0 < C := Nat.pos_of_ne_zero (fun h0 => by subst h0; simp at hw)
  have hwdm : w / C * C + w % C = w := by rw [Nat.mul_comm]; exact Nat.div_add_mod w C
  have hwy : w / C < R := p2_div_lt hw
  have hwx : w % C < C := p2_mod_lt hw
  unfold p2CellDeg
  have hup_s : w / C > 0 → R * C + (w / C - 1) * C + w % C = R * C + w - C := by
    intro hy0
    have hmul : (w / C - 1) * C + C = w / C * C := by
      have h1 : w / C - 1 + 1 = w / C := by omega
      calc (w / C - 1) * C + C = (w / C - 1) * C + 1 * C := by rw [Nat.one_mul]
        _ = (w / C - 1 + 1) * C := (Nat.add_mul (w / C - 1) 1 C).symm
        _ = w / C * C := by rw [h1]
    have hge : C ≤ w := by
      have : 1 * C ≤ w / C * C := Nat.mul_le_mul_right C hy0
      omega
    omega
  have hdn_s : R * C + w / C * C + w % C = R * C + w := by omega
  have hlt_s : w % C > 0 → w / C * C + (w % C - 1) = w - 1 := by intro hx0; omega
  have hrt_s : w / C * C + w % C = w := hwdm
  rcases he with ⟨h1, h2, hor⟩ | ⟨h1, h2, h3, ver⟩
  · -- Horizontal edge: slot < R * C, slot % C + 1 < C, {u, v} = {slot, slot + 1}
    have hneq_up : ∀ (h : w / C > 0), R * C + (w / C - 1) * C + w % C ≠ slot := by
      intro _; omega
    have hneq_dn : R * C + w / C * C + w % C ≠ slot := by omega
    have hlt_eq : (w % C > 0 ∧ w / C * C + (w % C - 1) = slot) ↔ w = slot + 1 := by
      constructor
      · rintro ⟨hx0, heq⟩; omega
      · intro hw1
        have hsdm : slot / C * C + slot % C = slot := by rw [Nat.mul_comm]; exact Nat.div_add_mod slot C
        have hwy' : w / C = slot / C := by
          rw [hw1]
          calc (slot + 1) / C = (C * (slot / C) + (slot % C + 1)) / C := by
                rw [Nat.mul_comm C, ← Nat.add_assoc, hsdm]
            _ = slot / C + (slot % C + 1) / C := Nat.mul_add_div hCpos _ _
            _ = slot / C + 0 := by rw [Nat.div_eq_of_lt (a := slot % C + 1) h2]
            _ = slot / C := Nat.add_zero _
        have hwx' : w % C = slot % C + 1 := by
          rw [hw1]
          calc (slot + 1) % C = (C * (slot / C) + (slot % C + 1)) % C := by
                rw [Nat.mul_comm C, ← Nat.add_assoc, hsdm]
            _ = (slot % C + 1) % C := Nat.mul_add_mod _ _ _
            _ = slot % C + 1 := Nat.mod_eq_of_lt h2
        refine ⟨by omega, by omega⟩
    have hrt_eq : (w % C + 1 < C ∧ w / C * C + w % C = slot) ↔ w = slot := by
      constructor
      · rintro ⟨_, heq⟩; omega
      · intro hws; subst hws; exact ⟨h2, hwdm⟩
    have huv_iff : (w = u ∨ w = v) ↔ (w = slot ∨ w = slot + 1) := by
      rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Iff.rfl
      · exact Or.comm
    have hq_up : (decide (w / C > 0) && Q (R * C + (w / C - 1) * C + w % C)) =
        (decide (w / C > 0) && P (R * C + (w / C - 1) * C + w % C)) := by
      by_cases hy0 : w / C > 0
      · rw [decide_eq_true hy0, Bool.true_and, Bool.true_and, hother _ (hneq_up hy0)]
      · rw [decide_eq_false hy0, Bool.false_and, Bool.false_and]
    have hq_dn : (decide (w / C + 1 < R) && Q (R * C + w / C * C + w % C)) =
        (decide (w / C + 1 < R) && P (R * C + w / C * C + w % C)) := by
      rw [hother _ hneq_dn]
    change (if (decide (w / C > 0) && Q (R * C + (w / C - 1) * C + w % C)) = true then 1 else 0) +
        (if (decide (w / C + 1 < R) && Q (R * C + w / C * C + w % C)) = true then 1 else 0) +
        (if (decide (w % C > 0) && Q (w / C * C + (w % C - 1))) = true then 1 else 0) +
        (if (decide (w % C + 1 < C) && Q (w / C * C + w % C)) = true then 1 else 0) + _ =
      (if (decide (w / C > 0) && P (R * C + (w / C - 1) * C + w % C)) = true then 1 else 0) +
        (if (decide (w / C + 1 < R) && P (R * C + w / C * C + w % C)) = true then 1 else 0) +
        (if (decide (w % C > 0) && P (w / C * C + (w % C - 1))) = true then 1 else 0) +
        (if (decide (w % C + 1 < C) && P (w / C * C + w % C)) = true then 1 else 0) + _
    rw [hq_up, hq_dn]
    by_cases hw0 : w = slot
    · have hne1 : w ≠ slot + 1 := by omega
      have hlt_ne : ¬ (w % C > 0 ∧ w / C * C + (w % C - 1) = slot) := fun h => hne1 (hlt_eq.mp h)
      have hrt_yes : w % C + 1 < C ∧ w / C * C + w % C = slot := hrt_eq.mpr hw0
      have hq_lt : (decide (w % C > 0) && Q (w / C * C + (w % C - 1))) =
          (decide (w % C > 0) && P (w / C * C + (w % C - 1))) := by
        by_cases hx0 : w % C > 0
        · rw [decide_eq_true hx0, Bool.true_and, Bool.true_and,
            hother _ (fun heq => hlt_ne ⟨hx0, heq⟩)]
        · rw [decide_eq_false hx0, Bool.false_and, Bool.false_and]
      rw [hq_lt, hrt_yes.2, decide_eq_true hrt_yes.1, Bool.true_and, Bool.true_and]
      have huv : w = u ∨ w = v := huv_iff.mpr (Or.inl hw0)
      simp only [huv, true_and]
      cases P slot <;> cases Q slot <;> simp <;> omega
    · by_cases hw1 : w = slot + 1
      · have hrt_ne : ¬ (w % C + 1 < C ∧ w / C * C + w % C = slot) := fun h => hw0 (hrt_eq.mp h)
        have hlt_yes : w % C > 0 ∧ w / C * C + (w % C - 1) = slot := hlt_eq.mpr hw1
        have hq_rt : (decide (w % C + 1 < C) && Q (w / C * C + w % C)) =
            (decide (w % C + 1 < C) && P (w / C * C + w % C)) := by
          by_cases hx1 : w % C + 1 < C
          · rw [decide_eq_true hx1, Bool.true_and, Bool.true_and,
              hother _ (fun heq => hrt_ne ⟨hx1, heq⟩)]
          · rw [decide_eq_false hx1, Bool.false_and, Bool.false_and]
        rw [hq_rt, hlt_yes.2, decide_eq_true hlt_yes.1, Bool.true_and, Bool.true_and]
        have huv : w = u ∨ w = v := huv_iff.mpr (Or.inr hw1)
        simp only [huv, true_and]
        cases P slot <;> cases Q slot <;> simp <;> omega
      · have hlt_ne : ¬ (w % C > 0 ∧ w / C * C + (w % C - 1) = slot) := fun h => hw1 (hlt_eq.mp h)
        have hrt_ne : ¬ (w % C + 1 < C ∧ w / C * C + w % C = slot) := fun h => hw0 (hrt_eq.mp h)
        have hq_lt : (decide (w % C > 0) && Q (w / C * C + (w % C - 1))) =
            (decide (w % C > 0) && P (w / C * C + (w % C - 1))) := by
          by_cases hx0 : w % C > 0
          · rw [decide_eq_true hx0, Bool.true_and, Bool.true_and,
              hother _ (fun heq => hlt_ne ⟨hx0, heq⟩)]
          · rw [decide_eq_false hx0, Bool.false_and, Bool.false_and]
        have hq_rt : (decide (w % C + 1 < C) && Q (w / C * C + w % C)) =
            (decide (w % C + 1 < C) && P (w / C * C + w % C)) := by
          by_cases hx1 : w % C + 1 < C
          · rw [decide_eq_true hx1, Bool.true_and, Bool.true_and,
              hother _ (fun heq => hrt_ne ⟨hx1, heq⟩)]
          · rw [decide_eq_false hx1, Bool.false_and, Bool.false_and]
        have hnuv : ¬ (w = u ∨ w = v) := fun h => by
          rcases huv_iff.mp h with h | h <;> contradiction
        rw [hq_lt, hq_rt]
        simp only [hnuv, false_and, ↓reduceIte]
  · -- Vertical edge: slot ≥ R * C, k = slot - R * C, k / C + 1 < R, {u, v} = {k, k + C}
    set k := slot - R * C
    have hk : k < R * C := by omega
    have hneq_lt : ∀ (h : w % C > 0), w / C * C + (w % C - 1) ≠ slot := by
      intro _; omega
    have hneq_rt : w / C * C + w % C ≠ slot := by omega
    have hup_eq : (w / C > 0 ∧ R * C + (w / C - 1) * C + w % C = slot) ↔ w = k + C := by
      constructor
      · rintro ⟨hy0, heq⟩
        have := hup_s hy0
        have hge : C ≤ w := by
          have : 1 * C ≤ w / C * C := Nat.mul_le_mul_right C hy0
          omega
        omega
      · intro hwk
        have hwy' : w / C = k / C + 1 := by rw [hwk]; exact Nat.add_div_right k hCpos
        have hwx' : w % C = k % C := by rw [hwk]; exact Nat.add_mod_right k C
        have hkdm : k / C * C + k % C = k := by rw [Nat.mul_comm]; exact Nat.div_add_mod k C
        refine ⟨by rw [hwy']; exact Nat.succ_pos _, ?_⟩
        rw [hwy', hwx']; simp only [Nat.add_sub_cancel]; omega
    have hdn_eq : (w / C + 1 < R ∧ R * C + w / C * C + w % C = slot) ↔ w = k := by
      constructor
      · rintro ⟨_, heq⟩; omega
      · intro hwk; subst hwk; exact ⟨h3, by omega⟩
    have huv_iff : (w = u ∨ w = v) ↔ (w = k ∨ w = k + C) := by
      rcases ver with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Iff.rfl
      · exact Or.comm
    have hq_lt : (decide (w % C > 0) && Q (w / C * C + (w % C - 1))) =
        (decide (w % C > 0) && P (w / C * C + (w % C - 1))) := by
      by_cases hx0 : w % C > 0
      · rw [decide_eq_true hx0, Bool.true_and, Bool.true_and, hother _ (hneq_lt hx0)]
      · rw [decide_eq_false hx0, Bool.false_and, Bool.false_and]
    have hq_rt : (decide (w % C + 1 < C) && Q (w / C * C + w % C)) =
        (decide (w % C + 1 < C) && P (w / C * C + w % C)) := by
      rw [hother _ hneq_rt]
    change (if (decide (w / C > 0) && Q (R * C + (w / C - 1) * C + w % C)) = true then 1 else 0) +
        (if (decide (w / C + 1 < R) && Q (R * C + w / C * C + w % C)) = true then 1 else 0) +
        (if (decide (w % C > 0) && Q (w / C * C + (w % C - 1))) = true then 1 else 0) +
        (if (decide (w % C + 1 < C) && Q (w / C * C + w % C)) = true then 1 else 0) + _ =
      (if (decide (w / C > 0) && P (R * C + (w / C - 1) * C + w % C)) = true then 1 else 0) +
        (if (decide (w / C + 1 < R) && P (R * C + w / C * C + w % C)) = true then 1 else 0) +
        (if (decide (w % C > 0) && P (w / C * C + (w % C - 1))) = true then 1 else 0) +
        (if (decide (w % C + 1 < C) && P (w / C * C + w % C)) = true then 1 else 0) + _
    rw [hq_lt, hq_rt]
    by_cases hw0 : w = k
    · have hne1 : w ≠ k + C := by omega
      have hup_ne : ¬ (w / C > 0 ∧ R * C + (w / C - 1) * C + w % C = slot) := fun h => hne1 (hup_eq.mp h)
      have hdn_yes : w / C + 1 < R ∧ R * C + w / C * C + w % C = slot := hdn_eq.mpr hw0
      have hq_up : (decide (w / C > 0) && Q (R * C + (w / C - 1) * C + w % C)) =
          (decide (w / C > 0) && P (R * C + (w / C - 1) * C + w % C)) := by
        by_cases hy0 : w / C > 0
        · rw [decide_eq_true hy0, Bool.true_and, Bool.true_and,
            hother _ (fun heq => hup_ne ⟨hy0, heq⟩)]
        · rw [decide_eq_false hy0, Bool.false_and, Bool.false_and]
      rw [hq_up, hdn_yes.2, decide_eq_true hdn_yes.1, Bool.true_and, Bool.true_and]
      have huv : w = u ∨ w = v := huv_iff.mpr (Or.inl hw0)
      simp only [huv, true_and]
      cases P slot <;> cases Q slot <;> simp <;> omega
    · by_cases hw1 : w = k + C
      · have hdn_ne : ¬ (w / C + 1 < R ∧ R * C + w / C * C + w % C = slot) := fun h => hw0 (hdn_eq.mp h)
        have hup_yes : w / C > 0 ∧ R * C + (w / C - 1) * C + w % C = slot := hup_eq.mpr hw1
        have hq_dn : (decide (w / C + 1 < R) && Q (R * C + w / C * C + w % C)) =
            (decide (w / C + 1 < R) && P (R * C + w / C * C + w % C)) := by
          by_cases hy1 : w / C + 1 < R
          · rw [decide_eq_true hy1, Bool.true_and, Bool.true_and,
              hother _ (fun heq => hdn_ne ⟨hy1, heq⟩)]
          · rw [decide_eq_false hy1, Bool.false_and, Bool.false_and]
        rw [hq_dn, hup_yes.2, decide_eq_true hup_yes.1, Bool.true_and, Bool.true_and]
        have huv : w = u ∨ w = v := huv_iff.mpr (Or.inr hw1)
        simp only [huv, true_and]
        cases P slot <;> cases Q slot <;> simp <;> omega
      · have hup_ne : ¬ (w / C > 0 ∧ R * C + (w / C - 1) * C + w % C = slot) := fun h => hw1 (hup_eq.mp h)
        have hdn_ne : ¬ (w / C + 1 < R ∧ R * C + w / C * C + w % C = slot) := fun h => hw0 (hdn_eq.mp h)
        have hq_up : (decide (w / C > 0) && Q (R * C + (w / C - 1) * C + w % C)) =
            (decide (w / C > 0) && P (R * C + (w / C - 1) * C + w % C)) := by
          by_cases hy0 : w / C > 0
          · rw [decide_eq_true hy0, Bool.true_and, Bool.true_and,
              hother _ (fun heq => hup_ne ⟨hy0, heq⟩)]
          · rw [decide_eq_false hy0, Bool.false_and, Bool.false_and]
        have hq_dn : (decide (w / C + 1 < R) && Q (R * C + w / C * C + w % C)) =
            (decide (w / C + 1 < R) && P (R * C + w / C * C + w % C)) := by
          by_cases hy1 : w / C + 1 < R
          · rw [decide_eq_true hy1, Bool.true_and, Bool.true_and,
              hother _ (fun heq => hdn_ne ⟨hy1, heq⟩)]
          · rw [decide_eq_false hy1, Bool.false_and, Bool.false_and]
        have hnuv : ¬ (w = u ∨ w = v) := fun h => by
          rcases huv_iff.mp h with h | h <;> contradiction
        rw [hq_up, hq_dn]
        simp only [hnuv, false_and, ↓reduceIte]

private def p2OnAdj (R C : Nat) (edge : Array UInt8) (u v : Fin (R * C)) : Prop :=
  ∃ slot, p2IsGridEdge R C slot u.val v.val ∧ edge[slot]! = 1

private def p2OnReach (R C : Nat) (edge : Array UInt8) (u v : Fin (R * C)) : Prop :=
  Relation.ReflTransGen (p2OnAdj R C edge) u v

private lemma p2OnAdj_symm {R C : Nat} {edge : Array UInt8} {u v : Fin (R * C)}
    (h : p2OnAdj R C edge u v) : p2OnAdj R C edge v u := by
  rcases h with ⟨slot, he, h1⟩
  exact ⟨slot, p2IsGridEdge_symm he, h1⟩

private lemma p2OnReach_symm {R C : Nat} {edge : Array UInt8} {u v : Fin (R * C)}
    (h : p2OnReach R C edge u v) : p2OnReach R C edge v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single (p2OnAdj_symm hstep)) ih

private noncomputable def p2OnComp (R C : Nat) (edge : Array UInt8) (u : Fin (R * C)) :
    Finset (Fin (R * C)) :=
  letI := Classical.decPred (fun v : Fin (R * C) => p2OnReach R C edge u v)
  Finset.univ.filter (fun v => p2OnReach R C edge u v)

private lemma mem_p2OnComp_iff {R C : Nat} {edge : Array UInt8} {u v : Fin (R * C)} :
    v ∈ p2OnComp R C edge u ↔ p2OnReach R C edge u v := by
  classical
  simp [p2OnComp]

private lemma p2OnComp_eq_of_reach {R C : Nat} {edge : Array UInt8} {u v : Fin (R * C)}
    (h : p2OnReach R C edge u v) : p2OnComp R C edge u = p2OnComp R C edge v := by
  ext w
  simp only [mem_p2OnComp_iff]
  exact ⟨fun huw => Relation.ReflTransGen.trans (p2OnReach_symm h) huw,
    fun hvw => Relation.ReflTransGen.trans h hvw⟩

private lemma p2OnComp_disjoint_of_not_reach {R C : Nat} {edge : Array UInt8} {u v : Fin (R * C)}
    (h : ¬ p2OnReach R C edge u v) : Disjoint (p2OnComp R C edge u) (p2OnComp R C edge v) := by
  rw [Finset.disjoint_left]
  intro w hwu hwv
  rw [mem_p2OnComp_iff] at hwu hwv
  exact h (Relation.ReflTransGen.trans hwu (p2OnReach_symm hwv))

private lemma p2OnReach_set_edge {R C : Nat} {edge : Array UInt8} (hesz : edge.size = 2 * (R * C))
    {slot : Nat} {u v : Fin (R * C)} (he : p2IsGridEdge R C slot u.val v.val)
    (x y : Fin (R * C)) :
    p2OnReach R C (edge.set! slot 1) x y ↔
      p2OnReach R C edge x y ∨
      (p2OnReach R C edge x u ∧ p2OnReach R C edge v y) ∨
      (p2OnReach R C edge x v ∧ p2OnReach R C edge u y) := by
  have hsl : slot < edge.size := by rw [hesz]; exact (p2IsGridEdge_bounds he).1
  have hadj_mono : ∀ a b, p2OnAdj R C edge a b → p2OnAdj R C (edge.set! slot 1) a b := by
    intro a b ⟨s, hs, h1⟩
    refine ⟨s, hs, ?_⟩
    rw [p2_arr_get!_set! edge slot s 1 hsl]
    split_ifs <;> first | rfl | exact h1
  have hreach_mono : ∀ a b, p2OnReach R C edge a b → p2OnReach R C (edge.set! slot 1) a b := by
    intro a b h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (hadj_mono _ _ hstep)
  have hnew_uv : p2OnAdj R C (edge.set! slot 1) u v :=
    ⟨slot, he, by rw [p2_arr_get!_set! edge slot slot 1 hsl, if_pos rfl]⟩
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl Relation.ReflTransGen.refl
    | @tail b c _ hstep ih =>
      rcases hstep with ⟨s, hs, h1⟩
      rw [p2_arr_get!_set! edge slot s 1 hsl] at h1
      by_cases hss : s = slot
      · subst hss
        -- {b, c} must be {u, v}
        have hbc : (b = u ∧ c = v) ∨ (b = v ∧ c = u) := by
          rcases he with ⟨_, _, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩ | ⟨_, _, _, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩ <;>
          rcases hs with ⟨_, _, ⟨hb, hc⟩ | ⟨hb, hc⟩⟩ | ⟨_, _, _, ⟨hb, hc⟩ | ⟨hb, hc⟩⟩
          all_goals first
            | exact Or.inl ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
            | exact Or.inr ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
            | omega
        rcases hbc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases ih with hxu | ⟨hxu, _⟩ | ⟨hxv, huu⟩
          · exact Or.inr (Or.inl ⟨hxu, Relation.ReflTransGen.refl⟩)
          · exact Or.inr (Or.inl ⟨hxu, Relation.ReflTransGen.refl⟩)
          · exact Or.inl hxv
        · rcases ih with hxv | ⟨hxu, hvv⟩ | ⟨hxv, _⟩
          · exact Or.inr (Or.inr ⟨hxv, Relation.ReflTransGen.refl⟩)
          · exact Or.inl hxu
          · exact Or.inr (Or.inr ⟨hxv, Relation.ReflTransGen.refl⟩)
      · rw [if_neg hss] at h1
        have hstep0 : p2OnAdj R C edge b c := ⟨s, hs, h1⟩
        rcases ih with hxb | ⟨hxu, hvb⟩ | ⟨hxv, hub⟩
        · exact Or.inl (Relation.ReflTransGen.tail hxb hstep0)
        · exact Or.inr (Or.inl ⟨hxu, Relation.ReflTransGen.tail hvb hstep0⟩)
        · exact Or.inr (Or.inr ⟨hxv, Relation.ReflTransGen.tail hub hstep0⟩)
  · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact hreach_mono _ _ h
    · exact Relation.ReflTransGen.trans (hreach_mono _ _ h1)
        (Relation.ReflTransGen.trans (Relation.ReflTransGen.single hnew_uv) (hreach_mono _ _ h2))
    · exact Relation.ReflTransGen.trans (hreach_mono _ _ h1)
        (Relation.ReflTransGen.trans (Relation.ReflTransGen.single (p2OnAdj_symm hnew_uv))
          (hreach_mono _ _ h2))

private def p2GridNonObsSet (grid : Grid) : Finset (Fin (grid.rows * grid.cols)) :=
  Finset.univ.filter (fun i =>
    grid.cells ⟨i.val / grid.cols, p2_div_lt i.isLt⟩ ⟨i.val % grid.cols, p2_mod_lt i.isLt⟩ != .obstruction)

private structure p2PathInv (grid : Grid) (edge : Array UInt8)
    (onDeg otherEnd pathLen : Array Nat) : Prop where
  he_sz : edge.size = 2 * (grid.rows * grid.cols)
  hod_sz : onDeg.size = grid.rows * grid.cols
  hoe_sz : otherEnd.size = grid.rows * grid.cols
  hpl_sz : pathLen.size = grid.rows * grid.cols
  hod_eq : ∀ u < grid.rows * grid.cols,
    onDeg[u]! = p2CellDeg grid.rows grid.cols u (fun s => edge[s]! == 1)
  hobs_off : ∀ slot u v, p2IsGridEdge grid.rows grid.cols slot u v →
    (hu : u < grid.rows * grid.cols) →
    grid.cells ⟨u / grid.cols, p2_div_lt hu⟩ ⟨u % grid.cols, p2_mod_lt hu⟩ = .obstruction →
    edge[slot]! = 0
  hdeg_le : ∀ u < grid.rows * grid.cols, onDeg[u]! ≤ 2
  hend : ∀ u (hu : u < grid.rows * grid.cols), onDeg[u]! ≤ 1 →
    let a := otherEnd[u]!
    ∃ ha : a < grid.rows * grid.cols,
      p2OnReach grid.rows grid.cols edge ⟨u, hu⟩ ⟨a, ha⟩ ∧
      pathLen[u]! = (p2OnComp grid.rows grid.cols edge ⟨u, hu⟩).card ∧
      (onDeg[u]! = 0 → a = u) ∧
      (onDeg[u]! = 1 → a ≠ u ∧ onDeg[a]! = 1) ∧
      (∀ w (hw : w < grid.rows * grid.cols),
        p2OnReach grid.rows grid.cols edge ⟨u, hu⟩ ⟨w, hw⟩ →
        w ≠ u → w ≠ a → onDeg[w]! = 2)

/-- Key subtour-avoidance lemma: if `(slot, u, v)` closes an `on`-path `u --- v` of length
    `< totalNonObs` in `edge` (where every `edge = 1` edge is `on` in `S`), then `slot`
    MUST be `off` in `S` (otherwise `C_u` would be a closed subtour contradicting `isSingleLoop S`). -/
private lemma p2_no_subtour {grid : Grid}
    {S : Matrix (Fin grid.rows) (Fin grid.cols) TraceCell}
    (hS_valid : isValidCompleteSolution grid.rows grid.cols grid.cells S)
    (hS_loop : isSingleLoop grid.rows grid.cols S)
    {edge : Array UInt8} {onDeg otherEnd pathLen : Array Nat}
    (hinv : p2PathInv grid edge onDeg otherEnd pathLen)
    (hEdgeOn : ∀ s < 2 * (grid.rows * grid.cols), edge[s]! = 1 →
      p2EdgeValInSol grid.rows grid.cols S s = true)
    {slot u v : Nat} (he : p2IsGridEdge grid.rows grid.cols slot u v)
    (hnot1 : edge[slot]! ≠ 1)
    (hu : u < grid.rows * grid.cols)
    (hodU : onDeg[u]! = 1)
    (hoeU : otherEnd[u]! = v)
    (hlen : pathLen[u]! < (p2GridNonObsSet grid).card) :
    p2EdgeValInSol grid.rows grid.cols S slot = false := by
  let R := grid.rows
  let C := grid.cols
  let N := R * C
  have hCpos : 0 < C := Nat.pos_of_ne_zero (NeZero.ne C)
  rcases p2IsGridEdge_bounds he with ⟨hsl, _, hv, huv_ne⟩
  by_contra hnotf
  have hSon : p2EdgeValInSol R C S slot = true := Bool.eq_true_of_not_eq_false hnotf
  obtain ⟨_, hreach_uv, hcard_u, _, hdeg1, hinterior⟩ := hinv.hend u hu (by omega)
  simp only [hoeU] at hreach_uv hdeg1 hinterior
  rcases hdeg1 hodU with ⟨_, hodV⟩
  let Cu : Finset (Fin N) := p2OnComp R C edge ⟨u, hu⟩
  -- Helper: any cell `w` with an incident `edge = 1` is non-obstruction (in both `grid` and `S`).
  have hnonObs_of_deg_pos : ∀ (w : Fin N), 0 < onDeg[w.val]! →
      grid.cells ⟨w.val / C, p2_div_lt w.isLt⟩ ⟨w.val % C, p2_mod_lt w.isLt⟩ ≠ .obstruction := by
    intro w hpos hobs
    have hdeg := hinv.hod_eq w.val w.isLt
    unfold p2CellDeg at hdeg
    have hy := p2_div_lt w.isLt
    have hx := p2_mod_lt w.isLt
    have hdm : w.val / C * C + w.val % C = w.val := by rw [Nat.mul_comm]; exact Nat.div_add_mod w.val C
    have hup0 : w.val / C > 0 → edge[N + (w.val / C - 1) * C + w.val % C]! = 0 := by
      intro hy0
      have hge : p2IsGridEdge R C (N + (w.val / C - 1) * C + w.val % C) w.val ((w.val / C - 1) * C + w.val % C) := by
        right
        have hlt : (w.val / C - 1) * C + w.val % C < N := p2_coord_lt (by omega) hx
        have hsub : N + (w.val / C - 1) * C + w.val % C - N = (w.val / C - 1) * C + w.val % C := by omega
        have hdv : ((w.val / C - 1) * C + w.val % C) / C = w.val / C - 1 := by
          rw [Nat.mul_comm, Nat.mul_add_div hCpos, Nat.div_eq_of_lt hx, Nat.add_zero]
        have hmul : (w.val / C - 1) * C + C = w.val / C * C := by
          have h1 : w.val / C - 1 + 1 = w.val / C := by omega
          calc (w.val / C - 1) * C + C = (w.val / C - 1) * C + 1 * C := by rw [Nat.one_mul]
            _ = (w.val / C - 1 + 1) * C := (Nat.add_mul (w.val / C - 1) 1 C).symm
            _ = w.val / C * C := by rw [h1]
        exact ⟨by omega, by omega, by rw [hsub, hdv]; omega, Or.inr ⟨by omega, by omega⟩⟩
      exact hinv.hobs_off _ _ _ hge w.isLt hobs
    have hdn0 : w.val / C + 1 < R → edge[N + w.val / C * C + w.val % C]! = 0 := by
      intro hy1
      have hge : p2IsGridEdge R C (N + w.val / C * C + w.val % C) w.val (w.val + C) := by
        right
        have hsub : N + w.val / C * C + w.val % C - N = w.val := by omega
        exact ⟨by omega, by omega, by rw [hsub]; exact hy1, Or.inl ⟨by omega, by omega⟩⟩
      exact hinv.hobs_off _ _ _ hge w.isLt hobs
    have hlt0 : w.val % C > 0 → edge[w.val / C * C + (w.val % C - 1)]! = 0 := by
      intro hx0
      have hge : p2IsGridEdge R C (w.val / C * C + (w.val % C - 1)) w.val (w.val / C * C + (w.val % C - 1)) := by
        left
        have hlt : w.val / C * C + (w.val % C - 1) < N := p2_coord_lt hy (by omega)
        have hmv : (w.val / C * C + (w.val % C - 1)) % C = w.val % C - 1 := by
          calc (w.val / C * C + (w.val % C - 1)) % C
              = (C * (w.val / C) + (w.val % C - 1)) % C := by rw [Nat.mul_comm (w.val / C) C]
            _ = (w.val % C - 1) % C := Nat.mul_add_mod _ _ _
            _ = w.val % C - 1 := Nat.mod_eq_of_lt (by omega)
        exact ⟨hlt, by rw [hmv]; omega, Or.inr ⟨by omega, rfl⟩⟩
      exact hinv.hobs_off _ _ _ hge w.isLt hobs
    have hrt0 : w.val % C + 1 < C → edge[w.val / C * C + w.val % C]! = 0 := by
      intro hx1
      have hge : p2IsGridEdge R C (w.val / C * C + w.val % C) w.val (w.val + 1) := by
        left; rw [hdm]; exact ⟨w.isLt, hx1, Or.inl ⟨rfl, rfl⟩⟩
      exact hinv.hobs_off _ _ _ hge w.isLt hobs
    have t1 : (if (decide (w.val / C > 0) && (edge[N + (w.val / C - 1) * C + w.val % C]! == 1)) = true then 1 else 0) = 0 := by
      by_cases h : w.val / C > 0 <;> simp [h, hup0]
    have t2 : (if (decide (w.val / C + 1 < R) && (edge[N + w.val / C * C + w.val % C]! == 1)) = true then 1 else 0) = 0 := by
      by_cases h : w.val / C + 1 < R <;> simp [h, hdn0]
    have t3 : (if (decide (w.val % C > 0) && (edge[w.val / C * C + (w.val % C - 1)]! == 1)) = true then 1 else 0) = 0 := by
      by_cases h : w.val % C > 0 <;> simp [h, hlt0]
    have t4 : (if (decide (w.val % C + 1 < C) && (edge[w.val / C * C + w.val % C]! == 1)) = true then 1 else 0) = 0 := by
      by_cases h : w.val % C + 1 < C <;> simp [h, hrt0]
    change onDeg[w.val]! =
      (if (decide (w.val / C > 0) && (edge[N + (w.val / C - 1) * C + w.val % C]! == 1)) = true then 1 else 0) +
      (if (decide (w.val / C + 1 < R) && (edge[N + w.val / C * C + w.val % C]! == 1)) = true then 1 else 0) +
      (if (decide (w.val % C > 0) && (edge[w.val / C * C + (w.val % C - 1)]! == 1)) = true then 1 else 0) +
      (if (decide (w.val % C + 1 < C) && (edge[w.val / C * C + w.val % C]! == 1)) = true then 1 else 0) at hdeg
    omega
  -- Every `w ∈ Cu` is non-obstruction
  have hCu_sub : Cu ⊆ p2GridNonObsSet grid := by
    intro w hw
    rw [mem_p2OnComp_iff] at hw
    simp only [p2GridNonObsSet, Finset.mem_filter, Finset.mem_univ, true_and, bne_iff_ne]
    by_cases hwu : w.val = u
    · exact hnonObs_of_deg_pos w (by rw [hwu, hodU]; omega)
    · by_cases hwv : w.val = v
      · exact hnonObs_of_deg_pos w (by rw [hwv, hodV]; omega)
      · exact hnonObs_of_deg_pos w (by rw [hinterior w.val w.isLt hw hwu hwv]; omega)
  -- Helper: S agrees with grid on obstructions
  have hS_obs_iff : ∀ (w : Fin N),
      S ⟨w.val / C, p2_div_lt w.isLt⟩ ⟨w.val % C, p2_mod_lt w.isLt⟩ = .obstruction ↔
      grid.cells ⟨w.val / C, p2_div_lt w.isLt⟩ ⟨w.val % C, p2_mod_lt w.isLt⟩ = .obstruction := by
    intro w
    have h1 := (hS_valid ⟨w.val % C, p2_mod_lt w.isLt⟩ ⟨w.val / C, p2_div_lt w.isLt⟩).1
    cases hc : grid.cells ⟨w.val / C, p2_div_lt w.isLt⟩ ⟨w.val % C, p2_mod_lt w.isLt⟩ <;>
      rw [hc] at h1 <;> simp [h1]
  -- Helper: every `S`-edge incident to `w ∈ Cu` stays inside `Cu`!
  have hCu_closed : ∀ (w z : Fin N), w ∈ Cu →
      pipeAdj R C S (p2Coord R C w.val w.isLt) (p2Coord R C z.val z.isLt) → z ∈ Cu := by
    intro w z hwCu hadj
    -- Find the grid edge slot `s` connecting `w` and `z`.
    have hex_slot : ∃ s, p2IsGridEdge R C s w.val z.val := by
      have hwdm : w.val / C * C + w.val % C = w.val := by rw [Nat.mul_comm]; exact Nat.div_add_mod w.val C
      have hzdm : z.val / C * C + z.val % C = z.val := by rw [Nat.mul_comm]; exact Nat.div_add_mod z.val C
      have hwy := p2_div_lt w.isLt; have hwx := p2_mod_lt w.isLt
      have hzy := p2_div_lt z.isLt; have hzx := p2_mod_lt z.isLt
      rcases hadj with ⟨h1, h2, _, _⟩ | ⟨h1, h2, _, _⟩ | ⟨h1, h2, _, _⟩ | ⟨h1, h2, _, _⟩
      · have h1' : z.val / C + 1 = w.val / C := h1
        have h2' : z.val % C = w.val % C := congrArg Fin.val h2
        refine ⟨N + z.val, Or.inr ⟨by omega, by omega, ?_, Or.inr ⟨?_, by omega⟩⟩⟩
        · rw [Nat.add_sub_cancel_left]; omega
        · rw [Nat.add_sub_cancel_left, ← hwdm, ← h1', ← h2', Nat.add_mul, Nat.one_mul]; omega
      · have h1' : w.val / C + 1 = z.val / C := h1
        have h2' : z.val % C = w.val % C := congrArg Fin.val h2
        refine ⟨N + w.val, Or.inr ⟨by omega, by omega, ?_, Or.inl ⟨by omega, ?_⟩⟩⟩
        · rw [Nat.add_sub_cancel_left]; omega
        · rw [Nat.add_sub_cancel_left, ← hzdm, ← h1', h2', Nat.add_mul, Nat.one_mul]; omega
      · have h1' : w.val / C = z.val / C := congrArg Fin.val h1
        have h2' : z.val % C + 1 = w.val % C := h2
        refine ⟨z.val, Or.inl ⟨z.isLt, by omega, Or.inr ⟨?_, rfl⟩⟩⟩
        have : w.val = z.val + 1 := by rw [← hwdm, h1', ← h2']; omega
        exact this
      · have h1' : w.val / C = z.val / C := congrArg Fin.val h1
        have h2' : w.val % C + 1 = z.val % C := h2
        refine ⟨w.val, Or.inl ⟨w.isLt, by omega, Or.inl ⟨rfl, ?_⟩⟩⟩
        have : z.val = w.val + 1 := by rw [← hzdm, ← h1', ← h2']; omega
        exact this
    rcases hex_slot with ⟨s, hs⟩
    have hs_on : p2EdgeValInSol R C S s = true :=
      (p2EdgeValInSol_iff_pipeAdj hS_valid hs w.isLt z.isLt).mpr hadj
    -- Either `edge[s]! = 1` (so `z ∈ Cu` directly), or `s = slot` (so `z ∈ {u, v} ⊆ Cu`),
    -- otherwise `w` would have `> 2` `S`-edges!
    by_cases hs1 : edge[s]! = 1
    · rw [mem_p2OnComp_iff] at hwCu ⊢
      exact Relation.ReflTransGen.tail hwCu ⟨s, hs, hs1⟩
    · by_cases hss : s = slot
      · subst hss
        -- `{w, z} = {u, v}`, so `z = u` or `z = v`, both in `Cu`!
        have he' : p2IsGridEdge R C s u v := he
        have hwz : z.val = u ∨ z.val = v := by
          rcases he' with ⟨_, _, ⟨hu', hv'⟩ | ⟨hu', hv'⟩⟩ | ⟨_, _, _, ⟨hu', hv'⟩ | ⟨hu', hv'⟩⟩ <;>
          rcases hs with ⟨_, _, ⟨hw', hz'⟩ | ⟨hw', hz'⟩⟩ | ⟨_, _, _, ⟨hw', hz'⟩ | ⟨hw', hz'⟩⟩
          all_goals omega
        rw [mem_p2OnComp_iff]
        rcases hwz with hzu | hzv
        · exact (Fin.ext hzu : z = ⟨u, hu⟩) ▸ Relation.ReflTransGen.refl
        · exact (Fin.ext hzv : z = ⟨v, hv⟩) ▸ hreach_uv
      · -- Contradiction: `w` has `onDeg[w]` edges with `edge = 1`, PLUS `s` (`edge[s] ≠ 1`, `S[s] = true`),
        -- AND if `w ∈ {u, v}`, PLUS `slot` (`edge[slot] ≠ 1`, `S[slot] = true`, `slot ≠ s`),
        -- so `p2CellDeg R C w (p2EdgeValInSol R C S) ≥ 3`, contradicting `= 2`!
        exfalso
        have hSdeg := p2CellDeg_sol hS_valid w.isLt
        have hw_noObs : grid.cells ⟨w.val / C, p2_div_lt w.isLt⟩ ⟨w.val % C, p2_mod_lt w.isLt⟩ ≠ .obstruction := by
          have := hCu_sub hwCu
          simp only [p2GridNonObsSet, Finset.mem_filter, Finset.mem_univ, true_and, bne_iff_ne] at this
          exact this
        have hSdeg2 : p2CellDeg R C w.val (p2EdgeValInSol R C S) = 2 := by
          have hw_S_noObs : S ⟨w.val / C, p2_div_lt w.isLt⟩ ⟨w.val % C, p2_mod_lt w.isLt⟩ ≠ .obstruction :=
            (hS_obs_iff w).not.mpr hw_noObs
          rw [show p2CellDeg R C w.val (p2EdgeValInSol R C S) =
              if (S ⟨w.val / C, p2_div_lt w.isLt⟩ ⟨w.val % C, p2_mod_lt w.isLt⟩ == .obstruction) = true
              then 0 else 2 from hSdeg]
          rw [if_neg (by simpa [beq_iff_eq] using hw_S_noObs)]
        -- Helper: `p2CellDeg w P ≤ p2CellDeg w Q` when `P ≤ Q` on all incident valid slots.
        have hle_deg : ∀ (P Q : Nat → Bool),
            (∀ t, (t = N + (w.val / C - 1) * C + w.val % C ∧ w.val / C > 0 ∨
                   t = N + w.val / C * C + w.val % C ∧ w.val / C + 1 < R ∨
                   t = w.val / C * C + (w.val % C - 1) ∧ w.val % C > 0 ∨
                   t = w.val / C * C + w.val % C ∧ w.val % C + 1 < C) →
              P t = true → Q t = true) →
            p2CellDeg R C w.val P ≤ p2CellDeg R C w.val Q := by
          intro P Q hPQ
          unfold p2CellDeg
          have c1 : (if (decide (w.val / C > 0) && P (N + (w.val / C - 1) * C + w.val % C)) = true then 1 else 0) ≤
              (if (decide (w.val / C > 0) && Q (N + (w.val / C - 1) * C + w.val % C)) = true then 1 else 0) := by
            by_cases h : w.val / C > 0
            · cases hp : P (N + (w.val / C - 1) * C + w.val % C)
              · simp [h]
              · simp [h, hPQ _ (Or.inl ⟨rfl, h⟩) hp]
            · simp [h]
          have c2 : (if (decide (w.val / C + 1 < R) && P (N + w.val / C * C + w.val % C)) = true then 1 else 0) ≤
              (if (decide (w.val / C + 1 < R) && Q (N + w.val / C * C + w.val % C)) = true then 1 else 0) := by
            by_cases h : w.val / C + 1 < R
            · cases hp : P (N + w.val / C * C + w.val % C)
              · simp [h]
              · simp [h, hPQ _ (Or.inr (Or.inl ⟨rfl, h⟩)) hp]
            · simp [h]
          have c3 : (if (decide (w.val % C > 0) && P (w.val / C * C + (w.val % C - 1))) = true then 1 else 0) ≤
              (if (decide (w.val % C > 0) && Q (w.val / C * C + (w.val % C - 1))) = true then 1 else 0) := by
            by_cases h : w.val % C > 0
            · cases hp : P (w.val / C * C + (w.val % C - 1))
              · simp [h]
              · simp [h, hPQ _ (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) hp]
            · simp [h]
          have c4 : (if (decide (w.val % C + 1 < C) && P (w.val / C * C + w.val % C)) = true then 1 else 0) ≤
              (if (decide (w.val % C + 1 < C) && Q (w.val / C * C + w.val % C)) = true then 1 else 0) := by
            by_cases h : w.val % C + 1 < C
            · cases hp : P (w.val / C * C + w.val % C)
              · simp [h]
              · simp [h, hPQ _ (Or.inr (Or.inr (Or.inr ⟨rfl, h⟩))) hp]
            · simp [h]
          exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add c1 c2) c3) c4
        -- Define P1 = (edge[t] == 1) ∨ (t == s), and P2 = P1 ∨ (t == slot).
        let P0 : Nat → Bool := fun t => edge[t]! == 1
        let P1 : Nat → Bool := fun t => P0 t || (t == s)
        have hdegP0 : p2CellDeg R C w.val P0 = onDeg[w.val]! := (hinv.hod_eq w.val w.isLt).symm
        have hupd1 := p2CellDeg_update_slot hs w.isLt P0 P1 (fun t ht => by simp [P1, ht])
        have hP0s : P0 s = false := beq_false_of_ne hs1
        have hP1s : P1 s = true := by simp [P1]
        have hdegP1 : p2CellDeg R C w.val P1 = onDeg[w.val]! + 1 := by
          simp only [true_or, hP0s, hP1s, true_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hupd1
          omega
        by_cases hwuv : w.val = u ∨ w.val = v
        · let P2 : Nat → Bool := fun t => P1 t || (t == slot)
          have he' : p2IsGridEdge R C slot u v := he
          have hupd2 := p2CellDeg_update_slot he' w.isLt P1 P2 (fun t ht => by simp [P2, ht])
          have hP1slot : P1 slot = false := by
            simp [P1, P0, beq_false_of_ne hnot1, beq_false_of_ne (Ne.symm hss)]
          have hP2slot : P2 slot = true := by simp [P2]
          have hdegP2 : p2CellDeg R C w.val P2 = onDeg[w.val]! + 2 := by
            simp only [hwuv, hP1slot, hP2slot, true_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hupd2
            omega
          have hle2 : p2CellDeg R C w.val P2 ≤ p2CellDeg R C w.val (p2EdgeValInSol R C S) := by
            apply hle_deg
            intro t ht hP2t
            have ht_lt : t < 2 * N := by
              have hwy := p2_div_lt w.isLt; have hwx := p2_mod_lt w.isLt
              rcases ht with ⟨rfl, hy0⟩ | ⟨rfl, hy1⟩ | ⟨rfl, hx0⟩ | ⟨rfl, hx1⟩
              · have := p2_coord_lt (by omega : w.val / C - 1 < R) hwx; omega
              · have := p2_coord_lt hwy hwx; omega
              · have := p2_coord_lt hwy (by omega : w.val % C - 1 < C); omega
              · have := p2_coord_lt hwy hwx; omega
            simp only [P2, P1, P0, Bool.or_eq_true, beq_iff_eq] at hP2t
            rcases hP2t with (h1 | rfl) | rfl
            · exact hEdgeOn t ht_lt h1
            · exact hs_on
            · exact hSon
          have hod1 : onDeg[w.val]! = 1 := by rcases hwuv with h | h <;> rw [h] <;> assumption
          omega
        · have hle1 : p2CellDeg R C w.val P1 ≤ p2CellDeg R C w.val (p2EdgeValInSol R C S) := by
            apply hle_deg
            intro t ht hP1t
            have ht_lt : t < 2 * N := by
              have hwy := p2_div_lt w.isLt; have hwx := p2_mod_lt w.isLt
              rcases ht with ⟨rfl, hy0⟩ | ⟨rfl, hy1⟩ | ⟨rfl, hx0⟩ | ⟨rfl, hx1⟩
              · have := p2_coord_lt (by omega : w.val / C - 1 < R) hwx; omega
              · have := p2_coord_lt hwy hwx; omega
              · have := p2_coord_lt hwy (by omega : w.val % C - 1 < C); omega
              · have := p2_coord_lt hwy hwx; omega
            simp only [P1, P0, Bool.or_eq_true, beq_iff_eq] at hP1t
            rcases hP1t with h1 | rfl
            · exact hEdgeOn t ht_lt h1
            · exact hs_on
          have hod2 : onDeg[w.val]! = 2 := by
            rw [mem_p2OnComp_iff] at hwCu
            exact hinterior w.val w.isLt hwCu (fun h => hwuv (Or.inl h)) (fun h => hwuv (Or.inr h))
          omega
  -- Now `Cu` has strictly fewer elements than `p2GridNonObsSet grid`, so pick `z ∉ Cu`!
  have hlt_card : Cu.card < (p2GridNonObsSet grid).card := by rw [← hcard_u]; exact hlen
  obtain ⟨z, hz_nonObs, hz_notCu⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_card
  have hu_mem : (⟨u, hu⟩ : Fin N) ∈ Cu := mem_p2OnComp_iff.mpr Relation.ReflTransGen.refl
  have hu_nonObs := hCu_sub hu_mem
  simp only [p2GridNonObsSet, Finset.mem_filter, Finset.mem_univ, true_and, bne_iff_ne] at hu_nonObs hz_nonObs
  have hu_S_noObs : S ⟨u / C, p2_div_lt hu⟩ ⟨u % C, p2_mod_lt hu⟩ ≠ .obstruction :=
    (hS_obs_iff ⟨u, hu⟩).not.mpr hu_nonObs
  have hz_S_noObs : S ⟨z.val / C, p2_div_lt z.isLt⟩ ⟨z.val % C, p2_mod_lt z.isLt⟩ ≠ .obstruction :=
    (hS_obs_iff z).not.mpr hz_nonObs
  have hu_S_noDam : S ⟨u / C, p2_div_lt hu⟩ ⟨u % C, p2_mod_lt hu⟩ ≠ .damaged := by
    intro hd; have h2 := (hS_valid ⟨u % C, p2_mod_lt hu⟩ ⟨u / C, p2_div_lt hu⟩).2
    rw [hd] at h2; exact Bool.false_ne_true h2
  have hz_S_noDam : S ⟨z.val / C, p2_div_lt z.isLt⟩ ⟨z.val % C, p2_mod_lt z.isLt⟩ ≠ .damaged := by
    intro hd; have h2 := (hS_valid ⟨z.val % C, p2_mod_lt z.isLt⟩ ⟨z.val / C, p2_div_lt z.isLt⟩).2
    rw [hd] at h2; exact Bool.false_ne_true h2
  have hreach_S := hS_loop (p2Coord R C u hu) (p2Coord R C z.val z.isLt)
    hu_S_noObs hu_S_noDam hz_S_noObs hz_S_noDam
  -- Every vertex reachable from `u` in `S` stays in `Cu`!
  have hstay : ∀ p : Fin R × Fin C,
      Relation.ReflTransGen (pipeAdj R C S) (p2Coord R C u hu) p →
      (⟨p.1.val * C + p.2.val, p2_coord_lt p.1.isLt p.2.isLt⟩ : Fin N) ∈ Cu := by
    intro p hr
    induction hr with
    | refl =>
      have hdm : u / C * C + u % C = u := by rw [Nat.mul_comm]; exact Nat.div_add_mod u C
      simpa [p2Coord, hdm] using hu_mem
    | @tail b c _ hstep ih =>
      have hb_lt := p2_coord_lt b.1.isLt b.2.isLt
      have hc_lt := p2_coord_lt c.1.isLt c.2.isLt
      have hcb : p2Coord R C (b.1.val * C + b.2.val) hb_lt = b := by
        refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
        · simp only [p2Coord]; rw [Nat.mul_comm, Nat.mul_add_div hCpos, Nat.div_eq_of_lt b.2.isLt, Nat.add_zero]
        · simp only [p2Coord]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.2.isLt]
      have hcc : p2Coord R C (c.1.val * C + c.2.val) hc_lt = c := by
        refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
        · simp only [p2Coord]; rw [Nat.mul_comm, Nat.mul_add_div hCpos, Nat.div_eq_of_lt c.2.isLt, Nat.add_zero]
        · simp only [p2Coord]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt c.2.isLt]
      exact hCu_closed ⟨b.1.val * C + b.2.val, hb_lt⟩ ⟨c.1.val * C + c.2.val, hc_lt⟩ ih
        (by rwa [hcb, hcc])
  have hz_in : z ∈ Cu := by
    have h1 := hstay (p2Coord R C z.val z.isLt) hreach_S
    have hzdm : z.val / C * C + z.val % C = z.val := by rw [Nat.mul_comm]; exact Nat.div_add_mod z.val C
    simpa [p2Coord, hzdm] using h1
  exact hz_notCu hz_in

/-- `p2MergeOn` preserves `p2PathInv` and `contradiction = false` whenever the added edge
    `(slot, u, v)` is `on` in `S` and not yet `1` in `st.edge`. -/
private lemma p2MergeOn_spec {grid : Grid}
    {S : Matrix (Fin grid.rows) (Fin grid.cols) TraceCell}
    (hS_valid : isValidCompleteSolution grid.rows grid.cols grid.cells S)
    (hS_loop : isSingleLoop grid.rows grid.cols S)
    {st : Part2State}
    (hcontra : st.contradiction = false)
    (hinv : p2PathInv grid st.edge st.onDeg st.otherEnd st.pathLen)
    (hEdgeOn : ∀ s < 2 * (grid.rows * grid.cols), st.edge[s]! = 1 →
      p2EdgeValInSol grid.rows grid.cols S s = true)
    {slot u v : Nat} (he : p2IsGridEdge grid.rows grid.cols slot u v)
    (hnot1 : st.edge[slot]! ≠ 1)
    (hSon : p2EdgeValInSol grid.rows grid.cols S slot = true) :
    let res := p2MergeOn (p2GridNonObsSet grid).card st slot u v
    res.1.contradiction = false ∧
    res.1.edge = st.edge.set! slot 1 ∧
    res.1.freeDeg = st.freeDeg ∧
    p2PathInv grid res.1.edge res.1.onDeg res.1.otherEnd res.1.pathLen ∧
    (∀ s < 2 * (grid.rows * grid.cols), res.1.edge[s]! = 1 →
      p2EdgeValInSol grid.rows grid.cols S s = true) ∧
    (∀ a b, res.2 = some (a, b) →
      a < grid.rows * grid.cols ∧ b < grid.rows * grid.cols ∧
      res.1.onDeg[a]! = 1 ∧ res.1.otherEnd[a]! = b ∧
      res.1.pathLen[a]! < (p2GridNonObsSet grid).card) := by
  let R := grid.rows
  let C := grid.cols
  let N := R * C
  have he' : p2IsGridEdge R C slot u v := he
  have hCpos : 0 < C := Nat.pos_of_ne_zero (NeZero.ne C)
  rcases p2IsGridEdge_bounds he' with ⟨hsl, hu, hv, huv_ne⟩
  have hsl_sz : slot < st.edge.size := by rw [hinv.he_sz]; exact hsl
  have hu_od : u < st.onDeg.size := by rw [hinv.hod_sz]; exact hu
  have hv_od : v < st.onDeg.size := by rw [hinv.hod_sz]; exact hv
  -- Helper: any endpoint `w ∈ {u, v}` is non-obstruction (since `slot` is `on` in `S`) and has `onDeg[w]! ≤ 1`!
  have hdeg_le1 : ∀ w, (w = u ∨ w = v) → st.onDeg[w]! ≤ 1 := by
    intro w hwuv
    have hw : w < N := by rcases hwuv with rfl | rfl <;> assumption
    have hSdeg := p2CellDeg_sol hS_valid hw
    have hSdeg_le2 : p2CellDeg R C w (p2EdgeValInSol R C S) ≤ 2 := by
      rw [hSdeg]; split_ifs <;> omega
    let P0 : Nat → Bool := fun t => st.edge[t]! == 1
    let P1 : Nat → Bool := fun t => P0 t || (t == slot)
    have hupd := p2CellDeg_update_slot he' hw P0 P1 (fun t ht => by simp [P1, ht])
    have hP0s : P0 slot = false := beq_false_of_ne hnot1
    have hP1s : P1 slot = true := by simp [P1]
    have hdegP0 : p2CellDeg R C w P0 = st.onDeg[w]! := (hinv.hod_eq w hw).symm
    have hdegP1 : p2CellDeg R C w P1 = st.onDeg[w]! + 1 := by
      simp only [hwuv, hP0s, hP1s, true_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hupd
      omega
    have hle : p2CellDeg R C w P1 ≤ p2CellDeg R C w (p2EdgeValInSol R C S) := by
      unfold p2CellDeg
      have hwy := p2_div_lt hw; have hwx := p2_mod_lt hw
      have hterm : ∀ (b : Bool) (t : Nat), (b = true → t < 2 * N) →
          (if (b && P1 t) = true then 1 else 0) ≤
          (if (b && p2EdgeValInSol R C S t) = true then 1 else 0) := by
        intro b t ht
        cases b
        · simp
        · cases hp : P1 t
          · simp
          · simp only [Bool.true_and, P1, P0, Bool.or_eq_true, beq_iff_eq] at hp ⊢
            rcases hp with h1 | rfl
            · rw [hEdgeOn t (ht rfl) h1]; simp
            · rw [hSon]; simp
      exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        (hterm _ _ (fun h => by have := of_decide_eq_true h; have := p2_coord_lt (by omega : w / C - 1 < R) hwx; omega))
        (hterm _ _ (fun h => by have := p2_coord_lt hwy hwx; omega)))
        (hterm _ _ (fun h => by have := of_decide_eq_true h; have := p2_coord_lt hwy (by omega : w % C - 1 < C); omega)))
        (hterm _ _ (fun h => by have := p2_coord_lt hwy hwx; omega))
    omega
  have hou_le1 : st.onDeg[u]! ≤ 1 := hdeg_le1 u (Or.inl rfl)
  have hov_le1 : st.onDeg[v]! ≤ 1 := hdeg_le1 v (Or.inr rfl)
  have hnot_ge2 : (st.onDeg[u]! >= 2 || st.onDeg[v]! >= 2) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  -- New `edge'` and `onDeg'` properties
  let edge' := st.edge.set! slot 1
  let onDeg' := (st.onDeg.set! u (st.onDeg[u]! + 1)).set! v (st.onDeg[v]! + 1)
  have hedge'_get : ∀ s : Nat, edge'[s]! = if s = slot then 1 else st.edge[s]! :=
    fun s => p2_arr_get!_set! st.edge slot s 1 hsl_sz
  have hod'_get : ∀ w : Nat, onDeg'[w]! =
      if w = v then st.onDeg[v]! + 1 else if w = u then st.onDeg[u]! + 1 else st.onDeg[w]! := by
    intro w
    rw [p2_arr_get!_set! _ v w _ (by rw [Array.size_set!]; exact hv_od)]
    by_cases hwv : w = v
    · simp [hwv]
    · rw [if_neg hwv, if_neg hwv, p2_arr_get!_set! _ u w _ hu_od]
  have hod'_eq : ∀ w < N, onDeg'[w]! = p2CellDeg R C w (fun s => edge'[s]! == 1) := by
    intro w hw
    have hupd := p2CellDeg_update_slot he' hw (fun s => st.edge[s]! == 1) (fun s => edge'[s]! == 1)
      (fun s hs => by rw [hedge'_get s, if_neg hs])
    have hP : (st.edge[slot]! == 1) = false := beq_false_of_ne hnot1
    have hQ : (edge'[slot]! == 1) = true := by rw [hedge'_get slot, if_pos rfl]; rfl
    have h0 : st.onDeg[w]! = p2CellDeg R C w (fun s => st.edge[s]! == 1) := hinv.hod_eq w hw
    rw [hod'_get w]
    by_cases hwv : w = v
    · subst hwv
      simp only [or_true, hP, hQ, true_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hupd ⊢
      omega
    · by_cases hwu : w = u
      · subst hwu
        simp only [true_or, hP, hQ, true_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, hwv] at hupd ⊢
        omega
      · have hnuv : ¬ (w = u ∨ w = v) := fun h => by rcases h with h | h <;> contradiction
        simp only [hnuv, false_and, ↓reduceIte, Nat.add_zero] at hupd
        simp only [hwv, hwu, ↓reduceIte]
        omega
  have hobs_off' : ∀ s x y, p2IsGridEdge R C s x y → (hx : x < N) →
      grid.cells ⟨x / C, p2_div_lt hx⟩ ⟨x % C, p2_mod_lt hx⟩ = .obstruction →
      edge'[s]! = 0 := by
    intro s x y hse hx hobs
    rw [hedge'_get s]
    by_cases hss : s = slot
    · exfalso
      subst hss
      have hSobs : S ⟨x / C, p2_div_lt hx⟩ ⟨x % C, p2_mod_lt hx⟩ = .obstruction := by
        have h1 := (hS_valid ⟨x % C, p2_mod_lt hx⟩ ⟨x / C, p2_div_lt hx⟩).1
        rw [hobs] at h1; exact h1
      have hSdeg := p2CellDeg_sol hS_valid hx
      rw [hSobs] at hSdeg
      simp only [beq_self_eq_true, ↓reduceIte] at hSdeg
      have hy := (p2IsGridEdge_bounds hse).2.2.1
      have hadj := (p2EdgeValInSol_iff_pipeAdj hS_valid hse hx hy).mp hSon
      have hne := p2_pipeAdj_ne_obs_dam (p2_pipeAdj_symm hadj)
      exact hne.1 hSobs
    · rw [if_neg hss]; exact hinv.hobs_off s x y hse hx hobs
  have hdeg_le' : ∀ w < N, onDeg'[w]! ≤ 2 := by
    intro w hw; rw [hod'_get w]
    split_ifs <;> first | omega | exact hinv.hdeg_le w hw
  have hEdgeOn' : ∀ s < 2 * N, edge'[s]! = 1 → p2EdgeValInSol R C S s = true := by
    intro s hs h1
    rw [hedge'_get s] at h1
    by_cases hss : s = slot
    · subst hss; exact hSon
    · rw [if_neg hss] at h1; exact hEdgeOn s hs h1
  -- Extract `hend` at `u` and `v`.
  obtain ⟨ha, hreach_ua, hlen_u, hdeg0_u, hdeg1_u, hint_u⟩ := hinv.hend u hu hou_le1
  obtain ⟨hb, hreach_vb, hlen_v, hdeg0_v, hdeg1_v, hint_v⟩ := hinv.hend v hv hov_le1
  set a := st.otherEnd[u]!
  set b := st.otherEnd[v]!
  -- Unfold `p2MergeOn`
  dsimp only [p2MergeOn]
  rw [hcontra, if_neg Bool.false_ne_true, hnot_ge2, if_neg Bool.false_ne_true]
  by_cases hav : a = v
  · -- Case 1: closing a cycle `v --- u`!
    rw [show (a == v) = true from beq_iff_eq.mpr hav, if_pos rfl]
    -- Must have `onDeg[u]! = 1`, `onDeg[v]! = 1`, and `pathLen[u]! ≥ totalNonObs` by `p2_no_subtour`!
    have hodU1 : st.onDeg[u]! = 1 := by
      by_cases h0 : st.onDeg[u]! = 0
      · exact absurd (hdeg0_u h0 |>.symm.trans hav) huv_ne
      · omega
    have hodV1 : st.onDeg[v]! = 1 := by
      have := (hdeg1_u hodU1).2; rwa [hav] at this
    have hnot_lt : ¬ (st.pathLen[u]! < (p2GridNonObsSet grid).card) := by
      intro hlt
      have hf := p2_no_subtour hS_valid hS_loop hinv hEdgeOn he hnot1 hu hodU1 hav hlt
      rw [hSon] at hf; exact Bool.false_ne_true hf.symm
    have hbad : decide (st.pathLen[u]! < (p2GridNonObsSet grid).card) = false :=
      decide_eq_false hnot_lt
    -- Since `u` and `v` are already in the same component, adding `(u, v)` does NOT change `p2OnReach`!
    have hreach_uv : p2OnReach R C st.edge ⟨u, hu⟩ ⟨v, hv⟩ := by
      have hfin : (⟨a, ha⟩ : Fin N) = ⟨v, hv⟩ := Fin.ext hav
      rwa [hfin] at hreach_ua
    have hreach_iff : ∀ x y : Fin N, p2OnReach R C edge' x y ↔ p2OnReach R C st.edge x y := by
      intro x y
      rw [p2OnReach_set_edge hinv.he_sz (u := ⟨u, hu⟩) (v := ⟨v, hv⟩) he x y]
      constructor
      · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact h
        · exact Relation.ReflTransGen.trans h1 (Relation.ReflTransGen.trans hreach_uv h2)
        · exact Relation.ReflTransGen.trans h1 (Relation.ReflTransGen.trans (p2OnReach_symm hreach_uv) h2)
      · exact Or.inl
    have hcomp_eq : ∀ x : Fin N, p2OnComp R C edge' x = p2OnComp R C st.edge x := by
      intro x; ext y; simp only [mem_p2OnComp_iff, hreach_iff]
    refine ⟨hbad, rfl, rfl, ?_, hEdgeOn', fun _ _ h => by simp at h⟩
    refine {
      he_sz := by rw [Array.size_set!]; exact hinv.he_sz
      hod_sz := by rw [Array.size_set!, Array.size_set!]; exact hinv.hod_sz
      hoe_sz := hinv.hoe_sz
      hpl_sz := hinv.hpl_sz
      hod_eq := hod'_eq
      hobs_off := hobs_off'
      hdeg_le := hdeg_le'
      hend := fun w hw hodW => by
        -- `w` cannot be in `C_u`, because every vertex of `C_u` now has `onDeg' = 2`!
        have hw_ne_u : w ≠ u := by
          intro h; subst w; rw [hod'_get u, if_neg huv_ne, if_pos rfl] at hodW; omega
        have hw_ne_v : w ≠ v := by
          intro h; subst w; rw [hod'_get v, if_pos rfl] at hodW; omega
        have hw_notCu : ¬ p2OnReach R C st.edge ⟨u, hu⟩ ⟨w, hw⟩ := by
          intro hr
          have := hint_u w hw hr hw_ne_u (by rwa [hav])
          rw [hod'_get w, if_neg hw_ne_v, if_neg hw_ne_u] at hodW
          omega
        have hodW_old : onDeg'[w]! = st.onDeg[w]! := by
          rw [hod'_get w, if_neg hw_ne_v, if_neg hw_ne_u]
        rw [hodW_old] at hodW
        obtain ⟨hc, hrc, hlc, h0c, h1c, hintc⟩ := hinv.hend w hw hodW
        refine ⟨hc, (hreach_iff ⟨w, hw⟩ ⟨st.otherEnd[w]!, hc⟩).mpr hrc, by rw [hcomp_eq]; exact hlc,
          fun h0 => h0c (by rwa [← hodW_old]), ?_, ?_⟩
        · intro h1
          rcases h1c (by rwa [← hodW_old]) with ⟨hne, hod_end⟩
          have hc_ne_u : st.otherEnd[w]! ≠ u := by
            intro h
            have hru : p2OnReach R C st.edge ⟨w, hw⟩ ⟨u, hu⟩ := by
              have hfin : (⟨st.otherEnd[w]!, hc⟩ : Fin N) = ⟨u, hu⟩ := Fin.ext h
              rwa [hfin] at hrc
            exact hw_notCu (p2OnReach_symm hru)
          have hc_ne_v : st.otherEnd[w]! ≠ v := by
            intro h
            have hrv : p2OnReach R C st.edge ⟨w, hw⟩ ⟨v, hv⟩ := by
              have hfin : (⟨st.otherEnd[w]!, hc⟩ : Fin N) = ⟨v, hv⟩ := Fin.ext h
              rwa [hfin] at hrc
            exact hw_notCu (Relation.ReflTransGen.trans hreach_uv (p2OnReach_symm hrv))
          refine ⟨hne, ?_⟩
          rw [hod'_get, if_neg hc_ne_v, if_neg hc_ne_u]; exact hod_end
        · intro z hz hrz hzw hzc
          rw [hreach_iff] at hrz
          have hz_ne_u : z ≠ u := by
            intro h
            have hru : p2OnReach R C st.edge ⟨w, hw⟩ ⟨u, hu⟩ := by
              have hfin : (⟨z, hz⟩ : Fin N) = ⟨u, hu⟩ := Fin.ext h
              rwa [hfin] at hrz
            exact hw_notCu (p2OnReach_symm hru)
          have hz_ne_v : z ≠ v := by
            intro h
            have hrv : p2OnReach R C st.edge ⟨w, hw⟩ ⟨v, hv⟩ := by
              have hfin : (⟨z, hz⟩ : Fin N) = ⟨v, hv⟩ := Fin.ext h
              rwa [hfin] at hrz
            exact hw_notCu (Relation.ReflTransGen.trans hreach_uv (p2OnReach_symm hrv))
          rw [hod'_get z, if_neg hz_ne_v, if_neg hz_ne_u]
          exact hintc z hz hrz hzw hzc
    }
  · -- Case 2: merging two distinct components `C_u` and `C_v`!
    rw [show (a == v) = false from beq_false_of_ne hav, if_neg Bool.false_ne_true]
    -- Show `¬ p2OnReach R C st.edge ⟨u, hu⟩ ⟨v, hv⟩` (so `C_u` and `C_v` are disjoint!).
    have hnot_reach_uv : ¬ p2OnReach R C st.edge ⟨u, hu⟩ ⟨v, hv⟩ := by
      intro hr
      have := hint_u v hv hr (Ne.symm huv_ne) (Ne.symm hav)
      omega
    have hdisj : Disjoint (p2OnComp R C st.edge ⟨u, hu⟩) (p2OnComp R C st.edge ⟨v, hv⟩) :=
      p2OnComp_disjoint_of_not_reach hnot_reach_uv
    have hab_ne : a ≠ b := by
      intro h
      have ha_mem : (⟨a, ha⟩ : Fin N) ∈ p2OnComp R C st.edge ⟨u, hu⟩ := mem_p2OnComp_iff.mpr hreach_ua
      have hb_mem : (⟨a, ha⟩ : Fin N) ∈ p2OnComp R C st.edge ⟨v, hv⟩ := by
        have hfin : (⟨b, hb⟩ : Fin N) = ⟨a, ha⟩ := Fin.ext h.symm
        exact mem_p2OnComp_iff.mpr (hfin ▸ hreach_vb)
      exact Finset.disjoint_left.mp hdisj ha_mem hb_mem
    have hbu_ne : b ≠ u := by
      intro h
      have hru : p2OnReach R C st.edge ⟨v, hv⟩ ⟨u, hu⟩ := by
        have hfin : (⟨b, hb⟩ : Fin N) = ⟨u, hu⟩ := Fin.ext h
        rwa [hfin] at hreach_vb
      exact hnot_reach_uv (p2OnReach_symm hru)
    -- New `otherEnd'` and `pathLen'`
    let newLen := st.pathLen[u]! + st.pathLen[v]!
    let otherEnd' := (st.otherEnd.set! a b).set! b a
    let pathLen' := (st.pathLen.set! a newLen).set! b newLen
    have ha_oe : a < st.otherEnd.size := by rw [hinv.hoe_sz]; exact ha
    have hb_oe : b < st.otherEnd.size := by rw [hinv.hoe_sz]; exact hb
    have ha_pl : a < st.pathLen.size := by rw [hinv.hpl_sz]; exact ha
    have hb_pl : b < st.pathLen.size := by rw [hinv.hpl_sz]; exact hb
    have hoe'_get : ∀ w : Nat, otherEnd'[w]! = if w = b then a else if w = a then b else st.otherEnd[w]! := by
      intro w
      rw [p2_arr_get!_set! _ b w a (by rw [Array.size_set!]; exact hb_oe)]
      by_cases hwb : w = b
      · simp [hwb]
      · rw [if_neg hwb, if_neg hwb, p2_arr_get!_set! _ a w b ha_oe]
    have hpl'_get : ∀ w : Nat, pathLen'[w]! = if w = b then newLen else if w = a then newLen else st.pathLen[w]! := by
      intro w
      rw [p2_arr_get!_set! _ b w newLen (by rw [Array.size_set!]; exact hb_pl)]
      by_cases hwb : w = b
      · simp [hwb]
      · rw [if_neg hwb, if_neg hwb, p2_arr_get!_set! _ a w newLen ha_pl]
    -- New `onDeg'` at `a` and `b` is `1`!
    have hod'_a : onDeg'[a]! = 1 := by
      rw [hod'_get a, if_neg hav]
      by_cases hau : a = u
      · rw [if_pos hau]
        by_cases h0 : st.onDeg[u]! = 0
        · omega
        · have := (hdeg1_u (by omega)).1; exact absurd hau this
      · rw [if_neg hau]
        have h1 : st.onDeg[u]! = 1 := by
          by_cases h0 : st.onDeg[u]! = 0
          · exact absurd (hdeg0_u h0) hau
          · omega
        exact (hdeg1_u h1).2
    have hod'_b : onDeg'[b]! = 1 := by
      rw [hod'_get b]
      by_cases hbv : b = v
      · rw [if_pos hbv]
        by_cases h0 : st.onDeg[v]! = 0
        · omega
        · have := (hdeg1_v (by omega)).1; exact absurd hbv this
      · rw [if_neg hbv, if_neg hbu_ne]
        have h1 : st.onDeg[v]! = 1 := by
          by_cases h0 : st.onDeg[v]! = 0
          · exact absurd (hdeg0_v h0) hbv
          · omega
        exact (hdeg1_v h1).2
    -- Every other vertex in `C_u ∪ C_v` has `onDeg' = 2`!
    have hmerged_deg2 : ∀ w (hw : w < N),
        (p2OnReach R C st.edge ⟨u, hu⟩ ⟨w, hw⟩ ∨ p2OnReach R C st.edge ⟨v, hv⟩ ⟨w, hw⟩) →
        w ≠ a → w ≠ b → onDeg'[w]! = 2 := by
      intro w hw hmem hwa hwb
      rcases hmem with hru | hrv
      · have hw_ne_v : w ≠ v := by
          intro h; subst h; exact hnot_reach_uv hru
        rw [hod'_get w, if_neg hw_ne_v]
        by_cases hwu : w = u
        · rw [if_pos hwu]
          have h1 : st.onDeg[u]! = 1 := by
            by_cases h0 : st.onDeg[u]! = 0
            · exact absurd (hwu.trans (hdeg0_u h0).symm) hwa
            · omega
          omega
        · rw [if_neg hwu]; exact hint_u w hw hru hwu hwa
      · have hw_ne_u : w ≠ u := by
          intro h; subst h; exact hnot_reach_uv (p2OnReach_symm hrv)
        rw [hod'_get w]
        by_cases hwv : w = v
        · rw [if_pos hwv]
          have h1 : st.onDeg[v]! = 1 := by
            by_cases h0 : st.onDeg[v]! = 0
            · exact absurd (hwv.trans (hdeg0_v h0).symm) hwb
            · omega
          omega
        · rw [if_neg hwv, if_neg hw_ne_u]; exact hint_v w hw hrv hwv hwb
    -- New component of `a` (and `b`) is `C_u ∪ C_v`!
    have hcomp_merged : ∀ x : Fin N,
        (p2OnReach R C st.edge ⟨u, hu⟩ x ∨ p2OnReach R C st.edge ⟨v, hv⟩ x) →
        p2OnComp R C edge' x = p2OnComp R C st.edge ⟨u, hu⟩ ∪ p2OnComp R C st.edge ⟨v, hv⟩ := by
      intro x hx
      ext y
      simp only [Finset.mem_union, mem_p2OnComp_iff]
      rw [p2OnReach_set_edge hinv.he_sz (u := ⟨u, hu⟩) (v := ⟨v, hv⟩) he x y]
      rcases hx with hxu | hxv
      · constructor
        · rintro (hxy | ⟨_, hvy⟩ | ⟨hxv', _⟩)
          · exact Or.inl (Relation.ReflTransGen.trans hxu hxy)
          · exact Or.inr hvy
          · exact absurd (Relation.ReflTransGen.trans hxu hxv') hnot_reach_uv
        · rintro (huy | hvy)
          · exact Or.inl (Relation.ReflTransGen.trans (p2OnReach_symm hxu) huy)
          · exact Or.inr (Or.inl ⟨p2OnReach_symm hxu, hvy⟩)
      · constructor
        · rintro (hxy | ⟨hxu', _⟩ | ⟨_, huy⟩)
          · exact Or.inr (Relation.ReflTransGen.trans hxv hxy)
          · exact absurd (Relation.ReflTransGen.trans (p2OnReach_symm hxu') (p2OnReach_symm hxv)) hnot_reach_uv
          · exact Or.inl huy
        · rintro (huy | hvy)
          · exact Or.inr (Or.inr ⟨p2OnReach_symm hxv, huy⟩)
          · exact Or.inl (Relation.ReflTransGen.trans (p2OnReach_symm hxv) hvy)
    have hcard_merged : (p2OnComp R C st.edge ⟨u, hu⟩ ∪ p2OnComp R C st.edge ⟨v, hv⟩).card = newLen := by
      rw [Finset.card_union_of_disjoint hdisj, ← hlen_u, ← hlen_v]
    -- Build `p2PathInv` for the merged state
    have hpath_merged : p2PathInv grid edge' onDeg' otherEnd' pathLen' := {
      he_sz := by rw [Array.size_set!]; exact hinv.he_sz
      hod_sz := by rw [Array.size_set!, Array.size_set!]; exact hinv.hod_sz
      hoe_sz := by rw [Array.size_set!, Array.size_set!]; exact hinv.hoe_sz
      hpl_sz := by rw [Array.size_set!, Array.size_set!]; exact hinv.hpl_sz
      hod_eq := hod'_eq
      hobs_off := hobs_off'
      hdeg_le := hdeg_le'
      hend := fun w hw hodW => by
        by_cases hwa : w = a
        · subst hwa
          rw [hoe'_get a, if_neg hab_ne, if_pos rfl, hpl'_get a, if_neg hab_ne, if_pos rfl]
          refine ⟨hb, ?_, ?_, fun h0 => by omega, fun _ => ⟨hab_ne.symm, hod'_b⟩, ?_⟩
          · rw [p2OnReach_set_edge hinv.he_sz (u := ⟨u, hu⟩) (v := ⟨v, hv⟩) he ⟨a, ha⟩ ⟨b, hb⟩]
            exact Or.inr (Or.inl ⟨p2OnReach_symm hreach_ua, hreach_vb⟩)
          · rw [hcomp_merged ⟨a, ha⟩ (Or.inl hreach_ua), hcard_merged]
          · intro z hz hrz hza hzb
            have hz_mem : z ∈ (p2OnComp R C st.edge ⟨u, hu⟩ ∪ p2OnComp R C st.edge ⟨v, hv⟩).map ⟨Fin.val, Fin.val_injective⟩ ∨ True := Or.inr trivial
            have hzm : (⟨z, hz⟩ : Fin N) ∈ p2OnComp R C st.edge ⟨u, hu⟩ ∪ p2OnComp R C st.edge ⟨v, hv⟩ := by
              rw [← hcomp_merged ⟨a, ha⟩ (Or.inl hreach_ua), mem_p2OnComp_iff]
              exact hrz
            rw [Finset.mem_union, mem_p2OnComp_iff, mem_p2OnComp_iff] at hzm
            exact hmerged_deg2 z hz hzm hza hzb
        · by_cases hwb : w = b
          · subst hwb
            rw [hoe'_get b, if_pos rfl, hpl'_get b, if_pos rfl]
            refine ⟨ha, ?_, ?_, fun h0 => by omega, fun _ => ⟨hab_ne, hod'_a⟩, ?_⟩
            · rw [p2OnReach_set_edge hinv.he_sz (u := ⟨u, hu⟩) (v := ⟨v, hv⟩) he ⟨b, hb⟩ ⟨a, ha⟩]
              exact Or.inr (Or.inr ⟨p2OnReach_symm hreach_vb, hreach_ua⟩)
            · rw [hcomp_merged ⟨b, hb⟩ (Or.inr hreach_vb), hcard_merged]
            · intro z hz hrz hzb hza
              have hzm : (⟨z, hz⟩ : Fin N) ∈ p2OnComp R C st.edge ⟨u, hu⟩ ∪ p2OnComp R C st.edge ⟨v, hv⟩ := by
                rw [← hcomp_merged ⟨b, hb⟩ (Or.inr hreach_vb), mem_p2OnComp_iff]
                exact hrz
              rw [Finset.mem_union, mem_p2OnComp_iff, mem_p2OnComp_iff] at hzm
              exact hmerged_deg2 z hz hzm hza hzb
          · -- `w` is neither `a` nor `b`, so `w ∉ C_u ∪ C_v`!
            have hw_not_uv : ¬ (p2OnReach R C st.edge ⟨u, hu⟩ ⟨w, hw⟩ ∨ p2OnReach R C st.edge ⟨v, hv⟩ ⟨w, hw⟩) := by
              intro hmem
              have := hmerged_deg2 w hw hmem hwa hwb
              omega
            have hw_ne_u : w ≠ u := fun h =>
              hw_not_uv (Or.inl ((Fin.ext h.symm : (⟨u, hu⟩ : Fin N) = ⟨w, hw⟩) ▸ Relation.ReflTransGen.refl))
            have hw_ne_v : w ≠ v := fun h =>
              hw_not_uv (Or.inr ((Fin.ext h.symm : (⟨v, hv⟩ : Fin N) = ⟨w, hw⟩) ▸ Relation.ReflTransGen.refl))
            have hodW_old : onDeg'[w]! = st.onDeg[w]! := by
              rw [hod'_get w, if_neg hw_ne_v, if_neg hw_ne_u]
            rw [hodW_old] at hodW
            obtain ⟨hc, hrc, hlc, h0c, h1c, hintc⟩ := hinv.hend w hw hodW
            have hreach_w : ∀ z : Fin N, p2OnReach R C edge' ⟨w, hw⟩ z ↔ p2OnReach R C st.edge ⟨w, hw⟩ z := by
              intro z
              rw [p2OnReach_set_edge hinv.he_sz (u := ⟨u, hu⟩) (v := ⟨v, hv⟩) he ⟨w, hw⟩ z]
              constructor
              · rintro (h | ⟨hwu', _⟩ | ⟨hwv', _⟩)
                · exact h
                · exact absurd (Or.inl (p2OnReach_symm hwu')) hw_not_uv
                · exact absurd (Or.inr (p2OnReach_symm hwv')) hw_not_uv
              · exact Or.inl
            have hcomp_w : p2OnComp R C edge' ⟨w, hw⟩ = p2OnComp R C st.edge ⟨w, hw⟩ := by
              ext z; simp only [mem_p2OnComp_iff, hreach_w]
            rw [hoe'_get w, if_neg hwb, if_neg hwa, hpl'_get w, if_neg hwb, if_neg hwa]
            refine ⟨hc, (hreach_w ⟨st.otherEnd[w]!, hc⟩).mpr hrc, by rw [hcomp_w]; exact hlc,
              fun h0 => h0c (by rwa [← hodW_old]), ?_, ?_⟩
            · intro h1
              rcases h1c (by rwa [← hodW_old]) with ⟨hne, hod_end⟩
              have hc_ne_u : st.otherEnd[w]! ≠ u := fun h =>
                hw_not_uv (Or.inl (p2OnReach_symm (by
                  have hfin : (⟨st.otherEnd[w]!, hc⟩ : Fin N) = ⟨u, hu⟩ := Fin.ext h
                  rwa [hfin] at hrc)))
              have hc_ne_v : st.otherEnd[w]! ≠ v := fun h =>
                hw_not_uv (Or.inr (p2OnReach_symm (by
                  have hfin : (⟨st.otherEnd[w]!, hc⟩ : Fin N) = ⟨v, hv⟩ := Fin.ext h
                  rwa [hfin] at hrc)))
              refine ⟨hne, ?_⟩
              rw [hod'_get, if_neg hc_ne_v, if_neg hc_ne_u]; exact hod_end
            · intro z hz hrz hzw hzc
              rw [hreach_w] at hrz
              have hz_ne_u : z ≠ u := fun h =>
                hw_not_uv (Or.inl (p2OnReach_symm (by
                  have hfin : (⟨z, hz⟩ : Fin N) = ⟨u, hu⟩ := Fin.ext h
                  rwa [hfin] at hrz)))
              have hz_ne_v : z ≠ v := fun h =>
                hw_not_uv (Or.inr (p2OnReach_symm (by
                  have hfin : (⟨z, hz⟩ : Fin N) = ⟨v, hv⟩ := Fin.ext h
                  rwa [hfin] at hrz)))
              rw [hod'_get z, if_neg hz_ne_v, if_neg hz_ne_u]
              exact hintc z hz hrz hzw hzc
    }
    by_cases hlt : newLen < (p2GridNonObsSet grid).card
    · rw [if_pos hlt]
      refine ⟨rfl, rfl, rfl, hpath_merged, hEdgeOn', fun a' b' h => ?_⟩
      injection h with hpair
      have ha' : a' = a := congrArg Prod.fst hpair |>.symm
      have hb' : b' = b := congrArg Prod.snd hpair |>.symm
      subst ha'; subst hb'
      refine ⟨ha, hb, hod'_a, by rw [hoe'_get a, if_neg hab_ne, if_pos rfl],
        by rw [hpl'_get a, if_neg hab_ne, if_pos rfl]; exact hlt⟩
    · rw [if_neg hlt]
      exact ⟨rfl, rfl, rfl, hpath_merged, hEdgeOn', fun _ _ h => by simp at h⟩

private def p2CountFree (R C : Nat) (edge : Array UInt8) : Nat :=
  ((Finset.univ : Finset (Fin (2 * (R * C)))).filter (fun s => edge[s.val]! == 2)).card

private lemma p2CountFree_set_ne2 {R C : Nat} {edge : Array UInt8}
    (hesz : edge.size = 2 * (R * C)) {slot : Nat} (hsl : slot < 2 * (R * C))
    {val : UInt8} (hval : val ≠ 2) (hwas2 : edge[slot]! = 2) :
    p2CountFree R C (edge.set! slot val) + 1 = p2CountFree R C edge := by
  have hsl' : slot < edge.size := by rw [hesz]; exact hsl
  have hget : ∀ s : Nat, (edge.set! slot val)[s]! = if s = slot then val else edge[s]! :=
    fun s => p2_arr_get!_set! edge slot s val hsl'
  let S0 : Finset (Fin (2 * (R * C))) := Finset.univ.filter (fun s => edge[s.val]! == 2)
  let S1 : Finset (Fin (2 * (R * C))) := Finset.univ.filter (fun s => (edge.set! slot val)[s.val]! == 2)
  have hmem : (⟨slot, hsl⟩ : Fin (2 * (R * C))) ∈ S0 := by simp [S0, hwas2]
  have hnotmem : (⟨slot, hsl⟩ : Fin (2 * (R * C))) ∉ S1 := by
    simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and, beq_iff_eq, hget, ↓reduceIte]
    exact hval
  have heq : S0 = insert ⟨slot, hsl⟩ S1 := by
    ext i
    simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      beq_iff_eq, hget, Fin.ext_iff]
    by_cases his : i.val = slot
    · rw [if_pos his]; simp [his, hwas2, hval]
    · rw [if_neg his]; simp [his]
  change S1.card + 1 = S0.card
  rw [heq, Finset.card_insert_of_notMem hnotmem]

private structure p2InitInv (grid : Grid)
    (S : Matrix (Fin grid.rows) (Fin grid.cols) TraceCell)
    (slotBound : Nat) (st : Part2State) : Prop where
  hcontra : st.contradiction = false
  hpath : p2PathInv grid st.edge st.onDeg st.otherEnd st.pathLen
  hfd_sz : st.freeDeg.size = grid.rows * grid.cols
  hfd_eq : ∀ u < grid.rows * grid.cols,
    st.freeDeg[u]! = p2CellDeg grid.rows grid.cols u (fun s => st.edge[s]! == 2)
  he_le2 : ∀ s < 2 * (grid.rows * grid.cols), st.edge[s]! = 0 ∨ st.edge[s]! = 1 ∨ st.edge[s]! = 2
  he_on : ∀ s < 2 * (grid.rows * grid.cols), st.edge[s]! = 1 →
    p2EdgeValInSol grid.rows grid.cols S s = true
  he_off : ∀ s < slotBound, s < 2 * (grid.rows * grid.cols) → st.edge[s]! = 0 →
    p2EdgeValInSol grid.rows grid.cols S s = false
  he_unseen : ∀ s, slotBound ≤ s → s < 2 * (grid.rows * grid.cols) → st.edge[s]! = 0
  he_dummy : ∀ s < 2 * (grid.rows * grid.cols),
    (¬ ∃ u v, p2IsGridEdge grid.rows grid.cols s u v) → st.edge[s]! = 0

private abbrev p2ValidFor (grid : Grid)
    (S : Matrix (Fin grid.rows) (Fin grid.cols) TraceCell) (st : Part2State) : Prop :=
  p2InitInv grid S (2 * (grid.rows * grid.cols)) st

/-- Helper: under `p2ValidFor`, if `st.edge[slot]! = 2` on a valid grid edge `(slot, u, v)`,
    then neither `u` nor `v` is an obstruction in `grid` or `S`, and `onDeg[u]! + freeDeg[u]! ≥ 2`. -/
private lemma p2ValidFor_deg_bounds {grid : Grid}
    {S : Matrix (Fin grid.rows) (Fin grid.cols) TraceCell}
    (hS_valid : isValidCompleteSolution grid.rows grid.cols grid.cells S)
    {st : Part2State} (hv : p2ValidFor grid S st)
    {u : Nat} (hu : u < grid.rows * grid.cols)
    (hnoObs : grid.cells ⟨u / grid.cols, p2_div_lt hu⟩ ⟨u % grid.cols, p2_mod_lt hu⟩ ≠ .obstruction) :
    st.onDeg[u]! ≤ 2 ∧ 2 ≤ st.onDeg[u]! + st.freeDeg[u]! := by
  let R := grid.rows
  let C := grid.cols
  let N := R * C
  have hSobs : S ⟨u / C, p2_div_lt hu⟩ ⟨u % C, p2_mod_lt hu⟩ ≠ .obstruction := by
    have h1 := (hS_valid ⟨u % C, p2_mod_lt hu⟩ ⟨u / C, p2_div_lt hu⟩).1
    cases hc : grid.cells ⟨u / C, p2_div_lt hu⟩ ⟨u % C, p2_mod_lt hu⟩
    · exact absurd hc hnoObs
    · rw [hc] at h1; exact h1
    all_goals rw [hc] at h1; rw [h1]; decide
  have hSdeg : p2CellDeg R C u (p2EdgeValInSol R C S) = 2 := by
    have h0 := p2CellDeg_sol hS_valid hu
    rw [show p2CellDeg R C u (p2EdgeValInSol R C S) =
        if (S ⟨u / C, p2_div_lt hu⟩ ⟨u % C, p2_mod_lt hu⟩ == .obstruction) = true then 0 else 2 from h0]
    rw [if_neg (by simpa [beq_iff_eq] using hSobs)]
  refine ⟨hv.hpath.hdeg_le u hu, ?_⟩
  have hod_u : st.onDeg[u]! = p2CellDeg R C u (fun s => st.edge[s]! == 1) := hv.hpath.hod_eq u hu
  have hfd_u : st.freeDeg[u]! = p2CellDeg R C u (fun s => st.edge[s]! == 2) := hv.hfd_eq u hu
  rw [hod_u, hfd_u, ← hSdeg]
  unfold p2CellDeg
  have hwy : u / C < R := p2_div_lt hu
  have hwx : u % C < C := p2_mod_lt hu
  have hterm : ∀ (b : Bool) (t : Nat), (b = true → t < 2 * N) →
      (if (b && p2EdgeValInSol R C S t) = true then 1 else 0) ≤
      (if (b && (st.edge[t]! == 1)) = true then 1 else 0) +
      (if (b && (st.edge[t]! == 2)) = true then 1 else 0) := by
    intro b t ht
    cases b
    · simp
    · simp only [Bool.true_and]
      by_cases hst : p2EdgeValInSol R C S t = true
      · rw [if_pos hst]
        rcases hv.he_le2 t (ht rfl) with h0 | h1 | h2
        · have hf := hv.he_off t (ht rfl) (ht rfl) h0
          rw [hst] at hf; exact False.elim (Bool.false_ne_true hf.symm)
        · simp [h1]
        · simp [h2]
      · simp [hst]
  have h1 := hterm (decide (u / C > 0)) (R * C + (u / C - 1) * C + u % C)
    (fun h => by
      have hpos : u / C > 0 := of_decide_eq_true h
      have hlt : (u / C - 1) * C + u % C < R * C := p2_coord_lt (by omega : u / C - 1 < R) hwx
      show R * C + (u / C - 1) * C + u % C < 2 * N; dsimp only [N]; omega)
  have h2 := hterm (decide (u / C + 1 < R)) (R * C + u / C * C + u % C)
    (fun _ => by
      have hlt : u / C * C + u % C < R * C := p2_coord_lt hwy hwx
      show R * C + u / C * C + u % C < 2 * N; dsimp only [N]; omega)
  have h3 := hterm (decide (u % C > 0)) (u / C * C + (u % C - 1))
    (fun h => by
      have hpos : u % C > 0 := of_decide_eq_true h
      have hlt : u / C * C + (u % C - 1) < R * C := p2_coord_lt hwy (by omega : u % C - 1 < C)
      show u / C * C + (u % C - 1) < 2 * N; dsimp only [N]; omega)
  have h4 := hterm (decide (u % C + 1 < C)) (u / C * C + u % C)
    (fun _ => by
      have hlt : u / C * C + u % C < R * C := p2_coord_lt hwy hwx
      show u / C * C + u % C < 2 * N; dsimp only [N]; omega)
  dsimp only [R, C] at h1 h2 h3 h4 ⊢
  omega

/-- `p2SetOff` preserves `p2ValidFor` when the edge is `off` in `S`, and strictly decreases
    `p2CountFree` when `st.edge[slot]! = 2`. -/
private lemma p2SetOff_preserves {grid : Grid}
    {S : Matrix (Fin grid.rows) (Fin grid.cols) TraceCell}
    (hS_valid : isValidCompleteSolution grid.rows grid.cols grid.cells S)
    {st : Part2State} (hv : p2ValidFor grid S st)
    {slot u v : Nat} (he : p2IsGridEdge grid.rows grid.cols slot u v)
    (hSoff : p2EdgeValInSol grid.rows grid.cols S slot = false) :
    p2ValidFor grid S (p2SetOff st slot u v) ∧
    (st.edge[slot]! = 2 →
      p2CountFree grid.rows grid.cols (p2SetOff st slot u v).edge + 1 =
        p2CountFree grid.rows grid.cols st.edge) ∧
    p2CountFree grid.rows grid.cols (p2SetOff st slot u v).edge ≤
      p2CountFree grid.rows grid.cols st.edge := by
  let R := grid.rows
  let C := grid.cols
  let N := R * C
  have he' : p2IsGridEdge R C slot u v := he
  rcases p2IsGridEdge_bounds he' with ⟨hsl, hu, hv_lt, huv_ne⟩
  simp only [p2SetOff]
  rw [hv.hcontra, if_neg Bool.false_ne_true]
  rcases hv.he_le2 slot hsl with h0 | h1 | h2
  · rw [show (st.edge[slot]! == 0) = true from beq_iff_eq.mpr h0, if_pos rfl]
    exact ⟨hv, (fun h2 => by rw [h0] at h2; cases h2), le_refl _⟩
  · exfalso
    have hon := hv.he_on slot hsl h1
    rw [hSoff] at hon; exact Bool.false_ne_true hon
  · rw [show (st.edge[slot]! == 0) = false from by rw [h2]; rfl, if_neg Bool.false_ne_true,
        show (st.edge[slot]! == 1) = false from by rw [h2]; rfl, if_neg Bool.false_ne_true]
    have hsl_sz : slot < st.edge.size := by rw [hv.hpath.he_sz]; exact hsl
    have hu_fd : u < st.freeDeg.size := by rw [hv.hfd_sz]; exact hu
    have hv_fd : v < st.freeDeg.size := by rw [hv.hfd_sz]; exact hv_lt
    let edge' := st.edge.set! slot 0
    let freeDeg' := (st.freeDeg.set! u (st.freeDeg[u]! - 1)).set! v (st.freeDeg[v]! - 1)
    have hedge'_get : ∀ s : Nat, edge'[s]! = if s = slot then 0 else st.edge[s]! :=
      fun s => p2_arr_get!_set! st.edge slot s 0 hsl_sz
    have hfd'_get : ∀ w : Nat, freeDeg'[w]! =
        if w = v then st.freeDeg[v]! - 1 else if w = u then st.freeDeg[u]! - 1 else st.freeDeg[w]! := by
      intro w
      rw [p2_arr_get!_set! _ v w _ (by rw [Array.size_set!]; exact hv_fd)]
      by_cases hwv : w = v
      · simp [hwv]
      · rw [if_neg hwv, if_neg hwv, p2_arr_get!_set! _ u w _ hu_fd]
    have hfd_pos_u : 1 ≤ st.freeDeg[u]! := by
      have h0 : st.freeDeg[u]! = p2CellDeg R C u (fun s => st.edge[s]! == 2) := hv.hfd_eq u hu
      have hupd := p2CellDeg_update_slot he' hu (fun s => st.edge[s]! == 2) (fun s => edge'[s]! == 2)
        (fun s hs => by rw [hedge'_get s, if_neg hs])
      have hP : (st.edge[slot]! == 2) = true := by rw [h2]; rfl
      have hQ : (edge'[slot]! == 2) = false := by rw [hedge'_get slot, if_pos rfl]; rfl
      simp only [true_or, hP, hQ, true_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hupd
      omega
    have hfd_pos_v : 1 ≤ st.freeDeg[v]! := by
      have h0 : st.freeDeg[v]! = p2CellDeg R C v (fun s => st.edge[s]! == 2) := hv.hfd_eq v hv_lt
      have hupd := p2CellDeg_update_slot he' hv_lt (fun s => st.edge[s]! == 2) (fun s => edge'[s]! == 2)
        (fun s hs => by rw [hedge'_get s, if_neg hs])
      have hP : (st.edge[slot]! == 2) = true := by rw [h2]; rfl
      have hQ : (edge'[slot]! == 2) = false := by rw [hedge'_get slot, if_pos rfl]; rfl
      simp only [or_true, hP, hQ, true_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hupd
      omega
    have hfd'_eq : ∀ w < N, freeDeg'[w]! = p2CellDeg R C w (fun s => edge'[s]! == 2) := by
      intro w hw
      have h0 : st.freeDeg[w]! = p2CellDeg R C w (fun s => st.edge[s]! == 2) := hv.hfd_eq w hw
      have hupd := p2CellDeg_update_slot he' hw (fun s => st.edge[s]! == 2) (fun s => edge'[s]! == 2)
        (fun s hs => by rw [hedge'_get s, if_neg hs])
      have hP : (st.edge[slot]! == 2) = true := by rw [h2]; rfl
      have hQ : (edge'[slot]! == 2) = false := by rw [hedge'_get slot, if_pos rfl]; rfl
      rw [hfd'_get w]
      by_cases hwv : w = v
      · subst hwv
        simp only [or_true, hP, hQ, true_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hupd ⊢
        omega
      · by_cases hwu : w = u
        · subst hwu
          simp only [true_or, hP, hQ, true_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, hwv] at hupd ⊢
          omega
        · have hnuv : ¬ (w = u ∨ w = v) := fun h => by rcases h with h | h <;> contradiction
          simp only [hnuv, false_and, ↓reduceIte, Nat.add_zero] at hupd
          simp only [hwv, hwu, ↓reduceIte]
          omega
    -- `edge'` has the EXACT same `edge = 1` edges as `st.edge`!
    have heq1 : ∀ s : Nat, (edge'[s]! == 1) = (st.edge[s]! == 1) := by
      intro s; rw [hedge'_get s]
      by_cases hss : s = slot
      · subst hss; rw [if_pos rfl, h2]; rfl
      · rw [if_neg hss]
    have h1_iff : ∀ s : Nat, edge'[s]! = 1 ↔ st.edge[s]! = 1 := by
      intro s; have := congrArg (· = true) (heq1 s); simpa [beq_iff_eq] using this
    have honAdj_iff : ∀ x y : Fin N, p2OnAdj R C edge' x y ↔ p2OnAdj R C st.edge x y := by
      intro x y; simp only [p2OnAdj, h1_iff]
    have honReach_iff : ∀ x y : Fin N, p2OnReach R C edge' x y ↔ p2OnReach R C st.edge x y := by
      intro x y
      unfold p2OnReach
      have hrel : p2OnAdj R C edge' = p2OnAdj R C st.edge := by
        funext a b; exact propext (honAdj_iff a b)
      rw [hrel]
    have honComp_eq : ∀ x : Fin N, p2OnComp R C edge' x = p2OnComp R C st.edge x := by
      intro x; ext y; simp only [mem_p2OnComp_iff, honReach_iff]
    have hpath' : p2PathInv grid edge' st.onDeg st.otherEnd st.pathLen := {
      he_sz := by rw [Array.size_set!]; exact hv.hpath.he_sz
      hod_sz := hv.hpath.hod_sz
      hoe_sz := hv.hpath.hoe_sz
      hpl_sz := hv.hpath.hpl_sz
      hod_eq := fun w hw => by
        rw [hv.hpath.hod_eq w hw]; unfold p2CellDeg; simp only [heq1]
      hobs_off := fun s x y hse hx hobs => by
        rw [hedge'_get s]; split_ifs
        · rfl
        · exact hv.hpath.hobs_off s x y hse hx hobs
      hdeg_le := hv.hpath.hdeg_le
      hend := fun w hw hodW => by
        obtain ⟨ha, hr, hl, h0, h1, hint⟩ := hv.hpath.hend w hw hodW
        exact ⟨ha, (honReach_iff _ _).mpr hr, by rw [honComp_eq]; exact hl, h0, h1,
          fun z hz hrz => hint z hz ((honReach_iff _ _).mp hrz)⟩
    }
    -- Build intermediate valid state with `contradiction = false` to deduce `bad = false`!
    have hst_tmp_valid : p2ValidFor grid S
        { st with edge := edge', freeDeg := freeDeg', contradiction := false } := {
      hcontra := rfl
      hpath := hpath'
      hfd_sz := by rw [Array.size_set!, Array.size_set!]; exact hv.hfd_sz
      hfd_eq := hfd'_eq
      he_le2 := fun s hs => by
        rw [hedge'_get s]; by_cases hss : s = slot
        · rw [if_pos hss]; exact Or.inl rfl
        · rw [if_neg hss]; exact hv.he_le2 s hs
      he_on := fun s hs h1' => hv.he_on s hs ((h1_iff s).mp h1')
      he_off := fun s _ hs h0' => by
        rw [hedge'_get s] at h0'
        by_cases hss : s = slot
        · subst hss; exact hSoff
        · rw [if_neg hss] at h0'; exact hv.he_off s hs hs h0'
      he_unseen := fun s h1 h2 => by omega
      he_dummy := fun s hs hnd => by
        rw [hedge'_get s]; split_ifs
        · rfl
        · exact hv.he_dummy s hs hnd
    }
    -- Neither `u` nor `v` is an obstruction (since `st.edge[slot]! = 2 ≠ 0`), so `bad = false`!
    have hu_noObs : grid.cells ⟨u / C, p2_div_lt hu⟩ ⟨u % C, p2_mod_lt hu⟩ ≠ .obstruction := by
      intro hobs; have := hv.hpath.hobs_off slot u v he' hu hobs; rw [h2] at this; cases this
    have hv_noObs : grid.cells ⟨v / C, p2_div_lt hv_lt⟩ ⟨v % C, p2_mod_lt hv_lt⟩ ≠ .obstruction := by
      intro hobs; have := hv.hpath.hobs_off slot v u (p2IsGridEdge_symm he') hv_lt hobs; rw [h2] at this; cases this
    have hbu := (p2ValidFor_deg_bounds hS_valid hst_tmp_valid hu hu_noObs).2
    have hbv := (p2ValidFor_deg_bounds hS_valid hst_tmp_valid hv_lt hv_noObs).2
    dsimp only at hbu hbv
    rw [hfd'_get u, if_neg huv_ne, if_pos rfl] at hbu
    rw [hfd'_get v, if_pos rfl] at hbv
    have hbad_f : (st.onDeg[u]! + (st.freeDeg[u]! - 1) < 2 || st.onDeg[v]! + (st.freeDeg[v]! - 1) < 2) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    have hcf := p2CountFree_set_ne2 hv.hpath.he_sz hsl (val := 0) (by decide) h2
    refine ⟨?_, fun _ => hcf, by dsimp only; omega⟩
    exact {
      hcontra := hbad_f
      hpath := hst_tmp_valid.hpath
      hfd_sz := hst_tmp_valid.hfd_sz
      hfd_eq := hst_tmp_valid.hfd_eq
      he_le2 := hst_tmp_valid.he_le2
      he_on := hst_tmp_valid.he_on
      he_off := hst_tmp_valid.he_off
      he_unseen := hst_tmp_valid.he_unseen
      he_dummy := hst_tmp_valid.he_dummy
    }

/-- `p2SetOn` preserves `p2ValidFor` when the edge is `on` in `S`, and strictly decreases
    `p2CountFree` when `st.edge[slot]! = 2`. -/
private lemma p2SetOn_preserves {grid : Grid}
    {S : Matrix (Fin grid.rows) (Fin grid.cols) TraceCell}
    (hS_valid : isValidCompleteSolution grid.rows grid.cols grid.cells S)
    (hS_loop : isSingleLoop grid.rows grid.cols S)
    {st : Part2State} (hv : p2ValidFor grid S st)
    {slot u v : Nat} (he : p2IsGridEdge grid.rows grid.cols slot u v)
    (hSon : p2EdgeValInSol grid.rows grid.cols S slot = true) :
    p2ValidFor grid S (p2SetOn grid.rows grid.cols (p2GridNonObsSet grid).card st slot u v) ∧
    (st.edge[slot]! = 2 →
      p2CountFree grid.rows grid.cols
        (p2SetOn grid.rows grid.cols (p2GridNonObsSet grid).card st slot u v).edge + 1 ≤
        p2CountFree grid.rows grid.cols st.edge) ∧
    p2CountFree grid.rows grid.cols
      (p2SetOn grid.rows grid.cols (p2GridNonObsSet grid).card st slot u v).edge ≤
      p2CountFree grid.rows grid.cols st.edge := by
  let R := grid.rows
  let C := grid.cols
  let N := R * C
  have he' : p2IsGridEdge R C slot u v := he
  rcases p2IsGridEdge_bounds he' with ⟨hsl, hu, hv_lt, huv_ne⟩
  simp only [p2SetOn]
  rw [hv.hcontra, if_neg Bool.false_ne_true]
  rcases hv.he_le2 slot hsl with h0 | h1 | h2
  · exfalso
    have hoff := hv.he_off slot hsl hsl h0
    rw [hSon] at hoff; exact Bool.false_ne_true hoff.symm
  · rw [show (st.edge[slot]! == 1) = true from beq_iff_eq.mpr h1, if_pos rfl]
    exact ⟨hv, (fun h2 => by rw [h1] at h2; cases h2), le_refl _⟩
  · rw [show (st.edge[slot]! == 1) = false from by rw [h2]; rfl, if_neg Bool.false_ne_true,
        show (st.edge[slot]! == 0) = false from by rw [h2]; rfl, if_neg Bool.false_ne_true]
    have hsl_sz : slot < st.edge.size := by rw [hv.hpath.he_sz]; exact hsl
    have hu_fd : u < st.freeDeg.size := by rw [hv.hfd_sz]; exact hu
    have hv_fd : v < st.freeDeg.size := by rw [hv.hfd_sz]; exact hv_lt
    let freeDeg' := (st.freeDeg.set! u (st.freeDeg[u]! - 1)).set! v (st.freeDeg[v]! - 1)
    let st0 : Part2State := { st with freeDeg := freeDeg', q := (st.q.push u).push v, contradiction := false }
    have hmerge := p2MergeOn_spec hS_valid hS_loop (st := st0) rfl hv.hpath hv.he_on he'
      (by rw [h2]; decide) hSon
    rcases hmerge with ⟨hcontra1, hedge1_eq, hfd1_eq, hpath1, he_on1, hmerged_spec⟩
    -- Prove `p2ValidFor grid S st1` where `(st1, merged?) = p2MergeOn ... st0 slot u v`
    let edge1 := st.edge.set! slot 1
    have hedge1_get : ∀ s : Nat, edge1[s]! = if s = slot then 1 else st.edge[s]! :=
      fun s => p2_arr_get!_set! st.edge slot s 1 hsl_sz
    have hfd'_get : ∀ w : Nat, freeDeg'[w]! =
        if w = v then st.freeDeg[v]! - 1 else if w = u then st.freeDeg[u]! - 1 else st.freeDeg[w]! := by
      intro w
      rw [p2_arr_get!_set! _ v w _ (by rw [Array.size_set!]; exact hv_fd)]
      by_cases hwv : w = v
      · simp [hwv]
      · rw [if_neg hwv, if_neg hwv, p2_arr_get!_set! _ u w _ hu_fd]
    have hfd_pos_u : 1 ≤ st.freeDeg[u]! := by
      have h0 : st.freeDeg[u]! = p2CellDeg R C u (fun s => st.edge[s]! == 2) := hv.hfd_eq u hu
      have hupd := p2CellDeg_update_slot he' hu (fun s => st.edge[s]! == 2) (fun s => edge1[s]! == 2)
        (fun s hs => by rw [hedge1_get s, if_neg hs])
      have hP : (st.edge[slot]! == 2) = true := by rw [h2]; rfl
      have hQ : (edge1[slot]! == 2) = false := by rw [hedge1_get slot, if_pos rfl]; rfl
      simp only [true_or, hP, hQ, true_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hupd
      omega
    have hfd_pos_v : 1 ≤ st.freeDeg[v]! := by
      have h0 : st.freeDeg[v]! = p2CellDeg R C v (fun s => st.edge[s]! == 2) := hv.hfd_eq v hv_lt
      have hupd := p2CellDeg_update_slot he' hv_lt (fun s => st.edge[s]! == 2) (fun s => edge1[s]! == 2)
        (fun s hs => by rw [hedge1_get s, if_neg hs])
      have hP : (st.edge[slot]! == 2) = true := by rw [h2]; rfl
      have hQ : (edge1[slot]! == 2) = false := by rw [hedge1_get slot, if_pos rfl]; rfl
      simp only [or_true, hP, hQ, true_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hupd
      omega
    have hfd1_cell : ∀ w < N, freeDeg'[w]! = p2CellDeg R C w (fun s => edge1[s]! == 2) := by
      intro w hw
      have h0 : st.freeDeg[w]! = p2CellDeg R C w (fun s => st.edge[s]! == 2) := hv.hfd_eq w hw
      have hupd := p2CellDeg_update_slot he' hw (fun s => st.edge[s]! == 2) (fun s => edge1[s]! == 2)
        (fun s hs => by rw [hedge1_get s, if_neg hs])
      have hP : (st.edge[slot]! == 2) = true := by rw [h2]; rfl
      have hQ : (edge1[slot]! == 2) = false := by rw [hedge1_get slot, if_pos rfl]; rfl
      rw [hfd'_get w]
      by_cases hwv : w = v
      · subst hwv
        simp only [or_true, hP, hQ, true_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hupd ⊢
        omega
      · by_cases hwu : w = u
        · subst hwu
          simp only [true_or, hP, hQ, true_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, hwv] at hupd ⊢
          omega
        · have hnuv : ¬ (w = u ∨ w = v) := fun h => by rcases h with h | h <;> contradiction
          simp only [hnuv, false_and, ↓reduceIte, Nat.add_zero] at hupd
          simp only [hwv, hwu, ↓reduceIte]
          omega
    have hv1 : p2ValidFor grid S (p2MergeOn (p2GridNonObsSet grid).card st0 slot u v).1 := {
      hcontra := hcontra1
      hpath := hpath1
      hfd_sz := by rw [hfd1_eq]; simp [st0, freeDeg', hv.hfd_sz]
      hfd_eq := fun w hw => by rw [hfd1_eq, hedge1_eq]; exact hfd1_cell w hw
      he_le2 := fun s hs => by
        rw [hedge1_eq]; change edge1[s]! = 0 ∨ edge1[s]! = 1 ∨ edge1[s]! = 2
        rw [hedge1_get s]; by_cases hss : s = slot
        · rw [if_pos hss]; exact Or.inr (Or.inl rfl)
        · rw [if_neg hss]; exact hv.he_le2 s hs
      he_on := he_on1
      he_off := fun s _ hs h0' => by
        rw [hedge1_eq] at h0'; change edge1[s]! = 0 at h0'
        rw [hedge1_get s] at h0'
        by_cases hss : s = slot
        · rw [if_pos hss] at h0'; cases h0'
        · rw [if_neg hss] at h0'; exact hv.he_off s hs hs h0'
      he_unseen := fun s h1 h2 => by omega
      he_dummy := fun s hs hnd => by
        rw [hedge1_eq]; change edge1[s]! = 0; rw [hedge1_get s]
        by_cases hss : s = slot
        · subst hss; exact absurd ⟨u, v, he'⟩ hnd
        · rw [if_neg hss]; exact hv.he_dummy s hs hnd
    }
    have hcf1 : p2CountFree R C (p2MergeOn (p2GridNonObsSet grid).card st0 slot u v).1.edge + 1 =
        p2CountFree R C st.edge := by
      rw [hedge1_eq]
      exact p2CountFree_set_ne2 hv.hpath.he_sz hsl (val := 1) (by decide) h2
    cases hm : p2MergeOn (p2GridNonObsSet grid).card st0 slot u v with
    | mk st1 merged? =>
      rw [hm] at hv1 hcf1 hmerged_spec
      dsimp only at hv1 hcf1 hmerged_spec ⊢
      cases merged? with
      | none =>
        dsimp only
        exact ⟨hv1, fun _ => le_of_eq hcf1, by dsimp only [R, C] at hcf1; omega⟩
      | some ab =>
        rcases ab with ⟨a, b⟩
        dsimp only
        rcases hmerged_spec a b rfl with ⟨ha, hb, hodA, hoeA, hlenA⟩
        cases hslot : gridEdgeSlot? grid.rows grid.cols a b with
        | none =>
          dsimp only
          exact ⟨hv1, fun _ => le_of_eq hcf1, by dsimp only [R, C] at hcf1; omega⟩
        | some s =>
          dsimp only
          by_cases hs2 : st1.edge[s]! = 2
          · rw [show (st1.edge[s]! == 2) = true from beq_iff_eq.mpr hs2, if_pos rfl]
            have hse : p2IsGridEdge R C s a b := gridEdgeSlot?_eq_some_iff.mp hslot
            have hSoff_s : p2EdgeValInSol R C S s = false :=
              p2_no_subtour hS_valid hS_loop hv1.hpath hv1.he_on hse
                (by rw [hs2]; decide) ha hodA hoeA hlenA
            have hoff := p2SetOff_preserves hS_valid hv1 hse hSoff_s
            exact ⟨hoff.1, fun _ => by have := hoff.2.2; dsimp only [R, C] at hcf1; omega,
              by have := hoff.2.2; dsimp only [R, C] at hcf1; omega⟩
          · rw [show (st1.edge[s]! == 2) = false from beq_false_of_ne hs2, if_neg Bool.false_ne_true]
            exact ⟨hv1, fun _ => le_of_eq hcf1, by dsimp only [R, C] at hcf1; omega⟩

/-- Helper: in `p2ProcessCell`, when `onDeg[u]! = 2` (under `p2ValidFor`), every incident free edge
    of `u` is `off` in `S`. -/
private lemma p2ValidFor_forced_off {grid : Grid}
    {S : Matrix (Fin grid.rows) (Fin grid.cols) TraceCell}
    (hS_valid : isValidCompleteSolution grid.rows grid.cols grid.cells S)
    {st : Part2State} (hv : p2ValidFor grid S st)
    {slot u v : Nat} (he : p2IsGridEdge grid.rows grid.cols slot u v)
    (hodU : st.onDeg[u]! = 2) (hfree : st.edge[slot]! = 2) :
    p2EdgeValInSol grid.rows grid.cols S slot = false := by
  let R := grid.rows
  let C := grid.cols
  let N := R * C
  have he' : p2IsGridEdge R C slot u v := he
  rcases p2IsGridEdge_bounds he' with ⟨hsl, hu, _, _⟩
  by_contra hnotf
  have hSon : p2EdgeValInSol R C S slot = true := Bool.eq_true_of_not_eq_false hnotf
  have hSdeg_le2 : p2CellDeg R C u (p2EdgeValInSol R C S) ≤ 2 := by
    have := p2CellDeg_sol hS_valid hu; rw [this]; split_ifs <;> omega
  let P0 : Nat → Bool := fun t => st.edge[t]! == 1
  let P1 : Nat → Bool := fun t => P0 t || (t == slot)
  have hupd := p2CellDeg_update_slot he' hu P0 P1 (fun t ht => by simp [P1, ht])
  have hP0s : P0 slot = false := by simp [P0, hfree]
  have hP1s : P1 slot = true := by simp [P1]
  have hdegP0 : p2CellDeg R C u P0 = 2 := by rw [← hv.hpath.hod_eq u hu, hodU]
  have hdegP1 : p2CellDeg R C u P1 = 3 := by
    simp only [true_or, hP0s, hP1s, true_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hupd
    omega
  have hle : p2CellDeg R C u P1 ≤ p2CellDeg R C u (p2EdgeValInSol R C S) := by
    unfold p2CellDeg
    have hwy := p2_div_lt hu; have hwx := p2_mod_lt hu
    have hterm : ∀ (b : Bool) (t : Nat), (b = true → t < 2 * N) →
        (if (b && P1 t) = true then 1 else 0) ≤
        (if (b && p2EdgeValInSol R C S t) = true then 1 else 0) := by
      intro b t ht
      cases b
      · simp
      · cases hp : P1 t
        · simp
        · simp only [Bool.true_and, P1, P0, Bool.or_eq_true, beq_iff_eq] at hp ⊢
          rcases hp with h1 | rfl
          · rw [hv.he_on t (ht rfl) h1]; simp
          · rw [hSon]; simp
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (hterm _ _ (fun h => by have := of_decide_eq_true h; have := p2_coord_lt (by omega : u / C - 1 < R) hwx; omega))
      (hterm _ _ (fun _ => by have := p2_coord_lt hwy hwx; omega)))
      (hterm _ _ (fun h => by have := of_decide_eq_true h; have := p2_coord_lt hwy (by omega : u % C - 1 < C); omega)))
      (hterm _ _ (fun _ => by have := p2_coord_lt hwy hwx; omega))
  omega

/-- Helper: in `p2ProcessCell`, when `onDeg[u]! + freeDeg[u]! = 2` (under `p2ValidFor`), every
    incident free edge of `u` is `on` in `S`. -/
private lemma p2ValidFor_forced_on {grid : Grid}
    {S : Matrix (Fin grid.rows) (Fin grid.cols) TraceCell}
    (hS_valid : isValidCompleteSolution grid.rows grid.cols grid.cells S)
    {st : Part2State} (hv : p2ValidFor grid S st)
    {slot u v : Nat} (he : p2IsGridEdge grid.rows grid.cols slot u v)
    (hsum2 : st.onDeg[u]! + st.freeDeg[u]! = 2) (hfree : st.edge[slot]! = 2) :
    p2EdgeValInSol grid.rows grid.cols S slot = true := by
  let R := grid.rows
  let C := grid.cols
  let N := R * C
  have he' : p2IsGridEdge R C slot u v := he
  rcases p2IsGridEdge_bounds he' with ⟨hsl, hu, _, _⟩
  by_contra hnott
  have hSoff : p2EdgeValInSol R C S slot = false := Bool.eq_false_iff.mpr hnott
  have hu_noObs : grid.cells ⟨u / C, p2_div_lt hu⟩ ⟨u % C, p2_mod_lt hu⟩ ≠ .obstruction := by
    intro hobs; have := hv.hpath.hobs_off slot u v he' hu hobs; rw [hfree] at this; cases this
  have hSobs : S ⟨u / C, p2_div_lt hu⟩ ⟨u % C, p2_mod_lt hu⟩ ≠ .obstruction := by
    have h1 := (hS_valid ⟨u % C, p2_mod_lt hu⟩ ⟨u / C, p2_div_lt hu⟩).1
    cases hc : grid.cells ⟨u / C, p2_div_lt hu⟩ ⟨u % C, p2_mod_lt hu⟩
    · exact absurd hc hu_noObs
    · rw [hc] at h1; exact h1
    all_goals rw [hc] at h1; rw [h1]; decide
  have hSdeg2 : p2CellDeg R C u (p2EdgeValInSol R C S) = 2 := by
    have h0 := p2CellDeg_sol hS_valid hu
    rw [show p2CellDeg R C u (p2EdgeValInSol R C S) =
        if (S ⟨u / C, p2_div_lt hu⟩ ⟨u % C, p2_mod_lt hu⟩ == .obstruction) = true then 0 else 2 from h0]
    rw [if_neg (by simpa [beq_iff_eq] using hSobs)]
  let P0 : Nat → Bool := fun t => (st.edge[t]! == 1) || (st.edge[t]! == 2)
  let P1 : Nat → Bool := fun t => P0 t && !(t == slot)
  have hdegP0 : p2CellDeg R C u P0 = 2 := by
    have h1 : st.onDeg[u]! = p2CellDeg R C u (fun t => st.edge[t]! == 1) := hv.hpath.hod_eq u hu
    have h2 : st.freeDeg[u]! = p2CellDeg R C u (fun t => st.edge[t]! == 2) := hv.hfd_eq u hu
    have hadd : p2CellDeg R C u P0 =
        p2CellDeg R C u (fun t => st.edge[t]! == 1) + p2CellDeg R C u (fun t => st.edge[t]! == 2) := by
      unfold p2CellDeg
      have hterm : ∀ (b : Bool) (t : Nat),
          (if (b && ((st.edge[t]! == 1) || (st.edge[t]! == 2))) = true then 1 else 0) =
          (if (b && (st.edge[t]! == 1)) = true then 1 else 0) +
          (if (b && (st.edge[t]! == 2)) = true then 1 else 0) := by
        intro b t; cases b
        · simp
        · simp only [Bool.true_and]
          by_cases h1 : st.edge[t]! = 1
          · simp [h1]
          · by_cases h2 : st.edge[t]! = 2
            · simp [h2]
            · simp [h1, h2]
      dsimp only [P0]
      rw [hterm, hterm, hterm, hterm]; omega
    omega
  have hupd := p2CellDeg_update_slot he' hu P0 P1 (fun t ht => by simp [P1, ht])
  have hP0s : P0 slot = true := by simp [P0, hfree]
  have hP1s : P1 slot = false := by simp [P1]
  have hdegP1 : p2CellDeg R C u P1 = 1 := by
    simp only [true_or, hP0s, hP1s, true_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hupd
    omega
  have hle : p2CellDeg R C u (p2EdgeValInSol R C S) ≤ p2CellDeg R C u P1 := by
    unfold p2CellDeg
    have hwy := p2_div_lt hu; have hwx := p2_mod_lt hu
    have hterm : ∀ (b : Bool) (t : Nat), (b = true → t < 2 * N) →
        (if (b && p2EdgeValInSol R C S t) = true then 1 else 0) ≤
        (if (b && P1 t) = true then 1 else 0) := by
      intro b t ht
      cases b
      · simp
      · cases hst : p2EdgeValInSol R C S t
        · simp
        · simp only [Bool.true_and, P1, P0, Bool.and_eq_true, Bool.or_eq_true,
            Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq]
          have hne : t ≠ slot := by intro heq; subst heq; rw [hSoff] at hst; cases hst
          rcases hv.he_le2 t (ht rfl) with h0 | h1 | h2
          · have hf := hv.he_off t (ht rfl) (ht rfl) h0; rw [hst] at hf; cases hf
          · simp [h1, hne]
          · simp [h2, hne]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (hterm _ _ (fun h => by have := of_decide_eq_true h; have := p2_coord_lt (by omega : u / C - 1 < R) hwx; omega))
      (hterm _ _ (fun _ => by have := p2_coord_lt hwy hwx; omega)))
      (hterm _ _ (fun h => by have := of_decide_eq_true h; have := p2_coord_lt hwy (by omega : u % C - 1 < C); omega)))
      (hterm _ _ (fun _ => by have := p2_coord_lt hwy hwx; omega))
  omega

/-- Helper: monotonicity of non-free edges under `p2SetOff` and `p2SetOn`:
    if an edge is `2` AFTER the update, it was `2` BEFORE the update! -/
private lemma p2SetOff_free_mono {R C : Nat} {st : Part2State} {slot u v s : Nat}
    (hesz : st.edge.size = 2 * (R * C)) (hsl : slot < 2 * (R * C))
    (h2 : (p2SetOff st slot u v).edge[s]! = 2) : st.edge[s]! = 2 := by
  simp only [p2SetOff] at h2
  split_ifs at h2
  · exact h2
  · exact h2
  · exact h2
  · rw [p2_arr_get!_set! st.edge slot s 0 (by rw [hesz]; exact hsl)] at h2
    split_ifs at h2
    · cases h2
    · exact h2

private lemma p2SetOn_free_mono {R C T : Nat} {st : Part2State} {slot u v s : Nat}
    (hesz : st.edge.size = 2 * (R * C)) (hsl : slot < 2 * (R * C))
    (h2 : (p2SetOn R C T st slot u v).edge[s]! = 2) : st.edge[s]! = 2 := by
  simp only [p2SetOn] at h2
  split_ifs at h2
  · exact h2
  · exact h2
  · exact h2
  · set st0 : Part2State := { st with
      freeDeg := (st.freeDeg.set! u (st.freeDeg[u]! - 1)).set! v (st.freeDeg[v]! - 1)
      q := (st.q.push u).push v }
    have hmerge_edge : ∀ (st1 : Part2State) (m : Option (Nat × Nat)),
        p2MergeOn T st0 slot u v = (st1, m) →
        st1.edge.size = 2 * (R * C) ∧
        (st1.edge = st.edge ∨ st1.edge = st.edge.set! slot 1) := by
      intro st1 m hm
      simp only [p2MergeOn] at hm
      split_ifs at hm
      · injection hm with h1; subst h1; exact ⟨hesz, Or.inl rfl⟩
      · injection hm with h1; subst h1; exact ⟨hesz, Or.inl rfl⟩
      · injection hm with h1; subst h1
        exact ⟨by rw [Array.size_set!]; exact hesz, Or.inr rfl⟩
      · injection hm with h1; subst h1
        exact ⟨by rw [Array.size_set!]; exact hesz, Or.inr rfl⟩
      · injection hm with h1; subst h1
        exact ⟨by rw [Array.size_set!]; exact hesz, Or.inr rfl⟩
    cases hm : p2MergeOn T st0 slot u v with
    | mk st1 merged? =>
      rw [hm] at h2; dsimp only at h2
      rcases hmerge_edge st1 merged? hm with ⟨hsz1, h1eq⟩
      have hst1_2 : st1.edge[s]! = 2 := by
        cases merged? with
        | none => exact h2
        | some ab =>
          rcases ab with ⟨a, b⟩
          dsimp only at h2
          cases hs' : gridEdgeSlot? R C a b with
          | none => rw [hs'] at h2; exact h2
          | some s' =>
            rw [hs'] at h2; dsimp only at h2
            split_ifs at h2
            · have hs'_lt : s' < 2 * (R * C) := (p2IsGridEdge_bounds (gridEdgeSlot?_eq_some_iff.mp hs')).1
              exact p2SetOff_free_mono hsz1 hs'_lt h2
            · exact h2
      rcases h1eq with heq | heq
      · rwa [heq] at hst1_2
      · rw [heq, p2_arr_get!_set! st.edge slot s 1 (by rw [hesz]; exact hsl)] at hst1_2
        split_ifs at hst1_2
        · cases hst1_2
        · exact hst1_2

private lemma p2ProcessCell_preserves {grid : Grid}
    {S : Matrix (Fin grid.rows) (Fin grid.cols) TraceCell}
    (hS_valid : isValidCompleteSolution grid.rows grid.cols grid.cells S)
    (hS_loop : isSingleLoop grid.rows grid.cols S)
    {st : Part2State} (hv : p2ValidFor grid S st) (u : Nat) :
    p2ValidFor grid S (p2ProcessCell grid.rows grid.cols (p2GridNonObsSet grid).card st u) ∧
    p2CountFree grid.rows grid.cols
      (p2ProcessCell grid.rows grid.cols (p2GridNonObsSet grid).card st u).edge ≤
      p2CountFree grid.rows grid.cols st.edge := by
  let R := grid.rows
  let C := grid.cols
  let N := R * C
  have hCpos : 0 < C := Nat.pos_of_ne_zero (NeZero.ne C)
  simp only [p2ProcessCell]
  rw [hv.hcontra]
  by_cases hu : u < R * C
  · rw [show (false || !(decide (u < R * C))) = false from by simp [hu], if_neg Bool.false_ne_true]
    by_cases hfd0 : st.freeDeg[u]! = 0
    · rw [show (st.freeDeg[u]! == 0) = true from beq_iff_eq.mpr hfd0, if_pos rfl]
      exact ⟨hv, le_refl _⟩
    · rw [show (st.freeDeg[u]! == 0) = false from beq_false_of_ne hfd0, if_neg Bool.false_ne_true]
      -- Since `freeDeg[u]! > 0`, `u` cannot be an obstruction!
      have hfd_pos : 0 < st.freeDeg[u]! := Nat.pos_of_ne_zero hfd0
      have hu_noObs : grid.cells ⟨u / C, p2_div_lt hu⟩ ⟨u % C, p2_mod_lt hu⟩ ≠ .obstruction := by
        intro hobs
        have hfd := hv.hfd_eq u hu
        have hy := p2_div_lt hu; have hx := p2_mod_lt hu
        have hdm : u / C * C + u % C = u := by rw [Nat.mul_comm]; exact Nat.div_add_mod u C
        have h0_up : u / C > 0 → st.edge[N + (u / C - 1) * C + u % C]! = 0 := fun hy0 => by
          have hge : p2IsGridEdge R C (N + (u / C - 1) * C + u % C) u ((u / C - 1) * C + u % C) := by
            right
            have hlt : (u / C - 1) * C + u % C < N := p2_coord_lt (by omega) hx
            have hsub : N + (u / C - 1) * C + u % C - N = (u / C - 1) * C + u % C := by omega
            have hdv : ((u / C - 1) * C + u % C) / C = u / C - 1 := by
              rw [Nat.mul_comm, Nat.mul_add_div hCpos, Nat.div_eq_of_lt hx, Nat.add_zero]
            have hmul : (u / C - 1) * C + C = u / C * C := by
              have h1 : u / C - 1 + 1 = u / C := by omega
              calc (u / C - 1) * C + C = (u / C - 1) * C + 1 * C := by rw [Nat.one_mul]
                _ = (u / C - 1 + 1) * C := (Nat.add_mul (u / C - 1) 1 C).symm
                _ = u / C * C := by rw [h1]
            exact ⟨by omega, by omega, by rw [hsub, hdv]; omega, Or.inr ⟨by omega, by omega⟩⟩
          exact hv.hpath.hobs_off _ _ _ hge hu hobs
        have h0_dn : u / C + 1 < R → st.edge[N + u / C * C + u % C]! = 0 := fun hy1 => by
          have hge : p2IsGridEdge R C (N + u / C * C + u % C) u (u + C) := by
            right; have hsub : N + u / C * C + u % C - N = u := by omega
            exact ⟨by omega, by omega, by rw [hsub]; exact hy1, Or.inl ⟨by omega, by omega⟩⟩
          exact hv.hpath.hobs_off _ _ _ hge hu hobs
        have h0_lt : u % C > 0 → st.edge[u / C * C + (u % C - 1)]! = 0 := fun hx0 => by
          have hge : p2IsGridEdge R C (u / C * C + (u % C - 1)) u (u / C * C + (u % C - 1)) := by
            left
            have hlt : u / C * C + (u % C - 1) < N := p2_coord_lt hy (by omega)
            have hmv : (u / C * C + (u % C - 1)) % C = u % C - 1 := by
              calc (u / C * C + (u % C - 1)) % C = (C * (u / C) + (u % C - 1)) % C := by rw [Nat.mul_comm (u / C) C]
                _ = (u % C - 1) % C := Nat.mul_add_mod _ _ _
                _ = u % C - 1 := Nat.mod_eq_of_lt (by omega)
            exact ⟨hlt, by rw [hmv]; omega, Or.inr ⟨by omega, rfl⟩⟩
          exact hv.hpath.hobs_off _ _ _ hge hu hobs
        have h0_rt : u % C + 1 < C → st.edge[u / C * C + u % C]! = 0 := fun hx1 => by
          have hge : p2IsGridEdge R C (u / C * C + u % C) u (u + 1) := by
            left; rw [hdm]; exact ⟨hu, hx1, Or.inl ⟨rfl, rfl⟩⟩
          exact hv.hpath.hobs_off _ _ _ hge hu hobs
        unfold p2CellDeg at hfd
        have t1 : (if (decide (u / C > 0) && (st.edge[N + (u / C - 1) * C + u % C]! == 2)) = true then 1 else 0) = 0 := by
          by_cases h : u / C > 0 <;> simp [h, h0_up]
        have t2 : (if (decide (u / C + 1 < R) && (st.edge[N + u / C * C + u % C]! == 2)) = true then 1 else 0) = 0 := by
          by_cases h : u / C + 1 < R <;> simp [h, h0_dn]
        have t3 : (if (decide (u % C > 0) && (st.edge[u / C * C + (u % C - 1)]! == 2)) = true then 1 else 0) = 0 := by
          by_cases h : u % C > 0 <;> simp [h, h0_lt]
        have t4 : (if (decide (u % C + 1 < C) && (st.edge[u / C * C + u % C]! == 2)) = true then 1 else 0) = 0 := by
          by_cases h : u % C + 1 < C <;> simp [h, h0_rt]
        change st.freeDeg[u]! =
          (if (decide (u / C > 0) && (st.edge[N + (u / C - 1) * C + u % C]! == 2)) = true then 1 else 0) +
          (if (decide (u / C + 1 < R) && (st.edge[N + u / C * C + u % C]! == 2)) = true then 1 else 0) +
          (if (decide (u % C > 0) && (st.edge[u / C * C + (u % C - 1)]! == 2)) = true then 1 else 0) +
          (if (decide (u % C + 1 < C) && (st.edge[u / C * C + u % C]! == 2)) = true then 1 else 0) at hfd
        omega
      rcases p2ValidFor_deg_bounds hS_valid hv hu hu_noObs with ⟨hod_le2, hsum_ge2⟩
      have hnot_bad : (st.onDeg[u]! > 2 || st.onDeg[u]! + st.freeDeg[u]! < 2) = false := by
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
      rw [hnot_bad, if_neg Bool.false_ne_true]
      -- Four grid-edge proofs for `u`'s 4 neighbors
      have hy := p2_div_lt hu; have hx := p2_mod_lt hu
      have hdm : u / C * C + u % C = u := by rw [Nat.mul_comm]; exact Nat.div_add_mod u C
      have he_up : u / C > 0 → p2IsGridEdge R C (N + (u / C - 1) * C + u % C) u ((u / C - 1) * C + u % C) := by
        intro hy0; right
        have hlt : (u / C - 1) * C + u % C < N := p2_coord_lt (by omega) hx
        have hsub : N + (u / C - 1) * C + u % C - N = (u / C - 1) * C + u % C := by omega
        have hdv : ((u / C - 1) * C + u % C) / C = u / C - 1 := by
          rw [Nat.mul_comm, Nat.mul_add_div hCpos, Nat.div_eq_of_lt hx, Nat.add_zero]
        have hmul : (u / C - 1) * C + C = u / C * C := by
          have h1 : u / C - 1 + 1 = u / C := by omega
          calc (u / C - 1) * C + C = (u / C - 1) * C + 1 * C := by rw [Nat.one_mul]
            _ = (u / C - 1 + 1) * C := (Nat.add_mul (u / C - 1) 1 C).symm
            _ = u / C * C := by rw [h1]
        exact ⟨by omega, by omega, by rw [hsub, hdv]; omega, Or.inr ⟨by omega, by omega⟩⟩
      have he_dn : u / C + 1 < R → p2IsGridEdge R C (N + u / C * C + u % C) u ((u / C + 1) * C + u % C) := by
        intro hy1; right
        have hsub : N + u / C * C + u % C - N = u := by omega
        rw [Nat.add_mul, Nat.one_mul]
        exact ⟨by omega, by omega, by rw [hsub]; exact hy1, Or.inl ⟨by omega, by omega⟩⟩
      have he_lt : u % C > 0 → p2IsGridEdge R C (u / C * C + (u % C - 1)) u (u / C * C + (u % C - 1)) := by
        intro hx0; left
        have hlt : u / C * C + (u % C - 1) < N := p2_coord_lt hy (by omega)
        have hmv : (u / C * C + (u % C - 1)) % C = u % C - 1 := by
          calc (u / C * C + (u % C - 1)) % C = (C * (u / C) + (u % C - 1)) % C := by rw [Nat.mul_comm (u / C) C]
            _ = (u % C - 1) % C := Nat.mul_add_mod _ _ _
            _ = u % C - 1 := Nat.mod_eq_of_lt (by omega)
        exact ⟨hlt, by rw [hmv]; omega, Or.inr ⟨by omega, rfl⟩⟩
      have he_rt : u % C + 1 < C → p2IsGridEdge R C (u / C * C + u % C) u (u / C * C + (u % C + 1)) := by
        intro hx1; left; rw [hdm]; exact ⟨hu, hx1, Or.inl ⟨rfl, by omega⟩⟩
      by_cases hod2 : st.onDeg[u]! = 2
      · rw [show (st.onDeg[u]! == 2) = true from beq_iff_eq.mpr hod2, if_pos rfl]
        -- 4 sequential `p2SetOff` steps, each preserving `p2ValidFor` and `free_mono`!
        have hstepOff : ∀ (stA : Part2State) (cond : Prop) [Decidable cond] (s v : Nat),
            p2ValidFor grid S stA →
            (∀ t : Nat, stA.edge[t]! = 2 → st.edge[t]! = 2) →
            (cond → p2IsGridEdge R C s u v) →
            let stB := if cond then (if stA.edge[s]! == 2 then p2SetOff stA s u v else stA) else stA
            p2ValidFor grid S stB ∧
            (∀ t : Nat, stB.edge[t]! = 2 → st.edge[t]! = 2) ∧
            p2CountFree R C stB.edge ≤ p2CountFree R C stA.edge := by
          intro stA cond _ s v hvA hmonoA hge
          dsimp only
          by_cases hc : cond
          · rw [if_pos hc]
            by_cases hs2 : stA.edge[s]! = 2
            · rw [show (stA.edge[s]! == 2) = true from beq_iff_eq.mpr hs2, if_pos rfl]
              have hSoff := p2ValidFor_forced_off hS_valid hv (hge hc) hod2 (hmonoA s hs2)
              have hr := p2SetOff_preserves hS_valid hvA (hge hc) hSoff
              exact ⟨hr.1, fun t ht => hmonoA t (p2SetOff_free_mono hvA.hpath.he_sz
                (p2IsGridEdge_bounds (hge hc)).1 ht), hr.2.2⟩
            · rw [show (stA.edge[s]! == 2) = false from beq_false_of_ne hs2, if_neg Bool.false_ne_true]
              exact ⟨hvA, hmonoA, le_refl _⟩
          · rw [if_neg hc]; exact ⟨hvA, hmonoA, le_refl _⟩
        have h1 := hstepOff st (u / C > 0) _ _ hv (fun _ h => h) he_up
        have h2 := hstepOff _ (u / C + 1 < R) _ _ h1.1 h1.2.1 he_dn
        have h3 := hstepOff _ (u % C > 0) _ _ h2.1 h2.2.1 he_lt
        have h4 := hstepOff _ (u % C + 1 < C) _ _ h3.1 h3.2.1 he_rt
        exact ⟨h4.1, le_trans h4.2.2 (le_trans h3.2.2 (le_trans h2.2.2 h1.2.2))⟩
      · rw [show (st.onDeg[u]! == 2) = false from beq_false_of_ne hod2, if_neg Bool.false_ne_true]
        by_cases hsum2 : st.onDeg[u]! + st.freeDeg[u]! = 2
        · rw [show (st.onDeg[u]! + st.freeDeg[u]! == 2) = true from beq_iff_eq.mpr hsum2, if_pos rfl]
          have hstepOn : ∀ (stA : Part2State) (cond : Prop) [Decidable cond] (s v : Nat),
              p2ValidFor grid S stA →
              (∀ t : Nat, stA.edge[t]! = 2 → st.edge[t]! = 2) →
              (cond → p2IsGridEdge R C s u v) →
              let stB := if cond then
                (if stA.edge[s]! == 2 then p2SetOn R C (p2GridNonObsSet grid).card stA s u v else stA)
                else stA
              p2ValidFor grid S stB ∧
              (∀ t : Nat, stB.edge[t]! = 2 → st.edge[t]! = 2) ∧
              p2CountFree R C stB.edge ≤ p2CountFree R C stA.edge := by
            intro stA cond _ s v hvA hmonoA hge
            dsimp only
            by_cases hc : cond
            · rw [if_pos hc]
              by_cases hs2 : stA.edge[s]! = 2
              · rw [show (stA.edge[s]! == 2) = true from beq_iff_eq.mpr hs2, if_pos rfl]
                have hSon := p2ValidFor_forced_on hS_valid hv (hge hc) hsum2 (hmonoA s hs2)
                have hr := p2SetOn_preserves hS_valid hS_loop hvA (hge hc) hSon
                exact ⟨hr.1, fun t ht => hmonoA t (p2SetOn_free_mono hvA.hpath.he_sz
                  (p2IsGridEdge_bounds (hge hc)).1 ht), hr.2.2⟩
              · rw [show (stA.edge[s]! == 2) = false from beq_false_of_ne hs2, if_neg Bool.false_ne_true]
                exact ⟨hvA, hmonoA, le_refl _⟩
            · rw [if_neg hc]; exact ⟨hvA, hmonoA, le_refl _⟩
          have h1 := hstepOn st (u / C > 0) _ _ hv (fun _ h => h) he_up
          have h2 := hstepOn _ (u / C + 1 < R) _ _ h1.1 h1.2.1 he_dn
          have h3 := hstepOn _ (u % C > 0) _ _ h2.1 h2.2.1 he_lt
          have h4 := hstepOn _ (u % C + 1 < C) _ _ h3.1 h3.2.1 he_rt
          exact ⟨h4.1, le_trans h4.2.2 (le_trans h3.2.2 (le_trans h2.2.2 h1.2.2))⟩
        · rw [show (st.onDeg[u]! + st.freeDeg[u]! == 2) = false from beq_false_of_ne hsum2,
              if_neg Bool.false_ne_true]
          exact ⟨hv, le_refl _⟩
  · rw [show (false || !(decide (u < R * C))) = true from by simp [hu], if_pos rfl]
    exact ⟨hv, le_refl _⟩

private lemma p2PropagateLoop_preserves {grid : Grid}
    {S : Matrix (Fin grid.rows) (Fin grid.cols) TraceCell}
    (hS_valid : isValidCompleteSolution grid.rows grid.cols grid.cells S)
    (hS_loop : isSingleLoop grid.rows grid.cols S) :
    ∀ fuel st, p2ValidFor grid S st →
      p2ValidFor grid S (p2PropagateLoop grid.rows grid.cols (p2GridNonObsSet grid).card fuel st) ∧
      p2CountFree grid.rows grid.cols
        (p2PropagateLoop grid.rows grid.cols (p2GridNonObsSet grid).card fuel st).edge ≤
        p2CountFree grid.rows grid.cols st.edge
  | 0, st, hv => ⟨hv, le_refl _⟩
  | fuel + 1, st, hv => by
    simp only [p2PropagateLoop]
    rw [hv.hcontra, if_neg Bool.false_ne_true]
    by_cases hq : st.qh < st.q.size
    · rw [dif_pos hq]
      have hv1 : p2ValidFor grid S { st with qh := st.qh + 1, contradiction := false } := {
        hcontra := rfl
        hpath := hv.hpath
        hfd_sz := hv.hfd_sz
        hfd_eq := hv.hfd_eq
        he_le2 := hv.he_le2
        he_on := hv.he_on
        he_off := hv.he_off
        he_unseen := hv.he_unseen
        he_dummy := hv.he_dummy
      }
      have hproc := p2ProcessCell_preserves hS_valid hS_loop hv1 st.q[st.qh]
      have hrec := p2PropagateLoop_preserves hS_valid hS_loop fuel _ hproc.1
      exact ⟨hrec.1, le_trans hrec.2 hproc.2⟩
    · rw [dif_neg hq]; exact ⟨hv, le_refl _⟩

private lemma p2Propagate_preserves {grid : Grid}
    {S : Matrix (Fin grid.rows) (Fin grid.cols) TraceCell}
    (hS_valid : isValidCompleteSolution grid.rows grid.cols grid.cells S)
    (hS_loop : isSingleLoop grid.rows grid.cols S)
    {st : Part2State} (hv : p2ValidFor grid S st) :
    p2ValidFor grid S (p2Propagate grid.rows grid.cols (p2GridNonObsSet grid).card st) ∧
    p2CountFree grid.rows grid.cols
      (p2Propagate grid.rows grid.cols (p2GridNonObsSet grid).card st).edge ≤
      p2CountFree grid.rows grid.cols st.edge :=
  p2PropagateLoop_preserves hS_valid hS_loop (5 * grid.rows * grid.cols + 1) st hv

private lemma p2CountNonObsLoop_spec (grid : Grid) :
    ∀ fuel u acc, u + fuel ≤ grid.rows * grid.cols →
      p2CountNonObsLoop grid u acc fuel =
        acc + ((Finset.univ : Finset (Fin (grid.rows * grid.cols))).filter
          (fun i => u ≤ i.val ∧ i.val < u + fuel ∧
            grid.cells ⟨i.val / grid.cols, p2_div_lt i.isLt⟩
              ⟨i.val % grid.cols, p2_mod_lt i.isLt⟩ != .obstruction)).card
  | 0, u, acc, _ => by
    simp only [p2CountNonObsLoop, Nat.add_zero]
    have hemp : ((Finset.univ : Finset (Fin (grid.rows * grid.cols))).filter
        (fun i => u ≤ i.val ∧ i.val < u ∧
          grid.cells ⟨i.val / grid.cols, p2_div_lt i.isLt⟩
            ⟨i.val % grid.cols, p2_mod_lt i.isLt⟩ != .obstruction)) = ∅ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      omega
    rw [hemp, Finset.card_empty, Nat.add_zero]
  | fuel + 1, u, acc, hle => by
    simp only [p2CountNonObsLoop]
    have hu : u < grid.rows * grid.cols := by omega
    have hy : u / grid.cols < grid.rows := p2_div_lt hu
    have hx : u % grid.cols < grid.cols := p2_mod_lt hu
    rw [dif_pos hy, dif_pos hx]
    have hsplit : ((Finset.univ : Finset (Fin (grid.rows * grid.cols))).filter
        (fun i => u ≤ i.val ∧ i.val < u + (fuel + 1) ∧
          grid.cells ⟨i.val / grid.cols, p2_div_lt i.isLt⟩
            ⟨i.val % grid.cols, p2_mod_lt i.isLt⟩ != .obstruction)) =
      (if grid.cells ⟨u / grid.cols, hy⟩ ⟨u % grid.cols, hx⟩ != .obstruction
        then {⟨u, hu⟩} else ∅) ∪
      ((Finset.univ : Finset (Fin (grid.rows * grid.cols))).filter
        (fun i => u + 1 ≤ i.val ∧ i.val < u + 1 + fuel ∧
          grid.cells ⟨i.val / grid.cols, p2_div_lt i.isLt⟩
            ⟨i.val % grid.cols, p2_mod_lt i.isLt⟩ != .obstruction)) := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hne : grid.cells ⟨u / grid.cols, hy⟩ ⟨u % grid.cols, hx⟩ != .obstruction
      · rw [if_pos hne, Finset.mem_singleton]
        constructor
        · rintro ⟨h1, h2, h3⟩
          by_cases hiu : i.val = u
          · exact Or.inl (Fin.ext hiu)
          · exact Or.inr ⟨by omega, by omega, h3⟩
        · rintro (rfl | ⟨h1, h2, h3⟩)
          · exact ⟨le_refl _, by dsimp; omega, hne⟩
          · exact ⟨by omega, by omega, h3⟩
      · rw [if_neg hne]
        simp only [Finset.notMem_empty, false_or]
        constructor
        · rintro ⟨h1, h2, h3⟩
          have hiu : i.val ≠ u := by
            intro heq
            have hfin : i = ⟨u, hu⟩ := Fin.ext heq
            rw [hfin] at h3; exact hne h3
          exact ⟨by omega, by omega, h3⟩
        · rintro ⟨h1, h2, h3⟩
          exact ⟨by omega, by omega, h3⟩
    by_cases hne : grid.cells ⟨u / grid.cols, hy⟩ ⟨u % grid.cols, hx⟩ != .obstruction
    · rw [if_pos hne, p2CountNonObsLoop_spec grid fuel (u + 1) (acc + 1) (by omega)]
      have hdisj : Disjoint ({⟨u, hu⟩} : Finset (Fin (grid.rows * grid.cols)))
          ((Finset.univ : Finset (Fin (grid.rows * grid.cols))).filter
            (fun i => u + 1 ≤ i.val ∧ i.val < u + 1 + fuel ∧
              grid.cells ⟨i.val / grid.cols, p2_div_lt i.isLt⟩
                ⟨i.val % grid.cols, p2_mod_lt i.isLt⟩ != .obstruction)) := by
        rw [Finset.disjoint_singleton_left]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hsplit, if_pos hne, Finset.card_union_of_disjoint hdisj, Finset.card_singleton]
      omega
    · rw [if_neg hne, p2CountNonObsLoop_spec grid fuel (u + 1) acc (by omega)]
      rw [hsplit, if_neg hne, Finset.empty_union]

private lemma p2_combineReq_compat {c1 c2 s1 s2 : TraceCell} {d1 d2 : Direction}
    (hs1 : match c1 with | .damaged => s1 ≠ .obstruction | c => s1 = c)
    (hs2 : match c2 with | .damaged => s2 ≠ .obstruction | c => s2 = c)
    (hcompat : cellEdgeReq s1 d1 = .on ↔ cellEdgeReq s2 d2 = .on)
    (hs1_nd : s1 ≠ .damaged) (hs2_nd : s2 ≠ .damaged) :
    (combineReqPart2 (cellEdgeReq c1 d1) (cellEdgeReq c2 d2) ≠ none) ∧
    (combineReqPart2 (cellEdgeReq c1 d1) (cellEdgeReq c2 d2) = some 0 → cellEdgeReq s1 d1 ≠ .on) ∧
    (combineReqPart2 (cellEdgeReq c1 d1) (cellEdgeReq c2 d2) = some 1 → cellEdgeReq s1 d1 = .on) ∧
    (∀ k, combineReqPart2 (cellEdgeReq c1 d1) (cellEdgeReq c2 d2) = some k → k ≠ 0 → k ≠ 1 →
      k = 2 ∧ c1 = .damaged ∧ c2 = .damaged) := by
  have hreq1 : cellEdgeReq c1 d1 ≠ .free → cellEdgeReq c1 d1 = cellEdgeReq s1 d1 := by
    cases c1 with
    | damaged => simp [cellEdgeReq]
    | _ => intro _; rw [hs1]
  have hreq2 : cellEdgeReq c2 d2 ≠ .free → cellEdgeReq c2 d2 = cellEdgeReq s2 d2 := by
    cases c2 with
    | damaged => simp [cellEdgeReq]
    | _ => intro _; rw [hs2]
  have hfree1 : cellEdgeReq c1 d1 = .free → c1 = .damaged := by
    cases c1 <;> cases d1 <;> simp [cellEdgeReq]
  have hfree2 : cellEdgeReq c2 d2 = .free → c2 = .damaged := by
    cases c2 <;> cases d2 <;> simp [cellEdgeReq]
  cases hr1 : cellEdgeReq c1 d1 <;> cases hr2 : cellEdgeReq c2 d2 <;>
    simp only [combineReqPart2]
  · -- on, on
    have e1 := hreq1 (by rw [hr1]; decide); rw [hr1] at e1
    exact ⟨by decide, (fun h => by cases h), (fun _ => e1.symm),
      (fun k hk _ h1 => by injection hk with hk; exact absurd hk.symm h1)⟩
  · -- on, off
    have e1 := hreq1 (by rw [hr1]; decide); rw [hr1] at e1
    have e2 := hreq2 (by rw [hr2]; decide); rw [hr2] at e2
    have := hcompat.mp e1.symm; rw [← e2] at this; cases this
  · -- on, free
    have e1 := hreq1 (by rw [hr1]; decide); rw [hr1] at e1
    exact ⟨by decide, (fun h => by cases h), (fun _ => e1.symm),
      (fun k hk _ h1 => by injection hk with hk; exact absurd hk.symm h1)⟩
  · -- off, on
    have e1 := hreq1 (by rw [hr1]; decide); rw [hr1] at e1
    have e2 := hreq2 (by rw [hr2]; decide); rw [hr2] at e2
    have := hcompat.mpr e2.symm; rw [← e1] at this; cases this
  · -- off, off
    have e1 := hreq1 (by rw [hr1]; decide); rw [hr1] at e1
    exact ⟨by decide, (fun _ => by rw [← e1]; decide), (fun h => by cases h),
      (fun k hk h0 _ => by injection hk with hk; exact absurd hk.symm h0)⟩
  · -- off, free
    have e1 := hreq1 (by rw [hr1]; decide); rw [hr1] at e1
    exact ⟨by decide, (fun _ => by rw [← e1]; decide), (fun h => by cases h),
      (fun k hk h0 _ => by injection hk with hk; exact absurd hk.symm h0)⟩
  · -- free, on
    have e2 := hreq2 (by rw [hr2]; decide); rw [hr2] at e2
    exact ⟨by decide, (fun h => by cases h), (fun _ => hcompat.mpr e2.symm),
      (fun k hk _ h1 => by injection hk with hk; exact absurd hk.symm h1)⟩
  · -- free, off
    have e2 := hreq2 (by rw [hr2]; decide); rw [hr2] at e2
    exact ⟨by decide, (fun _ h1 => by have := hcompat.mp h1; rw [← e2] at this; cases this),
      (fun h => by cases h),
      (fun k hk h0 _ => by injection hk with hk; exact absurd hk.symm h0)⟩
  · -- free, free
    exact ⟨by decide, (fun h => by cases h), (fun h => by cases h),
      (fun k hk _ _ => by injection hk with hk; exact ⟨hk.symm, hfree1 hr1, hfree2 hr2⟩)⟩

private lemma p2InitEdgesLoop_preserves {grid : Grid}
    {S : Matrix (Fin grid.rows) (Fin grid.cols) TraceCell}
    (hS_valid : isValidCompleteSolution grid.rows grid.cols grid.cells S)
    (hS_loop : isSingleLoop grid.rows grid.cols S) :
    ∀ fuel slot st, slot + fuel ≤ 2 * (grid.rows * grid.cols) →
      p2InitInv grid S slot st →
      p2InitInv grid S (slot + fuel)
        (p2InitEdgesLoop grid (p2GridNonObsSet grid).card slot fuel st)
  | 0, slot, st, _, hinv => by simpa [p2InitEdgesLoop] using hinv
  | fuel + 1, slot, st, hle, hinv => by
    let R := grid.rows
    let C := grid.cols
    let N := R * C
    have hsl : slot < 2 * N := by dsimp only [R, C, N]; omega
    have hCpos : 0 < C := Nat.pos_of_ne_zero (NeZero.ne C)
    -- Helper for adding one grid edge `(slot, u, v)` according to `combineReqPart2`.
    have hstep_edge : ∀ (u v : Nat) (he : p2IsGridEdge R C slot u v)
        (req : Option UInt8),
        (req ≠ none) →
        (req = some 0 → p2EdgeValInSol R C S slot = false) →
        (req = some 1 → p2EdgeValInSol R C S slot = true) →
        (∀ k, req = some k → k ≠ 0 → k ≠ 1 → k = 2 ∧
          grid.cells ⟨u / C, p2_div_lt (p2IsGridEdge_bounds he).2.1⟩
            ⟨u % C, p2_mod_lt (p2IsGridEdge_bounds he).2.1⟩ = .damaged ∧
          grid.cells ⟨v / C, p2_div_lt (p2IsGridEdge_bounds he).2.2.1⟩
            ⟨v % C, p2_mod_lt (p2IsGridEdge_bounds he).2.2.1⟩ = .damaged) →
        let st' := match req with
          | none => { st with contradiction := true }
          | some 0 => st
          | some 1 => (p2MergeOn (p2GridNonObsSet grid).card st slot u v).1
          | some _ =>
            let fu := st.freeDeg[u]! + 1
            let fv := st.freeDeg[v]! + 1
            { st with
              edge := st.edge.set! slot 2
              freeDeg := (st.freeDeg.set! u fu).set! v fv }
        p2InitInv grid S (slot + 1) st' := by
      intro u v he req hne h0 h1 h2
      rcases p2IsGridEdge_bounds he with ⟨_, hu, hv, huv_ne⟩
      have hcur0 : st.edge[slot]! = 0 := hinv.he_unseen slot (le_refl _) hsl
      cases hreq : req with
      | none => exact absurd hreq hne
      | some k =>
        by_cases hk0 : k = 0
        · subst hk0
          change p2InitInv grid S (slot + 1) st
          exact {
            hcontra := hinv.hcontra
            hpath := hinv.hpath
            hfd_sz := hinv.hfd_sz
            hfd_eq := hinv.hfd_eq
            he_le2 := hinv.he_le2
            he_on := hinv.he_on
            he_off := fun s hs1 hs2 hs0 => by
              by_cases hss : s = slot
              · subst hss; exact h0 hreq
              · exact hinv.he_off s (by omega) hs2 hs0
            he_unseen := fun s hs1 hs2 => hinv.he_unseen s (by omega) hs2
            he_dummy := hinv.he_dummy
          }
        · by_cases hk1 : k = 1
          · subst hk1
            change p2InitInv grid S (slot + 1) (p2MergeOn (p2GridNonObsSet grid).card st slot u v).1
            have hSon := h1 hreq
            have hm := p2MergeOn_spec hS_valid hS_loop hinv.hcontra hinv.hpath hinv.he_on he
              (by rw [hcur0]; decide) hSon
            rcases hm with ⟨hcontra', hedge', hfd', hpath', he_on', _⟩
            have hsl_sz : slot < st.edge.size := by rw [hinv.hpath.he_sz]; exact hsl
            have hedge'_get : ∀ s : Nat, (p2MergeOn (p2GridNonObsSet grid).card st slot u v).1.edge[s]! =
                if s = slot then 1 else st.edge[s]! := fun s => by
              rw [hedge']; exact p2_arr_get!_set! st.edge slot s 1 hsl_sz
            exact {
              hcontra := hcontra'
              hpath := hpath'
              hfd_sz := by rw [hfd']; exact hinv.hfd_sz
              hfd_eq := fun w hw => by
                rw [hfd', hinv.hfd_eq w hw]
                unfold p2CellDeg
                have heq2 : ∀ s : Nat,
                    ((p2MergeOn (p2GridNonObsSet grid).card st slot u v).1.edge[s]! == 2) =
                    (st.edge[s]! == 2) := by
                  intro s; rw [hedge'_get s]
                  by_cases hss : s = slot
                  · subst hss; rw [if_pos rfl, hcur0]; rfl
                  · rw [if_neg hss]
                simp only [heq2]
              he_le2 := fun s hs => by
                rw [hedge'_get s]; by_cases hss : s = slot
                · rw [if_pos hss]; exact Or.inr (Or.inl rfl)
                · rw [if_neg hss]; exact hinv.he_le2 s hs
              he_on := he_on'
              he_off := fun s hs1 hs2 hs0 => by
                rw [hedge'_get s] at hs0
                by_cases hss : s = slot
                · rw [if_pos hss] at hs0; cases hs0
                · rw [if_neg hss] at hs0; exact hinv.he_off s (by omega) hs2 hs0
              he_unseen := fun s hs1 hs2 => by
                rw [hedge'_get s, if_neg (by omega)]
                exact hinv.he_unseen s (by omega) hs2
              he_dummy := fun s hs hnd => by
                rw [hedge'_get s]
                by_cases hss : s = slot
                · subst hss; exact absurd ⟨u, v, he⟩ hnd
                · rw [if_neg hss]; exact hinv.he_dummy s hs hnd
            }
          · rcases h2 k hreq hk0 hk1 with ⟨rfl, hcu, hcv⟩
            have hsl_sz : slot < st.edge.size := by rw [hinv.hpath.he_sz]; exact hsl
            have hu_fd : u < st.freeDeg.size := by rw [hinv.hfd_sz]; exact hu
            have hv_fd : v < st.freeDeg.size := by rw [hinv.hfd_sz]; exact hv
            let edge' := st.edge.set! slot 2
            let freeDeg' := (st.freeDeg.set! u (st.freeDeg[u]! + 1)).set! v (st.freeDeg[v]! + 1)
            change p2InitInv grid S (slot + 1) { st with edge := edge', freeDeg := freeDeg' }
            have hedge'_get : ∀ s : Nat, edge'[s]! = if s = slot then 2 else st.edge[s]! :=
              fun s => p2_arr_get!_set! st.edge slot s 2 hsl_sz
            have hfd'_get : ∀ w : Nat, freeDeg'[w]! =
                if w = v then st.freeDeg[v]! + 1 else if w = u then st.freeDeg[u]! + 1 else st.freeDeg[w]! := by
              intro w
              rw [p2_arr_get!_set! _ v w _ (by rw [Array.size_set!]; exact hv_fd)]
              by_cases hwv : w = v
              · simp [hwv]
              · rw [if_neg hwv, if_neg hwv, p2_arr_get!_set! _ u w _ hu_fd]
            have heq1 : ∀ s : Nat, (edge'[s]! == 1) = (st.edge[s]! == 1) := by
              intro s; rw [hedge'_get s]
              by_cases hss : s = slot
              · subst hss; rw [if_pos rfl, hcur0]; rfl
              · rw [if_neg hss]
            have h1_iff : ∀ s : Nat, edge'[s]! = 1 ↔ st.edge[s]! = 1 := fun s => by
              have := congrArg (· = true) (heq1 s); simpa [beq_iff_eq] using this
            have honReach_iff : ∀ x y : Fin N, p2OnReach R C edge' x y ↔ p2OnReach R C st.edge x y := by
              intro x y; unfold p2OnReach
              have hrel : p2OnAdj R C edge' = p2OnAdj R C st.edge := by
                funext a b; exact propext (by simp only [p2OnAdj, h1_iff])
              rw [hrel]
            have honComp_eq : ∀ x : Fin N, p2OnComp R C edge' x = p2OnComp R C st.edge x := by
              intro x; ext y; simp only [mem_p2OnComp_iff, honReach_iff]
            have hpath' : p2PathInv grid edge' st.onDeg st.otherEnd st.pathLen := {
              he_sz := by rw [Array.size_set!]; exact hinv.hpath.he_sz
              hod_sz := hinv.hpath.hod_sz
              hoe_sz := hinv.hpath.hoe_sz
              hpl_sz := hinv.hpath.hpl_sz
              hod_eq := fun w hw => by rw [hinv.hpath.hod_eq w hw]; unfold p2CellDeg; simp only [heq1]
              hobs_off := fun s x y hse hx hobs => by
                rw [hedge'_get s]
                by_cases hss : s = slot
                · exfalso
                  subst hss
                  have hse' : p2IsGridEdge R C s x y := hse
                  have hxu_or_v : x = u ∨ x = v := by
                    rcases he with ⟨_, _, ⟨h1', h2'⟩ | ⟨h1', h2'⟩⟩ | ⟨_, _, _, ⟨h1', h2'⟩ | ⟨h1', h2'⟩⟩ <;>
                    rcases hse' with ⟨_, _, ⟨h3', h4'⟩ | ⟨h3', h4'⟩⟩ | ⟨_, _, _, ⟨h3', h4'⟩ | ⟨h3', h4'⟩⟩
                    all_goals omega
                  rcases hxu_or_v with rfl | rfl
                  · rw [hcu] at hobs; cases hobs
                  · rw [hcv] at hobs; cases hobs
                · rw [if_neg hss]; exact hinv.hpath.hobs_off s x y hse hx hobs
              hdeg_le := hinv.hpath.hdeg_le
              hend := fun w hw hodW => by
                obtain ⟨ha, hr, hl, h0', h1', hint⟩ := hinv.hpath.hend w hw hodW
                exact ⟨ha, (honReach_iff _ _).mpr hr, by rw [honComp_eq]; exact hl, h0', h1',
                  fun z hz hrz => hint z hz ((honReach_iff _ _).mp hrz)⟩
            }
            exact {
              hcontra := hinv.hcontra
              hpath := hpath'
              hfd_sz := by rw [Array.size_set!, Array.size_set!]; exact hinv.hfd_sz
              hfd_eq := fun w hw => by
                have h0' : st.freeDeg[w]! = p2CellDeg R C w (fun s => st.edge[s]! == 2) := hinv.hfd_eq w hw
                have hupd := p2CellDeg_update_slot he hw (fun s => st.edge[s]! == 2) (fun s => edge'[s]! == 2)
                  (fun s hs => by rw [hedge'_get s, if_neg hs])
                have hP : (st.edge[slot]! == 2) = false := by rw [hcur0]; rfl
                have hQ : (edge'[slot]! == 2) = true := by rw [hedge'_get slot, if_pos rfl]; rfl
                change freeDeg'[w]! = p2CellDeg R C w (fun s => edge'[s]! == 2)
                rw [hfd'_get w]
                by_cases hwv : w = v
                · subst hwv
                  simp only [or_true, hP, hQ, true_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hupd ⊢
                  omega
                · by_cases hwu : w = u
                  · subst hwu
                    simp only [true_or, hP, hQ, true_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, hwv] at hupd ⊢
                    omega
                  · have hnuv : ¬ (w = u ∨ w = v) := fun h => by rcases h with h | h <;> contradiction
                    simp only [hnuv, false_and, ↓reduceIte, Nat.add_zero] at hupd
                    simp only [hwv, hwu, ↓reduceIte]
                    omega
              he_le2 := fun s hs => by
                rw [hedge'_get s]; by_cases hss : s = slot
                · rw [if_pos hss]; exact Or.inr (Or.inr rfl)
                · rw [if_neg hss]; exact hinv.he_le2 s hs
              he_on := fun s hs h1' => hinv.he_on s hs ((h1_iff s).mp h1')
              he_off := fun s hs1 hs2 hs0 => by
                rw [hedge'_get s] at hs0
                by_cases hss : s = slot
                · rw [if_pos hss] at hs0; cases hs0
                · rw [if_neg hss] at hs0; exact hinv.he_off s (by omega) hs2 hs0
              he_unseen := fun s hs1 hs2 => by
                rw [hedge'_get s, if_neg (by omega)]
                exact hinv.he_unseen s (by omega) hs2
              he_dummy := fun s hs hnd => by
                rw [hedge'_get s]
                by_cases hss : s = slot
                · subst hss; exact absurd ⟨u, v, he⟩ hnd
                · rw [if_neg hss]; exact hinv.he_dummy s hs hnd
            }
    -- Helper for dummy slots (where `st' = st` and `p2EdgeValInSol R C S slot = false`).
    have hstep_dummy : p2EdgeValInSol R C S slot = false → p2InitInv grid S (slot + 1) st := fun hSoff => {
      hcontra := hinv.hcontra
      hpath := hinv.hpath
      hfd_sz := hinv.hfd_sz
      hfd_eq := hinv.hfd_eq
      he_le2 := hinv.he_le2
      he_on := hinv.he_on
      he_off := fun s hs1 hs2 hs0 => by
        by_cases hss : s = slot
        · subst hss; exact hSoff
        · exact hinv.he_off s (by omega) hs2 hs0
      he_unseen := fun s hs1 hs2 => hinv.he_unseen s (by omega) hs2
      he_dummy := hinv.he_dummy
    }
    simp only [p2InitEdgesLoop]
    rw [if_neg (by rw [hinv.hcontra]; exact Bool.false_ne_true)]
    have hinv_next : p2InitInv grid S (slot + 1)
        (if slot < R * C then
          if hy : slot / C < R then
            if hx : slot % C < C then
              if hx1 : slot % C + 1 < C then
                match combineReqPart2 (cellEdgeReq (grid.cells ⟨slot / C, hy⟩ ⟨slot % C, hx⟩) .right)
                    (cellEdgeReq (grid.cells ⟨slot / C, hy⟩ ⟨slot % C + 1, hx1⟩) .left) with
                | none => { st with contradiction := true }
                | some 0 => st
                | some 1 => (p2MergeOn (p2GridNonObsSet grid).card st slot slot (slot + 1)).1
                | some _ =>
                  { st with
                    edge := st.edge.set! slot 2
                    freeDeg := (st.freeDeg.set! slot (st.freeDeg[slot]! + 1)).set! (slot + 1) (st.freeDeg[slot + 1]! + 1) }
              else st
            else st
          else st
        else
          if hy : (slot - R * C) / C < R then
            if hy1 : (slot - R * C) / C + 1 < R then
              if hx : (slot - R * C) % C < C then
                match combineReqPart2 (cellEdgeReq (grid.cells ⟨(slot - R * C) / C, hy⟩ ⟨(slot - R * C) % C, hx⟩) .down)
                    (cellEdgeReq (grid.cells ⟨(slot - R * C) / C + 1, hy1⟩ ⟨(slot - R * C) % C, hx⟩) .up) with
                | none => { st with contradiction := true }
                | some 0 => st
                | some 1 => (p2MergeOn (p2GridNonObsSet grid).card st slot (slot - R * C) (slot - R * C + C)).1
                | some _ =>
                  { st with
                    edge := st.edge.set! slot 2
                    freeDeg := (st.freeDeg.set! (slot - R * C) (st.freeDeg[slot - R * C]! + 1)).set! (slot - R * C + C) (st.freeDeg[slot - R * C + C]! + 1) }
              else st
            else st
          else st) := by
      by_cases hslN : slot < R * C
      · rw [if_pos hslN]
        have hy : slot / C < R := p2_div_lt hslN
        have hx : slot % C < C := p2_mod_lt hslN
        rw [dif_pos hy, dif_pos hx]
        by_cases hx1 : slot % C + 1 < C
        · rw [dif_pos hx1]
          have he : p2IsGridEdge R C slot slot (slot + 1) := Or.inl ⟨hslN, hx1, Or.inl ⟨rfl, rfl⟩⟩
          have hdm : slot / C * C + slot % C = slot := by rw [Nat.mul_comm]; exact Nat.div_add_mod slot C
          have hval : p2EdgeValInSol R C S slot =
              (cellEdgeReq (S ⟨slot / C, hy⟩ ⟨slot % C, hx⟩) .right == .on) := by
            have h0 := p2EdgeValInSol_hor S (slot / C) (slot % C) hy hx hx1
            rwa [hdm] at h0
          have hs1_nd : S ⟨slot / C, hy⟩ ⟨slot % C, hx⟩ ≠ .damaged := by
            intro hd; have := (hS_valid ⟨slot % C, hx⟩ ⟨slot / C, hy⟩).2; rw [hd] at this; exact Bool.false_ne_true this
          have hs2_nd : S ⟨slot / C, hy⟩ ⟨slot % C + 1, hx1⟩ ≠ .damaged := by
            intro hd; have := (hS_valid ⟨slot % C + 1, hx1⟩ ⟨slot / C, hy⟩).2; rw [hd] at this; exact Bool.false_ne_true this
          have hcr := p2_combineReq_compat (hS_valid ⟨slot % C, hx⟩ ⟨slot / C, hy⟩).1
            (hS_valid ⟨slot % C + 1, hx1⟩ ⟨slot / C, hy⟩).1
            (p2_sol_hor_compat hS_valid ⟨slot / C, hy⟩ (slot % C) hx hx1) hs1_nd hs2_nd
          have hdv1 : (slot + 1) / C = slot / C := by
            calc (slot + 1) / C = (C * (slot / C) + (slot % C + 1)) / C := by rw [Nat.mul_comm C, ← Nat.add_assoc, hdm]
              _ = slot / C + (slot % C + 1) / C := Nat.mul_add_div hCpos _ _
              _ = slot / C + 0 := by rw [Nat.div_eq_of_lt (a := slot % C + 1) hx1]
              _ = slot / C := Nat.add_zero _
          have hmv1 : (slot + 1) % C = slot % C + 1 := by
            calc (slot + 1) % C = (C * (slot / C) + (slot % C + 1)) % C := by rw [Nat.mul_comm C, ← Nat.add_assoc, hdm]
              _ = (slot % C + 1) % C := Nat.mul_add_mod _ _ _
              _ = slot % C + 1 := Nat.mod_eq_of_lt hx1
          exact hstep_edge slot (slot + 1) he _ hcr.1
            (fun h => by rw [hval]; exact beq_false_of_ne (hcr.2.1 h))
            (fun h => by rw [hval]; exact beq_iff_eq.mpr (hcr.2.2.1 h))
            (fun k hk hk0 hk1 => by
              rcases hcr.2.2.2 k hk hk0 hk1 with ⟨rfl, hc1, hc2⟩
              refine ⟨rfl, hc1, ?_⟩
              convert hc2 using 2 <;> simp [hdv1, hmv1])
        · rw [dif_neg hx1]
          apply hstep_dummy
          unfold p2EdgeValInSol
          simp [hslN, hy, hx, hx1]
      · rw [if_neg hslN]
        have hkN : slot - R * C < R * C := by dsimp only [N] at hsl; omega
        have hy : (slot - R * C) / C < R := p2_div_lt hkN
        have hx : (slot - R * C) % C < C := p2_mod_lt hkN
        rw [dif_pos hy]
        by_cases hy1 : (slot - R * C) / C + 1 < R
        · rw [dif_pos hy1, dif_pos hx]
          have he : p2IsGridEdge R C slot (slot - R * C) (slot - R * C + C) :=
            Or.inr ⟨by omega, hsl, hy1, Or.inl ⟨rfl, rfl⟩⟩
          have hdm : (slot - R * C) / C * C + (slot - R * C) % C = slot - R * C := by
            rw [Nat.mul_comm]; exact Nat.div_add_mod _ C
          have hsl_eq : slot = R * C + (slot - R * C) / C * C + (slot - R * C) % C := by omega
          have hval : p2EdgeValInSol R C S slot =
              (cellEdgeReq (S ⟨(slot - R * C) / C, hy⟩ ⟨(slot - R * C) % C, hx⟩) .down == .on) := by
            have h0 := p2EdgeValInSol_ver S ((slot - R * C) / C) ((slot - R * C) % C) hy hy1 hx
            rwa [← hsl_eq] at h0
          have hs1_nd : S ⟨(slot - R * C) / C, hy⟩ ⟨(slot - R * C) % C, hx⟩ ≠ .damaged := by
            intro hd; have := (hS_valid ⟨(slot - R * C) % C, hx⟩ ⟨(slot - R * C) / C, hy⟩).2
            rw [hd] at this; exact Bool.false_ne_true this
          have hs2_nd : S ⟨(slot - R * C) / C + 1, hy1⟩ ⟨(slot - R * C) % C, hx⟩ ≠ .damaged := by
            intro hd; have := (hS_valid ⟨(slot - R * C) % C, hx⟩ ⟨(slot - R * C) / C + 1, hy1⟩).2
            rw [hd] at this; exact Bool.false_ne_true this
          have hcr := p2_combineReq_compat
            (hS_valid ⟨(slot - R * C) % C, hx⟩ ⟨(slot - R * C) / C, hy⟩).1
            (hS_valid ⟨(slot - R * C) % C, hx⟩ ⟨(slot - R * C) / C + 1, hy1⟩).1
            (p2_sol_ver_compat hS_valid ((slot - R * C) / C) hy hy1 ⟨(slot - R * C) % C, hx⟩) hs1_nd hs2_nd
          have hdv1 : (slot - R * C + C) / C = (slot - R * C) / C + 1 := Nat.add_div_right _ hCpos
          have hmv1 : (slot - R * C + C) % C = (slot - R * C) % C := Nat.add_mod_right _ C
          exact hstep_edge (slot - R * C) (slot - R * C + C) he _ hcr.1
            (fun h => by rw [hval]; exact beq_false_of_ne (hcr.2.1 h))
            (fun h => by rw [hval]; exact beq_iff_eq.mpr (hcr.2.2.1 h))
            (fun k hk hk0 hk1 => by
              rcases hcr.2.2.2 k hk hk0 hk1 with ⟨rfl, hc1, hc2⟩
              refine ⟨rfl, hc1, ?_⟩
              convert hc2 using 2 <;> simp [hdv1, hmv1])
        · rw [dif_neg hy1]
          apply hstep_dummy
          unfold p2EdgeValInSol
          simp [hslN, hsl, hy, hy1]
    have hrec := p2InitEdgesLoop_preserves hS_valid hS_loop fuel (slot + 1) _ (by omega) hinv_next
    have hadd_eq : slot + 1 + fuel = slot + (fuel + 1) := by omega
    rw [hadd_eq] at hrec
    exact hrec

private lemma p2InitSubtourLoop_preserves {grid : Grid}
    {S : Matrix (Fin grid.rows) (Fin grid.cols) TraceCell}
    (hS_valid : isValidCompleteSolution grid.rows grid.cols grid.cells S)
    (hS_loop : isSingleLoop grid.rows grid.cols S) :
    ∀ fuel u st, u + fuel ≤ grid.rows * grid.cols →
      p2ValidFor grid S st →
      p2ValidFor grid S
        (p2InitSubtourLoop grid.rows grid.cols (p2GridNonObsSet grid).card u fuel st)
  | 0, _, st, _, hv => hv
  | fuel + 1, u, st, hle, hv => by
    simp only [p2InitSubtourLoop]
    rw [hv.hcontra, if_neg Bool.false_ne_true]
    have hu : u < grid.rows * grid.cols := by omega
    have hv' : p2ValidFor grid S
        (if (st.onDeg[u]! == 1 && decide (st.pathLen[u]! < (p2GridNonObsSet grid).card)) = true then
          match gridEdgeSlot? grid.rows grid.cols u st.otherEnd[u]! with
          | none => st
          | some s => if (st.edge[s]! == 2) = true then p2SetOff st s u st.otherEnd[u]! else st
        else st) := by
      by_cases hcond : (st.onDeg[u]! == 1 && decide (st.pathLen[u]! < (p2GridNonObsSet grid).card)) = true
      · rw [if_pos hcond]
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
        rcases hcond with ⟨hod1, hlen⟩
        cases hslot : gridEdgeSlot? grid.rows grid.cols u st.otherEnd[u]! with
        | none => exact hv
        | some s =>
          dsimp only
          by_cases hs2 : st.edge[s]! = 2
          · rw [show (st.edge[s]! == 2) = true from beq_iff_eq.mpr hs2, if_pos rfl]
            have hse : p2IsGridEdge grid.rows grid.cols s u st.otherEnd[u]! :=
              gridEdgeSlot?_eq_some_iff.mp hslot
            have hSoff := p2_no_subtour hS_valid hS_loop hv.hpath hv.he_on hse
              (by rw [hs2]; decide) hu hod1 rfl hlen
            exact (p2SetOff_preserves hS_valid hv hse hSoff).1
          · rw [show (st.edge[s]! == 2) = false from beq_false_of_ne hs2, if_neg Bool.false_ne_true]
            exact hv
      · rw [if_neg hcond]; exact hv
    exact p2InitSubtourLoop_preserves hS_valid hS_loop fuel (u + 1) _ (by omega) hv'

private lemma p2InitQueueLoop_preserves {grid : Grid}
    {S : Matrix (Fin grid.rows) (Fin grid.cols) TraceCell} :
    ∀ fuel u st, p2ValidFor grid S st → p2ValidFor grid S (p2InitQueueLoop u fuel st)
  | 0, _, st, hv => hv
  | fuel + 1, u, st, hv => by
    simp only [p2InitQueueLoop]
    have hv' : p2ValidFor grid S
        (if st.freeDeg[u]! > 0 then { st with q := st.q.push u } else st) := by
      by_cases h : st.freeDeg[u]! > 0
      · rw [if_pos h]
        exact {
          hcontra := hv.hcontra
          hpath := hv.hpath
          hfd_sz := hv.hfd_sz
          hfd_eq := hv.hfd_eq
          he_le2 := hv.he_le2
          he_on := hv.he_on
          he_off := hv.he_off
          he_unseen := hv.he_unseen
          he_dummy := hv.he_dummy
        }
      · rw [if_neg h]; exact hv
    exact p2InitQueueLoop_preserves fuel (u + 1) _ hv'

private lemma p2InitState_valid {grid : Grid}
    {S : Matrix (Fin grid.rows) (Fin grid.cols) TraceCell}
    (hS_valid : isValidCompleteSolution grid.rows grid.cols grid.cells S)
    (hS_loop : isSingleLoop grid.rows grid.cols S) :
    (p2InitState grid).1 = (p2GridNonObsSet grid).card ∧
    p2ValidFor grid S (p2InitState grid).2 ∧
    p2CountFree grid.rows grid.cols (p2InitState grid).2.edge ≤ 2 * (grid.rows * grid.cols) := by
  let R := grid.rows
  let C := grid.cols
  let N := R * C
  have hcnt : p2CountNonObsLoop grid 0 0 N = (p2GridNonObsSet grid).card := by
    rw [p2CountNonObsLoop_spec grid N 0 0 (by dsimp only [R, C, N]; omega), Nat.zero_add]
    congr 1; ext i
    simp only [p2GridNonObsSet, Finset.mem_filter, Finset.mem_univ, true_and,
      Nat.zero_le, Nat.zero_add, show i.val < N from i.isLt]
  let st0 : Part2State := {
    edge := Array.replicate (2 * N) 0
    onDeg := Array.replicate N 0
    freeDeg := Array.replicate N 0
    otherEnd := Array.ofFn (n := N) (fun i => i.val)
    pathLen := Array.replicate N 1
    q := #[]
    qh := 0
    contradiction := false
  }
  have hedge0 : ∀ s : Nat, st0.edge[s]! = 0 := fun s => by
    dsimp only [st0]
    by_cases hs : s < 2 * N
    · rw [getElem!_pos _ s (by rw [Array.size_replicate]; exact hs), Array.getElem_replicate]
    · rw [getElem!_neg _ s (by rw [Array.size_replicate]; exact hs)]; rfl
  have hod0 : ∀ u : Nat, st0.onDeg[u]! = 0 := fun u => by
    dsimp only [st0]
    by_cases hu : u < N
    · rw [getElem!_pos _ u (by rw [Array.size_replicate]; exact hu), Array.getElem_replicate]
    · rw [getElem!_neg _ u (by rw [Array.size_replicate]; exact hu)]; rfl
  have hfd0 : ∀ u : Nat, st0.freeDeg[u]! = 0 := fun u => by
    dsimp only [st0]
    by_cases hu : u < N
    · rw [getElem!_pos _ u (by rw [Array.size_replicate]; exact hu), Array.getElem_replicate]
    · rw [getElem!_neg _ u (by rw [Array.size_replicate]; exact hu)]; rfl
  have hoe0 : ∀ u < N, st0.otherEnd[u]! = u := fun u hu => by
    dsimp only [st0]
    rw [getElem!_pos _ u (by rw [Array.size_ofFn]; exact hu), Array.getElem_ofFn]
  have hpl0 : ∀ u < N, st0.pathLen[u]! = 1 := fun u hu => by
    dsimp only [st0]
    rw [getElem!_pos _ u (by rw [Array.size_replicate]; exact hu), Array.getElem_replicate]
  have hreach0 : ∀ x y : Fin N, p2OnReach R C st0.edge x y ↔ x = y := by
    intro x y
    constructor
    · intro hr
      induction hr with
      | refl => rfl
      | tail _ hstep _ =>
        rcases hstep with ⟨s, _, h1⟩
        rw [hedge0 s] at h1; cases h1
    · rintro rfl; exact Relation.ReflTransGen.refl
  have hcomp0 : ∀ x : Fin N, p2OnComp R C st0.edge x = {x} := by
    intro x; ext y; simp only [mem_p2OnComp_iff, hreach0, Finset.mem_singleton]; exact eq_comm
  have hinv0 : p2InitInv grid S 0 st0 := {
    hcontra := rfl
    hpath := {
      he_sz := by simp [st0, R, C, N]
      hod_sz := by simp [st0, R, C, N]
      hoe_sz := by simp [st0, R, C, N]
      hpl_sz := by simp [st0, R, C, N]
      hod_eq := fun u _ => by rw [hod0 u]; unfold p2CellDeg; simp [hedge0]
      hobs_off := fun s _ _ _ _ _ => hedge0 s
      hdeg_le := fun u _ => by rw [hod0 u]; omega
      hend := fun u hu _ => by
        rw [hoe0 u hu, hpl0 u hu]
        exact ⟨hu, Relation.ReflTransGen.refl, by rw [hcomp0, Finset.card_singleton],
          fun _ => rfl, fun h1 => by rw [hod0 u] at h1; omega,
          fun w hw hr hwu _ => absurd (congrArg Fin.val ((hreach0 ⟨u, hu⟩ ⟨w, hw⟩).mp hr)).symm hwu⟩
    }
    hfd_sz := by simp [st0, R, C, N]
    hfd_eq := fun u _ => by rw [hfd0 u]; unfold p2CellDeg; simp [hedge0]
    he_le2 := fun s _ => Or.inl (hedge0 s)
    he_on := fun s _ h1 => by rw [hedge0 s] at h1; cases h1
    he_off := fun s h1 => by omega
    he_unseen := fun s _ _ => hedge0 s
    he_dummy := fun s _ _ => hedge0 s
  }
  have hst1 : p2ValidFor grid S (p2InitEdgesLoop grid (p2GridNonObsSet grid).card 0 (2 * N) st0) := by
    have h := p2InitEdgesLoop_preserves hS_valid hS_loop (2 * N) 0 st0 (by dsimp only [R, C, N]; omega) hinv0
    simpa [Nat.zero_add] using h
  have hst2 := p2InitSubtourLoop_preserves hS_valid hS_loop N 0 _ (by dsimp only [R, C, N]; omega) hst1
  have hst3 := p2InitQueueLoop_preserves N 0 _ hst2
  simp only [p2InitState]
  rw [hcnt]
  refine ⟨rfl, hst3, ?_⟩
  unfold p2CountFree
  calc ((Finset.univ : Finset (Fin (2 * (grid.rows * grid.cols)))).filter _).card
      ≤ (Finset.univ : Finset (Fin (2 * (grid.rows * grid.cols)))).card := Finset.card_filter_le _ _
    _ = 2 * (grid.rows * grid.cols) := by simp

private lemma p2FindFreeEdgeFrom_spec (R C : Nat) (edge : Array UInt8) :
    ∀ fuel slot, slot + fuel ≤ 2 * (R * C) →
      (∀ s u v, p2FindFreeEdgeFrom R C edge slot fuel = some (s, u, v) →
        p2IsGridEdge R C s u v ∧ edge[s]! = 2) ∧
      (p2FindFreeEdgeFrom R C edge slot fuel = none →
        ∀ s u v, slot ≤ s → s < slot + fuel → p2IsGridEdge R C s u v → edge[s]! ≠ 2)
  | 0, slot, _ => ⟨fun _ _ _ h => by simp [p2FindFreeEdgeFrom] at h,
      fun _ _ _ _ h1 h2 => by omega⟩
  | fuel + 1, slot, hle => by
    simp only [p2FindFreeEdgeFrom]
    have ih := p2FindFreeEdgeFrom_spec R C edge fuel (slot + 1) (by omega)
    by_cases h2 : edge[slot]! = 2
    · rw [show (edge[slot]! == 2) = true from beq_iff_eq.mpr h2, if_pos rfl]
      by_cases hltN : slot < R * C
      · rw [if_pos hltN]
        by_cases hx1 : slot % C + 1 < C
        · rw [if_pos hx1]
          refine ⟨fun s u v h => ?_, fun h => by simp at h⟩
          injection h with h1
          have hs : s = slot := congrArg Prod.fst h1 |>.symm
          have hu : u = slot := congrArg (fun p => p.2.1) h1 |>.symm
          have hv : v = slot + 1 := congrArg (fun p => p.2.2) h1 |>.symm
          subst hs; subst hu; subst hv
          exact ⟨Or.inl ⟨hltN, hx1, Or.inl ⟨rfl, rfl⟩⟩, h2⟩
        · rw [if_neg hx1]
          refine ⟨ih.1, fun hnone s u v h1 h2' hge => ?_⟩
          by_cases hss : s = slot
          · subst hss
            rcases hge with ⟨_, hx1', _⟩ | ⟨hgeN, _, _, _⟩ <;> omega
          · exact ih.2 hnone s u v (by omega) (by omega) hge
      · rw [if_neg hltN]
        by_cases hy1 : (slot - R * C) / C + 1 < R
        · rw [if_pos hy1]
          refine ⟨fun s u v h => ?_, fun h => by simp at h⟩
          injection h with h1
          have hs : s = slot := congrArg Prod.fst h1 |>.symm
          have hu : u = slot - R * C := congrArg (fun p => p.2.1) h1 |>.symm
          have hv : v = slot - R * C + C := congrArg (fun p => p.2.2) h1 |>.symm
          subst hs; subst hu; subst hv
          exact ⟨Or.inr ⟨by omega, by omega, hy1, Or.inl ⟨rfl, rfl⟩⟩, h2⟩
        · rw [if_neg hy1]
          refine ⟨ih.1, fun hnone s u v h1 h2' hge => ?_⟩
          by_cases hss : s = slot
          · subst hss
            rcases hge with ⟨hltN', _, _⟩ | ⟨_, _, hy1', _⟩ <;> omega
          · exact ih.2 hnone s u v (by omega) (by omega) hge
    · rw [show (edge[slot]! == 2) = false from beq_false_of_ne h2, if_neg Bool.false_ne_true]
      refine ⟨ih.1, fun hnone s u v h1 h2' hge => ?_⟩
      by_cases hss : s = slot
      · subst hss; exact h2
      · exact ih.2 hnone s u v (by omega) (by omega) hge

private lemma p2FindFreeEdge_spec (R C : Nat) (edge : Array UInt8) :
    (∀ s u v, p2FindFreeEdge R C edge = some (s, u, v) →
      p2IsGridEdge R C s u v ∧ edge[s]! = 2) ∧
    (p2FindFreeEdge R C edge = none →
      ∀ s u v, p2IsGridEdge R C s u v → edge[s]! ≠ 2) := by
  unfold p2FindFreeEdge
  rw [Nat.mul_assoc 2 R C]
  have h := p2FindFreeEdgeFrom_spec R C edge (2 * (R * C)) 0 (by omega)
  exact ⟨h.1, fun hnone s u v hge =>
    h.2 hnone s u v (Nat.zero_le _) (by have := (p2IsGridEdge_bounds hge).1; omega) hge⟩

private lemma p2Reconstruct_eq_sol {grid : Grid}
    {S : Matrix (Fin grid.rows) (Fin grid.cols) TraceCell}
    (hS_valid : isValidCompleteSolution grid.rows grid.cols grid.cells S)
    {st : Part2State} (hv : p2ValidFor grid S st)
    (hnone : p2FindFreeEdge grid.rows grid.cols st.edge = none) :
    (p2Reconstruct grid st.edge).size = grid.rows * grid.cols ∧
    p2Mat grid.rows grid.cols (p2Reconstruct grid st.edge) = S := by
  let R := grid.rows
  let C := grid.cols
  let N := R * C
  have hCpos : 0 < C := Nat.pos_of_ne_zero (NeZero.ne C)
  have hno2 : ∀ s u v, p2IsGridEdge R C s u v → st.edge[s]! ≠ 2 :=
    (p2FindFreeEdge_spec R C st.edge).2 hnone
  have h1_iff : ∀ s u v, p2IsGridEdge R C s u v →
      (st.edge[s]! == 1) = p2EdgeValInSol R C S s := by
    intro s u v hge
    have hsl := (p2IsGridEdge_bounds hge).1
    rcases hv.he_le2 s hsl with h0 | h1 | h2
    · rw [h0, hv.he_off s hsl hsl h0]; rfl
    · rw [h1, hv.he_on s hsl h1]; rfl
    · exact absurd h2 (hno2 s u v hge)
  refine ⟨by simp [p2Reconstruct], ?_⟩
  funext y x
  have hu : y.val * C + x.val < N := p2_coord_lt y.isLt x.isLt
  have hdiv : (y.val * C + x.val) / C = y.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hCpos, Nat.div_eq_of_lt x.isLt, Nat.add_zero]
  have hmod : (y.val * C + x.val) % C = x.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt x.isLt]
  simp only [p2Mat, p2Reconstruct]
  rw [getElem!_pos _ (y.val * grid.cols + x.val) (by rw [Array.size_ofFn]; exact hu), Array.getElem_ofFn]
  simp only [show (y.val * grid.cols + x.val) / grid.cols = y.val from hdiv,
    show (y.val * grid.cols + x.val) % grid.cols = x.val from hmod, y.isLt, x.isLt, ↓reduceDIte]
  have h1 := (hS_valid x y).1
  have h2 := (hS_valid x y).2
  by_cases hobs : grid.cells y x = .obstruction
  · rw [show (grid.cells y x == .obstruction) = true from beq_iff_eq.mpr hobs, if_pos rfl]
    rw [hobs] at h1; exact h1.symm
  · rw [show (grid.cells y x == .obstruction) = false from beq_false_of_ne hobs, if_neg Bool.false_ne_true]
    have hS_noObs : S y x ≠ .obstruction := by
      cases hc : grid.cells y x
      · exact absurd hc hobs
      · rw [hc] at h1; exact h1
      all_goals rw [hc] at h1; rw [h1]; decide
    have hS_noDam : S y x ≠ .damaged := by
      intro hd; rw [hd] at h2; exact Bool.false_ne_true h2
    -- Match each of the 4 booleans `(u, d, l, r)` with `cellEdgeReq (S y x) dir == .on`!
    have hup : (decide (y.val > 0) && (st.edge[N + (y.val - 1) * C + x.val]! == 1)) =
        (cellEdgeReq (S y x) .up == .on) := by
      by_cases hy0 : y.val > 0
      · have hy1 : y.val - 1 < R := by omega
        have hy1' : y.val - 1 + 1 < R := by omega
        have hge : p2IsGridEdge R C (N + (y.val - 1) * C + x.val) ((y.val - 1) * C + x.val) (y.val * C + x.val) := by
          right
          have hlt := p2_coord_lt hy1 x.isLt
          have hsub : N + (y.val - 1) * C + x.val - N = (y.val - 1) * C + x.val := by omega
          have hdv : ((y.val - 1) * C + x.val) / C = y.val - 1 := by
            rw [Nat.mul_comm, Nat.mul_add_div hCpos, Nat.div_eq_of_lt x.isLt, Nat.add_zero]
          have hmul : (y.val - 1) * C + C = y.val * C := by
            have h' : y.val - 1 + 1 = y.val := by omega
            calc (y.val - 1) * C + C = (y.val - 1) * C + 1 * C := by rw [Nat.one_mul]
              _ = (y.val - 1 + 1) * C := (Nat.add_mul (y.val - 1) 1 C).symm
              _ = y.val * C := by rw [h']
          exact ⟨by omega, by omega, by rw [hsub, hdv]; omega, Or.inl ⟨by omega, by omega⟩⟩
        rw [decide_eq_true hy0, Bool.true_and, h1_iff _ _ _ hge,
          p2EdgeValInSol_ver S (y.val - 1) x.val hy1 hy1' x.isLt]
        have hcomp := p2_sol_ver_compat hS_valid (y.val - 1) hy1 hy1' x
        have hfin : (⟨y.val - 1 + 1, hy1'⟩ : Fin R) = y := Fin.ext (by dsimp; omega)
        rw [hfin] at hcomp
        exact Bool.eq_iff_iff.mpr (by simpa [beq_iff_eq] using hcomp)
      · rw [decide_eq_false hy0, Bool.false_and]
        symm; rw [beq_eq_false_iff_ne]; intro hreq
        have hupv : isUpValid R C false x y S := by
          cases hc : S y x <;> rw [hc] at hreq h2 <;> simp [cellEdgeReq] at hreq
          all_goals exact h2.1
        exact hy0 hupv.1
    have hdn : (decide (y.val + 1 < R) && (st.edge[N + y.val * C + x.val]! == 1)) =
        (cellEdgeReq (S y x) .down == .on) := by
      by_cases hy1 : y.val + 1 < R
      · have hge : p2IsGridEdge R C (N + y.val * C + x.val) (y.val * C + x.val) ((y.val + 1) * C + x.val) := by
          right
          have hsub : N + y.val * C + x.val - N = y.val * C + x.val := by omega
          rw [Nat.add_mul, Nat.one_mul]
          exact ⟨by omega, by omega, by rw [hsub, hdiv]; exact hy1, Or.inl ⟨by omega, by omega⟩⟩
        rw [decide_eq_true hy1, Bool.true_and, h1_iff _ _ _ hge,
          p2EdgeValInSol_ver S y.val x.val y.isLt hy1 x.isLt]
      · rw [decide_eq_false hy1, Bool.false_and]
        symm; rw [beq_eq_false_iff_ne]; intro hreq
        have hdnv : isDownValid R C false x y S := by
          cases hc : S y x <;> rw [hc] at hreq h2 <;> simp [cellEdgeReq] at hreq
          · exact h2.2
          · exact h2.1
          · exact h2.1
        exact hy1 hdnv.1
    have hlt : (decide (x.val > 0) && (st.edge[y.val * C + (x.val - 1)]! == 1)) =
        (cellEdgeReq (S y x) .left == .on) := by
      by_cases hx0 : x.val > 0
      · have hx1 : x.val - 1 < C := by omega
        have hx1' : x.val - 1 + 1 < C := by omega
        have hge : p2IsGridEdge R C (y.val * C + (x.val - 1)) (y.val * C + (x.val - 1)) (y.val * C + x.val) := by
          left
          have hlt' := p2_coord_lt y.isLt hx1
          have hmv : (y.val * C + (x.val - 1)) % C = x.val - 1 := by
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hx1]
          exact ⟨hlt', by rw [hmv]; omega, Or.inl ⟨rfl, by omega⟩⟩
        rw [decide_eq_true hx0, Bool.true_and, h1_iff _ _ _ hge,
          p2EdgeValInSol_hor S y.val (x.val - 1) y.isLt hx1 hx1']
        have hcomp := p2_sol_hor_compat hS_valid y (x.val - 1) hx1 hx1'
        have hfin : (⟨x.val - 1 + 1, hx1'⟩ : Fin C) = x := Fin.ext (by dsimp; omega)
        rw [hfin] at hcomp
        exact Bool.eq_iff_iff.mpr (by simpa [beq_iff_eq] using hcomp)
      · rw [decide_eq_false hx0, Bool.false_and]
        symm; rw [beq_eq_false_iff_ne]; intro hreq
        have hlv : isLeftValid R C false x y S := by
          cases hc : S y x <;> rw [hc] at hreq h2 <;> simp [cellEdgeReq] at hreq
          · exact h2.1
          · exact h2.2
          · exact h2.2
        exact hx0 hlv.1
    have hrt : (decide (x.val + 1 < C) && (st.edge[y.val * C + x.val]! == 1)) =
        (cellEdgeReq (S y x) .right == .on) := by
      by_cases hx1 : x.val + 1 < C
      · have hge : p2IsGridEdge R C (y.val * C + x.val) (y.val * C + x.val) (y.val * C + (x.val + 1)) := by
          left; exact ⟨hu, by rw [hmod]; exact hx1, Or.inl ⟨rfl, by omega⟩⟩
        rw [decide_eq_true hx1, Bool.true_and, h1_iff _ _ _ hge,
          p2EdgeValInSol_hor S y.val x.val y.isLt x.isLt hx1]
      · rw [decide_eq_false hx1, Bool.false_and]
        symm; rw [beq_eq_false_iff_ne]; intro hreq
        have hrv : isRightValid R C false x y S := by
          cases hc : S y x <;> rw [hc] at hreq h2 <;> simp [cellEdgeReq] at hreq
          all_goals exact h2.2
        exact hx1 hrv.1
    rw [hup, hdn, hlt, hrt]
    cases hc : S y x
    · exact absurd hc hS_noObs
    · exact absurd hc hS_noDam
    all_goals rfl

private lemma p2Search_complete {grid : Grid}
    {S : Matrix (Fin grid.rows) (Fin grid.cols) TraceCell}
    (hS_valid : isValidCompleteSolution grid.rows grid.cols grid.cells S)
    (hS_loop : isSingleLoop grid.rows grid.cols S) :
    ∀ fuel st, p2ValidFor grid S st →
      p2CountFree grid.rows grid.cols st.edge ≤ fuel →
      ∃ sol, p2Search grid (p2GridNonObsSet grid).card fuel st = some sol
  | 0, st, hv, hfuel => by
    simp only [p2Search]
    have hprop := p2Propagate_preserves hS_valid hS_loop hv
    set st' := p2Propagate grid.rows grid.cols (p2GridNonObsSet grid).card st
    rw [hprop.1.hcontra, if_neg Bool.false_ne_true]
    have hcf0 : p2CountFree grid.rows grid.cols st'.edge = 0 := by have := hprop.2; omega
    cases hfind : p2FindFreeEdge grid.rows grid.cols st'.edge with
    | none =>
      dsimp only
      have hrec := p2Reconstruct_eq_sol hS_valid hprop.1 hfind
      have hver : p2VerifySolution grid (p2Reconstruct grid st'.edge) = true := by
        rw [p2VerifySolution_iff, hrec.2]
        exact ⟨hrec.1, hS_valid, hS_loop⟩
      rw [hver, if_pos rfl]
      exact ⟨_, rfl⟩
    | some suv =>
      rcases suv with ⟨slot, u, v⟩
      have hspec := (p2FindFreeEdge_spec grid.rows grid.cols st'.edge).1 slot u v hfind
      have hsl := (p2IsGridEdge_bounds hspec.1).1
      have hpos : 0 < p2CountFree grid.rows grid.cols st'.edge := by
        unfold p2CountFree
        exact Finset.card_pos.mpr ⟨⟨slot, hsl⟩, by simp [hspec.2]⟩
      omega
  | fuel + 1, st, hv, hfuel => by
    simp only [p2Search]
    have hprop := p2Propagate_preserves hS_valid hS_loop hv
    set st' := p2Propagate grid.rows grid.cols (p2GridNonObsSet grid).card st
    rw [hprop.1.hcontra, if_neg Bool.false_ne_true]
    cases hfind : p2FindFreeEdge grid.rows grid.cols st'.edge with
    | none =>
      dsimp only
      have hrec := p2Reconstruct_eq_sol hS_valid hprop.1 hfind
      have hver : p2VerifySolution grid (p2Reconstruct grid st'.edge) = true := by
        rw [p2VerifySolution_iff, hrec.2]
        exact ⟨hrec.1, hS_valid, hS_loop⟩
      rw [hver, if_pos rfl]
      exact ⟨_, rfl⟩
    | some suv =>
      rcases suv with ⟨slot, u, v⟩
      dsimp only
      have hspec := (p2FindFreeEdge_spec grid.rows grid.cols st'.edge).1 slot u v hfind
      let stCleared : Part2State := { st' with q := #[], qh := 0, contradiction := false }
      have hvCleared : p2ValidFor grid S stCleared := {
        hcontra := rfl
        hpath := hprop.1.hpath
        hfd_sz := hprop.1.hfd_sz
        hfd_eq := hprop.1.hfd_eq
        he_le2 := hprop.1.he_le2
        he_on := hprop.1.he_on
        he_off := hprop.1.he_off
        he_unseen := hprop.1.he_unseen
        he_dummy := hprop.1.he_dummy
      }
      cases honBranch : p2Search grid (p2GridNonObsSet grid).card fuel
          (p2SetOn grid.rows grid.cols (p2GridNonObsSet grid).card stCleared slot u v) with
      | some sol => exact ⟨sol, rfl⟩
      | none =>
        -- Since the ON branch returned `none`, `slot` CANNOT be `on` in `S`!
        have hSoff : p2EdgeValInSol grid.rows grid.cols S slot = false := by
          by_contra hnotf
          have hSon : p2EdgeValInSol grid.rows grid.cols S slot = true := Bool.eq_true_of_not_eq_false hnotf
          have hsetOn := p2SetOn_preserves hS_valid hS_loop hvCleared hspec.1 hSon
          have hcf_on : p2CountFree grid.rows grid.cols
              (p2SetOn grid.rows grid.cols (p2GridNonObsSet grid).card stCleared slot u v).edge ≤ fuel := by
            have h1 := hsetOn.2.1 hspec.2
            have h2 := hprop.2
            change p2CountFree grid.rows grid.cols
              (p2SetOn grid.rows grid.cols (p2GridNonObsSet grid).card stCleared slot u v).edge + 1 ≤
              p2CountFree grid.rows grid.cols st'.edge at h1
            omega
          obtain ⟨sol, hsol⟩ := p2Search_complete hS_valid hS_loop fuel _ hsetOn.1 hcf_on
          rw [honBranch] at hsol; cases hsol
        have hsetOff := p2SetOff_preserves hS_valid hvCleared hspec.1 hSoff
        have hcf_off : p2CountFree grid.rows grid.cols (p2SetOff stCleared slot u v).edge ≤ fuel := by
          have h1 := hsetOff.2.1 hspec.2
          have h2 := hprop.2
          change p2CountFree grid.rows grid.cols (p2SetOff stCleared slot u v).edge + 1 =
            p2CountFree grid.rows grid.cols st'.edge at h1
          omega
        exact p2Search_complete hS_valid hS_loop fuel _ hsetOff.1 hcf_off

private lemma p2_forIn_congr {α β : Type} (l : List α) (init : β)
    (f g : α → β → Id (ForInStep β))
    (hfg : ∀ a ∈ l, ∀ s, f a s = g a s) :
    forIn (m := Id) l init f = forIn (m := Id) l init g := by
  induction l generalizing init with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.forIn_cons, bind]
    rw [hfg a (List.mem_cons_self ..) init]
    cases g a init with
    | done s' => rfl
    | yield s' => exact ih s' (fun b hb => hfg b (List.mem_cons_of_mem a hb))

private lemma p2_cost_loop_eq (R C : Nat) [NeZero R] [NeZero C] (sol : Array TraceCell) :
    (Id.run do
      let mut totalCost : Nat := 0
      for y in [:R] do
        for x in [:C] do
          let weight : Nat := match sol[y * C + x]! with
            | .obstruction => 0
            | .damaged => 0
            | .vertical => 2
            | .horizontal => 3
            | .down_and_right => 5
            | .down_and_left => 7
            | .up_and_right => 11
            | .up_and_left => 13
          totalCost := totalCost + (1 + y + 1000 * x) * weight
      return totalCost) =
    forIn (m := Id) (List.range' 0 R) 0 (fun y acc =>
      pure (ForInStep.yield
        (forIn (m := Id) (List.range' 0 C) acc (fun x acc2 =>
          pure (ForInStep.yield (acc2 +
            if hy : y < R then
              if hx : x < C then
                (1 + y + 1000 * x) * match p2Mat R C sol ⟨y, hy⟩ ⟨x, hx⟩ with
                  | .obstruction => 0 | .damaged => 0 | .vertical => 2 | .horizontal => 3
                  | .down_and_right => 5 | .down_and_left => 7 | .up_and_right => 11 | .up_and_left => 13
              else 0
            else 0)))))) := by
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, Id.run, bind, pure]
  apply p2_forIn_congr
  intro y hy acc
  have hyR : y < R := by simpa using List.mem_range'.mp hy
  apply congrArg ForInStep.yield
  apply p2_forIn_congr
  intro x hx acc2
  have hxC : x < C := by simpa using List.mem_range'.mp hx
  simp only [hyR, hxC, ↓reduceDIte, p2Mat]

private lemma part2_correct_proof (grid : Grid)
    (_hpart : isValidPartialSolution grid.rows grid.cols grid.cells grid.cells)
    (hsol : ∃! solution, isValidCompleteSolution grid.rows grid.cols grid.cells solution ∧
      isSingleLoop grid.rows grid.cols solution) :
    specPart2 grid (solvePart2 grid) := by
  rcases hsol with ⟨S, ⟨hS_valid, hS_loop⟩, hS_uniq⟩
  have hinit := p2InitState_valid hS_valid hS_loop
  cases hinit_eq : p2InitState grid with
  | mk totalNonObs st0 =>
    rw [hinit_eq] at hinit
    rcases hinit with ⟨hT_eq, hv0, hcf0⟩
    dsimp only at hT_eq hv0 hcf0
    have hfuel : p2CountFree grid.rows grid.cols st0.edge ≤ 2 * grid.rows * grid.cols := by
      rw [Nat.mul_assoc]; exact hcf0
    obtain ⟨sol, hsearch⟩ :=
      p2Search_complete hS_valid hS_loop (2 * grid.rows * grid.cols) st0 hv0 hfuel
    rw [← hT_eq] at hsearch
    have hsound := p2Search_sound grid totalNonObs (2 * grid.rows * grid.cols) st0 sol hsearch
    have hmat_eq : p2Mat grid.rows grid.cols sol = S := hS_uniq _ ⟨hsound.2.1, hsound.2.2⟩
    have hcost : solvePart2 grid = printingCost grid.rows grid.cols S := by
      unfold solvePart2
      rw [hinit_eq]
      dsimp only
      rw [hsearch]
      dsimp only
      rw [← hmat_eq, ← printingCost_eq_nested_forIn grid.rows grid.cols (p2Mat grid.rows grid.cols sol)]
      exact p2_cost_loop_eq grid.rows grid.cols sol
    exact ⟨S, ⟨hS_valid, hS_loop, hcost⟩, fun S' ⟨h1, h2, _⟩ => hS_uniq S' ⟨h1, h2⟩⟩

private def sampleMidArr : Array TraceCell :=
  arrFromRows
    ["F7F-.....7",
     "|||F..|L..",
     "..||FJL-..",
     "...LJF---J",
     "L..7#L---7",
     "F..JF-7F7|",
     "|F7#L..|||",
     "|||F...JLJ",
     "||||..---7",
     "LJLJL----J"]

private def sampleGlobalTargetArr : Array TraceCell :=
  arrFromRows
    ["F7F-..7F-7",
     "|||F..|L..",
     "..||FJL-..",
     "...LJF---J",
     "L..7#L---7",
     "F..JF-7F7|",
     "|F7#L..|||",
     "|||F...JLJ",
     "||||..---7",
     "LJLJL----J"]

private def sampleContra56Steps : List (Fin 10 × Fin 10 × TraceCell) :=
  [(6, 6, .down_and_left), (7, 6, .up_and_right), (6, 5, .horizontal),
   (7, 5, .down_and_left), (8, 5, .up_and_right), (7, 4, .horizontal)]

private def sampleGood56Steps : List (Fin 10 × Fin 10 × TraceCell) :=
  [(4, 6, .horizontal), (4, 7, .horizontal), (3, 7, .horizontal), (3, 8, .horizontal)]

private def sampleContra06Steps : List (Fin 10 × Fin 10 × TraceCell) :=
  [(0, 5, .down_and_left), (0, 7, .down_and_left), (0, 8, .down_and_right),
   (1, 5, .vertical), (1, 8, .up_and_left), (1, 9, .vertical), (2, 8, .horizontal)]

private def sampleGood06Steps : List (Fin 10 × Fin 10 × TraceCell) :=
  [(0, 7, .down_and_right), (0, 8, .horizontal)]

private lemma isValidPartialSolution_of_complete_extension {R C : Nat} [NeZero R] [NeZero C]
    (inp mid comp : Matrix (Fin R) (Fin C) TraceCell)
    (hext : ∀ y x, inp y x ≠ .damaged → mid y x = inp y x)
    (hcomp_inp : isValidCompleteSolution R C inp comp)
    (hcomp : isValidCompleteSolution R C mid comp) :
    isValidPartialSolution R C inp mid := by
  have hagree : ∀ y x, mid y x ≠ .damaged → comp y x = mid y x := by
    intro y x hne
    have h1 := (hcomp x y).1
    cases hm : mid y x <;> rw [hm] at h1 hne <;> first | exact absurd rfl hne | exact h1
  have hup_mono : ∀ x y, isUpValid R C false x y comp → isUpValid R C true x y mid := by
    rintro x y ⟨hgt, hm⟩; refine ⟨hgt, ?_⟩
    by_cases hd : mid (y - 1) x = .damaged
    · rw [hd]
    · rw [← hagree (y - 1) x hd]
      cases hc : comp (y - 1) x <;> rw [hc] at hm <;> simp at hm ⊢
  have hdn_mono : ∀ x y, isDownValid R C false x y comp → isDownValid R C true x y mid := by
    rintro x y ⟨hlt, hm⟩; refine ⟨hlt, ?_⟩
    by_cases hd : mid (y + 1) x = .damaged
    · rw [hd]
    · rw [← hagree (y + 1) x hd]
      cases hc : comp (y + 1) x <;> rw [hc] at hm <;> simp at hm ⊢
  have hlt_mono : ∀ x y, isLeftValid R C false x y comp → isLeftValid R C true x y mid := by
    rintro x y ⟨hgt, hm⟩; refine ⟨hgt, ?_⟩
    by_cases hd : mid y (x - 1) = .damaged
    · rw [hd]
    · rw [← hagree y (x - 1) hd]
      cases hc : comp y (x - 1) <;> rw [hc] at hm <;> simp at hm ⊢
  have hrt_mono : ∀ x y, isRightValid R C false x y comp → isRightValid R C true x y mid := by
    rintro x y ⟨hlt, hm⟩; refine ⟨hlt, ?_⟩
    by_cases hd : mid y (x + 1) = .damaged
    · rw [hd]
    · rw [← hagree y (x + 1) hd]
      cases hc : comp y (x + 1) <;> rw [hc] at hm <;> simp at hm ⊢
  intro x y
  constructor
  · by_cases hd : inp y x = .damaged
    · rw [hd]
      by_cases hmd : mid y x = .damaged
      · rw [hmd]; decide
      · rw [← hagree y x hmd]
        have h1 := (hcomp_inp x y).1; rw [hd] at h1; exact h1
    · have he := hext y x hd
      cases hi : inp y x <;> rw [hi] at hd he <;> first | exact absurd rfl hd | exact he
  · by_cases hmd : mid y x = .damaged
    · rw [hmd]
    · have h2 := (hcomp x y).2
      have hce : mid y x = comp y x := (hagree y x hmd).symm
      rw [hce]
      cases hc : comp y x with
      | obstruction => trivial
      | damaged => exact absurd (hce.trans hc) hmd
      | vertical => rw [hc] at h2; dsimp only at h2 ⊢; exact ⟨hup_mono x y h2.1, hdn_mono x y h2.2⟩
      | horizontal => rw [hc] at h2; dsimp only at h2 ⊢; exact ⟨hlt_mono x y h2.1, hrt_mono x y h2.2⟩
      | down_and_right => rw [hc] at h2; dsimp only at h2 ⊢; exact ⟨hdn_mono x y h2.1, hrt_mono x y h2.2⟩
      | down_and_left => rw [hc] at h2; dsimp only at h2 ⊢; exact ⟨hdn_mono x y h2.1, hlt_mono x y h2.2⟩
      | up_and_right => rw [hc] at h2; dsimp only at h2 ⊢; exact ⟨hup_mono x y h2.1, hrt_mono x y h2.2⟩
      | up_and_left => rw [hc] at h2; dsimp only at h2 ⊢; exact ⟨hup_mono x y h2.1, hlt_mono x y h2.2⟩

private lemma sample_contra56_ok :
    ∃ out, runLocalStepsArr 10 10 (samplePartialTargetArr.set! (5 * 10 + 6) .up_and_left) sampleContra56Steps = some out ∧
      out[8 * 10 + 4]! = .damaged ∧
      allPipes.all (fun c => !isLocallyCompatible 10 10 (arrToMat 10 10 out) 8 4 c) = true := by
  refine ⟨(runLocalStepsArr 10 10 (samplePartialTargetArr.set! (5 * 10 + 6) .up_and_left) sampleContra56Steps).getD #[],
    by decide, by decide, by decide⟩

private lemma sample_good56_ok :
    runLocalStepsArr 10 10 (samplePartialTargetArr.set! (5 * 10 + 6) .down_and_left) sampleGood56Steps =
      some sampleMidArr := by decide

private lemma sample_contra06_ok :
    ∃ out, runLocalStepsArr 10 10 (sampleMidArr.set! (0 * 10 + 6) .down_and_right) sampleContra06Steps = some out ∧
      out[2 * 10 + 9]! = .damaged ∧
      allPipes.all (fun c => !isLocallyCompatible 10 10 (arrToMat 10 10 out) 2 9 c) = true := by
  refine ⟨(runLocalStepsArr 10 10 (sampleMidArr.set! (0 * 10 + 6) .down_and_right) sampleContra06Steps).getD #[],
    by decide, by decide, by decide⟩

private lemma sample_good06_ok :
    runLocalStepsArr 10 10 (sampleMidArr.set! (0 * 10 + 6) .down_and_left) sampleGood06Steps =
      some sampleGlobalTargetArr := by decide

set_option maxRecDepth 8000 in
private lemma part1_sample_proof : solvePart1 (parse sampleInputPart1) = 2080566 := by
  rw [parse_sampleInputPart1]
  have hpart_self : isValidPartialSolution 10 10 sampleGrid.cells sampleGrid.cells :=
    isValidPartialSolution_of_complete_extension sampleGrid.cells sampleGrid.cells sampleWitness0
      (fun _ _ _ => rfl) sampleWitness0_valid sampleWitness0_valid
  obtain ⟨sol, hsol_part, hsol_cost, hsol_card, hsol_min⟩ :=
    part1_correct_proof sampleGrid hpart_self ⟨sampleWitness0, sampleWitness0_valid, sampleWitness0_valid⟩
  let target : Matrix (Fin 10) (Fin 10) TraceCell := arrToMat 10 10 sampleGlobalTargetArr
  have hinit_eq : arrToMat 10 10 sampleInitArr = sampleGrid.cells := by
    funext y x
    have hlt : y.val * 10 + x.val < 100 := by omega
    have hlt' : y.val * 10 + x.val < sampleInitArr.size := by simp [sampleInitArr, hlt]
    have hdiv : (y.val * 10 + x.val) / 10 = y.val := by omega
    have hmod : (y.val * 10 + x.val) % 10 = x.val := by omega
    unfold arrToMat
    rw [getElem!_pos sampleInitArr (y.val * 10 + x.val) hlt']
    simp only [sampleInitArr, Array.getElem_ofFn, hdiv, hmod]
    rfl
  have hreach_partial : localReachable 10 10 sampleGrid.cells (arrToMat 10 10 samplePartialTargetArr) := by
    rw [← hinit_eq]
    exact localReachable_of_runLocalStepsArr sampleLocalSteps sampleInitArr samplePartialTargetArr
      (by decide) sample_local_steps_ok
  have hset_comp : ∀ (arr : Array TraceCell) (hsz : arr.size = 100) (S : Matrix (Fin 10) (Fin 10) TraceCell)
      (hS : isValidCompleteSolution 10 10 (arrToMat 10 10 arr) S) (y x : Fin 10) (c : TraceCell)
      (hSc : S y x = c) (hnc : c ≠ .damaged),
      isValidCompleteSolution 10 10 (arrToMat 10 10 (arr.set! (y.val * 10 + x.val) c)) S := by
    intro arr hsz S hS y x c hSc hnc
    rw [arr_set_toMat arr hsz y x c]
    intro x' y'
    refine ⟨?_, (hS x' y').2⟩
    by_cases hxy : y' = y ∧ x' = x
    · rcases hxy with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte]
      cases hc : c <;> rw [hc] at hSc hnc <;> first | exact absurd rfl hnc | exact hSc
    · simp only [hxy, ↓reduceIte]; exact (hS x' y').1
  have hpipe_mem : ∀ (c : TraceCell), c ≠ .damaged → c ≠ .obstruction → c ∈ allPipes := by
    intro c h1 h2; cases c <;> first | exact absurd rfl h1 | exact absurd rfl h2 | decide
  -- Every complete solution of sampleGrid also completes `target`!
  have hall_comp_target : ∀ S : Matrix (Fin 10) (Fin 10) TraceCell,
      isValidCompleteSolution 10 10 sampleGrid.cells S →
      isValidCompleteSolution 10 10 target S := by
    intro S hS
    have hSp : isValidCompleteSolution 10 10 (arrToMat 10 10 samplePartialTargetArr) S :=
      localReachable_complete hS hreach_partial
    have hcompat56 : isLocallyCompatible 10 10 (arrToMat 10 10 samplePartialTargetArr) 5 6 (S 5 6) = true :=
      localCompatible_of_complete hSp 5 6 (by decide)
    have h56_nd : S 5 6 ≠ .damaged := ((isValidCompleteSolution_iff _ _ _ _).mp hS).1 5 6 |>.1
    have h56_no : S 5 6 ≠ .obstruction := by
      have h1 := ((isValidCompleteSolution_iff _ _ _ _).mp hSp).1 5 6 |>.2
      have hdam : arrToMat 10 10 samplePartialTargetArr 5 6 = .damaged := by decide
      rw [hdam] at h1; exact h1
    have h56_opts : S 5 6 = .down_and_left ∨ S 5 6 = .up_and_left := by
      have hchk : allPipes.all (fun c => !isLocallyCompatible 10 10 (arrToMat 10 10 samplePartialTargetArr) 5 6 c ||
          c == .down_and_left || c == .up_and_left) = true := by decide
      simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hchk
      rcases hchk (S 5 6) (hpipe_mem _ h56_nd h56_no) with (hf | h1) | h2
      · rw [hcompat56] at hf; cases hf
      · exact Or.inl h1
      · exact Or.inr h2
    have h56_eq : S 5 6 = .down_and_left := by
      rcases h56_opts with hdl | hul
      · exact hdl
      · exfalso
        obtain ⟨out, hout_eq, hout_dam, hout_none⟩ := sample_contra56_ok
        have hS1 := hset_comp samplePartialTargetArr (by decide) S hSp 5 6 .up_and_left hul (by decide)
        have hreach1 := localReachable_of_runLocalStepsArr sampleContra56Steps _ out (by decide) hout_eq
        have hSout := localReachable_complete hS1 hreach1
        have hcomp84 := localCompatible_of_complete hSout 8 4 hout_dam
        have h84_nd := ((isValidCompleteSolution_iff _ _ _ _).mp hS).1 8 4 |>.1
        have h84_no : S 8 4 ≠ .obstruction := by
          have h1 := ((isValidCompleteSolution_iff _ _ _ _).mp hSout).1 8 4 |>.2
          change match out[8 * 10 + 4]! with | .damaged => _ | _ => _ at h1
          rw [hout_dam] at h1; exact h1
        simp only [List.all_eq_true, Bool.not_eq_true'] at hout_none
        have hf := hout_none (S 8 4) (hpipe_mem _ h84_nd h84_no)
        rw [hcomp84] at hf; cases hf
    have hS_56 := hset_comp samplePartialTargetArr (by decide) S hSp 5 6 .down_and_left h56_eq (by decide)
    have hreach_mid := localReachable_of_runLocalStepsArr sampleGood56Steps _ sampleMidArr (by decide) sample_good56_ok
    have hSmid : isValidCompleteSolution 10 10 (arrToMat 10 10 sampleMidArr) S :=
      localReachable_complete hS_56 hreach_mid
    have hcompat06 : isLocallyCompatible 10 10 (arrToMat 10 10 sampleMidArr) 0 6 (S 0 6) = true :=
      localCompatible_of_complete hSmid 0 6 (by decide)
    have h06_nd : S 0 6 ≠ .damaged := ((isValidCompleteSolution_iff _ _ _ _).mp hS).1 0 6 |>.1
    have h06_no : S 0 6 ≠ .obstruction := by
      have h1 := ((isValidCompleteSolution_iff _ _ _ _).mp hSmid).1 0 6 |>.2
      have hdam : arrToMat 10 10 sampleMidArr 0 6 = .damaged := by decide
      rw [hdam] at h1; exact h1
    have h06_opts : S 0 6 = .down_and_right ∨ S 0 6 = .down_and_left := by
      have hchk : allPipes.all (fun c => !isLocallyCompatible 10 10 (arrToMat 10 10 sampleMidArr) 0 6 c ||
          c == .down_and_right || c == .down_and_left) = true := by decide
      simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hchk
      rcases hchk (S 0 6) (hpipe_mem _ h06_nd h06_no) with (hf | h1) | h2
      · rw [hcompat06] at hf; cases hf
      · exact Or.inl h1
      · exact Or.inr h2
    have h06_eq : S 0 6 = .down_and_left := by
      rcases h06_opts with hdr | hdl
      · exfalso
        obtain ⟨out, hout_eq, hout_dam, hout_none⟩ := sample_contra06_ok
        have hS1 := hset_comp sampleMidArr (by decide) S hSmid 0 6 .down_and_right hdr (by decide)
        have hreach1 := localReachable_of_runLocalStepsArr sampleContra06Steps _ out (by decide) hout_eq
        have hSout := localReachable_complete hS1 hreach1
        have hcomp29 := localCompatible_of_complete hSout 2 9 hout_dam
        have h29_nd := ((isValidCompleteSolution_iff _ _ _ _).mp hS).1 2 9 |>.1
        have h29_no : S 2 9 ≠ .obstruction := by
          have h1 := ((isValidCompleteSolution_iff _ _ _ _).mp hSout).1 2 9 |>.2
          change match out[2 * 10 + 9]! with | .damaged => _ | _ => _ at h1
          rw [hout_dam] at h1; exact h1
        simp only [List.all_eq_true, Bool.not_eq_true'] at hout_none
        have hf := hout_none (S 2 9) (hpipe_mem _ h29_nd h29_no)
        rw [hcomp29] at hf; cases hf
      · exact hdl
    have hS_06 := hset_comp sampleMidArr (by decide) S hSmid 0 6 .down_and_left h06_eq (by decide)
    have hreach_glob := localReachable_of_runLocalStepsArr sampleGood06Steps _ sampleGlobalTargetArr
      (by decide) sample_good06_ok
    exact localReachable_complete hS_06 hreach_glob
  have htarget_ext : ∀ y x, sampleGrid.cells y x ≠ .damaged → target y x = sampleGrid.cells y x := by
    have hchk : (List.finRange 10).all (fun y => (List.finRange 10).all (fun x =>
        (sampleGrid.cells y x == .damaged) || (target y x == sampleGrid.cells y x))) = true := by decide
    simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true, beq_iff_eq] at hchk
    intro y x hne
    rcases hchk y x with hd | heq
    · exact absurd hd hne
    · exact heq
  have htarget_part : isValidPartialSolution 10 10 sampleGrid.cells target :=
    isValidPartialSolution_of_complete_extension sampleGrid.cells target sampleWitness0
      htarget_ext sampleWitness0_valid (hall_comp_target sampleWitness0 sampleWitness0_valid)
  have htarget_card : Nat.card (completeSolutions 10 10 sampleGrid.cells target) =
      Nat.card (completeSolutions 10 10 sampleGrid.cells sampleGrid.cells) := by
    have hset : completeSolutions 10 10 sampleGrid.cells target =
        completeSolutions 10 10 sampleGrid.cells sampleGrid.cells := by
      ext S; simp only [completeSolutions, Set.mem_setOf_eq]
      exact ⟨fun ⟨h1, _⟩ => ⟨h1, h1⟩, fun ⟨h1, _⟩ => ⟨h1, hall_comp_target S h1⟩⟩
    rw [hset]
  have hdam_le : damagedCount 10 10 sol ≤ damagedCount 10 10 target := hsol_min target htarget_part htarget_card
  have hsol_set : completeSolutions 10 10 sampleGrid.cells sol =
      completeSolutions 10 10 sampleGrid.cells sampleGrid.cells :=
    matrix_set_eq_of_natCard_eq 10 10 _ _ (fun S ⟨h1, _⟩ => ⟨h1, h1⟩) hsol_card
  have hW0_sol : isValidCompleteSolution 10 10 sol sampleWitness0 := by
    have : sampleWitness0 ∈ completeSolutions 10 10 sampleGrid.cells sol := by
      rw [hsol_set]; exact ⟨sampleWitness0_valid, sampleWitness0_valid⟩
    exact this.2
  have hW1_sol : isValidCompleteSolution 10 10 sol sampleWitness1 := by
    have : sampleWitness1 ∈ completeSolutions 10 10 sampleGrid.cells sol := by
      rw [hsol_set]; exact ⟨sampleWitness1_valid, sampleWitness1_valid⟩
    exact this.2
  have hwit_diff : ∀ y x, target y x = .damaged → sampleWitness0 y x ≠ sampleWitness1 y x := by
    have hchk : (List.finRange 10).all (fun y => (List.finRange 10).all (fun x =>
        !(target y x == .damaged) || (sampleWitness0 y x != sampleWitness1 y x))) = true := by decide
    simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true, Bool.not_eq_true',
      bne_iff_ne] at hchk
    intro y x hdam
    rcases hchk y x with hf | hne
    · rw [hdam] at hf; cases hf
    · exact hne
  unfold damagedCount Matrix.count at hdam_le
  have hdam_sub : (Finset.univ.product Finset.univ).filter (fun ij : Fin 10 × Fin 10 => target ij.1 ij.2 == .damaged) ⊆
      (Finset.univ.product Finset.univ).filter (fun ij : Fin 10 × Fin 10 => sol ij.1 ij.2 == .damaged) := by
    intro ij hij
    simp only [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_univ,
      true_and, beq_iff_eq] at hij ⊢
    have hne := hwit_diff ij.1 ij.2 hij
    by_contra hsd
    have h0 := (hW0_sol ij.2 ij.1).1
    have h1 := (hW1_sol ij.2 ij.1).1
    cases hc : sol ij.1 ij.2 <;> rw [hc] at hsd h0 h1
    all_goals first | exact hsd rfl | exact hne (h0.trans h1.symm)
  have hdam_eq : (Finset.univ.product Finset.univ).filter (fun ij : Fin 10 × Fin 10 => target ij.1 ij.2 == .damaged) =
      (Finset.univ.product Finset.univ).filter (fun ij : Fin 10 × Fin 10 => sol ij.1 ij.2 == .damaged) :=
    Finset.eq_of_subset_of_card_le hdam_sub hdam_le
  have hsol_eq : sol = target := by
    funext y x
    have hiff : target y x = .damaged ↔ sol y x = .damaged := by
      have hmem := Finset.ext_iff.mp hdam_eq (y, x)
      simp only [Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product, beq_iff_eq] at hmem
      exact ⟨fun h => (hmem.mp ⟨⟨Finset.mem_univ _, Finset.mem_univ _⟩, h⟩).2,
        fun h => (hmem.mpr ⟨⟨Finset.mem_univ _, Finset.mem_univ _⟩, h⟩).2⟩
    by_cases htd : target y x = .damaged
    · rw [htd, hiff.mp htd]
    · have hsd : sol y x ≠ .damaged := fun h => htd (hiff.mpr h)
      have h0s := (hW0_sol x y).1
      have h0t := (hall_comp_target sampleWitness0 sampleWitness0_valid x y).1
      have h1 : sampleWitness0 y x = sol y x := by
        cases hc : sol y x <;> rw [hc] at hsd h0s <;> first | exact absurd rfl hsd | exact h0s
      have h2 : sampleWitness0 y x = target y x := by
        cases hc : target y x <;> rw [hc] at htd h0t <;> first | exact absurd rfl htd | exact h0t
      exact h1.symm.trans h2
  rw [hsol_cost, hsol_eq]
  change printingCost 10 10 target = 2080566
  rw [← printingCost_eq_nested_forIn 10 10 target]
  decide

private def sampleGridFastRows : Array (Array TraceCell) := #[
  #[.damaged, .damaged, .damaged, .damaged, .damaged, .damaged, .damaged, .damaged, .damaged, .damaged],
  #[.damaged, .vertical, .damaged, .down_and_right, .damaged, .damaged, .vertical, .damaged, .damaged, .damaged],
  #[.damaged, .damaged, .vertical, .damaged, .damaged, .damaged, .damaged, .horizontal, .damaged, .damaged],
  #[.damaged, .damaged, .damaged, .up_and_right, .damaged, .down_and_right, .horizontal, .damaged, .damaged, .up_and_left],
  #[.up_and_right, .damaged, .damaged, .damaged, .obstruction, .damaged, .damaged, .damaged, .horizontal, .damaged],
  #[.damaged, .damaged, .damaged, .damaged, .damaged, .horizontal, .damaged, .damaged, .damaged, .vertical],
  #[.damaged, .damaged, .down_and_left, .obstruction, .up_and_right, .damaged, .damaged, .vertical, .damaged, .damaged],
  #[.vertical, .damaged, .damaged, .damaged, .damaged, .damaged, .damaged, .damaged, .damaged, .damaged],
  #[.damaged, .damaged, .vertical, .vertical, .damaged, .damaged, .horizontal, .damaged, .horizontal, .damaged],
  #[.damaged, .damaged, .damaged, .damaged, .damaged, .damaged, .damaged, .damaged, .damaged, .damaged]
]

private def sampleGridFast : Grid where
  rows := 10
  cols := 10
  rowsNeZero := ⟨by decide⟩
  colsNeZero := ⟨by decide⟩
  cells := fun y x => (sampleGridFastRows[y.val]!)[x.val]!

private lemma sampleGrid_eq_fast : sampleGrid = sampleGridFast := by
  unfold sampleGrid sampleGridFast
  congr 1
  funext y x
  fin_cases y <;> fin_cases x <;> rfl

private lemma part2_sample_proof : solvePart2 (parse sampleInputPart2) = 2663193 := by
  have h : sampleInputPart2 = sampleInputPart1 := rfl
  rw [h, parse_sampleInputPart1, sampleGrid_eq_fast]
  decide +kernel

theorem correctness : Correctness where
  part1_correct := part1_correct_proof
  part1Partial_correct := part1Partial_correct_proof
  part2_correct := part2_correct_proof
  part1_sample := part1_sample_proof
  part1Partial_sample := part1Partial_sample_proof
  part2_sample := part2_sample_proof

end AdventOfCode2026.Day09
