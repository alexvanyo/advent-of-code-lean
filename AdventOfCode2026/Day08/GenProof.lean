import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import AdventOfCode2026.Day08.GenSolution
import AdventOfCode2026.Day08.Proof

/-!
# Day 08 — Machine-Checked Correctness & $O(\log\log x)$ Proofs (`GenProof`)

Proves `AdventOfCode2026.Day08.Gen.Correctness`:
- Exactness of `roundOfOffset` (IEEE-754 double closed form with $O(1)$ integer guard)
  and `closedFormStep`.
- Equivalence of `getCharClosedFormWithSteps` with `Day08.getCharFast` and `Day08.getChar`.
- Functional correctness of `Gen.solvePart1` and `Gen.solvePart2` against `Day08.specPart1`
  and `Day08.specPart2` (plus both sample tests).
- Exact per-character step bound `≤ Nat.log2 (Nat.log2 x) + 16` and asymptotic complexity
  `maxStepsPerChar =O[atTop] (fun x => Real.log (Real.log x))`.
-/

namespace AdventOfCode2026.Day08.Gen

open AdventOfCode2026.Day08
open Asymptotics Filter

/-! ## Section 1: Exactness of `roundOfOffset` and `closedFormStep` -/

private lemma roundOfOffset_spec (d : Nat) :
    roundOfOffset d * (roundOfOffset d + 1) ≤ 2 * d ∧
    2 * d < (roundOfOffset d + 1) * (roundOfOffset d + 2) := by
  unfold roundOfOffset
  dsimp only
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h
  · split
    · rename_i hle
      refine ⟨hle, ?_⟩
      have hsq : 2 * d < (Nat.sqrt (2 * d) + 1) * (Nat.sqrt (2 * d) + 1) :=
        Nat.lt_succ_sqrt (2 * d)
      have hmono : (Nat.sqrt (2 * d) + 1) * (Nat.sqrt (2 * d) + 1) ≤
          (Nat.sqrt (2 * d) + 1) * (Nat.sqrt (2 * d) + 2) :=
        Nat.mul_le_mul_left _ (Nat.le_succ _)
      omega
    · rename_i hgt
      have hsq : Nat.sqrt (2 * d) * Nat.sqrt (2 * d) ≤ 2 * d := Nat.sqrt_le (2 * d)
      cases ht : Nat.sqrt (2 * d) with
      | zero => simp [ht] at hgt
      | succ k =>
        rw [ht] at hsq hgt
        simp only [Nat.add_sub_cancel]
        refine ⟨Nat.le_trans (Nat.mul_le_mul_right (k + 1) (Nat.le_succ k)) hsq, ?_⟩
        exact Nat.lt_of_not_ge hgt

private lemma round_unique {d r1 r2 : Nat}
    (h1 : r1 * (r1 + 1) ≤ 2 * d ∧ 2 * d < (r1 + 1) * (r1 + 2))
    (h2 : r2 * (r2 + 1) ≤ 2 * d ∧ 2 * d < (r2 + 1) * (r2 + 2)) :
    r1 = r2 := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have : (r1 + 1) * (r1 + 2) ≤ r2 * (r2 + 1) := by
      exact Nat.mul_le_mul (by omega) (by omega)
    omega
  · have : (r2 + 1) * (r2 + 2) ≤ r1 * (r1 + 1) := by
      exact Nat.mul_le_mul (by omega) (by omega)
    omega

private lemma closedFormStep_eq_div (L0 x : Nat) :
    closedFormStep L0 x =
      roundOfOffset (x - L0) * (roundOfOffset (x - L0) + 1) / 2 +
      2 * roundOfOffset (x - L0) - (x - L0) := by
  unfold closedFormStep
  set r := roundOfOffset (x - L0)
  have hdiv : r * (r + 5) / 2 = r * (r + 1) / 2 + 2 * r := by
    have : r * (r + 5) = r * (r + 1) + 2 * (2 * r) := by ring
    rw [this, Nat.add_mul_div_left _ _ (by decide)]
  dsimp only
  rw [hdiv]

private lemma getCharClosedForm_eq_getCharFast (seed : String) (hSeed : seed.length ≥ 2)
    (hL0 : 2 ≤ seed.toList.toArray.size) (x : Nat) :
    (getCharClosedFormWithSteps seed.toList.toArray hL0 x).1 =
      getCharFast seed hSeed x := by
  have hsize : seed.toList.toArray.size = seed.toList.length := by simp
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    rw [getCharClosedFormWithSteps.eq_def, getCharFast.eq_def]
    by_cases hlt : x < seed.toList.length
    · have hlt' : x < seed.toList.toArray.size := by omega
      simp only [hlt, hlt', ↓reduceDIte]
      simp
    · have hlt' : ¬ x < seed.toList.toArray.size := by omega
      simp only [hlt, hlt', ↓reduceDIte]
      set d := x - seed.toList.length
      set t := Nat.sqrt (2 * d)
      set rFast := if t * (t + 1) ≤ 2 * d then t else t - 1
      set jFast := d - rFast * (rFast + 1) / 2
      have hFast_spec : rFast * (rFast + 1) ≤ 2 * d ∧ 2 * d < (rFast + 1) * (rFast + 2) := by
        dsimp only [rFast]
        split_ifs with hle
        · refine ⟨hle, ?_⟩
          have hsq : 2 * d < (t + 1) * (t + 1) := Nat.lt_succ_sqrt (2 * d)
          have hmono : (t + 1) * (t + 1) ≤ (t + 1) * (t + 2) :=
            Nat.mul_le_mul_left _ (Nat.le_succ _)
          omega
        · have hsq : t * t ≤ 2 * d := Nat.sqrt_le (2 * d)
          cases ht : t with
          | zero => simp [ht] at hle
          | succ k =>
            rw [ht] at hsq hle
            simp only [Nat.add_sub_cancel]
            exact ⟨Nat.le_trans (Nat.mul_le_mul_right (k + 1) (Nat.le_succ k)) hsq,
                   Nat.lt_of_not_ge hle⟩
      have hr_eq : roundOfOffset d = rFast :=
        round_unique (roundOfOffset_spec d) hFast_spec
      have hstep_eq : closedFormStep seed.toList.toArray.size x = 2 * rFast - jFast := by
        rw [hsize, closedFormStep_eq_div]
        change roundOfOffset d * (roundOfOffset d + 1) / 2 + 2 * roundOfOffset d - d =
          2 * rFast - jFast
        rw [hr_eq]
        have heven : 2 * (rFast * (rFast + 1) / 2) = rFast * (rFast + 1) :=
          Nat.mul_div_cancel' (Nat.even_mul_succ_self rFast |>.two_dvd)
        have hle : rFast * (rFast + 1) / 2 ≤ d := by omega
        dsimp only [jFast]
        omega
      have hstep_lt : closedFormStep seed.toList.toArray.size x < x := by
        rw [hstep_eq]
        have heven : 2 * (rFast * (rFast + 1) / 2) = rFast * (rFast + 1) :=
          Nat.mul_div_cancel' (Nat.even_mul_succ_self rFast |>.two_dvd)
        have h2r : 2 * rFast + 1 ≤ 2 + rFast * (rFast + 1) / 2 := by
          match rFast with
          | 0 | 1 | 2 => simp
          | r' + 3 =>
            have : 4 * (r' + 3) ≤ (r' + 3) * (r' + 3 + 1) := by
              rw [Nat.mul_comm (r' + 3)]
              exact Nat.mul_le_mul_right (r' + 3) (by omega)
            omega
        have hL0' : 2 ≤ seed.toList.length := by omega
        dsimp only [jFast, d]
        omega
      change (getCharClosedFormWithSteps seed.toList.toArray hL0
          (closedFormStep seed.toList.toArray.size x)).1 =
        getCharFast seed hSeed (2 * rFast - jFast)
      rw [ih _ hstep_lt, hstep_eq]

/-! ## Section 2: Functional Correctness & Sample Proofs -/

private lemma solveWithStart_spec (prob : Problem) (actualStart : Nat) :
    let res := (solveWithStartSteps prob actualStart).1
    res.length = prob.length ∧
    res.toList.zipIdx.all (fun ⟨c, idx⟩ => getChar prob.seed (actualStart - 1 + idx) = c) := by
  unfold solveWithStartSteps
  dsimp only
  generalize actualStart - 1 = base
  constructor
  · simp [String.length_ofList, List.length_ofFn]
  · rw [String.toList_ofList, List.all_eq_true]
    intro p hp
    rcases p with ⟨c, idx⟩
    simp only [decide_eq_true_eq]
    have hmem := List.mem_zipIdx hp
    simp only [List.length_map, List.length_ofFn, Nat.zero_add, Nat.sub_zero] at hmem
    have hL0 : 2 ≤ prob.seed.toList.toArray.size := by
      have : prob.seed.toList.toArray.size = prob.seed.length := by simp [String.length_toList]
      have := prob.validSeed
      omega
    have hc_eq : c = (getCharClosedFormWithSteps prob.seed.toList.toArray hL0 (base + idx)).1 := by
      simpa [List.getElem_map, List.getElem_ofFn] using hmem.2.2
    rw [hc_eq, getCharClosedForm_eq_getCharFast prob.seed prob.validSeed,
        Day08.getCharFast_eq_getChar]

private lemma part1_correct_proof (prob : Problem) :
    Day08.specPart1 prob (solvePart1 prob) :=
  solveWithStart_spec prob prob.start

private lemma part2_correct_proof (prob : Problem) :
    Day08.specPart2 prob (solvePart2 prob) :=
  solveWithStart_spec prob (prob.start + 100000000000000)

private lemma spec_unique_of_chars {prob : Problem} {actualStart : Nat} {r1 r2 : String}
    (h1 : r1.length = prob.length ∧
      r1.toList.zipIdx.all (fun ⟨c, idx⟩ => getChar prob.seed (actualStart - 1 + idx) = c))
    (h2 : r2.length = prob.length ∧
      r2.toList.zipIdx.all (fun ⟨c, idx⟩ => getChar prob.seed (actualStart - 1 + idx) = c)) :
    r1 = r2 := by
  apply String.toList_injective
  have hl1 : r1.toList.length = prob.length := by simpa [String.length_toList] using h1.1
  have hl2 : r2.toList.length = prob.length := by simpa [String.length_toList] using h2.1
  apply List.ext_getElem (by omega)
  intro i hi1 hi2
  have ha1 := List.all_eq_true.mp h1.2
  have ha2 := List.all_eq_true.mp h2.2
  have hm1 : (r1.toList[i]'hi1, i) ∈ r1.toList.zipIdx := by
    rw [List.mem_iff_getElem]; exact ⟨i, by simp [hi1], by simp⟩
  have hm2 : (r2.toList[i]'hi2, i) ∈ r2.toList.zipIdx := by
    rw [List.mem_iff_getElem]; exact ⟨i, by simp [hi2], by simp⟩
  have he1 : getChar prob.seed (actualStart - 1 + i) = r1.toList[i]'hi1 := by
    simpa using ha1 _ hm1
  have he2 : getChar prob.seed (actualStart - 1 + i) = r2.toList[i]'hi2 := by
    simpa using ha2 _ hm2
  exact he1.symm.trans he2

private lemma part1_sample_proof :
    solvePart1 (Day08.parse Day08.sampleInputPart1) = "dceacbed" := by
  have h1 := part1_correct_proof (Day08.parse Day08.sampleInputPart1)
  have h2 := Day08.correctness.part1_correct (Day08.parse Day08.sampleInputPart1)
  rw [spec_unique_of_chars h1 h2]
  exact Day08.correctness.part1_sample

private lemma part2_sample_proof :
    solvePart2 (Day08.parse Day08.sampleInputPart2) = "edebcaac" := by
  have h1 := part2_correct_proof (Day08.parse Day08.sampleInputPart2)
  have h2 := Day08.correctness.part2_correct (Day08.parse Day08.sampleInputPart2)
  rw [spec_unique_of_chars h1 h2]
  exact Day08.correctness.part2_sample

/-! ## Section 3: Exact $O(\log\log x)$ Step Bound -/

private lemma closedFormStep_sq_lt (L0 x : Nat) (hL0 : 2 ≤ L0) (hx : L0 ≤ x) :
    closedFormStep L0 x * closedFormStep L0 x < 8 * x := by
  rw [closedFormStep_eq_div]
  set d := x - L0
  set r := roundOfOffset d
  have hspec : r * (r + 1) ≤ 2 * d ∧ 2 * d < (r + 1) * (r + 2) := roundOfOffset_spec d
  have heven : 2 * (r * (r + 1) / 2) = r * (r + 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_succ_self r |>.two_dvd)
  have hle : r * (r + 1) / 2 + 2 * r - d ≤ 2 * r := by omega
  have hsq1 : (r * (r + 1) / 2 + 2 * r - d) * (r * (r + 1) / 2 + 2 * r - d) ≤
      (2 * r) * (2 * r) := Nat.mul_le_mul hle hle
  have hsq2 : (2 * r) * (2 * r) ≤ 4 * (r * (r + 1)) := by nlinarith
  have hsq3 : 4 * (r * (r + 1)) ≤ 8 * d := by omega
  have hd_lt : d < x := by omega
  omega

private lemma nat_log2_mono {a b : Nat} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_cases ha : a = 0
  · subst ha; simp
  · rw [Nat.le_log2 (by omega)]
    exact Nat.le_trans (Nat.log2_self_le ha) h

private lemma log2_closedFormStep (L0 x : Nat) (hL0 : 2 ≤ L0) (hx : L0 ≤ x) (hx16 : 16 ≤ x) :
    Nat.log2 (closedFormStep L0 x) - 3 ≤ (Nat.log2 x - 3) / 2 := by
  set y := closedFormStep L0 x
  set b := Nat.log2 x
  have hb4 : 4 ≤ b := by
    rw [show b = Nat.log2 x from rfl, Nat.le_log2 (by omega)]
    omega
  have hx_lt : x < 2 ^ (b + 1) := Nat.lt_log2_self
  have hy_sq : y * y < 2 ^ (b + 4) := by
    have h1 : y * y < 8 * x := closedFormStep_sq_lt L0 x hL0 hx
    have h2 : 8 * x < 8 * 2 ^ (b + 1) := by omega
    have h3 : 8 * 2 ^ (b + 1) = 2 ^ (b + 4) := by
      rw [show (8 : Nat) = 2 ^ 3 by norm_num, ← Nat.pow_add]
      congr 1; omega
    omega
  set k := (b + 3) / 2 + 1
  have h2k : b + 4 ≤ 2 * k := by dsimp only [k]; omega
  have hy_lt : y < 2 ^ k := by
    by_contra hge
    have hge' : 2 ^ k ≤ y := Nat.le_of_not_lt hge
    have hmul : 2 ^ k * 2 ^ k ≤ y * y := Nat.mul_le_mul hge' hge'
    have hpow : 2 ^ (b + 4) ≤ 2 ^ k * 2 ^ k := by
      rw [← Nat.pow_add, show k + k = 2 * k by omega]
      exact Nat.pow_le_pow_right (by decide) h2k
    omega
  have hy_log : Nat.log2 y < k := by
    by_cases hy0 : y = 0
    · rw [hy0]; simp [k]
    · exact (Nat.log2_lt hy0).mpr hy_lt
  dsimp only [k] at hy_log
  omega

private lemma steps_le_self (cs : Array Char) (hL0 : 2 ≤ cs.size) (x : Nat) :
    (getCharClosedFormWithSteps cs hL0 x).2 ≤ x := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    rw [getCharClosedFormWithSteps.eq_def]
    by_cases hlt : x < cs.size
    · simp only [hlt, ↓reduceDIte]
      exact Nat.zero_le x
    · simp only [hlt, ↓reduceDIte]
      have hstep : closedFormStep cs.size x < x := by
        have hx : cs.size ≤ x := Nat.le_of_not_lt hlt
        rw [closedFormStep_eq_div]
        set d := x - cs.size
        set r := roundOfOffset d
        have hspec : r * (r + 1) ≤ 2 * d ∧ 2 * d < (r + 1) * (r + 2) := roundOfOffset_spec d
        have heven : 2 * (r * (r + 1) / 2) = r * (r + 1) :=
          Nat.mul_div_cancel' (Nat.even_mul_succ_self r |>.two_dvd)
        have h2r : 2 * r + 1 ≤ 2 + r * (r + 1) / 2 := by
          match r with
          | 0 | 1 | 2 => simp
          | r' + 3 =>
            have : 4 * (r' + 3) ≤ (r' + 3) * (r' + 3 + 1) := by
              rw [Nat.mul_comm (r' + 3)]
              exact Nat.mul_le_mul_right (r' + 3) (by omega)
            omega
        omega
      have hih := ih _ hstep
      omega

private lemma char_steps_upper_aux (cs : Array Char) (hL0 : 2 ≤ cs.size) (x : Nat) :
    (getCharClosedFormWithSteps cs hL0 x).2 ≤
      if x < 16 then x else Nat.log2 (Nat.log2 x - 3) + 16 := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    split_ifs with hx16
    · exact steps_le_self cs hL0 x
    · rw [getCharClosedFormWithSteps.eq_def]
      by_cases hlt : x < cs.size
      · simp only [hlt, ↓reduceDIte]
        exact Nat.zero_le _
      · simp only [hlt, ↓reduceDIte]
        set y := closedFormStep cs.size x
        have hx : cs.size ≤ x := Nat.le_of_not_lt hlt
        have hstep_lt : y < x := by
          have hy_sq := closedFormStep_sq_lt cs.size x hL0 hx
          nlinarith
        have hih := ih y hstep_lt
        by_cases hy16 : y < 16
        · simp only [hy16, ↓reduceIte] at hih
          omega
        · simp only [hy16, ↓reduceIte] at hih
          have hlog_y : 4 ≤ Nat.log2 y := by
            rw [Nat.le_log2 (by omega)]; omega
          have hhalf : Nat.log2 y - 3 ≤ (Nat.log2 x - 3) / 2 :=
            log2_closedFormStep cs.size x hL0 hx (by omega)
          have hlog_dec : Nat.log2 (Nat.log2 y - 3) + 1 ≤ Nat.log2 (Nat.log2 x - 3) := by
            rw [Nat.le_log2 (by omega)]
            have hpow : 2 ^ Nat.log2 (Nat.log2 y - 3) ≤ Nat.log2 y - 3 :=
              Nat.log2_self_le (by omega)
            rw [Nat.pow_succ]
            omega
          omega

private lemma char_steps_upper_proof (cs : Array Char) (hL0 : 2 ≤ cs.size) (x : Nat) :
    (getCharClosedFormWithSteps cs hL0 x).2 ≤ Nat.log2 (Nat.log2 x) + 16 := by
  have h := char_steps_upper_aux cs hL0 x
  split_ifs at h with hx16
  · omega
  · have hmono : Nat.log2 (Nat.log2 x - 3) ≤ Nat.log2 (Nat.log2 x) :=
      nat_log2_mono (Nat.sub_le _ _)
    omega

private lemma solveWithStart_steps_upper (prob : Problem) (actualStart : Nat) :
    (solveWithStartSteps prob actualStart).2 ≤
      prob.length * (Nat.log2 (Nat.log2 (actualStart - 1 + prob.length)) + 16) := by
  unfold solveWithStartSteps
  dsimp only
  generalize actualStart - 1 = base
  set cs := prob.seed.toList.toArray
  have hL0 : 2 ≤ cs.size := by
    have : cs.size = prob.seed.length := by simp [cs, String.length_toList]
    have := prob.validSeed
    omega
  set M := Nat.log2 (Nat.log2 (base + prob.length)) + 16
  have hbound : ∀ (n : Fin prob.length),
      (getCharClosedFormWithSteps cs hL0 (base + n.val)).2 ≤ M := by
    intro n
    have h1 := char_steps_upper_proof cs hL0 (base + n.val)
    have h2 : Nat.log2 (Nat.log2 (base + n.val)) ≤ Nat.log2 (Nat.log2 (base + prob.length)) :=
      nat_log2_mono (nat_log2_mono (by omega))
    omega
  have hsum : ((List.ofFn fun (n : Fin prob.length) =>
      getCharClosedFormWithSteps cs hL0 (base + n.val)).map Prod.snd).sum ≤
      prob.length * M := by
    have hle : ∀ a ∈ (List.ofFn fun (n : Fin prob.length) =>
        getCharClosedFormWithSteps cs hL0 (base + n.val)).map Prod.snd, a ≤ M := by
      intro a ha
      rw [List.mem_map] at ha
      obtain ⟨p, hp, rfl⟩ := ha
      rw [List.mem_ofFn] at hp
      obtain ⟨n, rfl⟩ := hp
      exact hbound n
    have h := List.sum_le_length_nsmul _ M hle
    simpa [List.length_map, List.length_ofFn, smul_eq_mul] using h
  exact hsum

private lemma part1_steps_upper_proof (prob : Problem) :
    stepsPart1 prob ≤ prob.length * (Nat.log2 (Nat.log2 (prob.start - 1 + prob.length)) + 16) :=
  solveWithStart_steps_upper prob prob.start

private lemma part2_steps_upper_proof (prob : Problem) :
    stepsPart2 prob ≤
      prob.length * (Nat.log2 (Nat.log2 (prob.start + 100000000000000 - 1 + prob.length)) + 16) :=
  solveWithStart_steps_upper prob (prob.start + 100000000000000)

/-! ## Section 4: Asymptotic Complexity `maxStepsPerChar =O[atTop] (log ∘ log)` -/

private lemma nat_log2_le_real_log_div (n : Nat) (hn : 1 ≤ n) :
    (Nat.log2 n : ℝ) ≤ Real.log n / Real.log 2 := by
  have hpow : (2 : ℝ) ^ Nat.log2 n ≤ (n : ℝ) := by
    exact_mod_cast Nat.log2_self_le (by omega)
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  rw [le_div_iff₀ hlog2_pos]
  calc (Nat.log2 n : ℝ) * Real.log 2
      = Real.log ((2 : ℝ) ^ Nat.log2 n) := (Real.log_pow 2 (Nat.log2 n)).symm
    _ ≤ Real.log (n : ℝ) := Real.log_le_log (by positivity) hpow

private lemma char_steps_isBigO_proof :
    maxStepsPerChar =O[atTop] (fun x : Nat => Real.log (Real.log x)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨20, Filter.eventually_atTop.mpr ⟨100, fun x hx => ?_⟩⟩
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt : (1 : ℝ) / 2 < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have h1_lt_loglog : (1 : ℝ) < Real.log (Real.log (x : ℝ)) := by
    have hexp1 : Real.exp 1 < 3 := by
      have := Real.exp_one_lt_d9; linarith
    have hexp3 : Real.exp (Real.exp 1) < (x : ℝ) := by
      have h1 : Real.exp (Real.exp 1) < Real.exp 3 := Real.exp_lt_exp.mpr hexp1
      have h2 : Real.exp 3 = (Real.exp 1) ^ 3 := by
        rw [← Real.exp_nat_mul]; norm_num
      have h3 : (Real.exp 1) ^ 3 < 27 := by
        have hpos : (0 : ℝ) ≤ Real.exp 1 := (Real.exp_pos 1).le
        have hpow : (Real.exp 1) ^ 3 < (3 : ℝ) ^ 3 := by gcongr
        linarith
      have hx' : (100 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
      linarith
    have hlogx : Real.exp 1 < Real.log (x : ℝ) := by
      rw [← Real.log_exp (Real.exp 1)]
      exact Real.log_lt_log (Real.exp_pos _) hexp3
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) hlogx
  have hnonneg : 0 ≤ maxStepsPerChar x := by
    apply Real.sSup_nonneg
    rintro _ ⟨cs, hL0, rfl⟩
    exact Nat.cast_nonneg _
  have hupper : maxStepsPerChar x ≤ (Nat.log2 (Nat.log2 x) : ℝ) + 16 := by
    apply csSup_le
    · exact ⟨_, #['a', 'b'], by decide, rfl⟩
    · rintro _ ⟨cs, hL0, rfl⟩
      exact_mod_cast char_steps_upper_proof cs hL0 x
  have hlog2x_ge1 : 1 ≤ Nat.log2 x := by
    rw [Nat.le_log2 (by omega)]; omega
  have hll_bound : (Nat.log2 (Nat.log2 x) : ℝ) ≤
      (Real.log (Real.log (x : ℝ)) + 1) / Real.log 2 := by
    have h1 := nat_log2_le_real_log_div (Nat.log2 x) hlog2x_ge1
    have h2 := nat_log2_le_real_log_div x (by omega)
    have hlogx_pos : (0 : ℝ) < Real.log (x : ℝ) := by
      have : (1 : ℝ) < (x : ℝ) := by exact_mod_cast (show 1 < x by omega)
      exact Real.log_pos this
    have h3 : Real.log (Nat.log2 x : ℝ) ≤ Real.log (Real.log (x : ℝ) / Real.log 2) :=
      Real.log_le_log (by exact_mod_cast hlog2x_ge1) h2
    have h4 : Real.log (Real.log (x : ℝ) / Real.log 2) =
        Real.log (Real.log (x : ℝ)) - Real.log (Real.log 2) :=
      Real.log_div hlogx_pos.ne' hlog2_pos.ne'
    have h5 : -Real.log (Real.log 2) ≤ 1 := by
      have : Real.exp (-1) < Real.log 2 := by
        have hinv : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
        have hgt2 : (2 : ℝ) < Real.exp 1 := by
          have := Real.exp_one_gt_d9; linarith
        have : (Real.exp 1)⁻¹ < (1 : ℝ) / 2 := by
          rw [one_div]
          exact inv_strictAnti₀ (by norm_num) hgt2
        linarith
      have hlog_lt : -1 < Real.log (Real.log 2) := by
        rw [← Real.log_exp (-1)]
        exact Real.log_lt_log (Real.exp_pos _) this
      linarith
    have h6 : Real.log (Nat.log2 x : ℝ) ≤ Real.log (Real.log (x : ℝ)) + 1 := by linarith
    exact le_trans h1 ((div_le_div_iff_of_pos_right hlog2_pos).mpr h6)
  have hdiv_le : (Real.log (Real.log (x : ℝ)) + 1) / Real.log 2 ≤
      2 * (Real.log (Real.log (x : ℝ)) + 1) := by
    rw [div_le_iff₀ hlog2_pos]
    nlinarith
  rw [Real.norm_of_nonneg hnonneg, Real.norm_of_nonneg (by linarith)]
  linarith

theorem correctness : Correctness where
  part1_correct := part1_correct_proof
  part2_correct := part2_correct_proof
  part1_sample := part1_sample_proof
  part2_sample := part2_sample_proof
  char_steps_upper := char_steps_upper_proof
  part1_steps_upper := part1_steps_upper_proof
  part2_steps_upper := part2_steps_upper_proof
  char_steps_isBigO := char_steps_isBigO_proof

end AdventOfCode2026.Day08.Gen
