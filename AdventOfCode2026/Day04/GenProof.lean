import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import AdventOfCode2026.Day04.GenSolution
import AdventOfCode2026.Day04.Proof

/-!
# Day 04 — Machine-Checked Correctness & $O(n \log n)$ / $\Theta(n \log n)$ Proofs (`GenProof`)

Proves `AdventOfCode2026.Day04.Gen.Correctness`:
- Exactness of our generic radix-2 Cooley–Tukey NTT over any odd modulus `M > 1` with
  `ω^(2^(t-1)) = -1` in `ZMod M` (covering both fast NTT primes and the general Fermat
  ring `ZMod (2^K + 1)` for arbitrary input lengths).
- Exactness of the Clifford–Clifford conflict-distance convolution and harmonic multiple sieve.
- Functional correctness of `Gen.solvePart1` and `Gen.solvePart2` against `Day04.specPart1`
  and `Day04.specPart2` (plus both sample tests).
- Exact step bounds (`≤ 72 * n * (Nat.log2 n + 1)`) and tight asymptotic complexity
  (`=O[atTop]` and `=Θ[atTop]` of `n * Real.log n`) for both Part 1 and Part 2.
-/

namespace AdventOfCode2026.Day04.Gen

open AdventOfCode2026.Day04
open Asymptotics Filter

/-! ### Section 1: `powMod` and `chooseNTTParams` -/

private theorem powMod_go_zmod (M : Nat) (b e acc : Nat) :
    (powMod.go M b e acc : ZMod M) = (acc : ZMod M) * (b : ZMod M) ^ e := by
  induction e using Nat.strong_induction_on generalizing b acc with
  | h e ih =>
    unfold powMod.go
    by_cases he : e = 0
    · simp only [he, ↓reduceDIte, pow_zero, mul_one, ZMod.natCast_mod]
    · simp only [he, ↓reduceDIte]
      have hlt : e / 2 < e := Nat.div_lt_self (Nat.pos_of_ne_zero he) (by decide)
      by_cases hodd : (e % 2 == 1) = true
      · simp only [hodd, ↓reduceIte]
        rw [ih (e / 2) hlt ((b * b) % M) ((acc * b) % M)]
        have hmod : e % 2 = 1 := by simpa using hodd
        have heq : e = 2 * (e / 2) + 1 := by omega
        push_cast [ZMod.natCast_mod]
        conv_rhs => rw [heq]
        rw [pow_add, pow_one, pow_mul]
        ring
      · simp only [hodd, Bool.false_eq_true, ↓reduceIte]
        rw [ih (e / 2) hlt ((b * b) % M) acc]
        have hmod : e % 2 = 0 := by
          have : e % 2 ≠ 1 := by simpa using hodd
          omega
        have heq : e = 2 * (e / 2) := by omega
        push_cast [ZMod.natCast_mod]
        conv_rhs => rw [heq]
        rw [pow_mul]
        ring

private theorem powMod_zmod (base exp M : Nat) (hM : 0 < M) :
    (powMod base exp M : ZMod M) = (base : ZMod M) ^ exp := by
  unfold powMod
  have hne : (M == 0) = false := beq_false_of_ne (Nat.ne_of_gt hM)
  rw [hne]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [powMod_go_zmod M]
  simp [ZMod.natCast_mod]

private theorem powMod_go_lt (M : Nat) (hM : 0 < M) (b e acc : Nat) :
    powMod.go M b e acc < M := by
  induction e using Nat.strong_induction_on generalizing b acc with
  | h e ih =>
    unfold powMod.go
    by_cases he : e = 0
    · simp only [he, ↓reduceDIte]
      exact Nat.mod_lt acc hM
    · simp only [he, ↓reduceDIte]
      exact ih (e / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero he) (by decide)) _ _

private theorem powMod_lt (base exp M : Nat) (hM : 0 < M) :
    powMod base exp M < M := by
  unfold powMod
  have hne : (M == 0) = false := beq_false_of_ne (Nat.ne_of_gt hM)
  rw [hne]
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact powMod_go_lt M hM _ _ _

/-- Structurally recursive repeated squaring mod `M` for fast kernel verification. -/
private def sqIter (M : Nat) : Nat → Nat → Nat
  | 0, x => x % M
  | k + 1, x => sqIter M k ((x * x) % M)

private theorem sqIter_zmod (M : Nat) : ∀ (k x : Nat),
    (sqIter M k x : ZMod M) = (x : ZMod M) ^ (2 ^ k)
  | 0, x => by simp [sqIter, ZMod.natCast_mod]
  | k + 1, x => by
    simp only [sqIter]
    rw [sqIter_zmod M k ((x * x) % M), ZMod.natCast_mod, Nat.cast_mul, ← sq, ← pow_mul,
      pow_succ, mul_comm]

private theorem nttPrime1_root_sq :
    sqIter nttPrime1 22 (3 ^ 119 % nttPrime1) = nttPrime1 - 1 := by
  decide

private theorem nttPrime2_root_sq :
    sqIter nttPrime2 56 (3 ^ 29 % nttPrime2) = nttPrime2 - 1 := by
  decide

private theorem natCast_sub_one_eq_neg_one (M : Nat) (hM : 1 ≤ M) :
    ((M - 1 : Nat) : ZMod M) = -1 := by
  have h : ((M - 1 : Nat) : ZMod M) + ((1 : Nat) : ZMod M) = 0 := by
    rw [← Nat.cast_add, Nat.sub_add_cancel hM, ZMod.natCast_self]
  rw [Nat.cast_one] at h
  exact eq_neg_of_add_eq_zero_left h

private theorem chooseNTTParams_spec (t bound : Nat) (ht : 1 ≤ t) :
    let p := chooseNTTParams t bound
    bound < p.1 ∧ 1 < p.1 ∧ p.1 % 2 = 1 ∧ (p.2 : ZMod p.1) ^ (2 ^ (t - 1)) = -1 := by
  by_cases h1 : t ≤ 23 ∧ bound < nttPrime1
  · have hp : chooseNTTParams t bound = (nttPrime1, powMod 3 (119 * 2 ^ (23 - t)) nttPrime1) := by
      unfold chooseNTTParams; simp [h1]
    dsimp only; rw [hp]; dsimp only
    refine ⟨h1.2, by decide, by decide, ?_⟩
    have hpos : 0 < nttPrime1 := by decide
    rw [powMod_zmod 3 _ nttPrime1 hpos, ← pow_mul]
    have hexp : 119 * 2 ^ (23 - t) * 2 ^ (t - 1) = 119 * 2 ^ 22 := by
      rw [mul_assoc, ← pow_add]
      have : (23 - t) + (t - 1) = 22 := by omega
      rw [this]
    rw [hexp, pow_mul]
    have h3 : (((3 : Nat) : ZMod nttPrime1) ^ 119) ^ (2 ^ 22) =
        ((sqIter nttPrime1 22 (3 ^ 119 % nttPrime1) : Nat) : ZMod nttPrime1) := by
      rw [sqIter_zmod, ZMod.natCast_mod, Nat.cast_pow]
    rw [h3, nttPrime1_root_sq]
    exact natCast_sub_one_eq_neg_one nttPrime1 (by decide)
  · by_cases h2 : t ≤ 57 ∧ bound < nttPrime2
    · have hp : chooseNTTParams t bound = (nttPrime2, powMod 3 (29 * 2 ^ (57 - t)) nttPrime2) := by
        unfold chooseNTTParams; simp [h1, h2]
      dsimp only; rw [hp]; dsimp only
      refine ⟨h2.2, by decide, by decide, ?_⟩
      have hpos : 0 < nttPrime2 := by decide
      rw [powMod_zmod 3 _ nttPrime2 hpos, ← pow_mul]
      have hexp : 29 * 2 ^ (57 - t) * 2 ^ (t - 1) = 29 * 2 ^ 56 := by
        rw [mul_assoc, ← pow_add]
        have : (57 - t) + (t - 1) = 56 := by omega
        rw [this]
      rw [hexp, pow_mul]
      have h3 : (((3 : Nat) : ZMod nttPrime2) ^ 29) ^ (2 ^ 56) =
          ((sqIter nttPrime2 56 (3 ^ 29 % nttPrime2) : Nat) : ZMod nttPrime2) := by
        rw [sqIter_zmod, ZMod.natCast_mod, Nat.cast_pow]
      rw [h3, nttPrime2_root_sq]
      exact natCast_sub_one_eq_neg_one nttPrime2 (by decide)
    · set half := 2 ^ (t - 1)
      set minBits := Nat.log2 bound + 1
      set s := minBits / half + 1
      set K := s * half
      have hp : chooseNTTParams t bound = (2 ^ K + 1, 2 ^ s) := by
        unfold chooseNTTParams; simp [h1, h2, half, minBits, s, K]
      dsimp only; rw [hp]
      have hhalf_pos : 0 < half := Nat.pos_of_ne_zero (by positivity)
      have hK_ge : minBits < K := by
        have hdiv := Nat.div_add_mod minBits half
        have hmod := Nat.mod_lt minBits hhalf_pos
        have : K = half * (minBits / half) + half := by
          dsimp only [K, s]
          ring
        omega
      have hK_pos : 1 ≤ K := by omega
      have hbound_lt : bound < 2 ^ K := by
        have hlog : bound < 2 ^ minBits := by
          rcases eq_or_ne bound 0 with rfl | hne
          · simp [minBits]
          · exact (Nat.log2_lt hne).mp (Nat.lt_succ_self _)
        have hpow : 2 ^ minBits ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have h2K_ge : 2 ≤ 2 ^ K := by
        calc 2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) hK_pos
      have hodd : (2 ^ K + 1) % 2 = 1 := by
        have h2 : 2 ∣ 2 ^ K := dvd_pow_self 2 (by omega)
        obtain ⟨q, hq⟩ := h2
        omega
      refine ⟨by omega, by omega, hodd, ?_⟩
      have hpow : ((2 ^ s : Nat) : ZMod (2 ^ K + 1)) ^ half = ((2 ^ K : Nat) : ZMod (2 ^ K + 1)) := by
        rw [← Nat.cast_pow, ← pow_mul]
      rw [hpow]
      have hsub : (2 ^ K : Nat) = (2 ^ K + 1) - 1 := by omega
      rw [hsub]
      exact natCast_sub_one_eq_neg_one (2 ^ K + 1) (by omega)

/-! ### Section 2: Generic Radix-2 Cooley–Tukey NTT & Exact Convolution Theorem -/

/-- Mathematical DFT of length `N` over `ZMod M` with root `ω`. -/
private def dft (M : Nat) (ω : ZMod M) (N : Nat) (a : Array Nat) (j : Nat) : ZMod M :=
  ∑ i ∈ Finset.range N, (a.getD i 0 : ZMod M) * ω ^ (i * j)

private theorem array_getD_eq_getElem {α : Type*} (a : Array α) (d : α) {i : Nat} (hi : i < a.size) :
    a.getD i d = a[i] := by
  simp [Array.getD, hi]

private theorem array_getD_push_lt {α : Type*} (a : Array α) (x d : α) {k : Nat} (hk : k < a.size) :
    (a.push x).getD k d = a.getD k d := by
  rw [array_getD_eq_getElem _ _ (by simp; omega), array_getD_eq_getElem _ _ hk,
    Array.getElem_push_lt hk]

private theorem array_getD_push_eq {α : Type*} (a : Array α) (x d : α) :
    (a.push x).getD a.size d = x := by
  rw [array_getD_eq_getElem _ _ (by simp), Array.getElem_push_eq]

private theorem array_getD_append_left {α : Type*} (a b : Array α) (d : α) {k : Nat} (hk : k < a.size) :
    (a ++ b).getD k d = a.getD k d := by
  rw [array_getD_eq_getElem _ _ (by simp; omega), array_getD_eq_getElem _ _ hk,
    Array.getElem_append_left hk]

private theorem array_getD_append_right {α : Type*} (a b : Array α) (d : α) {k : Nat} (hk : k < b.size) :
    (a ++ b).getD (a.size + k) d = b.getD k d := by
  have hlt : a.size + k < (a ++ b).size := by simp; omega
  rw [array_getD_eq_getElem _ _ hlt, array_getD_eq_getElem _ _ hk,
    Array.getElem_append_right (Nat.le_add_right a.size k)]
  simp

private theorem natCast_add_sub_zmod (M u v : Nat) (hv : v < M) :
    (((u + M - v) % M : Nat) : ZMod M) = (u : ZMod M) - (v : ZMod M) := by
  rw [ZMod.natCast_mod]
  have hle : v ≤ u + M := by omega
  have hcast : ((u + M - v : Nat) : ZMod M) + (v : ZMod M) = (u : ZMod M) := by
    rw [← Nat.cast_add, Nat.sub_add_cancel hle, Nat.cast_add, ZMod.natCast_self, add_zero]
  exact eq_sub_of_add_eq hcast

private theorem combineButterflies_spec (M ω half : Nat) (hM : 0 < M)
    (fe fo : Array Nat) (j w : Nat) (lo hi : Array Nat)
    (hj : j ≤ half) (hlo_sz : lo.size = j) (hhi_sz : hi.size = j)
    (hw : (w : ZMod M) = (ω : ZMod M) ^ j)
    (hlo : ∀ k < j, (lo.getD k 0 : ZMod M) =
      (fe.getD k 0 : ZMod M) + (ω : ZMod M) ^ k * (fo.getD k 0 : ZMod M))
    (hhi : ∀ k < j, (hi.getD k 0 : ZMod M) =
      (fe.getD k 0 : ZMod M) - (ω : ZMod M) ^ k * (fo.getD k 0 : ZMod M))
    (hlo_lt : ∀ k < j, lo.getD k 0 < M)
    (hhi_lt : ∀ k < j, hi.getD k 0 < M) :
    let out := combineButterflies M ω half fe fo j w lo hi
    out.size = 2 * half ∧
    (∀ k < 2 * half, out.getD k 0 < M) ∧
    (∀ k < half, (out.getD k 0 : ZMod M) =
      (fe.getD k 0 : ZMod M) + (ω : ZMod M) ^ k * (fo.getD k 0 : ZMod M)) ∧
    (∀ k < half, (out.getD (k + half) 0 : ZMod M) =
      (fe.getD k 0 : ZMod M) - (ω : ZMod M) ^ k * (fo.getD k 0 : ZMod M)) := by
  induction hrem : half - j generalizing j w lo hi with
  | zero =>
    have hjeq : j = half := by omega
    subst hjeq
    unfold combineButterflies
    simp only [lt_irrefl, ↓reduceDIte]
    refine ⟨by simp [hlo_sz, hhi_sz]; omega, ?_, ?_, ?_⟩
    · intro k hk
      by_cases hkh : k < j
      · rw [array_getD_append_left _ _ _ (by omega)]
        exact hlo_lt k hkh
      · have hk2 : k - j < hi.size := by omega
        have heq : k = lo.size + (k - j) := by omega
        rw [heq, array_getD_append_right _ _ _ hk2]
        exact hhi_lt (k - j) (by omega)
    · intro k hk
      rw [array_getD_append_left _ _ _ (by omega)]
      exact hlo k hk
    · intro k hk
      have heq : k + j = lo.size + k := by omega
      rw [heq, array_getD_append_right _ _ _ (by omega)]
      exact hhi k hk
  | succ rem ih =>
    have hlt : j < half := by omega
    unfold combineButterflies
    simp only [hlt, ↓reduceDIte]
    set u := fe.getD j 0 % M
    set v := (w * (fo.getD j 0 % M)) % M
    have hv_lt : v < M := Nat.mod_lt _ hM
    have hu_z : (u : ZMod M) = (fe.getD j 0 : ZMod M) := by
      simp [u, ZMod.natCast_mod]
    have hv_z : (v : ZMod M) = (ω : ZMod M) ^ j * (fo.getD j 0 : ZMod M) := by
      simp [v, ZMod.natCast_mod, hw]
    have hw' : (((w * ω) % M : Nat) : ZMod M) = (ω : ZMod M) ^ (j + 1) := by
      rw [ZMod.natCast_mod, Nat.cast_mul, hw, pow_succ]
    apply ih (j + 1) ((w * ω) % M) (lo.push ((u + v) % M)) (hi.push ((u + M - v) % M))
      (by omega) (by simp [hlo_sz]) (by simp [hhi_sz]) hw'
    · intro k hk
      by_cases hkj : k < j
      · rw [array_getD_push_lt _ _ _ (by omega)]
        exact hlo k hkj
      · have hkeq : k = j := by omega
        subst hkeq
        rw [← hlo_sz, array_getD_push_eq, hlo_sz, ZMod.natCast_mod, Nat.cast_add, hu_z, hv_z]
    · intro k hk
      by_cases hkj : k < j
      · rw [array_getD_push_lt _ _ _ (by omega)]
        exact hhi k hkj
      · have hkeq : k = j := by omega
        subst hkeq
        rw [← hhi_sz, array_getD_push_eq, hhi_sz, natCast_add_sub_zmod M u v hv_lt, hu_z, hv_z]
    · intro k hk
      by_cases hkj : k < j
      · rw [array_getD_push_lt _ _ _ (by omega)]
        exact hlo_lt k hkj
      · have hkeq : k = j := by omega
        subst hkeq
        rw [← hlo_sz, array_getD_push_eq]
        exact Nat.mod_lt _ hM
    · intro k hk
      by_cases hkj : k < j
      · rw [array_getD_push_lt _ _ _ (by omega)]
        exact hhi_lt k hkj
      · have hkeq : k = j := by omega
        subst hkeq
        rw [← hhi_sz, array_getD_push_eq]
        exact Nat.mod_lt _ hM
    · omega

private theorem sum_range_two_mul {R : Type*} [AddCommMonoid R] (m : Nat) (f : Nat → R) :
    ∑ i ∈ Finset.range (2 * m), f i =
      (∑ i ∈ Finset.range m, f (2 * i)) + (∑ i ∈ Finset.range m, f (2 * i + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, Finset.sum_range_succ]
    abel

private theorem nttAux_spec (M : Nat) (hM : 0 < M) :
    ∀ (t : Nat) (ω : Nat) (a : Array Nat),
      (1 ≤ t → (ω : ZMod M) ^ (2 ^ (t - 1)) = -1) →
      let res := nttAux M ω t a
      res.1.size = 2 ^ t ∧
      res.2 = t * 2 ^ t ∧
      (∀ j < 2 ^ t, res.1.getD j 0 < M) ∧
      (∀ j < 2 ^ t, (res.1.getD j 0 : ZMod M) = dft M (ω : ZMod M) (2 ^ t) a j) := by
  intro t
  induction t with
  | zero =>
    intro ω a _
    simp only [nttAux, pow_zero, zero_mul]
    refine ⟨by simp, trivial, ?_, ?_⟩
    · intro j hj
      have hj0 : j = 0 := by omega
      subst hj0
      simp [Array.getD, Nat.mod_lt _ hM]
    · intro j hj
      have hj0 : j = 0 := by omega
      subst hj0
      simp [Array.getD, dft, ZMod.natCast_mod]
  | succ t ih =>
    intro ω a hω
    have hω_half : (ω : ZMod M) ^ (2 ^ t) = -1 := by
      simpa using hω (by omega)
    have hω_full : (ω : ZMod M) ^ (2 ^ (t + 1)) = 1 := by
      rw [pow_succ, pow_mul, hω_half]
      norm_num
    set half := 2 ^ t
    set even := Array.ofFn (n := half) fun i => a.getD (2 * i.val) 0
    set odd := Array.ofFn (n := half) fun i => a.getD (2 * i.val + 1) 0
    set ω2 := (ω * ω) % M
    have hω2_cast : (ω2 : ZMod M) = (ω : ZMod M) ^ 2 := by
      simp [ω2, ZMod.natCast_mod, sq]
    have hω2_root : 1 ≤ t → (ω2 : ZMod M) ^ (2 ^ (t - 1)) = -1 := by
      intro ht
      rw [hω2_cast, ← pow_mul]
      have hexp : 2 * 2 ^ (t - 1) = 2 ^ t := by
        cases t with
        | zero => omega
        | succ k => simp [pow_succ, mul_comm]
      rw [hexp]
      exact hω_half
    have hfe := ih ω2 even hω2_root
    have hfo := ih ω2 odd hω2_root
    obtain ⟨hfe_sz, hfe_st, _, hfe_dft⟩ := hfe
    obtain ⟨hfo_sz, hfo_st, _, hfo_dft⟩ := hfo
    have hcomb := combineButterflies_spec M ω half hM
      (nttAux M ω2 t even).1 (nttAux M ω2 t odd).1 0 (1 % M)
      (Array.mkEmpty half) (Array.mkEmpty half)
      (Nat.zero_le half) (by simp) (by simp)
      (by simp [ZMod.natCast_mod])
      (by intro k hk; omega) (by intro k hk; omega)
      (by intro k hk; omega) (by intro k hk; omega)
    obtain ⟨hcomb_sz, hcomb_lt, hcomb_lo, hcomb_hi⟩ := hcomb
    have h2pow : 2 * half = 2 ^ (t + 1) := by
      dsimp only [half]
      rw [pow_succ, mul_comm]
    have hntt_eq : nttAux M ω (t + 1) a =
        (combineButterflies M ω half (nttAux M ω2 t even).1 (nttAux M ω2 t odd).1
          0 (1 % M) (Array.mkEmpty half) (Array.mkEmpty half),
         (nttAux M ω2 t even).2 + (nttAux M ω2 t odd).2 + 2 * half) := rfl
    rw [hntt_eq]
    refine ⟨by rw [hcomb_sz, h2pow], ?_, ?_, ?_⟩
    · rw [hfe_st, hfo_st]
      dsimp only [half]
      rw [pow_succ]
      ring
    · intro j hj
      exact hcomb_lt j (by omega)
    · intro j hj
      have heven_get : ∀ i < half, even.getD i 0 = a.getD (2 * i) 0 := by
        intro i hi
        rw [array_getD_eq_getElem even 0 (by simp [even, hi])]
        simp [even]
      have hodd_get : ∀ i < half, odd.getD i 0 = a.getD (2 * i + 1) 0 := by
        intro i hi
        rw [array_getD_eq_getElem odd 0 (by simp [odd, hi])]
        simp [odd]
      by_cases hjl : j < half
      · rw [hcomb_lo j hjl, hfe_dft j hjl, hfo_dft j hjl]
        unfold dft
        rw [← h2pow, sum_range_two_mul]
        rw [Finset.mul_sum]
        congr 1
        · apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.mem_range] at hi
          rw [heven_get i hi, hω2_cast, ← pow_mul]
          congr 2; ring
        · apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.mem_range] at hi
          rw [hodd_get i hi, hω2_cast, ← pow_mul]
          have hpow_eq : (ω : ZMod M) ^ j * ((a.getD (2 * i + 1) 0 : ZMod M) *
              (ω : ZMod M) ^ (2 * (i * j))) =
              (a.getD (2 * i + 1) 0 : ZMod M) * (ω : ZMod M) ^ ((2 * i + 1) * j) := by
            have hexp : (2 * i + 1) * j = j + 2 * (i * j) := by ring
            rw [hexp, pow_add]
            ring
          exact hpow_eq
      · set k := j - half
        have hk : k < half := by omega
        have hjk : j = k + half := by omega
        rw [hjk, hcomb_hi k hk, hfe_dft k hk, hfo_dft k hk]
        unfold dft
        rw [← h2pow, sum_range_two_mul]
        rw [Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
        congr 1
        · apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.mem_range] at hi
          rw [heven_get i hi, hω2_cast, ← pow_mul]
          have hmul : 2 * i * (k + half) = 2 * (i * k) + 2 ^ (t + 1) * i := by
            have : 2 * half = 2 ^ (t + 1) := h2pow
            nlinarith
          have hpow1 : (ω : ZMod M) ^ (2 ^ (t + 1) * i) = 1 := by
            rw [pow_mul, hω_full, one_pow]
          rw [hmul, pow_add, hpow1, mul_one]
        · apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.mem_range] at hi
          rw [hodd_get i hi, hω2_cast, ← pow_mul]
          have hmul : (2 * i + 1) * (k + half) =
              k + 2 * (i * k) + 2 ^ (t + 1) * i + half := by
            have : 2 * half = 2 ^ (t + 1) := h2pow
            nlinarith
          have hpow1 : (ω : ZMod M) ^ (2 ^ (t + 1) * i) = 1 := by
            rw [pow_mul, hω_full, one_pow]
          rw [hmul, pow_add, pow_add, pow_add, hpow1, mul_one,
            show (ω : ZMod M) ^ half = -1 from hω_half]
          ring

/-! #### Orthogonality in Any Commutative Ring -/

private theorem geom_sum_pow_two {R : Type*} [CommRing R] (x : R) :
    ∀ t : Nat, ∑ j ∈ Finset.range (2 ^ t), x ^ j = ∏ m ∈ Finset.range t, (1 + x ^ (2 ^ m))
  | 0 => by simp
  | t + 1 => by
    have hpow : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by rw [pow_succ]; ring
    rw [hpow, Finset.sum_range_add, Finset.prod_range_succ, ← geom_sum_pow_two x t]
    have hshift : ∑ j ∈ Finset.range (2 ^ t), x ^ (2 ^ t + j) =
        x ^ (2 ^ t) * ∑ j ∈ Finset.range (2 ^ t), x ^ j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [pow_add]
    rw [hshift]
    ring

private theorem exists_pow_two_mul_odd (d : Nat) (hd : 0 < d) :
    ∃ r q : Nat, d = 2 ^ r * (2 * q + 1) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases hodd : d % 2 = 1
    · exact ⟨0, d / 2, by omega⟩
    · have hlt : d / 2 < d := Nat.div_lt_self hd (by decide)
      have hpos : 0 < d / 2 := by omega
      obtain ⟨r, q, hrq⟩ := ih (d / 2) hlt hpos
      refine ⟨r + 1, q, ?_⟩
      have hd2 : d = 2 * (d / 2) := by omega
      rw [hd2, hrq, pow_succ]
      ring

private theorem orthogonality {R : Type*} [CommRing R] {t : Nat} (ht : 1 ≤ t)
    {ω : R} (hω : ω ^ (2 ^ (t - 1)) = -1)
    (d : Nat) (hd0 : 0 < d) (hdN : d < 2 ^ t) :
    ∑ j ∈ Finset.range (2 ^ t), (ω ^ d) ^ j = 0 := by
  rw [geom_sum_pow_two]
  obtain ⟨r, q, rfl⟩ := exists_pow_two_mul_odd d hd0
  have hr_lt : r < t := by
    by_contra hge
    have hle : t ≤ r := by omega
    have h1 : 2 ^ t ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hle
    have h2 : 2 ^ r ≤ 2 ^ r * (2 * q + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  set m := t - 1 - r
  have hm : m ∈ Finset.range t := by
    rw [Finset.mem_range]
    omega
  apply Finset.prod_eq_zero hm
  rw [← pow_mul]
  have hexp : 2 ^ r * (2 * q + 1) * 2 ^ m = 2 ^ (t - 1) * (2 * q + 1) := by
    have hadd : r + m = t - 1 := by omega
    calc 2 ^ r * (2 * q + 1) * 2 ^ m
        = (2 ^ r * 2 ^ m) * (2 * q + 1) := by ring
      _ = 2 ^ (r + m) * (2 * q + 1) := by rw [← pow_add]
      _ = 2 ^ (t - 1) * (2 * q + 1) := by rw [hadd]
  rw [hexp, pow_mul, hω]
  have hneg : (-1 : R) ^ (2 * q + 1) = -1 := by
    rw [pow_add, pow_mul]
    norm_num
  rw [hneg]
  ring

private theorem zmod_inv_two_pow (M t : Nat) (hOdd : M % 2 = 1) :
    ((2 ^ t : Nat) : ZMod M) * ((powMod ((M + 1) / 2) t M : Nat) : ZMod M) = 1 := by
  have hM : 0 < M := by omega
  rw [powMod_zmod _ _ _ hM, Nat.cast_pow, ← mul_pow]
  have h2 : ((2 : Nat) : ZMod M) * (((M + 1) / 2 : Nat) : ZMod M) = 1 := by
    rw [← Nat.cast_mul]
    have hmul : 2 * ((M + 1) / 2) = M + 1 := by omega
    rw [hmul, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
  rw [h2, one_pow]

/-- Exact linear convolution of two length-`n` arrays (padded with zeros outside `[0, n)`). -/
private def exactConv (n : Nat) (a b : Array Nat) (k : Nat) : Nat :=
  ∑ i ∈ Finset.range n, if i ≤ k ∧ k - i < n then a.getD i 0 * b.getD (k - i) 0 else 0

private theorem convolveModWithSteps_spec (M ω t n : Nat) (ht : 1 ≤ t)
    (hM : 1 < M) (hOdd : M % 2 = 1)
    (hRoot : (ω : ZMod M) ^ (2 ^ (t - 1)) = -1)
    (hn : 2 * n ≤ 2 ^ t)
    (a b : Array Nat)
    (ha_zero : ∀ i, n ≤ i → a.getD i 0 = 0)
    (hb_zero : ∀ i, n ≤ i → b.getD i 0 = 0) :
    let res := convolveModWithSteps M ω t a b
    res.1.size = 2 ^ t ∧
    res.2 = (3 * t + 2) * 2 ^ t ∧
    (∀ k < 2 ^ t, res.1.getD k 0 < M) ∧
    (∀ k < 2 ^ t, (res.1.getD k 0 : ZMod M) = (exactConv n a b k : ZMod M)) := by
  have hM0 : 0 < M := by omega
  set N := 2 ^ t
  have hN_pos : 0 < N := Nat.pos_of_ne_zero (by positivity)
  have hωN : (ω : ZMod M) ^ N = 1 := by
    have h2 : N = 2 ^ (t - 1) * 2 := by
      cases t with
      | zero => omega
      | succ m => simp [N, pow_succ]
    rw [h2, pow_mul, hRoot]
    norm_num
  set ωInv := powMod ω (N - 1) M
  have hωInv_cast : (ωInv : ZMod M) = (ω : ZMod M) ^ (N - 1) := powMod_zmod ω (N - 1) M hM0
  have hω_mul_inv : (ω : ZMod M) * (ωInv : ZMod M) = 1 := by
    rw [hωInv_cast, ← pow_succ', Nat.sub_add_cancel hN_pos, hωN]
  have hωInv_root : (ωInv : ZMod M) ^ (2 ^ (t - 1)) = -1 := by
    have hmul : (ω : ZMod M) ^ (2 ^ (t - 1)) * (ωInv : ZMod M) ^ (2 ^ (t - 1)) = 1 := by
      rw [← mul_pow, hω_mul_inv, one_pow]
    rw [hRoot] at hmul
    calc (ωInv : ZMod M) ^ (2 ^ (t - 1))
        = -(-1 * (ωInv : ZMod M) ^ (2 ^ (t - 1))) := by ring
      _ = -(1 : ZMod M) := by rw [hmul]
      _ = -1 := rfl
  have hfa := nttAux_spec M hM0 t ω a (fun _ => hRoot)
  have hfb := nttAux_spec M hM0 t ω b (fun _ => hRoot)
  set fa := (nttAux M ω t a).1
  set fb := (nttAux M ω t b).1
  set prod := Array.ofFn (n := N) fun i => (fa.getD i.val 0 * fb.getD i.val 0) % M
  have hfc := nttAux_spec M hM0 t ωInv prod (fun _ => hωInv_root)
  set convRaw := (nttAux M ωInv t prod).1
  set inv2 := (M + 1) / 2
  set invN := powMod inv2 t M
  have hconv_eq : convolveModWithSteps M ω t a b =
      (Array.ofFn (n := N) fun i => (convRaw.getD i.val 0 * invN) % M,
       (nttAux M ω t a).2 + (nttAux M ω t b).2 + N + (nttAux M ωInv t prod).2 + N) := rfl
  rw [hconv_eq]
  refine ⟨by simp [N], ?_, ?_, ?_⟩
  · rw [hfa.2.1, hfb.2.1, hfc.2.1]
    dsimp only [N]
    ring
  · intro k hk
    rw [array_getD_eq_getElem _ _ (by simp [N, hk])]
    simp only [Array.getElem_ofFn]
    exact Nat.mod_lt _ hM0
  · intro k hk
    rw [array_getD_eq_getElem _ _ (by simp [N, hk])]
    simp only [Array.getElem_ofFn, ZMod.natCast_mod, Nat.cast_mul]
    rw [hfc.2.2.2 k hk]
    unfold dft
    have hprod_term : ∀ j ∈ Finset.range N,
        (prod.getD j 0 : ZMod M) * (ωInv : ZMod M) ^ (j * k) =
          (∑ u ∈ Finset.range n, (a.getD u 0 : ZMod M) * (ω : ZMod M) ^ (u * j)) *
          (∑ v ∈ Finset.range n, (b.getD v 0 : ZMod M) * (ω : ZMod M) ^ (v * j)) *
          (ωInv : ZMod M) ^ (j * k) := by
      intro j hj
      rw [Finset.mem_range] at hj
      have hpj : (prod.getD j 0 : ZMod M) = (fa.getD j 0 : ZMod M) * (fb.getD j 0 : ZMod M) := by
        rw [array_getD_eq_getElem prod 0 (by simp [prod, hj])]
        simp [prod, ZMod.natCast_mod]
      rw [hpj, hfa.2.2.2 j hj, hfb.2.2.2 j hj]
      unfold dft
      have htrunc_a : ∑ u ∈ Finset.range N, (a.getD u 0 : ZMod M) * (ω : ZMod M) ^ (u * j) =
          ∑ u ∈ Finset.range n, (a.getD u 0 : ZMod M) * (ω : ZMod M) ^ (u * j) := by
        symm
        apply Finset.sum_subset (Finset.range_mono (by omega : n ≤ N))
        intro u _ hu
        rw [Finset.mem_range] at hu
        simp [ha_zero u (by omega)]
      have htrunc_b : ∑ v ∈ Finset.range N, (b.getD v 0 : ZMod M) * (ω : ZMod M) ^ (v * j) =
          ∑ v ∈ Finset.range n, (b.getD v 0 : ZMod M) * (ω : ZMod M) ^ (v * j) := by
        symm
        apply Finset.sum_subset (Finset.range_mono (by omega : n ≤ N))
        intro v _ hv
        rw [Finset.mem_range] at hv
        simp [hb_zero v (by omega)]
      rw [htrunc_a, htrunc_b]
    rw [Finset.sum_congr rfl hprod_term]
    -- Expand double sum and swap summation order so `j` is innermost
    have hswap :
        ∑ j ∈ Finset.range N,
          (∑ u ∈ Finset.range n, (a.getD u 0 : ZMod M) * (ω : ZMod M) ^ (u * j)) *
          (∑ v ∈ Finset.range n, (b.getD v 0 : ZMod M) * (ω : ZMod M) ^ (v * j)) *
          (ωInv : ZMod M) ^ (j * k) =
        ∑ u ∈ Finset.range n, ∑ v ∈ Finset.range n,
          (a.getD u 0 : ZMod M) * (b.getD v 0 : ZMod M) *
          ∑ j ∈ Finset.range N,
            ((ω : ZMod M) ^ u * (ω : ZMod M) ^ v * (ωInv : ZMod M) ^ k) ^ j := by
      have hinner : ∀ j ∈ Finset.range N,
          (∑ u ∈ Finset.range n, (a.getD u 0 : ZMod M) * (ω : ZMod M) ^ (u * j)) *
          (∑ v ∈ Finset.range n, (b.getD v 0 : ZMod M) * (ω : ZMod M) ^ (v * j)) *
          (ωInv : ZMod M) ^ (j * k) =
          ∑ u ∈ Finset.range n, ∑ v ∈ Finset.range n,
            (a.getD u 0 : ZMod M) * (b.getD v 0 : ZMod M) *
            ((ω : ZMod M) ^ u * (ω : ZMod M) ^ v * (ωInv : ZMod M) ^ k) ^ j := by
        intro j _
        rw [Finset.sum_mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro u _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro v _
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
        have hjk : k * j = j * k := mul_comm k j
        rw [hjk]
        ring
      rw [Finset.sum_congr rfl hinner]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v _
      rw [← Finset.mul_sum]
    rw [hswap]
    -- Evaluate the inner orthogonality sum for each `(u, v)` with `u < n, v < n`
    have horth : ∀ u ∈ Finset.range n, ∀ v ∈ Finset.range n,
        ∑ j ∈ Finset.range N,
          ((ω : ZMod M) ^ u * (ω : ZMod M) ^ v * (ωInv : ZMod M) ^ k) ^ j =
        if u + v = k then (N : ZMod M) else 0 := by
      intro u hu v hv
      rw [Finset.mem_range] at hu hv
      have hbase : (ω : ZMod M) ^ u * (ω : ZMod M) ^ v * (ωInv : ZMod M) ^ k =
          (ω : ZMod M) ^ ((u + v + N - k) % N) := by
        have hstep1 : (ω : ZMod M) ^ u * (ω : ZMod M) ^ v * (ωInv : ZMod M) ^ k =
            (ω : ZMod M) ^ (u + v + (N - 1) * k) := by
          rw [hωInv_cast, ← pow_mul, ← pow_add, ← pow_add]
        have hmod_eq : ∀ m : Nat, (ω : ZMod M) ^ m = (ω : ZMod M) ^ (m % N) := by
          intro m
          conv_lhs => rw [← Nat.div_add_mod m N]
          rw [pow_add, pow_mul, hωN, one_pow, one_mul]
        rw [hstep1, hmod_eq]
        congr 1
        have h2 : u + v + (N - 1) * k = u + v + N - k + N * (k - 1) ∨ k = 0 := by
          by_cases hk0 : k = 0
          · exact Or.inr hk0
          · left
            have hmul : (N - 1) * k = N - k + N * (k - 1) := by
              zify [show 1 ≤ N by omega, show 1 ≤ k by omega, show k ≤ N by omega]
              ring
            calc u + v + (N - 1) * k
                = u + v + (N - k + N * (k - 1)) := by rw [hmul]
              _ = u + v + N - k + N * (k - 1) := by omega
        rcases h2 with h2 | rfl
        · rw [h2, Nat.add_mul_mod_self_left]
        · simp [Nat.add_mod_right]
      rw [hbase]
      by_cases huv : u + v = k
      · simp only [huv, ↓reduceIte]
        have hzero : (k + N - k) % N = 0 := by
          have : k + N - k = N := by omega
          rw [this, Nat.mod_self]
        rw [hzero]
        simp
      · simp only [huv, ↓reduceIte]
        set d := (u + v + N - k) % N
        have hd_lt : d < N := Nat.mod_lt _ hN_pos
        have hd_pos : 0 < d := by
          have hbound : u + v < N := by omega
          by_cases hlt : u + v < k
          · have hsub : u + v + N - k < N := by omega
            have : d = u + v + N - k := Nat.mod_eq_of_lt hsub
            omega
          · have hsub : u + v - k < N := by omega
            have heq : u + v + N - k = (u + v - k) + N := by omega
            have : d = u + v - k := by
              dsimp only [d]
              rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hsub]
            omega
        exact orthogonality ht hRoot d hd_pos hd_lt
    -- Substitute `horth` and simplify with `N * invN = 1`
    have hsum_eval :
        (∑ u ∈ Finset.range n, ∑ v ∈ Finset.range n,
          (a.getD u 0 : ZMod M) * (b.getD v 0 : ZMod M) *
          ∑ j ∈ Finset.range N,
            ((ω : ZMod M) ^ u * (ω : ZMod M) ^ v * (ωInv : ZMod M) ^ k) ^ j) *
          (invN : ZMod M) =
        (exactConv n a b k : ZMod M) := by
      have hinner2 : ∀ u ∈ Finset.range n,
          ∑ v ∈ Finset.range n,
            (a.getD u 0 : ZMod M) * (b.getD v 0 : ZMod M) *
            ∑ j ∈ Finset.range N,
              ((ω : ZMod M) ^ u * (ω : ZMod M) ^ v * (ωInv : ZMod M) ^ k) ^ j =
          (if u ≤ k ∧ k - u < n then
            (a.getD u 0 : ZMod M) * (b.getD (k - u) 0 : ZMod M) * (N : ZMod M)
          else 0) := by
        intro u hu
        have hcongr : ∀ v ∈ Finset.range n,
            (a.getD u 0 : ZMod M) * (b.getD v 0 : ZMod M) *
            ∑ j ∈ Finset.range N,
              ((ω : ZMod M) ^ u * (ω : ZMod M) ^ v * (ωInv : ZMod M) ^ k) ^ j =
            if v = k - u ∧ u ≤ k then
              (a.getD u 0 : ZMod M) * (b.getD v 0 : ZMod M) * (N : ZMod M)
            else 0 := by
          intro v hv
          rw [horth u hu v hv]
          by_cases h : u + v = k
          · have h' : v = k - u ∧ u ≤ k := ⟨by omega, by omega⟩
            simp [h']
          · have h' : ¬(v = k - u ∧ u ≤ k) := by omega
            simp [h, h']
        rw [Finset.sum_congr rfl hcongr]
        by_cases hcond : u ≤ k ∧ k - u < n
        · simp only [hcond, and_self, ↓reduceIte]
          rw [Finset.sum_eq_single (k - u)]
          · simp
          · intro v _ hne
            simp [hne]
          · intro hnot
            exact absurd (Finset.mem_range.mpr hcond.2) hnot
        · simp only [hcond, ↓reduceIte]
          apply Finset.sum_eq_zero
          intro v hv
          rw [Finset.mem_range] at hv
          have : ¬(v = k - u ∧ u ≤ k) := by omega
          simp [this]
      rw [Finset.sum_congr rfl hinner2, Finset.sum_mul]
      unfold exactConv
      push_cast
      apply Finset.sum_congr rfl
      intro u _
      by_cases hcond : u ≤ k ∧ k - u < n
      · simp only [hcond, and_self, ↓reduceIte]
        have hNinv : (N : ZMod M) * (invN : ZMod M) = 1 := zmod_inv_two_pow M t hOdd
        calc (a.getD u 0 : ZMod M) * (b.getD (k - u) 0 : ZMod M) * (N : ZMod M) * (invN : ZMod M)
            = (a.getD u 0 : ZMod M) * (b.getD (k - u) 0 : ZMod M) * ((N : ZMod M) * (invN : ZMod M)) := by ring
          _ = (a.getD u 0 : ZMod M) * (b.getD (k - u) 0 : ZMod M) * 1 := by rw [hNinv]
          _ = (a.getD u 0 : ZMod M) * (b.getD (k - u) 0 : ZMod M) := by ring
      · simp [hcond]
    exact hsum_eval

private theorem convolveModWithSteps_exact (M ω t n : Nat) (ht : 1 ≤ t)
    (hM : 1 < M) (hOdd : M % 2 = 1)
    (hRoot : (ω : ZMod M) ^ (2 ^ (t - 1)) = -1)
    (hn : 2 * n ≤ 2 ^ t)
    (a b : Array Nat)
    (ha_zero : ∀ i, n ≤ i → a.getD i 0 = 0)
    (hb_zero : ∀ i, n ≤ i → b.getD i 0 = 0)
    (k : Nat) (hk : k < 2 ^ t) (hbound : exactConv n a b k < M) :
    (convolveModWithSteps M ω t a b).1.getD k 0 = exactConv n a b k := by
  have hspec := convolveModWithSteps_spec M ω t n ht hM hOdd hRoot hn a b ha_zero hb_zero
  have hlt := hspec.2.2.1 k hk
  have hcast := hspec.2.2.2 k hk
  have hval := congrArg ZMod.val hcast
  have : NeZero M := ⟨by omega⟩
  rw [ZMod.val_natCast_of_lt hlt, ZMod.val_natCast_of_lt hbound] at hval
  exact hval

/-! ### Section 3: Alphabet Compression, Clifford–Clifford Equivalence & Harmonic Sieve -/

/-- Invariant for `compressBarcodeAux` after processing `pref` into `(mp, k, acc)`. -/
private def CompressInv (pref : List (Option Char)) (mp : Std.HashMap Char Nat)
    (k : Nat) (acc : Array Nat) : Prop :=
  acc.size = pref.length ∧
  k ≤ pref.length ∧
  (∀ (c : Char) (id : Nat), mp[c]? = some id → 1 ≤ id ∧ id ≤ k) ∧
  (∀ (c1 c2 : Char) (id : Nat), mp[c1]? = some id → mp[c2]? = some id → c1 = c2) ∧
  (∀ (i : Nat) (hi : i < pref.length),
    match pref[i] with
    | none => acc.getD i 0 = 0
    | some c => ∃ id, mp[c]? = some id ∧ acc.getD i 0 = id)

private theorem compressBarcodeAux_inv :
    ∀ (rest pref : List (Option Char)) (mp : Std.HashMap Char Nat) (k : Nat) (acc : Array Nat),
      CompressInv pref mp k acc →
      let res := compressBarcodeAux rest mp k acc
      ∃ mp' : Std.HashMap Char Nat, CompressInv (pref ++ rest) mp' res.2 res.1
  | [], pref, mp, k, acc, hinv => by
    simp only [compressBarcodeAux, List.append_nil]
    exact ⟨mp, hinv⟩
  | none :: rest, pref, mp, k, acc, hinv => by
    have hstep : CompressInv (pref ++ [none]) mp k (acc.push 0) := by
      rcases hinv with ⟨hsz, hk, hrange, hinj, hmatch⟩
      refine ⟨by simp [hsz], by simp; omega, hrange, hinj, ?_⟩
      intro i hi
      simp only [List.length_append, List.length_singleton] at hi
      by_cases hip : i < pref.length
      · rw [List.getElem_append_left hip, array_getD_push_lt _ _ _ (by omega)]
        exact hmatch i hip
      · have hieq : i = pref.length := by omega
        subst hieq
        rw [List.getElem_append_right (le_refl _)]
        simp only [Nat.sub_self, List.getElem_cons_zero]
        rw [← hsz, array_getD_push_eq]
    have hrec := compressBarcodeAux_inv rest (pref ++ [none]) mp k (acc.push 0) hstep
    simpa [compressBarcodeAux, List.append_assoc] using hrec
  | some c :: rest, pref, mp, k, acc, hinv => by
    rcases hinv with ⟨hsz, hk, hrange, hinj, hmatch⟩
    cases hget : mp[c]? with
    | some id =>
      have hstep : CompressInv (pref ++ [some c]) mp k (acc.push id) := by
        refine ⟨by simp [hsz], by simp; omega, hrange, hinj, ?_⟩
        intro i hi
        simp only [List.length_append, List.length_singleton] at hi
        by_cases hip : i < pref.length
        · rw [List.getElem_append_left hip, array_getD_push_lt _ _ _ (by omega)]
          exact hmatch i hip
        · have hieq : i = pref.length := by omega
          subst hieq
          rw [List.getElem_append_right (le_refl _)]
          simp only [Nat.sub_self, List.getElem_cons_zero]
          refine ⟨id, hget, ?_⟩
          rw [← hsz, array_getD_push_eq]
      have hrec := compressBarcodeAux_inv rest (pref ++ [some c]) mp k (acc.push id) hstep
      simpa [compressBarcodeAux, hget, List.append_assoc] using hrec
    | none =>
      have hstep : CompressInv (pref ++ [some c]) (mp.insert c (k + 1)) (k + 1) (acc.push (k + 1)) := by
        refine ⟨by simp [hsz], by simp; omega, ?_, ?_, ?_⟩
        · intro c' id' hget'
          rw [Std.HashMap.getElem?_insert] at hget'
          by_cases hcc : c == c'
          · simp only [hcc, ↓reduceIte, Option.some.injEq] at hget'
            omega
          · simp only [hcc, Bool.false_eq_true, ↓reduceIte] at hget'
            have hr := hrange c' id' hget'
            omega
        · intro c1 c2 id' h1 h2
          rw [Std.HashMap.getElem?_insert] at h1 h2
          by_cases hc1 : c == c1 <;> by_cases hc2 : c == c2
          · have e1 : c = c1 := by simpa using hc1
            have e2 : c = c2 := by simpa using hc2
            exact e1.symm.trans e2
          · simp only [hc1, ↓reduceIte, Option.some.injEq] at h1
            simp only [hc2, Bool.false_eq_true, ↓reduceIte] at h2
            have hr := hrange c2 id' h2
            omega
          · simp only [hc1, Bool.false_eq_true, ↓reduceIte] at h1
            simp only [hc2, ↓reduceIte, Option.some.injEq] at h2
            have hr := hrange c1 id' h1
            omega
          · simp only [hc1, Bool.false_eq_true, ↓reduceIte] at h1
            simp only [hc2, Bool.false_eq_true, ↓reduceIte] at h2
            exact hinj c1 c2 id' h1 h2
        · intro i hi
          simp only [List.length_append, List.length_singleton] at hi
          by_cases hip : i < pref.length
          · rw [List.getElem_append_left hip, array_getD_push_lt _ _ _ (by omega)]
            have hm := hmatch i hip
            cases hpi : pref[i] with
            | none => simpa [hpi] using hm
            | some c' =>
              rw [hpi] at hm
              obtain ⟨id', hid', hacc'⟩ := hm
              have hne : c ≠ c' := by
                intro heq; subst heq; rw [hget] at hid'; cases hid'
              have hbeq : (c == c') = false := beq_false_of_ne hne
              refine ⟨id', ?_, hacc'⟩
              rw [Std.HashMap.getElem?_insert, hbeq]
              simpa using hid'
          · have hieq : i = pref.length := by omega
            subst hieq
            rw [List.getElem_append_right (le_refl _)]
            simp only [Nat.sub_self, List.getElem_cons_zero]
            refine ⟨k + 1, ?_, ?_⟩
            · rw [Std.HashMap.getElem?_insert]
              simp
            · rw [← hsz, array_getD_push_eq]
      have hrec := compressBarcodeAux_inv rest (pref ++ [some c])
        (mp.insert c (k + 1)) (k + 1) (acc.push (k + 1)) hstep
      simpa [compressBarcodeAux, hget, List.append_assoc] using hrec

private theorem compressBarcode_spec (barcode : List (Option Char)) :
    let (codes, k) := compressBarcode barcode
    codes.size = barcode.length ∧
    k ≤ barcode.length ∧
    (∀ i, i < barcode.length → codes.getD i 0 ≤ k) ∧
    (∀ (i : Nat) (hi : i < barcode.length), codes.getD i 0 = 0 ↔ barcode[i] = none) ∧
    (∀ (i j : Nat) (hi : i < barcode.length) (hj : j < barcode.length) (c1 c2 : Char),
      barcode[i] = some c1 → barcode[j] = some c2 →
      (codes.getD i 0 = codes.getD j 0 ↔ c1 = c2)) := by
  have hinit : CompressInv [] ∅ 0 (Array.mkEmpty barcode.length) := by
    refine ⟨by simp, by simp, ?_, ?_, ?_⟩
    · intro c id h; simp at h
    · intro c1 c2 id h; simp at h
    · intro i hi; simp at hi
  obtain ⟨mp, hsz, hk, hrange, hinj, hmatch⟩ :=
    compressBarcodeAux_inv barcode [] ∅ 0 (Array.mkEmpty barcode.length) hinit
  simp only [List.nil_append] at hsz hk hmatch
  refine ⟨hsz, hk, ?_, ?_, ?_⟩
  · intro i hi
    have hm := hmatch i hi
    cases hbi : barcode[i] with
    | none =>
      rw [hbi] at hm
      omega
    | some c =>
      rw [hbi] at hm
      obtain ⟨id, hid, hacc⟩ := hm
      have hr := hrange c id hid
      omega
  · intro i hi
    have hm := hmatch i hi
    cases hbi : barcode[i] with
    | none =>
      rw [hbi] at hm
      exact ⟨fun _ => rfl, fun _ => hm⟩
    | some c =>
      rw [hbi] at hm
      obtain ⟨id, hid, hacc⟩ := hm
      have hr := hrange c id hid
      constructor
      · intro h0; omega
      · intro hnone; cases hnone
  · intro i j hi hj c1 c2 h1 h2
    have hm1 := hmatch i hi
    have hm2 := hmatch j hj
    rw [h1] at hm1
    rw [h2] at hm2
    obtain ⟨id1, hid1, hacc1⟩ := hm1
    obtain ⟨id2, hid2, hacc2⟩ := hm2
    rw [hacc1, hacc2]
    constructor
    · intro heq
      rw [heq] at hid1
      exact hinj c1 c2 id2 hid1 hid2
    · intro heq
      subst heq
      rw [hid1] at hid2
      exact Option.some.inj hid2

/-! #### Clifford–Clifford Pairwise Inequality & Convolution Evaluation -/

private theorem clifford_pair_le (x y : Nat) :
    2 * (x * y) ≤ x * x * (if 0 < y then 1 else 0) + y * y * (if 0 < x then 1 else 0) := by
  by_cases hx : x = 0
  · subst hx; simp
  · by_cases hy : y = 0
    · subst hy; simp
    · have hx0 : 0 < x := Nat.pos_of_ne_zero hx
      have hy0 : 0 < y := Nat.pos_of_ne_zero hy
      simp only [hx0, hy0, ↓reduceIte, mul_one]
      have hsq : (0 : Int) ≤ ((x : Int) - (y : Int)) ^ 2 := sq_nonneg _
      have hint : (2 : Int) * ((x : Int) * (y : Int)) ≤ (x : Int) * x + (y : Int) * y := by
        linarith
      exact_mod_cast hint

private theorem clifford_pair_eq_iff (x y : Nat) :
    2 * (x * y) = x * x * (if 0 < y then 1 else 0) + y * y * (if 0 < x then 1 else 0) ↔
      ¬(0 < x ∧ 0 < y ∧ x ≠ y) := by
  by_cases hx : x = 0
  · subst hx; simp
  · by_cases hy : y = 0
    · subst hy; simp
    · have hx0 : 0 < x := Nat.pos_of_ne_zero hx
      have hy0 : 0 < y := Nat.pos_of_ne_zero hy
      simp only [hx0, hy0, ↓reduceIte, mul_one, true_and, not_not]
      constructor
      · intro heq
        have hint : ((x : Int) - (y : Int)) ^ 2 = 0 := by
          have h1 : (2 : Int) * ((x : Int) * (y : Int)) = (x : Int) * x + (y : Int) * y := by
            exact_mod_cast heq
          linarith
        have hsub : (x : Int) - (y : Int) = 0 := sq_eq_zero_iff.mp hint
        have hxy : (x : Int) = (y : Int) := sub_eq_zero.mp hsub
        exact_mod_cast hxy
      · intro heq
        subst heq
        ring

private theorem exactConv_cRev_aArr_plus (codes : Array Nat) (n N d : Nat)
    (hn : 2 * n ≤ N) (hd0 : 0 < d) (hdn : d < n) :
    let aArr := Array.ofFn (n := N) fun i => if i.val < n ∧ 0 < codes.getD i.val 0 then 1 else 0
    let cRev := Array.ofFn (n := N) fun i =>
      if i.val < n then let v := codes.getD (n - 1 - i.val) 0; v * v else 0
    exactConv n cRev aArr (n - 1 + d) =
      ∑ i ∈ Finset.range (n - d),
        codes.getD i 0 * codes.getD i 0 * (if 0 < codes.getD (i + d) 0 then 1 else 0) := by
  intro aArr cRev
  unfold exactConv
  have hzero : ∀ u ∈ Finset.range n,
      (if u ≤ n - 1 + d ∧ n - 1 + d - u < n then
        cRev.getD u 0 * aArr.getD (n - 1 + d - u) 0 else 0) =
      if d ≤ u then cRev.getD u 0 * aArr.getD (n - 1 + d - u) 0 else 0 := by
    intro u hu
    rw [Finset.mem_range] at hu
    have hiff : (u ≤ n - 1 + d ∧ n - 1 + d - u < n) ↔ d ≤ u := by omega
    simp [hiff]
  rw [Finset.sum_congr rfl hzero, ← Finset.sum_filter]
  have hfilt : (Finset.range n).filter (fun u => d ≤ u) = Finset.Ico d n := by
    ext u; simp [Finset.mem_Ico]; omega
  rw [hfilt]
  refine Finset.sum_bij (fun u _ => n - 1 - u) ?_ ?_ ?_ ?_
  · intro u hu
    rw [Finset.mem_Ico] at hu
    rw [Finset.mem_range]; omega
  · intro u1 hu1 u2 hu2 heq
    rw [Finset.mem_Ico] at hu1 hu2
    omega
  · intro i hi
    rw [Finset.mem_range] at hi
    exact ⟨n - 1 - i, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro u hu
    rw [Finset.mem_Ico] at hu
    have huN : u < N := by omega
    have hv : n - 1 + d - u = (n - 1 - u) + d := by omega
    have hvN : n - 1 + d - u < N := by omega
    rw [array_getD_eq_getElem cRev 0 (by simp [cRev, huN]),
      array_getD_eq_getElem aArr 0 (by simp [aArr, hvN])]
    simp only [cRev, aArr, Array.getElem_ofFn, hu.2, ↓reduceIte, hv, show n - 1 - u + d < n by omega,
      true_and]

private theorem exactConv_cRev_aArr_minus (codes : Array Nat) (n N d : Nat)
    (hn : 2 * n ≤ N) (hd0 : 0 < d) (hdn : d < n) :
    let aArr := Array.ofFn (n := N) fun i => if i.val < n ∧ 0 < codes.getD i.val 0 then 1 else 0
    let cRev := Array.ofFn (n := N) fun i =>
      if i.val < n then let v := codes.getD (n - 1 - i.val) 0; v * v else 0
    exactConv n cRev aArr (n - 1 - d) =
      ∑ i ∈ Finset.range (n - d),
        codes.getD (i + d) 0 * codes.getD (i + d) 0 * (if 0 < codes.getD i 0 then 1 else 0) := by
  intro aArr cRev
  unfold exactConv
  have hzero : ∀ u ∈ Finset.range n,
      (if u ≤ n - 1 - d ∧ n - 1 - d - u < n then
        cRev.getD u 0 * aArr.getD (n - 1 - d - u) 0 else 0) =
      if u < n - d then cRev.getD u 0 * aArr.getD (n - 1 - d - u) 0 else 0 := by
    intro u hu
    rw [Finset.mem_range] at hu
    have hiff : (u ≤ n - 1 - d ∧ n - 1 - d - u < n) ↔ u < n - d := by omega
    simp [hiff]
  rw [Finset.sum_congr rfl hzero, ← Finset.sum_filter]
  have hfilt : (Finset.range n).filter (fun u => u < n - d) = Finset.range (n - d) := by
    ext u; simp; omega
  rw [hfilt]
  refine Finset.sum_bij (fun u _ => n - 1 - d - u) ?_ ?_ ?_ ?_
  · intro u hu
    rw [Finset.mem_range] at hu ⊢; omega
  · intro u1 hu1 u2 hu2 heq
    rw [Finset.mem_range] at hu1 hu2; omega
  · intro i hi
    rw [Finset.mem_range] at hi
    exact ⟨n - 1 - d - i, Finset.mem_range.mpr (by omega), by omega⟩
  · intro u hu
    rw [Finset.mem_range] at hu
    have huN : u < N := by omega
    have hvN : n - 1 - d - u < N := by omega
    have hidx : n - 1 - u = (n - 1 - d - u) + d := by omega
    rw [array_getD_eq_getElem cRev 0 (by simp [cRev, huN]),
      array_getD_eq_getElem aArr 0 (by simp [aArr, hvN])]
    simp only [cRev, aArr, Array.getElem_ofFn, show u < n by omega, ↓reduceIte,
      show n - 1 - d - u < n by omega, true_and, hidx]

private theorem exactConv_bRev_bArr_plus (codes : Array Nat) (n N d : Nat)
    (hn : 2 * n ≤ N) (hd0 : 0 < d) (hdn : d < n) :
    let bArr := Array.ofFn (n := N) fun i => if i.val < n then codes.getD i.val 0 else 0
    let bRev := Array.ofFn (n := N) fun i => if i.val < n then codes.getD (n - 1 - i.val) 0 else 0
    exactConv n bRev bArr (n - 1 + d) =
      ∑ i ∈ Finset.range (n - d), codes.getD i 0 * codes.getD (i + d) 0 := by
  intro bArr bRev
  unfold exactConv
  have hzero : ∀ u ∈ Finset.range n,
      (if u ≤ n - 1 + d ∧ n - 1 + d - u < n then
        bRev.getD u 0 * bArr.getD (n - 1 + d - u) 0 else 0) =
      if d ≤ u then bRev.getD u 0 * bArr.getD (n - 1 + d - u) 0 else 0 := by
    intro u hu
    rw [Finset.mem_range] at hu
    have hiff : (u ≤ n - 1 + d ∧ n - 1 + d - u < n) ↔ d ≤ u := by omega
    simp [hiff]
  rw [Finset.sum_congr rfl hzero, ← Finset.sum_filter]
  have hfilt : (Finset.range n).filter (fun u => d ≤ u) = Finset.Ico d n := by
    ext u; simp [Finset.mem_Ico]; omega
  rw [hfilt]
  refine Finset.sum_bij (fun u _ => n - 1 - u) ?_ ?_ ?_ ?_
  · intro u hu
    rw [Finset.mem_Ico] at hu
    rw [Finset.mem_range]; omega
  · intro u1 hu1 u2 hu2 heq
    rw [Finset.mem_Ico] at hu1 hu2
    omega
  · intro i hi
    rw [Finset.mem_range] at hi
    exact ⟨n - 1 - i, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro u hu
    rw [Finset.mem_Ico] at hu
    have huN : u < N := by omega
    have hv : n - 1 + d - u = (n - 1 - u) + d := by omega
    have hvN : n - 1 + d - u < N := by omega
    rw [array_getD_eq_getElem bRev 0 (by simp [bRev, huN]),
      array_getD_eq_getElem bArr 0 (by simp [bArr, hvN])]
    simp only [bRev, bArr, Array.getElem_ofFn, hu.2, ↓reduceIte, hv, show n - 1 - u + d < n by omega]

private theorem exactConv_le_bound (n B : Nat) (a b : Array Nat) (k : Nat)
    (hprod : ∀ u < n, ∀ v < n, a.getD u 0 * b.getD v 0 ≤ B) :
    exactConv n a b k ≤ n * B := by
  unfold exactConv
  calc ∑ i ∈ Finset.range n, (if i ≤ k ∧ k - i < n then a.getD i 0 * b.getD (k - i) 0 else 0)
      ≤ ∑ _i ∈ Finset.range n, B := by
        apply Finset.sum_le_sum
        intro i hi
        rw [Finset.mem_range] at hi
        by_cases h : i ≤ k ∧ k - i < n
        · simp only [h, and_self, ↓reduceIte]
          exact hprod i hi (k - i) h.2
        · simp [h]
    _ = n * B := by simp

/-! #### Harmonic Multiple Sieve Correctness & Dyadic Bound -/

private theorem checkMultiplesAux_spec (forbidden : Array Bool) (n p : Nat) (hp : 0 < p) :
    ∀ (m st : Nat),
      let res := checkMultiplesAux forbidden n p m st hp
      (res.1 = true ↔ ∀ q : Nat, m + q * p < n → forbidden.getD (m + q * p) false = false) ∧
      res.2 ≤ st + (n - m + p - 1) / p := by
  intro m st
  induction hrem : n - m using Nat.strong_induction_on generalizing m st with
  | h rem ih =>
    unfold checkMultiplesAux
    by_cases hm : m < n
    · simp only [hm, ↓reduceDIte]
      by_cases hf : forbidden.getD m false = true
      · simp only [hf, ↓reduceIte]
        refine ⟨⟨fun h => (by cases h), fun hall => ?_⟩, ?_⟩
        · have h0 := hall 0 (by simpa using hm)
          simp [hf] at h0
        · have hpos : 1 ≤ (n - m + p - 1) / p := by
            rw [Nat.le_div_iff_mul_le hp]
            omega
          rw [← hrem]
          omega
      · have hff : forbidden.getD m false = false := by
          cases h : forbidden.getD m false <;> simp_all
        simp only [hff, Bool.false_eq_true, ↓reduceIte]
        have hlt : n - (m + p) < rem := by omega
        obtain ⟨hiff, hst⟩ := ih (n - (m + p)) hlt (m + p) (st + 1) rfl
        refine ⟨?_, ?_⟩
        · rw [hiff]
          constructor
          · intro hall q hq
            cases q with
            | zero => simpa using hff
            | succ q' =>
              have heq : m + (q' + 1) * p = (m + p) + q' * p := by ring
              rw [heq] at hq ⊢
              exact hall q' hq
          · intro hall q hq
            have heq : (m + p) + q * p = m + (q + 1) * p := by ring
            rw [heq] at hq ⊢
            exact hall (q + 1) hq
        · have hdiv_step : (n - (m + p) + p - 1) / p + 1 ≤ (n - m + p - 1) / p := by
            by_cases hmp : m + p ≤ n
            · have heq : n - m + p - 1 = (n - (m + p) + p - 1) + p := by omega
              rw [heq, Nat.add_div_right _ hp]
            · have h0 : n - (m + p) = 0 := by omega
              rw [h0, Nat.zero_add]
              have hlt1 : (p - 1) / p = 0 := Nat.div_eq_of_lt (by omega)
              have hge1 : 1 ≤ (n - m + p - 1) / p := by
                rw [Nat.le_div_iff_mul_le hp]; omega
              omega
          rw [← hrem]
          omega
    · simp only [hm, ↓reduceDIte]
      refine ⟨⟨fun _ q hq => by omega, fun _ => trivial⟩, Nat.le_add_right st _⟩

private theorem checkMultiples_start_p (forbidden : Array Bool) (n p st : Nat)
    (hp : 0 < p) (hpn : p < n) :
    let res := checkMultiplesAux forbidden n p p st hp
    (res.1 = true ↔ ∀ k : Nat, 1 ≤ k → k * p < n → forbidden.getD (k * p) false = false) ∧
    res.2 ≤ st + (n - 1) / p := by
  obtain ⟨hiff, hst⟩ := checkMultiplesAux_spec forbidden n p hp p st
  refine ⟨?_, ?_⟩
  · rw [hiff]
    constructor
    · intro hall k hk1 hkn
      have heq : k * p = p + (k - 1) * p := by
        cases k with
        | zero => omega
        | succ q => simp [Nat.succ_mul]; omega
      rw [heq] at hkn ⊢
      exact hall (k - 1) hkn
    · intro hall q hq
      have heq : p + q * p = (q + 1) * p := by ring
      rw [heq] at hq ⊢
      exact hall (q + 1) (by omega) hq
  · have hdiv : n - p + p - 1 = n - 1 := by omega
    rw [hdiv] at hst
    exact hst

private theorem findMinPeriodAux_spec (forbidden : Array Bool) (n : Nat) (_hn : 1 ≤ n) :
    ∀ (p st : Nat) (hp : 0 < p), p ≤ n →
      let res := findMinPeriodAux forbidden n p st hp
      p ≤ res.1 ∧ res.1 ≤ n ∧
      (∀ k : Nat, 1 ≤ k → k * res.1 < n → forbidden.getD (k * res.1) false = false) ∧
      (∀ q : Nat, p ≤ q → q < res.1 →
        ∃ k : Nat, 1 ≤ k ∧ k * q < n ∧ forbidden.getD (k * q) false = true) ∧
      res.2 ≤ st + (n - p + 1) + ∑ q ∈ Finset.Ico p n, (n - 1) / q := by
  intro p st hp hpn
  induction hrem : n - p using Nat.strong_induction_on generalizing p st with
  | h rem ih =>
    unfold findMinPeriodAux
    by_cases hlt : p < n
    · simp only [hlt, ↓reduceDIte]
      have hchk := checkMultiples_start_p forbidden n p (st + 1) hp hlt
      set r := checkMultiplesAux forbidden n p p (st + 1) hp
      cases hok : r.1 with
      | true =>
        simp only [↓reduceIte]
        have hvalid := hchk.1.mp hok
        have hsum_ge : (n - 1) / p ≤ ∑ q ∈ Finset.Ico p n, (n - 1) / q := by
          exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_Ico.mpr ⟨le_refl p, hlt⟩)
        refine ⟨le_refl p, le_of_lt hlt, hvalid, fun q h1 h2 => by omega, ?_⟩
        have hst := hchk.2
        omega
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hbad : ∃ k : Nat, 1 ≤ k ∧ k * p < n ∧ forbidden.getD (k * p) false = true := by
          by_contra hno
          push Not at hno
          have htrue : r.1 = true := hchk.1.mpr (fun k hk1 hkn => by
            have hne := hno k hk1 hkn
            cases h : forbidden.getD (k * p) false <;> simp_all)
          rw [hok] at htrue
          cases htrue
        have hrec := ih (n - (p + 1)) (by omega) (p + 1) r.2 (by omega) (by omega) rfl
        obtain ⟨hge, hle, hvalid, hmin, hst_rec⟩ := hrec
        have hsum_split : ∑ q ∈ Finset.Ico p n, (n - 1) / q =
            (n - 1) / p + ∑ q ∈ Finset.Ico (p + 1) n, (n - 1) / q := by
          rw [← Finset.sum_eq_sum_Ico_succ_bot hlt]
        refine ⟨by omega, hle, hvalid, ?_, ?_⟩
        · intro q hqp hqlt
          by_cases hqeq : q = p
          · subst hqeq; exact hbad
          · exact hmin q (by omega) hqlt
        · have hst := hchk.2
          rw [hsum_split]
          omega
    · simp only [hlt, ↓reduceDIte]
      have hpeq : p = n := by omega
      refine ⟨by omega, le_refl n, ?_, fun q h1 h2 => by omega, ?_⟩
      · intro k hk1 hkn
        have : n ≤ k * n := Nat.le_mul_of_pos_left n (by omega)
        omega
      · rw [hpeq]; simp

/-! #### Elementary Dyadic Bound for the Harmonic Sum -/

private theorem harmonic_dyadic (n m : Nat) :
    ∑ p ∈ Finset.Ico 1 (2 ^ m), (n - 1) / p ≤ n * m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hle : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
    have hpow : 2 ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ m)
    rw [← Finset.sum_Ico_consecutive (f := fun p => (n - 1) / p) hle hpow]
    have h2 : ∑ p ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), (n - 1) / p ≤ n := by
      calc ∑ p ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), (n - 1) / p
          ≤ ∑ _p ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), n / 2 ^ m := by
            apply Finset.sum_le_sum
            intro p hp
            rw [Finset.mem_Ico] at hp
            calc (n - 1) / p ≤ n / p := Nat.div_le_div_right (Nat.sub_le n 1)
              _ ≤ n / 2 ^ m := Nat.div_le_div_left hp.1 (by positivity)
        _ = (2 ^ (m + 1) - 2 ^ m) * (n / 2 ^ m) := by simp [Nat.card_Ico]
        _ = 2 ^ m * (n / 2 ^ m) := by
            congr 1; rw [pow_succ]; omega
        _ ≤ n := Nat.mul_div_le n (2 ^ m)
    have : n * (m + 1) = n * m + n := by ring
    omega

private theorem harmonic_sum_le (n : Nat) :
    ∑ p ∈ Finset.Ico 1 n, (n - 1) / p ≤ n * (Nat.log2 n + 1) := by
  by_cases hn : n = 0
  · subst hn; simp
  · have hlt : n < 2 ^ (Nat.log2 n + 1) := (Nat.log2_lt hn).mp (Nat.lt_succ_self _)
    calc ∑ p ∈ Finset.Ico 1 n, (n - 1) / p
        ≤ ∑ p ∈ Finset.Ico 1 (2 ^ (Nat.log2 n + 1)), (n - 1) / p := by
          apply Finset.sum_le_sum_of_subset
          intro p hp
          rw [Finset.mem_Ico] at hp ⊢
          omega
      _ ≤ n * (Nat.log2 n + 1) := harmonic_dyadic n (Nat.log2 n + 1)

/-! #### Equivalence Between Conflict-Free Period and `sequenceWorksForBarcode` -/

private theorem gen_sequenceWorks_iff (sequence : List Char) (barcode : List (Option Char)) :
    sequenceWorksForBarcode sequence barcode ↔
      0 < sequence.length ∧
      ∀ (i : Nat) (hi : i < barcode.length) (c : Char),
        barcode[i] = some c → sequence[i % sequence.length]? = some c := by
  unfold sequenceWorksForBarcode
  rw [Bool.not_eq_true', List.isEmpty_eq_false_iff_exists_mem, List.all_eq_true]
  constructor
  · rintro ⟨⟨x, hx⟩, hall⟩
    refine ⟨List.length_pos_of_mem hx, ?_⟩
    intro i hi c hbi
    have hmem : (barcode[i], i) ∈ barcode.zipIdx := by
      rw [List.mem_zipIdx_iff_getElem?]; simp [hi]
    have h := hall (barcode[i], i) hmem
    simpa [hbi] using h
  · rintro ⟨hpos, hall⟩
    have hne : ∃ x, x ∈ sequence := by
      cases sequence with
      | nil => simp at hpos
      | cons x _ => exact ⟨x, List.mem_cons_self ..⟩
    refine ⟨hne, ?_⟩
    intro ⟨optC, i⟩ hmem
    rw [List.mem_zipIdx_iff_getElem?] at hmem
    cases optC with
    | none => simp
    | some c =>
      simp only [decide_eq_true_eq]
      have hi : i < barcode.length := by
        by_contra hge
        rw [List.getElem?_eq_none (by omega)] at hmem
        cases hmem
      rw [List.getElem?_eq_getElem hi] at hmem
      exact hall i hi c (Option.some.inj hmem)

private theorem no_sequence_of_conflict_dist (barcode : List (Option Char)) (p i d : Nat)
    (hid : i + d < barcode.length) (c1 c2 : Char)
    (h1 : barcode[i]'(by omega) = some c1) (h2 : barcode[i + d]'hid = some c2)
    (hne : c1 ≠ c2) (hdvd : p ∣ d) :
    ¬ ∃ s : List Char, s.length = p ∧ sequenceWorksForBarcode s barcode := by
  rintro ⟨s, rfl, hworks⟩
  rw [gen_sequenceWorks_iff] at hworks
  obtain ⟨k, hk⟩ := hdvd
  have hmod : (i + d) % s.length = i % s.length := by
    rw [hk, mul_comm, Nat.add_mul_mod_self_right]
  have hs1 := hworks.2 i (by omega) c1 h1
  have hs2 := hworks.2 (i + d) hid c2 h2
  rw [hmod, hs1] at hs2
  exact hne (Option.some.inj hs2)

private theorem exists_sequence_of_no_conflict (barcode : List (Option Char)) (p : Nat)
    (hp : 0 < p)
    (hfree : ∀ (i j : Nat) (hi : i < barcode.length) (hj : j < barcode.length) (c1 c2 : Char),
      i % p = j % p → barcode[i] = some c1 → barcode[j] = some c2 → c1 = c2) :
    ∃ s : List Char, s.length = p ∧ sequenceWorksForBarcode s barcode := by
  classical
  let pick : Fin p → Char := fun r =>
    if h : ∃ (i : Nat) (hi : i < barcode.length) (c : Char), i % p = r.val ∧ barcode[i] = some c
    then h.choose_spec.choose_spec.choose
    else 'a'
  refine ⟨List.ofFn pick, by simp, ?_⟩
  rw [gen_sequenceWorks_iff]
  refine ⟨by simp [hp], ?_⟩
  intro i hi c hbi
  have hlen : (List.ofFn pick).length = p := List.length_ofFn
  rw [hlen]
  have hmod : i % p < p := Nat.mod_lt i hp
  rw [List.getElem?_eq_getElem (by rw [hlen]; exact hmod), List.getElem_ofFn]
  dsimp only [pick]
  have hex : ∃ (j : Nat) (hj : j < barcode.length) (c' : Char), j % p = i % p ∧ barcode[j] = some c' :=
    ⟨i, hi, c, rfl, hbi⟩
  simp only [hex, ↓reduceDIte]
  have hspec := hex.choose_spec.choose_spec.choose_spec
  congr 1
  exact hfree hex.choose i hex.choose_spec.choose hi _ c hspec.1 hspec.2 hbi

/-! #### Correctness & Step Bounds of `solveBarcodeWithSteps` -/

private theorem nat_log2_mono {a b : Nat} (hab : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_cases ha : a = 0
  · subst ha; simp
  · have hb : b ≠ 0 := by omega
    rw [Nat.le_log2 hb]
    exact le_trans (Nat.log2_self_le ha) hab

private theorem log2_two_mul_sub_one_bounds (n : Nat) (hn : 2 ≤ n) :
    let t := Nat.log2 (2 * n - 1) + 1
    1 ≤ t ∧ 2 * n ≤ 2 ^ t ∧ 2 ^ t < 4 * n ∧
    Nat.log2 n + 1 ≤ t ∧ t ≤ Nat.log2 n + 2 := by
  dsimp only
  have hne : 2 * n - 1 ≠ 0 := by omega
  have hgt : 2 * n - 1 < 2 ^ (Nat.log2 (2 * n - 1) + 1) :=
    (Nat.log2_lt hne).mp (Nat.lt_succ_self _)
  have hle : 2 ^ Nat.log2 (2 * n - 1) ≤ 2 * n - 1 := Nat.log2_self_le hne
  have hpow4 : 2 ^ (Nat.log2 (2 * n - 1) + 1) < 4 * n := by
    rw [pow_succ]; omega
  have hlog_ge : Nat.log2 n ≤ Nat.log2 (2 * n - 1) := nat_log2_mono (by omega)
  have hlog_le : Nat.log2 (2 * n - 1) ≤ Nat.log2 n + 1 := by
    have h1 : Nat.log2 (2 * n - 1) ≤ Nat.log2 (2 * n) := nat_log2_mono (by omega)
    have h2 : Nat.log2 (2 * n) = Nat.log2 n + 1 := by
      rw [Nat.log2_eq_iff (by omega)]
      have hn0 : n ≠ 0 := by omega
      have ha : 2 ^ Nat.log2 n ≤ n := Nat.log2_self_le hn0
      have hb : n < 2 ^ (Nat.log2 n + 1) := (Nat.log2_lt hn0).mp (Nat.lt_succ_self _)
      constructor <;> rw [pow_succ] <;> omega
    omega
  refine ⟨by omega, by omega, hpow4, by omega, by omega⟩

private theorem solveBarcode_correct (barcode : List (Option Char)) :
    minimumForBarcode barcode (solveBarcode barcode) := by
  unfold solveBarcode solveBarcodeWithSteps
  set n := barcode.length
  by_cases hn1 : n ≤ 1
  · simp only [hn1, ↓reduceIte]
    have h1 : ∃ s : List Char, s.length = 1 ∧ sequenceWorksForBarcode s barcode := by
      apply exists_sequence_of_no_conflict barcode 1 (by omega)
      intro i j hi hj c1 c2 _ h1 h2
      have hij : i = j := by omega
      subst hij
      rw [h1] at h2
      exact Option.some.inj h2
    obtain ⟨s, hslen, hsworks⟩ := h1
    refine ⟨s, hsworks, hslen.symm, fun t ht => ?_⟩
    exact ((gen_sequenceWorks_iff t barcode).mp ht).1
  · simp only [hn1, ↓reduceIte]
    have hn2 : 2 ≤ n := by omega
    have hcomp := compressBarcode_spec barcode
    rcases hcp : compressBarcode barcode with ⟨codes, k⟩
    rw [hcp] at hcomp
    dsimp only at hcomp ⊢
    obtain ⟨hcodes_sz, hk_le, hcodes_le, hcodes_zero, hcodes_eq⟩ := hcomp
    by_cases hk1 : k ≤ 1
    · simp only [hk1, ↓reduceIte]
      have h1 : ∃ s : List Char, s.length = 1 ∧ sequenceWorksForBarcode s barcode := by
        apply exists_sequence_of_no_conflict barcode 1 (by omega)
        intro i j hi hj c1 c2 _ h1 h2
        have hi0 : codes.getD i 0 ≠ 0 := by
          intro hz; rw [(hcodes_zero i hi).mp hz] at h1; cases h1
        have hj0 : codes.getD j 0 ≠ 0 := by
          intro hz; rw [(hcodes_zero j hj).mp hz] at h2; cases h2
        have hile := hcodes_le i hi
        have hjle := hcodes_le j hj
        exact (hcodes_eq i j hi hj c1 c2 h1 h2).mp (by omega)
      obtain ⟨s, hslen, hsworks⟩ := h1
      refine ⟨s, hsworks, hslen.symm, fun t ht => ?_⟩
      exact ((gen_sequenceWorks_iff t barcode).mp ht).1
    · simp only [hk1, ↓reduceIte]
      set t := Nat.log2 (2 * n - 1) + 1
      set N := 2 ^ t
      have htb := log2_two_mul_sub_one_bounds n hn2
      have ht1 : 1 ≤ t := htb.1
      have h2nN : 2 * n ≤ N := htb.2.1
      set aArr := Array.ofFn (n := N) fun i =>
        if i.val < n ∧ 0 < codes.getD i.val 0 then 1 else 0
      set bArr := Array.ofFn (n := N) fun i =>
        if i.val < n then codes.getD i.val 0 else 0
      set cRev := Array.ofFn (n := N) fun i =>
        if i.val < n then let v := codes.getD (n - 1 - i.val) 0; v * v else 0
      set bRev := Array.ofFn (n := N) fun i =>
        if i.val < n then codes.getD (n - 1 - i.val) 0 else 0
      have hparams := chooseNTTParams_spec t (n * k * k) ht1
      rcases hpp : chooseNTTParams t (n * k * k) with ⟨M, ω⟩
      rw [hpp] at hparams
      dsimp only at hparams ⊢
      obtain ⟨hboundM, hM1, hModd, hRoot⟩ := hparams
      have ha_zero : ∀ i, n ≤ i → aArr.getD i 0 = 0 := by
        intro i hi
        by_cases hiN : i < N
        · rw [array_getD_eq_getElem aArr 0 (by simp [aArr, hiN])]
          simp [aArr, show ¬(i < n) by omega]
        · simp [Array.getD, aArr, show ¬(i < N) by omega]
      have hb_zero : ∀ i, n ≤ i → bArr.getD i 0 = 0 := by
        intro i hi
        by_cases hiN : i < N
        · rw [array_getD_eq_getElem bArr 0 (by simp [bArr, hiN])]
          simp [bArr, show ¬(i < n) by omega]
        · simp [Array.getD, bArr, show ¬(i < N) by omega]
      have hcRev_zero : ∀ i, n ≤ i → cRev.getD i 0 = 0 := by
        intro i hi
        by_cases hiN : i < N
        · rw [array_getD_eq_getElem cRev 0 (by simp [cRev, hiN])]
          simp [cRev, show ¬(i < n) by omega]
        · simp [Array.getD, cRev, show ¬(i < N) by omega]
      have hbRev_zero : ∀ i, n ≤ i → bRev.getD i 0 = 0 := by
        intro i hi
        by_cases hiN : i < N
        · rw [array_getD_eq_getElem bRev 0 (by simp [bRev, hiN])]
          simp [bRev, show ¬(i < n) by omega]
        · simp [Array.getD, bRev, show ¬(i < N) by omega]
      have hCA_bound : ∀ idx, exactConv n cRev aArr idx < M := by
        intro idx
        have hle := exactConv_le_bound n (k * k) cRev aArr idx (fun u hu v hv => by
          rw [array_getD_eq_getElem cRev 0 (by simp [cRev]; omega),
            array_getD_eq_getElem aArr 0 (by simp [aArr]; omega)]
          simp only [cRev, aArr, Array.getElem_ofFn, hu, hv, ↓reduceIte, true_and]
          have hvle := hcodes_le (n - 1 - u) (by omega)
          have hsq : codes.getD (n - 1 - u) 0 * codes.getD (n - 1 - u) 0 ≤ k * k :=
            Nat.mul_le_mul hvle hvle
          split_ifs <;> omega)
        have : n * (k * k) = n * k * k := by ring
        omega
      have hBB_bound : ∀ idx, exactConv n bRev bArr idx < M := by
        intro idx
        have hle := exactConv_le_bound n (k * k) bRev bArr idx (fun u hu v hv => by
          rw [array_getD_eq_getElem bRev 0 (by simp [bRev]; omega),
            array_getD_eq_getElem bArr 0 (by simp [bArr]; omega)]
          simp only [bRev, bArr, Array.getElem_ofFn, hu, hv, ↓reduceIte]
          exact Nat.mul_le_mul (hcodes_le (n - 1 - u) (by omega)) (hcodes_le v hv))
        have : n * (k * k) = n * k * k := by ring
        omega
      set convCA := (convolveModWithSteps M ω t cRev aArr).1
      set convBB := (convolveModWithSteps M ω t bRev bArr).1
      set forbidden := Array.ofFn (n := n) fun d =>
        if d.val == 0 then false
        else
          convCA.getD (n - 1 + d.val) 0 + convCA.getD (n - 1 - d.val) 0 !=
            2 * convBB.getD (n - 1 + d.val) 0
      -- Characterize `forbidden.getD d false = true` for `0 < d < n`
      have hforb_iff : ∀ d, 0 < d → d < n →
          (forbidden.getD d false = true ↔
            ∃ (i : Nat) (hid : i + d < n) (c1 c2 : Char),
              barcode[i]'(by omega) = some c1 ∧ barcode[i + d]'hid = some c2 ∧ c1 ≠ c2) := by
        intro d hd0 hdn
        rw [array_getD_eq_getElem forbidden false (by simp [forbidden, hdn])]
        simp only [forbidden, Array.getElem_ofFn, beq_false_of_ne (Nat.ne_of_gt hd0),
          Bool.false_eq_true, ↓reduceIte, bne_iff_ne]
        have hCA1 : convCA.getD (n - 1 + d) 0 = exactConv n cRev aArr (n - 1 + d) :=
          convolveModWithSteps_exact M ω t n ht1 hM1 hModd hRoot h2nN cRev aArr
            hcRev_zero ha_zero (n - 1 + d) (by omega) (hCA_bound _)
        have hCA2 : convCA.getD (n - 1 - d) 0 = exactConv n cRev aArr (n - 1 - d) :=
          convolveModWithSteps_exact M ω t n ht1 hM1 hModd hRoot h2nN cRev aArr
            hcRev_zero ha_zero (n - 1 - d) (by omega) (hCA_bound _)
        have hBB1 : convBB.getD (n - 1 + d) 0 = exactConv n bRev bArr (n - 1 + d) :=
          convolveModWithSteps_exact M ω t n ht1 hM1 hModd hRoot h2nN bRev bArr
            hbRev_zero hb_zero (n - 1 + d) (by omega) (hBB_bound _)
        rw [hCA1, hCA2, hBB1,
          exactConv_cRev_aArr_plus codes n N d h2nN hd0 hdn,
          exactConv_cRev_aArr_minus codes n N d h2nN hd0 hdn,
          exactConv_bRev_bArr_plus codes n N d h2nN hd0 hdn,
          ← Finset.sum_add_distrib, Finset.mul_sum]
        rw [ne_comm, ne_eq, Finset.sum_eq_sum_iff_of_le (fun i _ =>
          clifford_pair_le (codes.getD i 0) (codes.getD (i + d) 0))]
        push Not
        constructor
        · rintro ⟨i, hi, hne⟩
          rw [Finset.mem_range] at hi
          have hcond : 0 < codes.getD i 0 ∧ 0 < codes.getD (i + d) 0 ∧
              codes.getD i 0 ≠ codes.getD (i + d) 0 := by
            by_contra hnot
            exact hne ((clifford_pair_eq_iff (codes.getD i 0) (codes.getD (i + d) 0)).mpr hnot)
          have hi_lt : i < barcode.length := by omega
          have hid_lt : i + d < barcode.length := by omega
          cases hbi : barcode[i]'hi_lt with
          | none =>
            have := (hcodes_zero i hi_lt).mpr hbi; omega
          | some c1 =>
            cases hbid : barcode[i + d]'hid_lt with
            | none =>
              have := (hcodes_zero (i + d) hid_lt).mpr hbid; omega
            | some c2 =>
              refine ⟨i, hid_lt, c1, c2, hbi, hbid, ?_⟩
              intro heq
              exact hcond.2.2 ((hcodes_eq i (i + d) hi_lt hid_lt c1 c2 hbi hbid).mpr heq)
        · rintro ⟨i, hid, c1, c2, hbi, hbid, hne⟩
          refine ⟨i, Finset.mem_range.mpr (by omega), ?_⟩
          intro heq
          have hnot := (clifford_pair_eq_iff (codes.getD i 0) (codes.getD (i + d) 0)).mp heq
          have hi0 : 0 < codes.getD i 0 := by
            have hz : codes.getD i 0 ≠ 0 := by
              intro h0; rw [(hcodes_zero i (by omega)).mp h0] at hbi; cases hbi
            omega
          have hid0 : 0 < codes.getD (i + d) 0 := by
            have hz : codes.getD (i + d) 0 ≠ 0 := by
              intro h0; rw [(hcodes_zero (i + d) hid).mp h0] at hbid; cases hbid
            omega
          have hne_code : codes.getD i 0 ≠ codes.getD (i + d) 0 := by
            intro hcode
            exact hne ((hcodes_eq i (i + d) (by omega) hid c1 c2 hbi hbid).mp hcode)
          exact hnot ⟨hi0, hid0, hne_code⟩
      have hfind := findMinPeriodAux_spec forbidden n (by omega) 1 0 (by omega) (by omega)
      set ans := (findMinPeriodAux forbidden n 1 0 (by omega)).1
      obtain ⟨hans1, hansn, hvalid, hmin, _⟩ := hfind
      -- Construct valid witness of length `ans`
      have hwit : ∃ s : List Char, s.length = ans ∧ sequenceWorksForBarcode s barcode := by
        apply exists_sequence_of_no_conflict barcode ans (by omega)
        intro i j hi hj c1 c2 hmod hbi hbj
        by_contra hne
        rcases lt_trichotomy i j with hij | rfl | hji
        · set d := j - i
          have hd0 : 0 < d := by omega
          have hdn : d < n := by omega
          have hdvd : ans ∣ d := by
            have h1 := Nat.div_add_mod i ans
            have h2 := Nat.div_add_mod j ans
            refine ⟨j / ans - i / ans, ?_⟩
            zify [show i ≤ j by omega, show i / ans ≤ j / ans by exact Nat.div_le_div_right (le_of_lt hij)]
            have hdz : (d : Int) = j - i := by dsimp only [d]; omega
            have : (i % ans : Int) = (j % ans : Int) := by exact_mod_cast hmod
            have h1z : (ans : Int) * (i / ans) + (i % ans) = i := by exact_mod_cast h1
            have h2z : (ans : Int) * (j / ans) + (j % ans) = j := by exact_mod_cast h2
            linarith
          obtain ⟨q, hq⟩ := hdvd
          have hq1 : 1 ≤ q := by
            cases q with
            | zero => simp at hq; omega
            | succ _ => omega
          have hfalse := hvalid q hq1 (by rw [mul_comm, ← hq]; exact hdn)
          have htrue : forbidden.getD d false = true :=
            (hforb_iff d hd0 hdn).mpr ⟨i, by omega, c1, c2, hbi, by simpa [d, Nat.add_sub_cancel' (le_of_lt hij)] using hbj, hne⟩
          rw [mul_comm, ← hq, htrue] at hfalse
          cases hfalse
        · rw [hbi] at hbj; exact hne (Option.some.inj hbj)
        · set d := i - j
          have hd0 : 0 < d := by omega
          have hdn : d < n := by omega
          have hdvd : ans ∣ d := by
            have h1 := Nat.div_add_mod i ans
            have h2 := Nat.div_add_mod j ans
            refine ⟨i / ans - j / ans, ?_⟩
            zify [show j ≤ i by omega, show j / ans ≤ i / ans by exact Nat.div_le_div_right (le_of_lt hji)]
            have hdz : (d : Int) = i - j := by dsimp only [d]; omega
            have : (i % ans : Int) = (j % ans : Int) := by exact_mod_cast hmod
            have h1z : (ans : Int) * (i / ans) + (i % ans) = i := by exact_mod_cast h1
            have h2z : (ans : Int) * (j / ans) + (j % ans) = j := by exact_mod_cast h2
            linarith
          obtain ⟨q, hq⟩ := hdvd
          have hq1 : 1 ≤ q := by
            cases q with
            | zero => simp at hq; omega
            | succ _ => omega
          have hfalse := hvalid q hq1 (by rw [mul_comm, ← hq]; exact hdn)
          have htrue : forbidden.getD d false = true :=
            (hforb_iff d hd0 hdn).mpr ⟨j, by omega, c2, c1, hbj, by simpa [d, Nat.add_sub_cancel' (le_of_lt hji)] using hbi, Ne.symm hne⟩
          rw [mul_comm, ← hq, htrue] at hfalse
          cases hfalse
      obtain ⟨s, hslen, hsworks⟩ := hwit
      refine ⟨s, hsworks, hslen.symm, fun cand hcand => ?_⟩
      by_contra hlt
      have hpos := ((gen_sequenceWorks_iff cand barcode).mp hcand).1
      obtain ⟨q, hq1, hqn, hforb_q⟩ := hmin cand.length hpos (by omega)
      have hqpos : 0 < q * cand.length := Nat.mul_pos (by omega) hpos
      obtain ⟨i, hid, c1, c2, hbi, hbid, hne⟩ := (hforb_iff (q * cand.length) hqpos hqn).mp hforb_q
      exact no_sequence_of_conflict_dist barcode cand.length i (q * cand.length) hid c1 c2
        hbi hbid hne (dvd_mul_left cand.length q) ⟨cand, rfl, hcand⟩

/-! #### Part 1 & Part 2 Functional Correctness and Samples -/

private theorem foldl_solvePart1_eq (barcodes : List (List (Option Char))) (a0 s0 : Nat) :
    barcodes.foldl (fun (accAns, accSteps) b =>
      let (ans, st) := solveBarcodeWithSteps b
      (accAns + ans, accSteps + st)) (a0, s0) =
    (a0 + (barcodes.map solveBarcode).sum, s0 + (barcodes.map stepsBarcode).sum) := by
  induction barcodes generalizing a0 s0 with
  | nil => simp
  | cons b rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have h1 := ih (a0 + (solveBarcodeWithSteps b).1) (s0 + (solveBarcodeWithSteps b).2)
    rw [h1]
    ext <;> dsimp only [solveBarcode, stepsBarcode] <;> omega

theorem solvePart1_eq_sum (barcodes : List (List (Option Char))) :
    solvePart1 barcodes = (barcodes.map solveBarcode).sum := by
  unfold solvePart1 solvePart1WithSteps
  rw [foldl_solvePart1_eq]
  simp

theorem stepsPart1_eq_sum (barcodes : List (List (Option Char))) :
    stepsPart1 barcodes = (barcodes.map stepsBarcode).sum := by
  unfold stepsPart1 solvePart1WithSteps
  rw [foldl_solvePart1_eq]
  simp

theorem part1_correct : ∀ xs, (∀ b ∈ xs, b ≠ []) → Day04.specPart1 xs (solvePart1 xs) := by
  intro xs _
  refine ⟨xs.map solveBarcode, solvePart1_eq_sum xs, ?_⟩
  rw [List.forall₂_map_right_iff]
  exact List.forall₂_same.mpr (fun b _ => solveBarcode_correct b)

theorem part2_correct : ∀ xs, (∀ b ∈ xs, b ≠ []) → Day04.specPart2 xs (solvePart2 xs) := by
  intro xs _
  unfold Day04.specPart2 Day04.specPart1
  refine ⟨[solveBarcode xs.flatten], by simp [solvePart2, solvePart2WithSteps, solveBarcode], ?_⟩
  exact List.Forall₂.cons (solveBarcode_correct xs.flatten) List.Forall₂.nil

private theorem minimumForBarcode_unique_gen {barcode : List (Option Char)} {r1 r2 : Nat}
    (h1 : minimumForBarcode barcode r1) (h2 : minimumForBarcode barcode r2) : r1 = r2 := by
  obtain ⟨s1, hs1, rfl, hmin1⟩ := h1
  obtain ⟨s2, hs2, rfl, hmin2⟩ := h2
  exact le_antisymm (hmin1 s2 hs2) (hmin2 s1 hs1)

private theorem specPart1_unique_gen {xs : List (List (Option Char))} {r1 r2 : Nat}
    (h1 : Day04.specPart1 xs r1) (h2 : Day04.specPart1 xs r2) : r1 = r2 := by
  obtain ⟨rs1, rfl, hf1⟩ := h1
  obtain ⟨rs2, rfl, hf2⟩ := h2
  have heq : rs1 = rs2 := by
    induction hf1 generalizing rs2 with
    | nil => cases hf2; rfl
    | cons hb1 _ ih =>
      cases hf2 with
      | cons hb2 hrest2 =>
        rw [minimumForBarcode_unique_gen hb1 hb2, ih _ hrest2]
  rw [heq]

private theorem parse_all_nonempty (input : String) :
    ∀ b ∈ Day04.parse input, b ≠ [] := by
  intro b hb
  unfold Day04.parse at hb
  rw [List.mem_filterMap] at hb
  obtain ⟨line, _, hsome⟩ := hb
  dsimp only at hsome
  by_cases hemp : line.trimAscii.toString.isEmpty = true
  · rw [hemp] at hsome
    simp at hsome
  · have hfalse : line.trimAscii.toString.isEmpty = false := by
      cases h : line.trimAscii.toString.isEmpty <;> simp_all
    rw [hfalse] at hsome
    simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsome
    subst hsome
    intro hnil
    have htl : line.trimAscii.toString.toList = [] := List.map_eq_nil_iff.mp hnil
    have hstr : line.trimAscii.toString = "" := by
      have := congrArg String.ofList htl
      simpa using this
    rw [hstr] at hemp
    exact hemp rfl

theorem part1_sample : solvePart1 (Day04.parse Day04.sampleInputPart1) = 16 := by
  have hgen := part1_correct (Day04.parse Day04.sampleInputPart1) (parse_all_nonempty _)
  have hman := Day04.correctness.part1_correct (Day04.parse Day04.sampleInputPart1) (parse_all_nonempty _)
  rw [specPart1_unique_gen hgen hman, Day04.correctness.part1_sample]

theorem part2_sample : solvePart2 (Day04.parse Day04.sampleInputPart2) = 16 := by
  have hgen := part2_correct (Day04.parse Day04.sampleInputPart2) (parse_all_nonempty _)
  have hman := Day04.correctness.part2_correct (Day04.parse Day04.sampleInputPart2) (parse_all_nonempty _)
  rw [specPart1_unique_gen hgen hman, Day04.correctness.part2_sample]

/-! ### Section 4: Exact Step Bounds & Asymptotic `=O[atTop]` / `=Θ[atTop]` Proofs -/

theorem barcode_steps_upper (b : List (Option Char)) :
    stepsBarcode b ≤ 72 * b.length * (Nat.log2 b.length + 1) := by
  unfold stepsBarcode solveBarcodeWithSteps
  set n := b.length
  by_cases hn1 : n ≤ 1
  · simp only [hn1, ↓reduceIte]
    have : 0 ≤ Nat.log2 n := Nat.zero_le _
    nlinarith
  · simp only [hn1, ↓reduceIte]
    have hn2 : 2 ≤ n := by omega
    rcases hcp : compressBarcode b with ⟨codes, k⟩
    dsimp only
    by_cases hk1 : k ≤ 1
    · simp only [hk1, ↓reduceIte]
      nlinarith
    · simp only [hk1, ↓reduceIte]
      set t := Nat.log2 (2 * n - 1) + 1
      set N := 2 ^ t
      have htb := log2_two_mul_sub_one_bounds n hn2
      obtain ⟨ht1, h2nN, hN4n, _, ht_le⟩ := htb
      have hparams := chooseNTTParams_spec t (n * k * k) ht1
      rcases hpp : chooseNTTParams t (n * k * k) with ⟨M, ω⟩
      rw [hpp] at hparams
      dsimp only at hparams ⊢
      obtain ⟨_, hM1, hModd, hRoot⟩ := hparams
      set aArr := Array.ofFn (n := N) fun i =>
        if i.val < n ∧ 0 < codes.getD i.val 0 then 1 else 0
      set bArr := Array.ofFn (n := N) fun i =>
        if i.val < n then codes.getD i.val 0 else 0
      set cRev := Array.ofFn (n := N) fun i =>
        if i.val < n then let v := codes.getD (n - 1 - i.val) 0; v * v else 0
      set bRev := Array.ofFn (n := N) fun i =>
        if i.val < n then codes.getD (n - 1 - i.val) 0 else 0
      have hs1 : (convolveModWithSteps M ω t cRev aArr).2 = (3 * t + 2) * N := by
        have h := convolveModWithSteps_spec M ω t n ht1 hM1 hModd hRoot h2nN cRev aArr
          (fun i hi => by
            by_cases hiN : i < N
            · rw [array_getD_eq_getElem cRev 0 (by simp [cRev, hiN])]; simp [cRev, show ¬(i < n) by omega]
            · simp [Array.getD, cRev, show ¬(i < N) by omega])
          (fun i hi => by
            by_cases hiN : i < N
            · rw [array_getD_eq_getElem aArr 0 (by simp [aArr, hiN])]; simp [aArr, show ¬(i < n) by omega]
            · simp [Array.getD, aArr, show ¬(i < N) by omega])
        exact h.2.1
      have hs2 : (convolveModWithSteps M ω t bRev bArr).2 = (3 * t + 2) * N := by
        have h := convolveModWithSteps_spec M ω t n ht1 hM1 hModd hRoot h2nN bRev bArr
          (fun i hi => by
            by_cases hiN : i < N
            · rw [array_getD_eq_getElem bRev 0 (by simp [bRev, hiN])]; simp [bRev, show ¬(i < n) by omega]
            · simp [Array.getD, bRev, show ¬(i < N) by omega])
          (fun i hi => by
            by_cases hiN : i < N
            · rw [array_getD_eq_getElem bArr 0 (by simp [bArr, hiN])]; simp [bArr, show ¬(i < n) by omega]
            · simp [Array.getD, bArr, show ¬(i < N) by omega])
        exact h.2.1
      set forbidden := Array.ofFn (n := n) fun d =>
        if d.val == 0 then false
        else
          (convolveModWithSteps M ω t cRev aArr).1.getD (n - 1 + d.val) 0 +
            (convolveModWithSteps M ω t cRev aArr).1.getD (n - 1 - d.val) 0 !=
            2 * (convolveModWithSteps M ω t bRev bArr).1.getD (n - 1 + d.val) 0
      have hsSieve : (findMinPeriodAux forbidden n 1 0 (by omega)).2 ≤ n + n * (Nat.log2 n + 1) := by
        have hf := (findMinPeriodAux_spec forbidden n (by omega) 1 0 (by omega) (by omega)).2.2.2.2
        have hh := harmonic_sum_le n
        omega
      rw [hs1, hs2]
      have hntt_bound : (6 * t + 5) * N ≤ (24 * Nat.log2 n + 68) * n := by
        calc (6 * t + 5) * N
            ≤ (6 * (Nat.log2 n + 2) + 5) * (4 * n) := Nat.mul_le_mul (by omega) (le_of_lt hN4n)
          _ = (24 * Nat.log2 n + 68) * n := by ring
      nlinarith

theorem part1_steps_upper (xs : List (List (Option Char))) :
    stepsPart1 xs ≤ 72 * totalLen xs * (Nat.log2 (totalLen xs) + 1) := by
  rw [stepsPart1_eq_sum]
  set N := totalLen xs
  have hsum : ∀ l : List (List (Option Char)),
      (∀ b ∈ l, b.length ≤ N) →
      (l.map stepsBarcode).sum ≤ 72 * (l.map List.length).sum * (Nat.log2 N + 1) := by
    intro l hl
    induction l with
    | nil => simp
    | cons b rest ih =>
      simp only [List.map_cons, List.sum_cons]
      have hb_le : b.length ≤ N := hl b (List.mem_cons_self ..)
      have hb_st := barcode_steps_upper b
      have hlog_le : Nat.log2 b.length ≤ Nat.log2 N := nat_log2_mono hb_le
      have hb_bound : stepsBarcode b ≤ 72 * b.length * (Nat.log2 N + 1) := by
        calc stepsBarcode b ≤ 72 * b.length * (Nat.log2 b.length + 1) := hb_st
          _ ≤ 72 * b.length * (Nat.log2 N + 1) :=
            Nat.mul_le_mul_left _ (by omega)
      have hrest := ih (fun b' hb' => hl b' (List.mem_cons_of_mem _ hb'))
      nlinarith
  exact hsum xs (fun b hb => List.le_sum_of_mem (List.mem_map.mpr ⟨b, hb, rfl⟩))

theorem part2_steps_upper (xs : List (List (Option Char))) :
    stepsPart2 xs ≤ 72 * totalLen xs * (Nat.log2 (totalLen xs) + 1) := by
  have hlen : xs.flatten.length = totalLen xs := by
    unfold totalLen
    exact List.length_flatten
  have h := barcode_steps_upper xs.flatten
  rw [hlen] at h
  exact h

/-! #### Worst-Case Lower-Bound Family (`worstBarcode`) -/

private theorem worstBarcode_length (n : Nat) : (worstBarcode n).length = n := by
  cases n with
  | zero => rfl
  | succ m => simp [worstBarcode]

private theorem worstBarcode_ne_nil (n : Nat) (hn : 1 ≤ n) : worstBarcode n ≠ [] := by
  cases n with
  | zero => omega
  | succ m => simp [worstBarcode]

private theorem compressBarcodeAux_replicate_known (c : Char) (id : Nat)
    (mp : Std.HashMap Char Nat) (hget : mp[c]? = some id) (k : Nat) :
    ∀ (m : Nat) (acc : Array Nat),
      (compressBarcodeAux (List.replicate m (some c)) mp k acc).2 = k
  | 0, acc => rfl
  | m + 1, acc => by
    simp only [List.replicate_succ, compressBarcodeAux, hget]
    exact compressBarcodeAux_replicate_known c id mp hget k m (acc.push id)

private theorem compressBarcode_worstBarcode_k (n : Nat) (hn : 2 ≤ n) :
    (compressBarcode (worstBarcode n)).2 = 2 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  unfold worstBarcode compressBarcode
  simp only [List.replicate_succ, compressBarcodeAux]
  have h1 : (∅ : Std.HashMap Char Nat)['a']? = none := by simp
  rw [h1]
  dsimp only
  have h2 : ((∅ : Std.HashMap Char Nat).insert 'a' 1)['b']? = none := by
    rw [Std.HashMap.getElem?_insert]
    simp
  rw [h2]
  dsimp only
  have h3 : (((∅ : Std.HashMap Char Nat).insert 'a' 1).insert 'b' 2)['b']? = some 2 := by
    rw [Std.HashMap.getElem?_insert]
    simp
  exact compressBarcodeAux_replicate_known 'b' 2 _ h3 2 m _

private theorem worstBarcode_steps_lower (n : Nat) (hn : 2 ≤ n) :
    12 * n * (Nat.log2 n + 1) ≤ stepsBarcode (worstBarcode n) := by
  unfold stepsBarcode solveBarcodeWithSteps
  have hlen : (worstBarcode n).length = n := worstBarcode_length n
  rw [hlen]
  have hn1 : ¬(n ≤ 1) := by omega
  simp only [hn1, ↓reduceIte]
  have hk2 : (compressBarcode (worstBarcode n)).2 = 2 := compressBarcode_worstBarcode_k n hn
  rcases hcp : compressBarcode (worstBarcode n) with ⟨codes, k⟩
  rw [hcp] at hk2
  dsimp only at hk2 ⊢
  subst hk2
  simp only [show ¬(2 ≤ 1) by omega, ↓reduceIte]
  set t := Nat.log2 (2 * n - 1) + 1
  set N := 2 ^ t
  have htb := log2_two_mul_sub_one_bounds n hn
  obtain ⟨ht1, h2nN, _, ht_ge, _⟩ := htb
  have hparams := chooseNTTParams_spec t (n * 2 * 2) ht1
  rcases hpp : chooseNTTParams t (n * 2 * 2) with ⟨M, ω⟩
  rw [hpp] at hparams
  dsimp only at hparams ⊢
  obtain ⟨_, hM1, hModd, hRoot⟩ := hparams
  set aArr := Array.ofFn (n := N) fun i =>
    if i.val < n ∧ 0 < codes.getD i.val 0 then 1 else 0
  set bArr := Array.ofFn (n := N) fun i =>
    if i.val < n then codes.getD i.val 0 else 0
  set cRev := Array.ofFn (n := N) fun i =>
    if i.val < n then let v := codes.getD (n - 1 - i.val) 0; v * v else 0
  set bRev := Array.ofFn (n := N) fun i =>
    if i.val < n then codes.getD (n - 1 - i.val) 0 else 0
  have hs1 : (convolveModWithSteps M ω t cRev aArr).2 = (3 * t + 2) * N := by
    exact (convolveModWithSteps_spec M ω t n ht1 hM1 hModd hRoot h2nN cRev aArr
      (fun i hi => by
        by_cases hiN : i < N
        · rw [array_getD_eq_getElem cRev 0 (by simp [cRev, hiN])]; simp [cRev, show ¬(i < n) by omega]
        · simp [Array.getD, cRev, show ¬(i < N) by omega])
      (fun i hi => by
        by_cases hiN : i < N
        · rw [array_getD_eq_getElem aArr 0 (by simp [aArr, hiN])]; simp [aArr, show ¬(i < n) by omega]
        · simp [Array.getD, aArr, show ¬(i < N) by omega])).2.1
  have hs2 : (convolveModWithSteps M ω t bRev bArr).2 = (3 * t + 2) * N := by
    exact (convolveModWithSteps_spec M ω t n ht1 hM1 hModd hRoot h2nN bRev bArr
      (fun i hi => by
        by_cases hiN : i < N
        · rw [array_getD_eq_getElem bRev 0 (by simp [bRev, hiN])]; simp [bRev, show ¬(i < n) by omega]
        · simp [Array.getD, bRev, show ¬(i < N) by omega])
      (fun i hi => by
        by_cases hiN : i < N
        · rw [array_getD_eq_getElem bArr 0 (by simp [bArr, hiN])]; simp [bArr, show ¬(i < n) by omega]
        · simp [Array.getD, bArr, show ¬(i < N) by omega])).2.1
  rw [hs1, hs2]
  have h1 : 12 * n * (Nat.log2 n + 1) ≤ 6 * t * N := by
    calc 12 * n * (Nat.log2 n + 1)
        = 6 * (Nat.log2 n + 1) * (2 * n) := by ring
      _ ≤ 6 * t * N := Nat.mul_le_mul (by omega) h2nN
  nlinarith

/-! #### Asymptotic `=O[atTop]` and `=Θ[atTop]` Bounds for Part 1 and Part 2 -/

private theorem log2_le_real_log_bound (n : Nat) (hn : 2 ≤ n) :
    ((Nat.log2 n + 1 : Nat) : ℝ) ≤ 4 * Real.log (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h2_le_n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpow_le : (2 : ℝ) ^ Nat.log2 n ≤ (n : ℝ) := by
    exact_mod_cast Nat.log2_self_le (by omega : n ≠ 0)
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ Nat.log2 n := by positivity
  have hlog1 : (Nat.log2 n : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
    have h := Real.log_le_log hpow_pos hpow_le
    rwa [Real.log_pow] at h
  have hlog2 : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) h2_le_n
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hsum : ((Nat.log2 n + 1 : Nat) : ℝ) * Real.log 2 ≤ 2 * Real.log (n : ℝ) := by
    push_cast
    linarith
  have hnonneg : (0 : ℝ) ≤ ((Nat.log2 n + 1 : Nat) : ℝ) := by positivity
  nlinarith

private theorem real_log_le_log2_succ (n : Nat) (hn : 2 ≤ n) :
    Real.log (n : ℝ) ≤ ((Nat.log2 n + 1 : Nat) : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlt : (n : ℝ) ≤ (2 : ℝ) ^ (Nat.log2 n + 1) := by
    have := (Nat.log2_lt (by omega : n ≠ 0)).mp (Nat.lt_succ_self _)
    exact_mod_cast le_of_lt this
  have hlog : Real.log (n : ℝ) ≤ ((Nat.log2 n + 1 : Nat) : ℝ) * Real.log 2 := by
    have h := Real.log_le_log hn_pos hlt
    rwa [Real.log_pow] at h
  have hlog2_lt : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hnonneg : (0 : ℝ) ≤ ((Nat.log2 n + 1 : Nat) : ℝ) := by positivity
  nlinarith

private theorem nonempty_inputs_of_len (n : Nat) :
    ∃ xs : List (List (Option Char)), totalLen xs = n ∧ ∀ b ∈ xs, b ≠ [] := by
  cases n with
  | zero => exact ⟨[], by simp [totalLen], by simp⟩
  | succ m =>
    exact ⟨[worstBarcode (m + 1)],
      by simp [totalLen, worstBarcode_length],
      fun b hb => by
        simp only [List.mem_singleton] at hb
        subst hb
        exact worstBarcode_ne_nil (m + 1) (by omega)⟩

private theorem maxStepsPart1_nonneg (n : Nat) : 0 ≤ maxStepsPart1 n := by
  unfold maxStepsPart1
  obtain ⟨xs, hlen, hne⟩ := nonempty_inputs_of_len n
  have hbdd : BddAbove { (stepsPart1 xs : ℝ) |
      (xs : List (List (Option Char))) (_ : totalLen xs = n) (_ : ∀ b ∈ xs, b ≠ []) } := by
    refine ⟨(72 * n * (Nat.log2 n + 1) : Nat), ?_⟩
    rintro x ⟨ys, hylen, _, rfl⟩
    have h := part1_steps_upper ys
    rw [hylen] at h
    exact_mod_cast h
  exact le_trans (Nat.cast_nonneg _) (le_csSup hbdd ⟨xs, hlen, hne, rfl⟩)

private theorem maxStepsPart2_nonneg (n : Nat) : 0 ≤ maxStepsPart2 n := by
  unfold maxStepsPart2
  obtain ⟨xs, hlen, hne⟩ := nonempty_inputs_of_len n
  have hbdd : BddAbove { (stepsPart2 xs : ℝ) |
      (xs : List (List (Option Char))) (_ : totalLen xs = n) (_ : ∀ b ∈ xs, b ≠ []) } := by
    refine ⟨(72 * n * (Nat.log2 n + 1) : Nat), ?_⟩
    rintro x ⟨ys, hylen, _, rfl⟩
    have h := part2_steps_upper ys
    rw [hylen] at h
    exact_mod_cast h
  exact le_trans (Nat.cast_nonneg _) (le_csSup hbdd ⟨xs, hlen, hne, rfl⟩)

private theorem maxStepsPart1_le (n : Nat) :
    maxStepsPart1 n ≤ (72 * n * (Nat.log2 n + 1) : Nat) := by
  unfold maxStepsPart1
  obtain ⟨xs, hlen, hne⟩ := nonempty_inputs_of_len n
  have hnonempty : Set.Nonempty { (stepsPart1 xs : ℝ) |
      (xs : List (List (Option Char))) (_ : totalLen xs = n) (_ : ∀ b ∈ xs, b ≠ []) } :=
    ⟨(stepsPart1 xs : ℝ), ⟨xs, hlen, hne, rfl⟩⟩
  apply csSup_le hnonempty
  rintro x ⟨ys, hylen, _, rfl⟩
  have h := part1_steps_upper ys
  rw [hylen] at h
  exact_mod_cast h

private theorem maxStepsPart2_le (n : Nat) :
    maxStepsPart2 n ≤ (72 * n * (Nat.log2 n + 1) : Nat) := by
  unfold maxStepsPart2
  obtain ⟨xs, hlen, hne⟩ := nonempty_inputs_of_len n
  have hnonempty : Set.Nonempty { (stepsPart2 xs : ℝ) |
      (xs : List (List (Option Char))) (_ : totalLen xs = n) (_ : ∀ b ∈ xs, b ≠ []) } :=
    ⟨(stepsPart2 xs : ℝ), ⟨xs, hlen, hne, rfl⟩⟩
  apply csSup_le hnonempty
  rintro x ⟨ys, hylen, _, rfl⟩
  have h := part2_steps_upper ys
  rw [hylen] at h
  exact_mod_cast h

private theorem maxStepsPart1_ge_worst (n : Nat) (hn : 2 ≤ n) :
    ((12 * n * (Nat.log2 n + 1) : Nat) : ℝ) ≤ maxStepsPart1 n := by
  unfold maxStepsPart1
  have hbdd : BddAbove { (stepsPart1 xs : ℝ) |
      (xs : List (List (Option Char))) (_ : totalLen xs = n) (_ : ∀ b ∈ xs, b ≠ []) } := by
    refine ⟨(72 * n * (Nat.log2 n + 1) : Nat), ?_⟩
    rintro x ⟨ys, hylen, _, rfl⟩
    have h := part1_steps_upper ys
    rw [hylen] at h
    exact_mod_cast h
  have hmem : (stepsPart1 [worstBarcode n] : ℝ) ∈ { (stepsPart1 xs : ℝ) |
      (xs : List (List (Option Char))) (_ : totalLen xs = n) (_ : ∀ b ∈ xs, b ≠ []) } :=
    ⟨[worstBarcode n], by simp [totalLen, worstBarcode_length],
      fun b hb => by simp only [List.mem_singleton] at hb; subst hb; exact worstBarcode_ne_nil n (by omega),
      rfl⟩
  have hlow : 12 * n * (Nat.log2 n + 1) ≤ stepsPart1 [worstBarcode n] := by
    rw [stepsPart1_eq_sum]
    simpa using worstBarcode_steps_lower n hn
  exact le_trans (by exact_mod_cast hlow) (le_csSup hbdd hmem)

private theorem maxStepsPart2_ge_worst (n : Nat) (hn : 2 ≤ n) :
    ((12 * n * (Nat.log2 n + 1) : Nat) : ℝ) ≤ maxStepsPart2 n := by
  unfold maxStepsPart2
  have hbdd : BddAbove { (stepsPart2 xs : ℝ) |
      (xs : List (List (Option Char))) (_ : totalLen xs = n) (_ : ∀ b ∈ xs, b ≠ []) } := by
    refine ⟨(72 * n * (Nat.log2 n + 1) : Nat), ?_⟩
    rintro x ⟨ys, hylen, _, rfl⟩
    have h := part2_steps_upper ys
    rw [hylen] at h
    exact_mod_cast h
  have hmem : (stepsPart2 [worstBarcode n] : ℝ) ∈ { (stepsPart2 xs : ℝ) |
      (xs : List (List (Option Char))) (_ : totalLen xs = n) (_ : ∀ b ∈ xs, b ≠ []) } :=
    ⟨[worstBarcode n], by simp [totalLen, worstBarcode_length],
      fun b hb => by simp only [List.mem_singleton] at hb; subst hb; exact worstBarcode_ne_nil n (by omega),
      rfl⟩
  have hlow : 12 * n * (Nat.log2 n + 1) ≤ stepsPart2 [worstBarcode n] := by
    unfold stepsPart2 solvePart2WithSteps
    simpa [stepsBarcode] using worstBarcode_steps_lower n hn
  exact le_trans (by exact_mod_cast hlow) (le_csSup hbdd hmem)

theorem part1_steps_isBigO :
    maxStepsPart1 =O[atTop] (fun n : Nat => (n : ℝ) * Real.log n) := by
  refine IsBigO.of_bound 288 (Filter.eventually_atTop.mpr ⟨2, fun n hn => ?_⟩)
  have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  rw [Real.norm_of_nonneg (maxStepsPart1_nonneg n),
    Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg n) hlog_nonneg)]
  have h1 := maxStepsPart1_le n
  have h2 := log2_le_real_log_bound n hn
  have hcast : ((72 * n * (Nat.log2 n + 1) : Nat) : ℝ) =
      72 * (n : ℝ) * ((Nat.log2 n + 1 : Nat) : ℝ) := by push_cast; ring
  rw [hcast] at h1
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

theorem part1_steps_isTheta :
    maxStepsPart1 =Θ[atTop] (fun n : Nat => (n : ℝ) * Real.log n) := by
  refine ⟨part1_steps_isBigO, ?_⟩
  refine IsBigO.of_bound (1 / 12) (Filter.eventually_atTop.mpr ⟨2, fun n hn => ?_⟩)
  have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg n) hlog_nonneg),
    Real.norm_of_nonneg (maxStepsPart1_nonneg n)]
  have h1 := maxStepsPart1_ge_worst n hn
  have h2 := real_log_le_log2_succ n hn
  have hcast : ((12 * n * (Nat.log2 n + 1) : Nat) : ℝ) =
      12 * (n : ℝ) * ((Nat.log2 n + 1 : Nat) : ℝ) := by push_cast; ring
  rw [hcast] at h1
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

theorem part2_steps_isBigO :
    maxStepsPart2 =O[atTop] (fun n : Nat => (n : ℝ) * Real.log n) := by
  refine IsBigO.of_bound 288 (Filter.eventually_atTop.mpr ⟨2, fun n hn => ?_⟩)
  have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  rw [Real.norm_of_nonneg (maxStepsPart2_nonneg n),
    Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg n) hlog_nonneg)]
  have h1 := maxStepsPart2_le n
  have h2 := log2_le_real_log_bound n hn
  have hcast : ((72 * n * (Nat.log2 n + 1) : Nat) : ℝ) =
      72 * (n : ℝ) * ((Nat.log2 n + 1 : Nat) : ℝ) := by push_cast; ring
  rw [hcast] at h1
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

theorem part2_steps_isTheta :
    maxStepsPart2 =Θ[atTop] (fun n : Nat => (n : ℝ) * Real.log n) := by
  refine ⟨part2_steps_isBigO, ?_⟩
  refine IsBigO.of_bound (1 / 12) (Filter.eventually_atTop.mpr ⟨2, fun n hn => ?_⟩)
  have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg n) hlog_nonneg),
    Real.norm_of_nonneg (maxStepsPart2_nonneg n)]
  have h1 := maxStepsPart2_ge_worst n hn
  have h2 := real_log_le_log2_succ n hn
  have hcast : ((12 * n * (Nat.log2 n + 1) : Nat) : ℝ) =
      12 * (n : ℝ) * ((Nat.log2 n + 1 : Nat) : ℝ) := by push_cast; ring
  rw [hcast] at h1
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

/-! ### Top-Level Correctness & Optimality Bundle -/

theorem correctness : Correctness where
  part1_correct := Gen.part1_correct
  part2_correct := Gen.part2_correct
  part1_sample := Gen.part1_sample
  part2_sample := Gen.part2_sample
  barcode_steps_upper := Gen.barcode_steps_upper
  part1_steps_upper := Gen.part1_steps_upper
  part2_steps_upper := Gen.part2_steps_upper
  part1_steps_isBigO := Gen.part1_steps_isBigO
  part1_steps_isTheta := Gen.part1_steps_isTheta
  part2_steps_isBigO := Gen.part2_steps_isBigO
  part2_steps_isTheta := Gen.part2_steps_isTheta

end AdventOfCode2026.Day04.Gen
