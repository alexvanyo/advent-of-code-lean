import AdventOfCode2026.Day04.Solution
import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ZMod.Defs

/-!
# Day 04 — Runtime-Optimal Solutions (`GenSolution`)

Optimal $O(n \log n)$ (tight $\Theta(n \log n)$) solutions for Day 04 using the exact
specifications from `AdventOfCode2026.Day04.Solution` (`specPart1`, `specPart2`,
`sampleInputPart1`, `sampleInputPart2`).

## Algorithm Overview

A positive integer $p \ge 1$ is a valid strong period of a partial word (barcode with `?`
wildcards) $b[0..n-1]$ if and only if no two non-wildcard positions $i < j$ with
$b[i] \ne b[j]$ satisfy $p \mid (j - i)$.

Rather than checking every period $p \in \{1, \dots, n\}$ in $O(n)$ each ($O(n^2)$ total,
or $O(n^3)$ on linked lists), we:

1. **Alphabet compression ($O(n)$)**: map each distinct non-wildcard character in $b$ to a
   dense integer ID $v_i \in \{1, \dots, k\}$ ($k \le n$), with $v_i = 0$ for wildcards.
   If $n \le 1$ or $k \le 1$, return `1` immediately.
2. **Conflict-distance convolution ($O(n \log n)$, independent of $|\Sigma|$)**:
   Using the Clifford–Clifford identity, for every distance $1 \le d < n$,
   $$S(d) = \sum_{i=0}^{n-1-d} a_i a_{i+d} (v_i - v_{i+d})^2
          = (C^R * A)[n-1+d] + (C^R * A)[n-1-d] - 2(B^R * B)[n-1+d],$$
   where $A[i] = \mathbf{1}[v_i > 0]$, $B[i] = v_i$, and $C[i] = v_i^2$.
   Since every summand is non-negative, $d$ is a forbidden distance iff $S(d) > 0$, i.e.
   $(C^R * A)[n-1+d] + (C^R * A)[n-1-d] \ne 2(B^R * B)[n-1+d]$.
   Both convolutions are computed exactly via radix-2 Cooley–Tukey NTT over an odd modulus
   $M > n k^2$ with a principal $2^t$-th root of unity ($\omega^{2^{t-1}} \equiv -1 \pmod M$):
   - fast prime $998244353 = 119 \cdot 2^{23} + 1$ when $t \le 23$ and $n k^2 < 998244353$,
   - 64-bit prime $4179340454199820289 = 29 \cdot 2^{57} + 1$ when $t \le 57$ and $n k^2 < 29 \cdot 2^{57} + 1$,
   - general Fermat ring $\mathbb{Z}/(2^K + 1)\mathbb{Z}$ for arbitrarily large inputs.
3. **Harmonic multiple sieve ($O(n \log n)$)**:
   Scan $p = 1, 2, \dots, n$ and check multiples $p, 2p, 3p, \dots < n$ in the forbidden
   distance table, returning the first $p$ with no forbidden multiple. Total sieve checks
   are bounded by $\sum_{p=1}^{n} \lfloor (n-1)/p \rfloor \le n (\lfloor \log_2 n \rfloor + 1)$.

Both **Part 1** (sum over barcodes) and **Part 2** (flattened barcode) run in
$\Theta(N \log N)$ operations where $N = \sum_{b \in \text{barcodes}} |b|$.
-/

namespace AdventOfCode2026.Day04.Gen

open AdventOfCode2026.Day04
open Asymptotics Filter

/-! ### Exact Modular Exponentiation & Generic Radix-2 NTT -/

/-- Binary modular exponentiation `base ^ exp % M` (`0` if `M = 0`). -/
def powMod (base exp M : Nat) : Nat :=
  if M == 0 then 0
  else go (base % M) exp 1
where
  go (b e acc : Nat) : Nat :=
    if h : e = 0 then acc % M
    else
      let acc' := if e % 2 == 1 then (acc * b) % M else acc
      go ((b * b) % M) (e / 2) acc'
  termination_by e

/-- Fast 30-bit NTT prime `119 * 2^23 + 1`. -/
def nttPrime1 : Nat := 998244353

/-- Fast 62-bit NTT prime `29 * 2^57 + 1`. -/
def nttPrime2 : Nat := 4179340454199820289

/--
Choose an odd modulus `M > bound` and an element `ω` such that `ω^(2^(t-1)) ≡ -1 (mod M)`.
Uses fast fixed NTT primes for all realistic sizes and falls back to the Fermat ring
`ZMod (2^K + 1)` so exactness holds unconditionally for all `t ≥ 1` and all `bound : Nat`.
-/
def chooseNTTParams (t bound : Nat) : Nat × Nat :=
  if t ≤ 23 ∧ bound < nttPrime1 then
    (nttPrime1, powMod 3 (119 * 2 ^ (23 - t)) nttPrime1)
  else if t ≤ 57 ∧ bound < nttPrime2 then
    (nttPrime2, powMod 3 (29 * 2 ^ (57 - t)) nttPrime2)
  else
    let half := 2 ^ (t - 1)
    let minBits := Nat.log2 bound + 1
    let s := minBits / half + 1
    let K := s * half
    (2 ^ K + 1, 2 ^ s)

/--
Single-pass Cooley–Tukey butterfly combiner: computes
- `lo[j] = (fe[j] + ω^j * fo[j]) % M`
- `hi[j] = (fe[j] - ω^j * fo[j]) % M`
for `j = 0, ..., half - 1` using one modular multiplication per index.
-/
def combineButterflies (M ω half : Nat) (fe fo : Array Nat)
    (j w : Nat) (lo hi : Array Nat) : Array Nat :=
  if _h : j < half then
    let u := fe.getD j 0 % M
    let v := (w * (fo.getD j 0 % M)) % M
    let lo' := lo.push ((u + v) % M)
    let hi' := hi.push ((u + M - v) % M)
    combineButterflies M ω half fe fo (j + 1) ((w * ω) % M) lo' hi'
  else
    lo ++ hi
termination_by half - j

/--
Step-counted radix-2 Cooley–Tukey NTT of length `2^t` modulo `M` with root `ω`.
Returns `(transformedArray, workSteps)` where `workSteps = t * 2^t`.
-/
def nttAux (M ω : Nat) : (t : Nat) → Array Nat → Array Nat × Nat
  | 0, a => (#[a.getD 0 0 % M], 0)
  | t + 1, a =>
    let half := 2 ^ t
    let even := Array.ofFn (n := half) fun i => a.getD (2 * i.val) 0
    let odd := Array.ofFn (n := half) fun i => a.getD (2 * i.val + 1) 0
    let ω2 := (ω * ω) % M
    let (fe, se) := nttAux M ω2 t even
    let (fo, so) := nttAux M ω2 t odd
    let combined := combineButterflies M ω half fe fo 0 (1 % M)
      (Array.mkEmpty half) (Array.mkEmpty half)
    (combined, se + so + 2 * half)

/--
Step-counted exact cyclic convolution of length `N = 2^t` modulo odd `M` with root `ω`.
Returns `(convArray, workSteps)` where `workSteps = (3 * t + 2) * 2^t`.
-/
def convolveModWithSteps (M ω t : Nat) (a b : Array Nat) : Array Nat × Nat :=
  let N := 2 ^ t
  let (fa, sa) := nttAux M ω t a
  let (fb, sb) := nttAux M ω t b
  let prod := Array.ofFn (n := N) fun i => (fa.getD i.val 0 * fb.getD i.val 0) % M
  let ωInv := powMod ω (N - 1) M
  let (convRaw, sc) := nttAux M ωInv t prod
  let inv2 := (M + 1) / 2
  let invN := powMod inv2 t M
  let res := Array.ofFn (n := N) fun i => (convRaw.getD i.val 0 * invN) % M
  (res, sa + sb + N + sc + N)

/-! ### Alphabet Compression & Harmonic Multiple Sieve -/

/-- Compress non-wildcard characters in `barcode` to dense IDs `1 .. k` (`0` for `none`). -/
def compressBarcodeAux :
    List (Option Char) → Std.HashMap Char Nat → Nat → Array Nat → Array Nat × Nat
  | [], _, k, acc => (acc, k)
  | none :: rest, mp, k, acc => compressBarcodeAux rest mp k (acc.push 0)
  | some c :: rest, mp, k, acc =>
    match mp[c]? with
    | some id => compressBarcodeAux rest mp k (acc.push id)
    | none =>
      let id := k + 1
      compressBarcodeAux rest (mp.insert c id) id (acc.push id)

def compressBarcode (barcode : List (Option Char)) : Array Nat × Nat :=
  compressBarcodeAux barcode ∅ 0 (Array.mkEmpty barcode.length)

/--
Check whether any multiple `m = p, 2p, 3p, ... < n` is marked forbidden.
Returns `(isValidPeriod, updatedSteps)`.
-/
def checkMultiplesAux (forbidden : Array Bool) (n p m st : Nat) (hp : 0 < p) : Bool × Nat :=
  if _h : m < n then
    if forbidden.getD m false then
      (false, st + 1)
    else
      checkMultiplesAux forbidden n p (m + p) (st + 1) hp
  else
    (true, st)
termination_by n - m

/--
Scan candidate periods `p, p+1, ..., n` and return the smallest valid period together with
accumulated sieve steps.
-/
def findMinPeriodAux (forbidden : Array Bool) (n p st : Nat) (hp : 0 < p) : Nat × Nat :=
  if _h : p < n then
    let (ok, st') := checkMultiplesAux forbidden n p p (st + 1) hp
    if ok then
      (p, st')
    else
      findMinPeriodAux forbidden n (p + 1) st' (by omega)
  else
    (n, st + 1)
termination_by n - p

/-! ### Top-Level Solvers (Single Barcode, Part 1, Part 2) -/

/--
Step-counted $O(n \log n)$ solver for a single barcode returning `(minPeriod, totalSteps)`.
Counts every phase: alphabet compression (`n`), polynomial setup (`N`), both NTT
convolutions (`(6*t + 4) * N`), forbidden-distance scan (`n`), and harmonic sieve
(`≤ n * (Nat.log2 n + 2)`).
-/
def solveBarcodeWithSteps (barcode : List (Option Char)) : Nat × Nat :=
  let n := barcode.length
  if n ≤ 1 then
    (1, n)
  else
    let (codes, k) := compressBarcode barcode
    if k ≤ 1 then
      (1, n)
    else
      let t := Nat.log2 (2 * n - 1) + 1
      let N := 2 ^ t
      let aArr := Array.ofFn (n := N) fun i =>
        if i.val < n ∧ 0 < codes.getD i.val 0 then 1 else 0
      let bArr := Array.ofFn (n := N) fun i =>
        if i.val < n then codes.getD i.val 0 else 0
      let cRev := Array.ofFn (n := N) fun i =>
        if i.val < n then
          let v := codes.getD (n - 1 - i.val) 0
          v * v
        else 0
      let bRev := Array.ofFn (n := N) fun i =>
        if i.val < n then codes.getD (n - 1 - i.val) 0 else 0
      let (M, ω) := chooseNTTParams t (n * k * k)
      let (convCA, s1) := convolveModWithSteps M ω t cRev aArr
      let (convBB, s2) := convolveModWithSteps M ω t bRev bArr
      let forbidden := Array.ofFn (n := n) fun d =>
        if d.val == 0 then false
        else
          convCA.getD (n - 1 + d.val) 0 + convCA.getD (n - 1 - d.val) 0 !=
            2 * convBB.getD (n - 1 + d.val) 0
      let (ans, sSieve) := findMinPeriodAux forbidden n 1 0 (by omega)
      (ans, n + N + s1 + s2 + n + sSieve)

def solveBarcode (barcode : List (Option Char)) : Nat :=
  (solveBarcodeWithSteps barcode).1

def stepsBarcode (barcode : List (Option Char)) : Nat :=
  (solveBarcodeWithSteps barcode).2

/-- Step-counted $O(N \log N)$ solver for Part 1 returning `(sumMinPeriods, totalSteps)`. -/
def solvePart1WithSteps (barcodes : List (List (Option Char))) : Nat × Nat :=
  barcodes.foldl (fun (accAns, accSteps) b =>
    let (ans, st) := solveBarcodeWithSteps b
    (accAns + ans, accSteps + st)
  ) (0, 0)

def solvePart1 (barcodes : List (List (Option Char))) : Nat :=
  (solvePart1WithSteps barcodes).1

def stepsPart1 (barcodes : List (List (Option Char))) : Nat :=
  (solvePart1WithSteps barcodes).2

/-- Step-counted $O(N \log N)$ solver for Part 2 returning `(minPeriod, totalSteps)`. -/
def solvePart2WithSteps (barcodes : List (List (Option Char))) : Nat × Nat :=
  solveBarcodeWithSteps barcodes.flatten

def solvePart2 (barcodes : List (List (Option Char))) : Nat :=
  (solvePart2WithSteps barcodes).1

def stepsPart2 (barcodes : List (List (Option Char))) : Nat :=
  (solvePart2WithSteps barcodes).2

def part1 (input : String) : String :=
  toString (solvePart1 (Day04.parse input))

def part2 (input : String) : String :=
  toString (solvePart2 (Day04.parse input))

/-! ### Input Size, Worst-Case Family & Asymptotic Measures -/

/-- Total character length across all barcodes (`= barcodes.flatten.length`). -/
def totalLen (barcodes : List (List (Option Char))) : Nat :=
  (barcodes.map List.length).sum

/--
Worst-case barcode of length `n`: `a b b ... b` (minimum period `n`, triggers the full
NTT + harmonic sieve pipeline for all `n ≥ 2`).
-/
def worstBarcode (n : Nat) : List (Option Char) :=
  match n with
  | 0 => []
  | m + 1 => some 'a' :: List.replicate m (some 'b')

/-- Worst-case total work of `solvePart1` over non-empty barcode lists of total length `n`. -/
noncomputable def maxStepsPart1 (n : Nat) : ℝ :=
  sSup { (stepsPart1 xs : ℝ) |
    (xs : List (List (Option Char))) (_ : totalLen xs = n) (_ : ∀ b ∈ xs, b ≠ []) }

/-- Worst-case total work of `solvePart2` over non-empty barcode lists of total length `n`. -/
noncomputable def maxStepsPart2 (n : Nat) : ℝ :=
  sSup { (stepsPart2 xs : ℝ) |
    (xs : List (List (Option Char))) (_ : totalLen xs = n) (_ : ∀ b ∈ xs, b ≠ []) }

/--
Correctness and $O(n \log n)$ / $\Theta(n \log n)$ runtime specification for `Day04.Gen`,
proved in `AdventOfCode2026/Day04/GenProof.lean`.
-/
structure Correctness : Prop where
  /-- Functional correctness for Part 1 against `Day04.specPart1`. -/
  part1_correct : ∀ xs, (∀ b ∈ xs, b ≠ []) → Day04.specPart1 xs (solvePart1 xs)
  /-- Functional correctness for Part 2 against `Day04.specPart2`. -/
  part2_correct : ∀ xs, (∀ b ∈ xs, b ≠ []) → Day04.specPart2 xs (solvePart2 xs)
  /-- Sample test for Part 1 using `Day04.sampleInputPart1`. -/
  part1_sample : solvePart1 (Day04.parse Day04.sampleInputPart1) = 16
  /-- Sample test for Part 2 using `Day04.sampleInputPart2`. -/
  part2_sample : solvePart2 (Day04.parse Day04.sampleInputPart2) = 16
  /-- Exact single-barcode upper bound: `stepsBarcode b ≤ 72 * n * (Nat.log2 n + 1)`. -/
  barcode_steps_upper : ∀ b : List (Option Char),
    stepsBarcode b ≤ 72 * b.length * (Nat.log2 b.length + 1)
  /-- Part 1 exact upper bound: `stepsPart1 xs ≤ 72 * N * (Nat.log2 N + 1)`. -/
  part1_steps_upper : ∀ xs : List (List (Option Char)),
    stepsPart1 xs ≤ 72 * totalLen xs * (Nat.log2 (totalLen xs) + 1)
  /-- Part 2 exact upper bound: `stepsPart2 xs ≤ 72 * N * (Nat.log2 N + 1)`. -/
  part2_steps_upper : ∀ xs : List (List (Option Char)),
    stepsPart2 xs ≤ 72 * totalLen xs * (Nat.log2 (totalLen xs) + 1)
  /-- Part 1 asymptotic upper bound: worst-case work is `O(n log n)`. -/
  part1_steps_isBigO : maxStepsPart1 =O[atTop] (fun n : Nat => (n : ℝ) * Real.log n)
  /-- Part 1 tight asymptotic runtime: worst-case work is `Θ(n log n)`. -/
  part1_steps_isTheta : maxStepsPart1 =Θ[atTop] (fun n : Nat => (n : ℝ) * Real.log n)
  /-- Part 2 asymptotic upper bound: worst-case work is `O(n log n)`. -/
  part2_steps_isBigO : maxStepsPart2 =O[atTop] (fun n : Nat => (n : ℝ) * Real.log n)
  /-- Part 2 tight asymptotic runtime: worst-case work is `Θ(n log n)`. -/
  part2_steps_isTheta : maxStepsPart2 =Θ[atTop] (fun n : Nat => (n : ℝ) * Real.log n)

end AdventOfCode2026.Day04.Gen
