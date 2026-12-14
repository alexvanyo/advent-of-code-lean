import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import AdventOfCode2026.Day08.Solution

/-!
# Day 08 — Runtime-Optimal Closed-Form Solver (`GenSolution`)

Computes both Part 1 and Part 2 in $O(\text{length} \cdot \log\log(\text{start} + \text{length}))$
time and $O(\text{seed.length} + \text{length})$ space using the closed-form backward recurrence:

For any seed of length $L_0 \ge 2$ and index $x \ge L_0$, let $d = x - L_0$:
$$r = \left\lfloor \frac{\sqrt{8d + 1} - 1}{2} \right\rfloor, \qquad
  x_{\text{next}} = \frac{r(r + 5)}{2} - d.$$

At runtime, `roundOfOffset` evaluates $r$ in a single IEEE-754 double-precision (`Float`)
`sqrt` instruction (exact for all $d < 2^{50} \approx 1.125 \times 10^{15}$, more than $11\times$
beyond Part 2's $10^{14}$) and checks the defining inequality
$r(r + 1) \le 2d < (r + 1)(r + 2)$ in $O(1)$ integer arithmetic, falling back to exact
`Nat.sqrt` only for $d \ge 2^{50}$.
-/

namespace AdventOfCode2026.Day08.Gen

open AdventOfCode2026.Day08
open Asymptotics Filter

/--
Compute the unique round `r` satisfying `r * (r + 1) ≤ 2 * d < (r + 1) * (r + 2)` using
the IEEE-754 double closed form `⌊(√(8d + 1) - 1) / 2⌋`, verified in $O(1)$ integer
arithmetic (with exact `Nat.sqrt` fallback for `d ≥ 2^50` where double loses precision).
-/
def roundOfOffset (d : Nat) : Nat :=
  let rFloat : Float := (Float.sqrt (Float.ofNat (8 * d + 1)) - 1.0) / 2.0
  let r0 : Nat := rFloat.toUInt64.toNat
  if r0 * (r0 + 1) ≤ 2 * d && 2 * d < (r0 + 1) * (r0 + 2) then
    r0
  else
    let t := Nat.sqrt (2 * d)
    if t * (t + 1) ≤ 2 * d then t else t - 1

/-- Single closed-form backward recurrence step: `x ↦ r * (r + 5) / 2 - (x - L0)`. -/
def closedFormStep (L0 x : Nat) : Nat :=
  let d := x - L0
  let r := roundOfOffset d
  r * (r + 5) / 2 - d

private theorem roundOfOffset_le (d : Nat) :
    roundOfOffset d * (roundOfOffset d + 1) ≤ 2 * d := by
  unfold roundOfOffset
  dsimp only
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1
  · split
    · assumption
    · have hsq : Nat.sqrt (2 * d) * Nat.sqrt (2 * d) ≤ 2 * d := Nat.sqrt_le (2 * d)
      cases ht : Nat.sqrt (2 * d) with
      | zero => simp
      | succ k =>
        rw [ht] at hsq
        simp only [Nat.add_sub_cancel]
        exact Nat.le_trans (Nat.mul_le_mul_right (k + 1) (Nat.le_succ k)) hsq

private theorem closedFormStep_lt (L0 x : Nat) (hL0 : 2 ≤ L0) (hx : L0 ≤ x) :
    closedFormStep L0 x < x := by
  unfold closedFormStep
  set d := x - L0
  set r := roundOfOffset d
  have hle : r * (r + 1) ≤ 2 * d := roundOfOffset_le d
  have h2r : 2 * r + 1 ≤ 2 + r * (r + 1) / 2 := by
    match r with
    | 0 | 1 | 2 => simp
    | r' + 3 =>
      have : 4 * (r' + 3) ≤ (r' + 3) * (r' + 3 + 1) := by
        rw [Nat.mul_comm (r' + 3)]
        exact Nat.mul_le_mul_right (r' + 3) (by omega)
      omega
  have hdiv : r * (r + 5) / 2 = r * (r + 1) / 2 + 2 * r := by
    have : r * (r + 5) = r * (r + 1) + 2 * (2 * r) := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
      have : r * 5 = r + 2 * (2 * r) := by omega
      omega
    rw [this, Nat.add_mul_div_left _ _ (by decide)]
  change r * (r + 5) / 2 - d < x
  omega

/--
Compute the character at `x` together with the number of closed-form recurrence steps
taken, using an `Array Char` representation of the seed (`L0 = cs.size ≥ 2`).
-/
def getCharClosedFormWithSteps (cs : Array Char) (hL0 : 2 ≤ cs.size) (x : Nat) : Char × Nat :=
  if h : x < cs.size then
    (cs[x]'h, 0)
  else
    let (c, s) := getCharClosedFormWithSteps cs hL0 (closedFormStep cs.size x)
    (c, s + 1)
termination_by x
decreasing_by
  exact closedFormStep_lt cs.size x hL0 (Nat.le_of_not_lt h)

/-- Step-counted closed-form solver for an arbitrary 1-based `actualStart`. -/
def solveWithStartSteps (prob : Problem) (actualStart : Nat) : String × Nat :=
  let cs := prob.seed.toList.toArray
  have hL0 : 2 ≤ cs.size := by
    have : cs.size = prob.seed.length := by simp [cs, String.length_toList]
    have := prob.validSeed
    omega
  let base := actualStart - 1
  let pairs := List.ofFn fun (n : Fin prob.length) =>
    getCharClosedFormWithSteps cs hL0 (base + n.val)
  (String.ofList (pairs.map Prod.fst), (pairs.map Prod.snd).sum)

def solvePart1WithSteps (prob : Problem) : String × Nat :=
  solveWithStartSteps prob prob.start

def solvePart2WithSteps (prob : Problem) : String × Nat :=
  solveWithStartSteps prob (prob.start + 100000000000000)

def solvePart1 (prob : Problem) : String :=
  (solvePart1WithSteps prob).1

def solvePart2 (prob : Problem) : String :=
  (solvePart2WithSteps prob).1

def stepsPart1 (prob : Problem) : Nat :=
  (solvePart1WithSteps prob).2

def stepsPart2 (prob : Problem) : Nat :=
  (solvePart2WithSteps prob).2

def part1 (input : String) : String :=
  toString (solvePart1 (Day08.parse input))

def part2 (input : String) : String :=
  toString (solvePart2 (Day08.parse input))

/-! ### Asymptotic Complexity Measure -/

/-- Worst-case closed-form recurrence steps for a single character lookup at index `x`
over all valid seeds (`cs.size ≥ 2`). -/
noncomputable def maxStepsPerChar (x : Nat) : ℝ :=
  sSup { ((getCharClosedFormWithSteps cs hL0 x).2 : ℝ) | (cs : Array Char) (hL0 : 2 ≤ cs.size) }

/--
Correctness and runtime-complexity specification for `Day08.Gen`,
proved in `AdventOfCode2026/Day08/GenProof.lean`.
-/
structure Correctness : Prop where
  /-- Functional correctness for Part 1 against `Day08.specPart1`. -/
  part1_correct : ∀ prob : Problem, Day08.specPart1 prob (solvePart1 prob)
  /-- Functional correctness for Part 2 against `Day08.specPart2`. -/
  part2_correct : ∀ prob : Problem, Day08.specPart2 prob (solvePart2 prob)
  /-- Sample test for Part 1 using `Day08.sampleInputPart1`. -/
  part1_sample : solvePart1 (Day08.parse Day08.sampleInputPart1) = "dceacbed"
  /-- Sample test for Part 2 using `Day08.sampleInputPart2`. -/
  part2_sample : solvePart2 (Day08.parse Day08.sampleInputPart2) = "edebcaac"
  /-- Exact per-character recurrence step upper bound: `≤ Nat.log2 (Nat.log2 x) + 16`. -/
  char_steps_upper : ∀ (cs : Array Char) (hL0 : 2 ≤ cs.size) (x : Nat),
    (getCharClosedFormWithSteps cs hL0 x).2 ≤ Nat.log2 (Nat.log2 x) + 16
  /-- Exact Part 1 total step upper bound. -/
  part1_steps_upper : ∀ prob : Problem,
    stepsPart1 prob ≤ prob.length * (Nat.log2 (Nat.log2 (prob.start - 1 + prob.length)) + 16)
  /-- Exact Part 2 total step upper bound. -/
  part2_steps_upper : ∀ prob : Problem,
    stepsPart2 prob ≤ prob.length * (Nat.log2 (Nat.log2 (prob.start + 100000000000000 - 1 + prob.length)) + 16)
  /-- Asymptotic per-character complexity: $O(\log\log x)$. -/
  char_steps_isBigO : maxStepsPerChar =O[atTop] (fun x : Nat => Real.log (Real.log x))

end AdventOfCode2026.Day08.Gen
