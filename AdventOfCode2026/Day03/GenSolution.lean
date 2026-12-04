import AdventOfCode2026.Day03.Solution
import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Day 03 — Runtime-Optimal Solutions (`GenSolution`)

Optimal-complexity solutions for Day 03 using the exact specifications from
`AdventOfCode2026.Day03.Solution` (`specPart1`, `specPart2`, `sampleInputPart1`,
`sampleInputPart2`), with practical constant-factor optimizations:

- **Part 1 (axis-aligned squares)**: $O(n \sqrt{n})$ heavy/light row decomposition
  (van Kreveld & de Berg, *BIT* 1991), refined with:
  - sorted row `x`-lists and unordered light-row pairs (`x1 < x2`) with `max(y, maxY - y)` early exit,
  - sorted heavy rows (`y1 < y2`) iterating the shorter row of each heavy pair with `x1 + d ≤ maxX` early exit.
  Worst-case inner-loop work satisfies `2 * stepsPart1 trees ≤ n * Nat.sqrt n`
  ($\Theta(n^{3/2})$), matching the $\Theta(n^{3/2})$ worst-case square count.

- **Part 2 (arbitrary-angle squares)**: $O(n^2)$ canonical edge-pair enumeration,
  refined with:
  - lexicographic `(x, y)` sorting so only one canonical orientation (`p1 → p2`) is ever checked,
  - `x2 ≤ x1 + (maxY - y1)` bounding-box early exit in the inner loop.
  Worst-case inner-loop work satisfies `stepsPart2 trees ≤ n * (n - 1) / 2` ($\Theta(n^2)$),
  matching the $\Theta(n^2)$ worst-case square count.
-/

namespace AdventOfCode2026.Day03.Gen

open AdventOfCode2026.Day03
open Asymptotics Filter

/-! ### Shared Bounding-Box & Sorting Helpers -/

/-- Maximum `x`-coordinate among a list of points (`0` if empty). -/
def maxXOf (pts : List (Nat × Nat)) : Nat :=
  pts.foldl (fun acc p => max acc p.1) 0

/-- Maximum `y`-coordinate among a list of points (`0` if empty). -/
def maxYOf (pts : List (Nat × Nat)) : Nat :=
  pts.foldl (fun acc p => max acc p.2) 0

/-- Lexicographic order `(x1, y1) ≤ (x2, y2)` on points. -/
def ptLe (a b : Nat × Nat) : Bool :=
  a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2)

/-! ### Part 1: $O(n \sqrt{n})$ Heavy/Light Row Decomposition with Early Exits -/

/-- Group distinct points by their `y`-coordinate into `rowMap : Std.HashMap Nat (List Nat)`. -/
def groupByY (pts : List (Nat × Nat)) : Std.HashMap Nat (List Nat) :=
  pts.foldr (fun (x, y) acc => acc.alter y fun v => some (x :: v.getD [])) ∅

/--
Scan sorted `x2` candidates (`x1 < x2`) in a light row `y`, breaking early once
`x2 - x1 > maxD` (where `maxD = max y (maxY - y)`).
-/
def scanLightX2 (treesSet : Std.HashSet (Nat × Nat)) (heavySet : Std.HashSet Nat)
    (y x1 maxD : Nat) : List Nat → Nat → Nat → Nat × Nat
  | [], c, st => (c, st)
  | x2 :: rest, c, st =>
    let d := x2 - x1
    if d > maxD then
      (c, st)
    else
      let add1 := if (x1, y + d) ∈ treesSet ∧ (x2, y + d) ∈ treesSet then 1 else 0
      let add2 :=
        if d ≤ y ∧ (y - d) ∈ heavySet ∧
            (x1, y - d) ∈ treesSet ∧ (x2, y - d) ∈ treesSet then 1 else 0
      scanLightX2 treesSet heavySet y x1 maxD rest (c + add1 + add2) (st + 1)

/-- Iterate unordered pairs `x1 < x2` in a sorted light row `y`. -/
def countLightRowTail (treesSet : Std.HashSet (Nat × Nat)) (heavySet : Std.HashSet Nat)
    (y maxD : Nat) : List Nat → Nat → Nat → Nat × Nat
  | [], c, st => (c, st)
  | x1 :: rest, c, st =>
    let (c', st') := scanLightX2 treesSet heavySet y x1 maxD rest c st
    countLightRowTail treesSet heavySet y maxD rest c' st'

/--
Scan sorted `x1` candidates from either the bottom (`fromBottom = true`) or top
(`fromBottom = false`) heavy row of a pair `(y1, y2)` with `d = y2 - y1`, breaking
early once `x1 + d > maxX`.
-/
def scanHeavyXs (treesSet : Std.HashSet (Nat × Nat))
    (y1 y2 d maxX : Nat) (fromBottom : Bool) : List Nat → Nat → Nat → Nat × Nat
  | [], c, st => (c, st)
  | x1 :: rest, c, st =>
    if x1 + d > maxX then
      (c, st)
    else
      let ok :=
        if fromBottom then
          (x1 + d, y1) ∈ treesSet ∧ (x1, y2) ∈ treesSet ∧ (x1 + d, y2) ∈ treesSet
        else
          (x1, y1) ∈ treesSet ∧ (x1 + d, y1) ∈ treesSet ∧ (x1 + d, y2) ∈ treesSet
      let c' := if ok then c + 1 else c
      scanHeavyXs treesSet y1 y2 d maxX fromBottom rest c' (st + 1)

/-- Pair a heavy row `r1` with all later heavy rows `r2` (`r1.1 < r2.1`), iterating the shorter row. -/
def countHeavyPairList (treesSet : Std.HashSet (Nat × Nat)) (maxX : Nat)
    (r1 : Nat × List Nat) : List (Nat × List Nat) → Nat → Nat → Nat × Nat
  | [], c, st => (c, st)
  | r2 :: rest, c, st =>
    let d := r2.1 - r1.1
    let (c', st') :=
      if r1.2.length ≤ r2.2.length then
        scanHeavyXs treesSet r1.1 r2.1 d maxX true r1.2 c st
      else
        scanHeavyXs treesSet r1.1 r2.1 d maxX false r2.2 c st
    countHeavyPairList treesSet maxX r1 rest c' st'

/-- Iterate all unordered pairs `{r1, r2}` of sorted heavy rows (`r1.1 < r2.1`). -/
def countHeavyRowsTail (treesSet : Std.HashSet (Nat × Nat)) (maxX : Nat) :
    List (Nat × List Nat) → Nat → Nat → Nat × Nat
  | [], c, st => (c, st)
  | r1 :: rest, c, st =>
    let (c', st') := countHeavyPairList treesSet maxX r1 rest c st
    countHeavyRowsTail treesSet maxX rest c' st'

/--
Step-counted $O(n \sqrt{n})$ solver for Part 1 returning `(squareCount, innerSteps)`.

Let `n = treesSet.size` and `T = Nat.sqrt n`:
- Every row's `x`-list is sorted ascending (`x1 < x2`).
- **Light rows** (`xs.length ≤ T`): unordered pairs `x1 < x2` with `d ≤ max y (maxY - y)` early exit.
- **Heavy–heavy rows** (`xs.length > T`): sorted by `y` ascending; each unordered pair `y1 < y2`
  iterates over the shorter of the two rows with `x1 + d ≤ maxX` early exit.
-/
def solvePart1WithSteps (trees : List (Nat × Nat)) : Nat × Nat :=
  let treesSet := Std.HashSet.ofList trees
  let pts := treesSet.toList
  let n := treesSet.size
  let threshold := Nat.sqrt n
  let maxX := maxXOf pts
  let maxY := maxYOf pts
  let rows := (groupByY pts).toList.map fun (y, xs) => (y, xs.mergeSort (· ≤ ·))
  let lightRows := rows.filter (fun (_, xs) => xs.length ≤ threshold)
  let heavyRows :=
    (rows.filter (fun (_, xs) => threshold < xs.length)).mergeSort (fun a b => a.1 ≤ b.1)
  let heavySet := Std.HashSet.ofList (heavyRows.map Prod.fst)
  let (lightCount, lightSteps) :=
    lightRows.foldl (fun (c, st) (y, xs) =>
      countLightRowTail treesSet heavySet y (max y (maxY - y)) xs c st
    ) (0, 0)
  countHeavyRowsTail treesSet maxX heavyRows lightCount lightSteps

def solvePart1 (trees : List (Nat × Nat)) : Nat :=
  (solvePart1WithSteps trees).1

def stepsPart1 (trees : List (Nat × Nat)) : Nat :=
  (solvePart1WithSteps trees).2

/-! ### Part 2: $O(n^2)$ Sorted Single-Orientation Enumeration with Early Exit -/

/-- Check if `(p1, p2)` forms the canonical bottom-right edge of a square in `treesSet`. -/
def checkCanonicalEdge (treesSet : Std.HashSet (Nat × Nat)) (p1 p2 : Nat × Nat) : Nat :=
  let (x1, y1) := p1
  let (x2, y2) := p2
  if x1 < x2 ∧ y1 ≤ y2 then
    let i := x2 - x1
    let j := y2 - y1
    if j ≤ x1 ∧ (x1 - j, y1 + i) ∈ treesSet ∧ (x2 - j, y2 + i) ∈ treesSet then 1 else 0
  else 0

/--
Scan lexicographically sorted `p2` candidates after `p1 = (x1, y1)`, checking only the
single canonical orientation `p1 → p2` and breaking early once `p2.1 > xLimit`
(where `xLimit = x1 + (maxY - y1)`).
-/
def scanPart2P2 (treesSet : Std.HashSet (Nat × Nat)) (x1 y1 xLimit : Nat) :
    List (Nat × Nat) → Nat → Nat → Nat × Nat
  | [], c, st => (c, st)
  | p2 :: rest, c, st =>
    if p2.1 > xLimit then
      (c, st)
    else
      let add := checkCanonicalEdge treesSet (x1, y1) p2
      scanPart2P2 treesSet x1 y1 xLimit rest (c + add) (st + 1)

/-- Iterate over all pairs `p1` before `p2` in lexicographically sorted `pts`. -/
def countPairsSorted (treesSet : Std.HashSet (Nat × Nat)) (maxY : Nat) :
    List (Nat × Nat) → Nat → Nat → Nat × Nat
  | [], c, st => (c, st)
  | p1 :: rest, c, st =>
    let (c', st') := scanPart2P2 treesSet p1.1 p1.2 (p1.1 + (maxY - p1.2)) rest c st
    countPairsSorted treesSet maxY rest c' st'

/--
Step-counted $O(n^2)$ solver for Part 2 returning `(squareCount, pairSteps)`.

Sorts distinct points lexicographically by `(x, y)` so only one orientation (`p1 → p2`)
is checked per unordered pair, and breaks early once `p2.1 > p1.1 + (maxY - p1.2)`.
-/
def solvePart2WithSteps (trees : List (Nat × Nat)) : Nat × Nat :=
  let treesSet := Std.HashSet.ofList trees
  let sortedPts := treesSet.toList.mergeSort ptLe
  let maxY := maxYOf sortedPts
  countPairsSorted treesSet maxY sortedPts 0 0

def solvePart2 (trees : List (Nat × Nat)) : Nat :=
  (solvePart2WithSteps trees).1

def stepsPart2 (trees : List (Nat × Nat)) : Nat :=
  (solvePart2WithSteps trees).2

def part1 (input : String) : String :=
  toString (solvePart1 (Day03.parse input))

def part2 (input : String) : String :=
  toString (solvePart2 (Day03.parse input))

/-! ### Worst-Case Lower-Bound Family & Asymptotic Measures -/

/-- The `k × k` integer grid `{0, ..., k - 1} × {0, ..., k - 1}` (`k²` distinct points). -/
def grid (k : Nat) : List (Nat × Nat) :=
  (List.range k).flatMap fun y => (List.range k).map fun x => (x, y)

/-- Worst-case inner-loop step count of `solvePart1` over all inputs with `n` distinct points. -/
noncomputable def maxStepsPart1 (n : Nat) : ℝ :=
  sSup { (stepsPart1 trees : ℝ) | (trees : List (Nat × Nat)) (_ : (Std.HashSet.ofList trees).size = n) }

/-- Worst-case number of axis-aligned squares over all inputs with `n` distinct points. -/
noncomputable def maxSquaresPart1 (n : Nat) : ℝ :=
  sSup { (solvePart1 trees : ℝ) | (trees : List (Nat × Nat)) (_ : (Std.HashSet.ofList trees).size = n) }

/-- Worst-case pair-check step count of `solvePart2` over all inputs with `n` distinct points. -/
noncomputable def maxStepsPart2 (n : Nat) : ℝ :=
  sSup { (stepsPart2 trees : ℝ) | (trees : List (Nat × Nat)) (_ : (Std.HashSet.ofList trees).size = n) }

/-- Worst-case number of arbitrary-angle squares over all inputs with `n` distinct points. -/
noncomputable def maxSquaresPart2 (n : Nat) : ℝ :=
  sSup { (solvePart2 trees : ℝ) | (trees : List (Nat × Nat)) (_ : (Std.HashSet.ofList trees).size = n) }

/--
Correctness and runtime-optimality specification for `Day03.Gen`, proved in
`AdventOfCode2026/Day03/GenProof.lean`.
-/
structure Correctness : Prop where
  /-- Functional correctness for Part 1 against `Day03.specPart1`. -/
  part1_correct : ∀ trees : List (Nat × Nat), Day03.specPart1 trees (solvePart1 trees)
  /-- Functional correctness for Part 2 against `Day03.specPart2`. -/
  part2_correct : ∀ trees : List (Nat × Nat), Day03.specPart2 trees (solvePart2 trees)
  /-- Sample test for Part 1 using `Day03.sampleInputPart1`. -/
  part1_sample : solvePart1 (Day03.parse Day03.sampleInputPart1) = 5
  /-- Sample test for Part 2 using `Day03.sampleInputPart2`. -/
  part2_sample : solvePart2 (Day03.parse Day03.sampleInputPart2) = 5
  /-- Part 1 exact upper bound: inner-loop work is at most `(n * √n) / 2`. -/
  part1_steps_upper : ∀ trees : List (Nat × Nat),
    let n := (Std.HashSet.ofList trees).size
    2 * stepsPart1 trees ≤ n * Nat.sqrt n
  /-- Part 1 worst-case lower bound on the `k × k` grid (`n = k²` points):
      `(k - 1) * k * (2 * k - 1) / 6` axis-aligned squares. -/
  part1_grid_lower : ∀ k : Nat,
    (Std.HashSet.ofList (grid k)).size = k * k ∧
    6 * solvePart1 (grid k) = (k - 1) * k * (2 * k - 1)
  /-- Part 1 asymptotic upper bound: worst-case work is `O(n^(3/2))`. -/
  part1_steps_isBigO : maxStepsPart1 =O[atTop] (fun n : Nat => (n : ℝ) ^ (3 / 2 : ℝ))
  /-- Part 1 tight asymptotic runtime: worst-case work is `Θ(n^(3/2))`. -/
  part1_steps_isTheta : maxStepsPart1 =Θ[atTop] (fun n : Nat => (n : ℝ) ^ (3 / 2 : ℝ))
  /-- Part 1 tight worst-case output size: `maxSquaresPart1(n) = Θ(n^(3/2))`. -/
  part1_squares_isTheta : maxSquaresPart1 =Θ[atTop] (fun n : Nat => (n : ℝ) ^ (3 / 2 : ℝ))
  /-- Part 1 enumeration optimality: worst-case work is `Θ` of the worst-case square count. -/
  part1_optimal : maxStepsPart1 =Θ[atTop] maxSquaresPart1
  /-- Part 2 exact upper bound: inner-loop work is at most `n * (n - 1) / 2`. -/
  part2_steps_upper : ∀ trees : List (Nat × Nat),
    let n := (Std.HashSet.ofList trees).size
    stepsPart2 trees ≤ n * (n - 1) / 2
  /-- Part 2 worst-case lower bound on the `k × k` grid (`n = k²` points):
      `n * (n - 1) / 12` arbitrary-angle squares. -/
  part2_grid_lower : ∀ k : Nat,
    (Std.HashSet.ofList (grid k)).size = k * k ∧
    12 * solvePart2 (grid k) = (k * k) * (k * k - 1)
  /-- Part 2 asymptotic upper bound: worst-case work is `O(n²)`. -/
  part2_steps_isBigO : maxStepsPart2 =O[atTop] (fun n : Nat => (n : ℝ) ^ 2)
  /-- Part 2 tight asymptotic runtime: worst-case work is `Θ(n²)`. -/
  part2_steps_isTheta : maxStepsPart2 =Θ[atTop] (fun n : Nat => (n : ℝ) ^ 2)
  /-- Part 2 tight worst-case output size: `maxSquaresPart2(n) = Θ(n²)`. -/
  part2_squares_isTheta : maxSquaresPart2 =Θ[atTop] (fun n : Nat => (n : ℝ) ^ 2)
  /-- Part 2 enumeration optimality: worst-case work is `Θ` of the worst-case square count. -/
  part2_optimal : maxStepsPart2 =Θ[atTop] maxSquaresPart2

end AdventOfCode2026.Day03.Gen
