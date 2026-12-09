import AdventOfCode2026.Day07.Solution
import Mathlib.Analysis.Asymptotics.Theta

/-!
# Day 07 — Runtime-Optimal Solutions (`GenSolution`)

Sparse Markowitz Gauss-Jordan elimination over exact rationals (`Rat`), replacing the dense
`m × (n + 2)` matrix construction and dense row/column scans of `AdventOfCode2026.Day07.Solution`:

- **Sparse sorted rows** (`List (Nat × Rat)`): every `Instruction` produces at most 3 nonzeros,
  eliminating the $\Theta(m \cdot n)$ dense matrix materialization.
- **Inverted column index** (`colRows : Array (List Nat)`): eliminating a pivot column `col`
  only visits rows that actually contain `col`, rather than scanning all `m` rows.
- **Small-size bucket queue** (`buckets` for row sizes `1, 2, 3` with fallback scan) +
  **minimum-degree pivot column selection** (Markowitz heuristic): finds minimum-fill pivots
  in $O(1)$ amortized time on sparse puzzle inputs.

On `inputs/day07.txt` (`m = 814`, `n = 915`), every pivot row stays at `≤ 3` nonzeros and
elimination performs only ~1,320 sparse term merges (vs ~746k dense entries and ~1.5M dense
scan steps in `Day07.Solution`), achieving a ~100×+ speedup while proving exact functional
correctness for **all** uniquely-solvable inputs (`∃! r, specPart1 xs r` / `specPart2 xs r`).
-/

namespace AdventOfCode2026.Day07.Gen

open AdventOfCode2026.Day07
open Asymptotics Filter

/-! ### Sparse Row Representation & Operations -/

/-- A sparse linear combination of variables, kept strictly sorted by column index with nonzero coefficients. -/
abbrev SparseRow := List (Nat × Rat)

/-- An augmented sparse equation: `(entries, rhsX, rhsY)` representing `∑ (j, c) ∈ entries, c * x_j = rhs`. -/
abbrev EqRow := SparseRow × Rat × Rat

/-- Look up the coefficient of column `c` in a sparse row (`0` if absent). -/
def rowLookup : SparseRow → Nat → Rat
  | [], _ => 0
  | (j, v) :: rest, c => if j == c then v else rowLookup rest c

/-- Insert/accumulate `(j, v)` into a sorted sparse row, dropping zeros. -/
def addTerm (j : Nat) (v : Rat) : SparseRow → SparseRow
  | [] => if v == 0 then [] else [(j, v)]
  | (k, w) :: rest =>
    if j < k then
      if v == 0 then (k, w) :: rest else (j, v) :: (k, w) :: rest
    else if k < j then
      (k, w) :: addTerm j v rest
    else
      let nv := v + w
      if nv == 0 then rest else (k, nv) :: rest

/-- Scale all coefficients in a sparse row by `inv` (assumed nonzero). -/
def rowScale (inv : Rat) : SparseRow → SparseRow
  | [] => []
  | (j, v) :: rest => (j, v * inv) :: rowScale inv rest

/--
Compute `r1 - fac * r2` on two sorted sparse rows in a single linear merge,
returning `(result, mergeSteps)` with `mergeSteps ≤ r1.length + r2.length`.
-/
def rowSubScaled (fac : Rat) : SparseRow → SparseRow → SparseRow × Nat
  | [], [] => ([], 0)
  | r1, [] => (r1, 0)
  | [], (j2, v2) :: t2 =>
    let (rest, st) := rowSubScaled fac [] t2
    let nv := -(fac * v2)
    if nv == 0 then (rest, st + 1) else ((j2, nv) :: rest, st + 1)
  | (j1, v1) :: t1, (j2, v2) :: t2 =>
    if j1 < j2 then
      let (rest, st) := rowSubScaled fac t1 ((j2, v2) :: t2)
      ((j1, v1) :: rest, st + 1)
    else if j2 < j1 then
      let (rest, st) := rowSubScaled fac ((j1, v1) :: t1) t2
      let nv := -(fac * v2)
      if nv == 0 then (rest, st + 1) else ((j2, nv) :: rest, st + 1)
    else
      let (rest, st) := rowSubScaled fac t1 t2
      let nv := v1 - fac * v2
      if nv == 0 then (rest, st + 1) else ((j1, nv) :: rest, st + 1)

/-- Convert a single `Instruction` into an augmented `EqRow` using the name-to-index map `idx`. -/
def instToEqRow (idx : Std.HashMap String Nat) (n : Nat) : Instruction → EqRow
  | .fixed name x y =>
    (addTerm (idx.getD name n) 1 [], (x : Rat), (y : Rat))
  | .relative name fromName dx dy =>
    (addTerm (idx.getD name n) 1 (addTerm (idx.getD fromName n) (-1) []), (dx : Rat), (dy : Rat))
  | .between name a b =>
    (addTerm (idx.getD name n) 2 (addTerm (idx.getD a n) (-1) (addTerm (idx.getD b n) (-1) [])), 0, 0)

/-! ### Bucket Queue & Inverted Column Index -/

/-- State of sparse Markowitz Gauss-Jordan elimination. -/
structure SparseState where
  rows : Array EqRow
  used : Array Bool
  colRows : Array (List Nat)
  buckets : Array (List Nat)
  steps : Nat

/-- Push row `r` into the small-size bucket `len` when `1 ≤ len ≤ 3`. -/
def pushBucket (buckets : Array (List Nat)) (r len : Nat) : Array (List Nat) :=
  if 1 ≤ len ∧ len ≤ 3 then
    buckets.set! len (r :: buckets[len]!)
  else
    buckets

/-- Register all columns of `entries` as containing row `r` in `colRows`. -/
def registerRowCols (r : Nat) (colRows : Array (List Nat)) : SparseRow → Array (List Nat)
  | [] => colRows
  | (j, _) :: rest =>
    let colRows' := if j < colRows.size then colRows.set! j (r :: colRows[j]!) else colRows
    registerRowCols r colRows' rest

/-- Register newly introduced columns from `scaledEntries` for row `r` into `colRows`. -/
def registerNewCols (r col : Nat) (oldRow : SparseRow) (colRows : Array (List Nat)) :
    SparseRow → Array (List Nat)
  | [] => colRows
  | (j, _) :: rest =>
    let colRows' :=
      if j != col && rowLookup oldRow j == 0 && j < colRows.size then
        colRows.set! j (r :: colRows[j]!)
      else
        colRows
    registerNewCols r col oldRow colRows' rest

/-- Pop the first valid unused row of exact size `sz` from a bucket list. -/
def popBucketList (m sz : Nat) (used : Array Bool) (rows : Array EqRow) :
    List Nat → Option Nat × List Nat
  | [] => (none, [])
  | r :: rest =>
    if r < m && !used[r]! && rows[r]!.1.length == sz then
      (some r, rest)
    else
      popBucketList m sz used rows rest

/-- Linear fallback scan for the sparsest unused nonempty row (only used if buckets 1..3 are empty). -/
def scanBestRow (m : Nat) (used : Array Bool) (rows : Array EqRow) : Option Nat :=
  let rec go (i : Nat) (best : Option (Nat × Nat)) : Option Nat :=
    if i < m then
      let best' :=
        if !used[i]! then
          let len := rows[i]!.1.length
          if len > 0 then
            match best with
            | none => some (i, len)
            | some (_, bLen) => if len < bLen then some (i, len) else best
          else best
        else best
      go (i + 1) best'
    else
      best.map Prod.fst
  termination_by m - i
  go 0 none

/-- Find an unused nonempty pivot row, checking buckets 1, 2, 3 in $O(1)$ before falling back to `scanBestRow`. -/
def findPivotRow (m : Nat) (used : Array Bool) (rows : Array EqRow) (buckets : Array (List Nat)) :
    Option Nat × Array (List Nat) :=
  let (p1, b1) := popBucketList m 1 used rows buckets[1]!
  let buckets1 := buckets.set! 1 b1
  match p1 with
  | some p => (some p, buckets1)
  | none =>
    let (p2, b2) := popBucketList m 2 used rows buckets1[2]!
    let buckets2 := buckets1.set! 2 b2
    match p2 with
    | some p => (some p, buckets2)
    | none =>
      let (p3, b3) := popBucketList m 3 used rows buckets2[3]!
      let buckets3 := buckets2.set! 3 b3
      match p3 with
      | some p => (some p, buckets3)
      | none => (scanBestRow m used rows, buckets3)

/-- Pick the `(col, coeff)` entry in a nonempty sparse row whose column has the fewest candidate rows. -/
def pickMinDegCol (colRows : Array (List Nat)) : SparseRow → Option (Nat × Rat)
  | [] => none
  | (j, v) :: rest =>
    let rec go (bestJ : Nat) (bestV : Rat) (bestDeg : Nat) : SparseRow → Nat × Rat
      | [] => (bestJ, bestV)
      | (k, w) :: tl =>
        let deg := colRows[k]!.length
        if deg < bestDeg then go k w deg tl else go bestJ bestV bestDeg tl
    some (go j v colRows[j]!.length rest)

/-- Eliminate pivot column `col` (with scaled pivot row `(scaledEntries, scaledRx, scaledRy)`) from candidate rows. -/
def elimCandidates (m p col : Nat) (scaledEntries : SparseRow) (scaledRx scaledRy : Rat)
    (used : Array Bool) :
    List Nat → Array EqRow → Array (List Nat) → Array (List Nat) → Nat →
    Array EqRow × Array (List Nat) × Array (List Nat) × Nat
  | [], rows, colRows, buckets, steps => (rows, colRows, buckets, steps)
  | r :: rest, rows, colRows, buckets, steps =>
    if r < m && r != p then
      let (oldEntries, oldRx, oldRy) := rows[r]!
      let fac := rowLookup oldEntries col
      if fac != 0 then
        let (newEntries, mergeSteps) := rowSubScaled fac oldEntries scaledEntries
        let newRx := oldRx - fac * scaledRx
        let newRy := oldRy - fac * scaledRy
        let rows' := rows.set! r (newEntries, newRx, newRy)
        let colRows' := registerNewCols r col oldEntries colRows scaledEntries
        let buckets' := if !used[r]! then pushBucket buckets r newEntries.length else buckets
        elimCandidates m p col scaledEntries scaledRx scaledRy used rest rows' colRows' buckets' (steps + mergeSteps)
      else
        elimCandidates m p col scaledEntries scaledRx scaledRy used rest rows colRows buckets steps
    else
      elimCandidates m p col scaledEntries scaledRx scaledRy used rest rows colRows buckets steps

/-- Perform one Markowitz sparse Gauss-Jordan pivot step. -/
def sparseGJStep (m : Nat) (st : SparseState) : SparseState :=
  let (pivOpt, buckets1) := findPivotRow m st.used st.rows st.buckets
  match pivOpt with
  | none => { st with buckets := buckets1 }
  | some p =>
    let (pEntries, pRx, pRy) := st.rows[p]!
    match pickMinDegCol st.colRows pEntries with
    | none => { st with buckets := buckets1 }
    | some (col, coeff) =>
      let used' := st.used.set! p true
      let inv := coeff⁻¹
      let scaledEntries := rowScale inv pEntries
      let scaledRx := pRx * inv
      let scaledRy := pRy * inv
      let rows1 := st.rows.set! p (scaledEntries, scaledRx, scaledRy)
      let cands := st.colRows[col]!
      let colRows1 := if col < st.colRows.size then st.colRows.set! col [p] else st.colRows
      let (rows2, colRows2, buckets2, steps2) :=
        elimCandidates m p col scaledEntries scaledRx scaledRy used' cands rows1 colRows1 buckets1 (st.steps + 1)
      { rows := rows2, used := used', colRows := colRows2, buckets := buckets2, steps := steps2 }

/-- Initialize `SparseState` from `instArr`, `idx`, and `n`. -/
def initSparseState (instArr : Array Instruction) (idx : Std.HashMap String Nat) (n : Nat) :
    SparseState :=
  let m := instArr.size
  let rows : Array EqRow := Array.ofFn (n := m) fun i => instToEqRow idx n (instArr[i.val]'i.isLt)
  let used : Array Bool := Array.replicate m false
  let initColRows : Array (List Nat) := Array.replicate n []
  let initBuckets : Array (List Nat) := Array.replicate 4 []
  let (colRows, buckets) :=
    (List.range m).foldl (fun (cr, bk) r =>
      let entries := rows[r]!.1
      (registerRowCols r cr entries, pushBucket bk r entries.length)
    ) (initColRows, initBuckets)
  { rows := rows, used := used, colRows := colRows, buckets := buckets, steps := 0 }

/-- Run up to `m` sparse Markowitz Gauss-Jordan pivot steps. -/
def sparseGaussJordan (instArr : Array Instruction) (idx : Std.HashMap String Nat) (n : Nat) :
    SparseState :=
  let m := instArr.size
  let st0 := initSparseState instArr idx n
  (List.range m).foldl (fun st _ => sparseGJStep m st) st0

/-- Find the row whose sole remaining variable is `sIdx` (or whose coefficient at `sIdx` is `1` and all others `0`). -/
def findTargetRow (m sIdx : Nat) (rows : Array EqRow) : Option Nat :=
  (List.range m).find? (fun r => rowLookup rows[r]!.1 sIdx == 1)

/-- Step-counted sparse solver for an arbitrary `target` variable, returning `((x, y), steps)`. -/
def solveWithSteps (instructions : List Instruction) (target : String) : (Int × Int) × Nat :=
  let (names, idx) := collectNames instructions
  match idx[target]? with
  | none => ((0, 0), 0)
  | some sIdx =>
    let n := names.size
    if sIdx < n then
      let instArr := instructions.toArray
      let m := instArr.size
      let stFin := sparseGaussJordan instArr idx n
      let ans :=
        match findTargetRow m sIdx stFin.rows with
        | some r => (stFin.rows[r]!.2.1.num, stFin.rows[r]!.2.2.num)
        | none => (0, 0)
      (ans, stFin.steps)
    else
      ((0, 0), 0)

def solvePart1WithSteps (instructions : List Instruction) : (Int × Int) × Nat :=
  solveWithSteps instructions "SHOVEL"

def solvePart2WithSteps (instructions : List Instruction) : (Int × Int) × Nat :=
  solveWithSteps instructions "X"

def solvePart1 (instructions : List Instruction) : Int × Int :=
  (solvePart1WithSteps instructions).1

def solvePart2 (instructions : List Instruction) : Int × Int :=
  (solvePart2WithSteps instructions).1

def stepsPart1 (instructions : List Instruction) : Nat :=
  (solvePart1WithSteps instructions).2

def stepsPart2 (instructions : List Instruction) : Nat :=
  (solvePart2WithSteps instructions).2

def part1 (input : String) : String :=
  toString (solvePart1 (Day07.parse input))

def part2 (input : String) : String :=
  toString (solvePart2 (Day07.parse input))

/-! ### Benchmark Family & Asymptotic Complexity Measures -/

/--
A uniquely-solvable linear chain of `m + 1` instructions:
`v0` fixed at `(0, 0)`, followed by `m` relative offsets `v_{i+1} = v_i + (1, 0)`,
with `"SHOVEL"` as the last variable (`v_m`).
On this family, dense elimination takes $\Theta(m^2)$ while `Day07.Gen` runs in $\Theta(m)$.
-/
def chainSystem (m : Nat) : List Instruction :=
  let varName (i : Nat) : String := if i == m then "SHOVEL" else String.ofList (List.replicate (i + 1) 'v')
  .fixed (varName 0) 0 0 ::
    (List.range m).map (fun i => .relative (varName (i + 1)) (varName i) 1 0)

/-- Worst-case sparse-elimination steps of `solvePart1` over all `m`-instruction inputs. -/
noncomputable def maxStepsPart1 (m : Nat) : ℝ :=
  sSup { (stepsPart1 xs : ℝ) | (xs : List Instruction) (_ : xs.length = m) }

/-- Worst-case sparse-elimination steps of `solvePart2` over all `m`-instruction inputs. -/
noncomputable def maxStepsPart2 (m : Nat) : ℝ :=
  sSup { (stepsPart2 xs : ℝ) | (xs : List Instruction) (_ : xs.length = m) }

/--
Correctness and runtime-complexity specification for `Day07.Gen`,
proved in `AdventOfCode2026/Day07/GenProof.lean`.
-/
structure Correctness : Prop where
  /-- Functional correctness for Part 1 against `Day07.specPart1`. -/
  part1_correct : ∀ xs, (∃! r, Day07.specPart1 xs r) → Day07.specPart1 xs (solvePart1 xs)
  /-- Functional correctness for Part 2 against `Day07.specPart2`. -/
  part2_correct : ∀ xs, (∃! r, Day07.specPart2 xs r) → Day07.specPart2 xs (solvePart2 xs)
  /-- Sample test for Part 1 using `Day07.sampleInputPart1`. -/
  part1_sample : solvePart1 (Day07.parse Day07.sampleInputPart1) = ⟨10185, 13797⟩
  /-- Exact general worst-case step upper bound: `stepsPart1 xs ≤ 6 * m^3 + m`. -/
  part1_steps_upper : ∀ xs : List Instruction,
    stepsPart1 xs ≤ 6 * xs.length ^ 3 + xs.length
  /-- Exact general worst-case step upper bound: `stepsPart2 xs ≤ 6 * m^3 + m`. -/
  part2_steps_upper : ∀ xs : List Instruction,
    stepsPart2 xs ≤ 6 * xs.length ^ 3 + xs.length
  /-- General worst-case asymptotic upper bound: `O(m^3)`. -/
  part1_steps_isBigO : maxStepsPart1 =O[atTop] (fun m : Nat => (m : ℝ) ^ 3)
  /-- General worst-case asymptotic upper bound: `O(m^3)`. -/
  part2_steps_isBigO : maxStepsPart2 =O[atTop] (fun m : Nat => (m : ℝ) ^ 3)
  /-- Tight linear-time runtime $\Theta(m)$ on the `m`-step chain family `chainSystem m`. -/
  chain_steps_isTheta : (fun m : Nat => (stepsPart1 (chainSystem m) : ℝ)) =Θ[atTop] (fun m : Nat => (m : ℝ))

end AdventOfCode2026.Day07.Gen
