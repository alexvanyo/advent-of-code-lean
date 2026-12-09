import AdventOfCode2026.Day
import Std.Data.HashMap.Basic
import Mathlib.Basic.ExistsUnique
import Mathlib.Data.Matrix.Basic

/-!
# Day 07 — Manual Runtime Code & Theorem Statements

Manually authored: runtime solver, pure specification, and `Correctness`.
LLMs generating proofs must NOT modify this file.
-/

namespace AdventOfCode2026.Day07

inductive Instruction
  | fixed (name : String) (x : Int) (y : Int)
  | relative (name: String) (fromName : String) (δx : Int) (δy : Int)
  | between (name: String) (a : String) (b : String)

def parseInt (s : String) : Option Int :=
  let s' := if s.startsWith "+" then (s.drop 1).toString else s
  s'.toInt?

def parseCoords (s : String) : Option (Int × Int) :=
  match s.splitOn "," with
  | [xs, ys] =>
    match parseInt xs, parseInt ys with
    | some x, some y => some (x, y)
    | _, _ => none
  | _ => none

def parseLine (line : String) : Option Instruction :=
  match line.splitOn " " with
  | [name, "is", "at", coords] =>
    match parseCoords coords with
    | some (x, y) => some (.fixed name x y)
    | none => none
  | [name, "is", coords, "from", fromName] =>
    match parseCoords coords with
    | some (dx, dy) => some (.relative name fromName dx dy)
    | none => none
  | [name, "is", "between", a, "and", b] =>
    some (.between name a b)
  | _ => none

def parse (input : String) : List Instruction :=
  (input.splitOn "\n").filterMap (fun line =>
    let trimmed := line.trimAscii.toString
    if trimmed.isEmpty then none else parseLine trimmed
  )

/-- Collect all distinct variable names appearing in `instructions`. -/
def collectNames (instructions : List Instruction) : Array String × Std.HashMap String Nat := Id.run do
  let mut names : Array String := #[]
  let mut idx : Std.HashMap String Nat := {}
  let addName (names : Array String) (idx : Std.HashMap String Nat) (s : String) :=
    if idx.contains s then (names, idx)
    else (names.push s, idx.insert s names.size)
  for inst in instructions do
    match inst with
    | .fixed n _ _ =>
      let (names', idx') := addName names idx n
      names := names'; idx := idx'
    | .relative n fn _ _ =>
      let (names', idx') := addName names idx n
      let (names'', idx'') := addName names' idx' fn
      names := names''; idx := idx''
    | .between n a b =>
      let (names', idx') := addName names idx n
      let (names'', idx'') := addName names' idx' a
      let (names''', idx''') := addName names'' idx'' b
      names := names'''; idx := idx'''
  return (names, idx)

/-- Build the augmented `m × (n + 2)` rational matrix `[A | b_x | b_y]` for `instArr`. -/
def buildMatrix (instArr : Array Instruction) (idx : Std.HashMap String Nat) (n : Nat) :
    Matrix (Fin instArr.size) (Fin (n + 2)) Rat :=
  Matrix.of fun i j =>
    match instArr[i.val]'i.isLt with
    | .fixed name x y =>
      if j.val < n then
        if j.val == idx.getD name n then (1 : Rat) else 0
      else if j.val == n then (x : Rat)
      else (y : Rat)
    | .relative name fromName dx dy =>
      if j.val < n then
        (if j.val == idx.getD name n then (1 : Rat) else 0) +
        (if j.val == idx.getD fromName n then (-1 : Rat) else 0)
      else if j.val == n then (dx : Rat)
      else (dy : Rat)
    | .between name a b =>
      if j.val < n then
        (if j.val == idx.getD name n then (2 : Rat) else 0) +
        (if j.val == idx.getD a n then (-1 : Rat) else 0) +
        (if j.val == idx.getD b n then (-1 : Rat) else 0)
      else 0

/-- Gauss-Jordan elimination (pivoted RREF) over the first `numVars` columns of an `m × k` rational `Matrix`,
    returning the materialized `Array (Array Rat)` so it is evaluated once rather than per-entry. -/
def gaussJordanArray {m k : Nat} (M : Matrix (Fin m) (Fin k) Rat) (numVars : Nat) :
    Array (Array Rat) := Id.run do
  let nv := min numVars k
  let mut mat : Array (Array Rat) :=
    Array.ofFn (n := m) fun i => Array.ofFn (n := k) fun j => M i j
  let mut rowNnz : Array Nat := Array.ofFn (n := m) fun i => Id.run do
    let mut cnt := 0
    for j in List.range nv do
      if (mat[i.val]!)[j]! != 0 then cnt := cnt + 1
    return cnt
  let mut used : Array Bool := Array.replicate m false
  for _ in List.range m do
    -- Pick an unused row with the fewest nonzero variable entries (> 0)
    let mut bestRow : Option Nat := none
    let mut bestNnz : Nat := nv + 1
    for r in List.range m do
      if !used[r]! then
        let cnt := rowNnz[r]!
        if cnt > 0 && cnt < bestNnz then
          bestNnz := cnt
          bestRow := some r
    if let some p := bestRow then
      -- Find a pivot column `col < nv` with `mat[p][col] ≠ 0`
      let mut pivCol : Option Nat := none
      for j in List.range nv do
        if pivCol.isNone then
          if (mat[p]!)[j]! != 0 then
            pivCol := some j
      if let some col := pivCol then
        used := used.set! p true
        let inv : Rat := ((mat[p]!)[col]!)⁻¹
        let scaledRow := mat[p]!.map (fun v => if v == 0 then 0 else v * inv)
        mat := mat.set! p scaledRow
        let mut nzCols : Array (Nat × Rat) := #[]
        for j in List.range k do
          let v := scaledRow[j]!
          if v != 0 then
            nzCols := nzCols.push (j, v)
        for r in List.range m do
          if r != p then
            let factor := (mat[r]!)[col]!
            if factor != 0 then
              let mut row := mat[r]!
              let mut cnt := rowNnz[r]!
              mat := mat.set! r #[]
              for (j, sv) in nzCols do
                let oldVal := row[j]!
                let newVal := oldVal - factor * sv
                if j < nv then
                  if oldVal == 0 && newVal != 0 then cnt := cnt + 1
                  else if oldVal != 0 && newVal == 0 then cnt := cnt - 1
                row := row.set! j newVal
              mat := mat.set! r row
              rowNnz := rowNnz.set! r cnt
  return mat

def solve (instructions : List Instruction) (name : String) : Int × Int :=
  let (names, idx) := collectNames instructions
  let n := names.size
  match idx[name]? with
  | none => ⟨0, 0⟩
  | some sIdx =>
    if hs : sIdx < n then
      let instArr := instructions.toArray
      let M := buildMatrix instArr idx n
      let mat := gaussJordanArray M n
      let R : Matrix (Fin instArr.size) (Fin (n + 2)) Rat :=
        Matrix.of fun i j => (mat[i.val]!)[j.val]!
      match (List.finRange instArr.size).find? (fun r => R r ⟨sIdx, by omega⟩ == 1) with
      | some r => ⟨(R r ⟨n, by omega⟩).num, (R r ⟨n + 1, by omega⟩).num⟩
      | none => ⟨0, 0⟩
    else ⟨0, 0⟩

def solvePart1 (instructions : List Instruction) : Int × Int :=
  solve instructions "SHOVEL"

def solvePart2 (instructions : List Instruction) : Int × Int :=
  solve instructions "X"

def part1 (input : String) : String :=
  toString (solvePart1 (parse input))

def part2 (input : String) : String :=
  toString (solvePart2 (parse input))

def specPart1 (instructions : List Instruction) (result : Int × Int) : Prop :=
  ∃ solution : Std.HashMap String (Int × Int),
    (∀ name, name ∈ solution ↔ (∃ instruction ∈ instructions, match instruction with
      | AdventOfCode2026.Day07.Instruction.fixed n _ _ => n = name
      | AdventOfCode2026.Day07.Instruction.relative n fn _ _ => n = name ∨ fn = name
      | AdventOfCode2026.Day07.Instruction.between n a b => n = name ∨ a = name ∨ b = name)) ∧
    (∀ instruction ∈ instructions, match instruction with
      | AdventOfCode2026.Day07.Instruction.fixed n x y => solution[n]! = ⟨x, y⟩
      | AdventOfCode2026.Day07.Instruction.relative n fn δx δy => solution[n]! = ⟨solution[fn]!.1 + δx, solution[fn]!.2 + δy⟩
      | AdventOfCode2026.Day07.Instruction.between n a b =>
          2 * solution[n]!.1 = solution[a]!.1 + solution[b]!.1 ∧
          2 * solution[n]!.2 = solution[a]!.2 + solution[b]!.2) ∧
    solution["SHOVEL"]? = some result

def specPart2 (instructions : List Instruction) (result : Int × Int) : Prop :=
  ∃ solution : Std.HashMap String (Int × Int),
    (∀ name, name ∈ solution ↔ (∃ instruction ∈ instructions, match instruction with
      | AdventOfCode2026.Day07.Instruction.fixed n _ _ => n = name
      | AdventOfCode2026.Day07.Instruction.relative n fn _ _ => n = name ∨ fn = name
      | AdventOfCode2026.Day07.Instruction.between n a b => n = name ∨ a = name ∨ b = name)) ∧
    (∀ instruction ∈ instructions, match instruction with
      | AdventOfCode2026.Day07.Instruction.fixed n x y => solution[n]! = ⟨x, y⟩
      | AdventOfCode2026.Day07.Instruction.relative n fn δx δy => solution[n]! = ⟨solution[fn]!.1 + δx, solution[fn]!.2 + δy⟩
      | AdventOfCode2026.Day07.Instruction.between n a b =>
          2 * solution[n]!.1 = solution[a]!.1 + solution[b]!.1 ∧
          2 * solution[n]!.2 = solution[a]!.2 + solution[b]!.2) ∧
    solution["X"]? = some result

def sampleInputPart1 : String :=
  "A is at 10606,13707
   B is +17,-161 from A
   C is -91,+60 from D
   E is at 10379,13888
   G is +0,-0 from H
   SHOVEL is between F and C
   F is at 9960,13817
   D is between E and B"

/-- Theorem statements to be proved in `AdventOfCode2026/Day07/Proof.lean`. -/
structure Correctness : Prop where
  part1_correct : ∀ xs, (∃! r, specPart1 xs r) → specPart1 xs (solvePart1 xs)
  part2_correct : ∀ xs, (∃! r, specPart2 xs r) → specPart2 xs (solvePart2 xs)
  part1_sample : solvePart1 (parse sampleInputPart1) = ⟨10185, 13797⟩

def dayEntry : DayEntry where
  day := 7
  title := "Day 07"
  modulePrefix := "AdventOfCode2026.Day07"
  part1 := part1
  part2 := part2

end AdventOfCode2026.Day07
