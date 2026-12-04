import AdventOfCode2026.Day
import Mathlib.Data.Set.Card

/-!
# Day 03 — Manual Runtime Code & Theorem Statements

Manually authored: runtime solver, pure specification, and `Correctness`.
LLMs generating proofs must NOT modify this file.
-/

namespace AdventOfCode2026.Day03

/-- Parse newline-separated natural numbers, ignoring empty or non-numeric lines. -/
def parse (input : String) : List (Nat × Nat) :=
  (input.splitOn "\n").zipIdx.flatMap (fun (line, i) =>
    line.trimAscii.toString.toList.zipIdx.filterMap (fun (char, j) =>
      match char with
      | '#' => some (j, i)
      | _ => none
    )
  )

def solvePart1 (trees : List (Nat × Nat)) : Nat := Id.run do
  if h : trees.isEmpty then
    return 0
  else
    have hne : trees ≠ [] := by simpa using h
    let treesSet := Std.HashSet.ofList trees
    let maxX := (trees.map Prod.fst).max (by simpa)
    let mut count := 0
    for ⟨x, y⟩ in treesSet do
      for i in [1:maxX + 1 - x] do
        if ⟨x + i, y⟩ ∈ treesSet ∧ ⟨x, y + i⟩ ∈ treesSet ∧ ⟨x + i, y + i⟩ ∈ treesSet then
          count := count + 1
    return count

def solvePart2 (trees : List (Nat × Nat)) : Nat := Id.run do
  if h : trees.isEmpty then
    return 0
  else
    have hne : trees ≠ [] := by simpa using h
    let treesSet := Std.HashSet.ofList trees
    let maxX := (trees.map Prod.fst).max (by simpa)
    let maxY := (trees.map Prod.snd).max (by simpa)
    let mut count := 0
    for ⟨x, y⟩ in treesSet do
      for i in [1:maxX + 1 - x] do
        for j in [0:maxY + 1 - y] do
          if j ≤ x ∧ ⟨x + i, y + j⟩ ∈ treesSet ∧ ⟨x - j, y + i⟩ ∈ treesSet ∧ ⟨x + i - j, y + j + i⟩ ∈ treesSet then
            count := count + 1
    return count

def part1 (input : String) : String :=
  toString (solvePart1 (parse input))

def part2 (input : String) : String :=
  toString (solvePart2 (parse input))

def specPart1 (trees : List (Nat × Nat)) (result : Nat) : Prop :=
  { ((x1, y1), (x2, y2)) : (Nat × Nat) × (Nat × Nat) | x2 > x1 ∧ y2 > y1 ∧ x2 - x1 = y2 - y1 ∧
    ⟨x1, y1⟩ ∈ trees ∧ ⟨x2, y2⟩ ∈ trees ∧ ⟨x1, y2⟩ ∈ trees ∧ ⟨x2, y1⟩ ∈ trees }.ncard = result

def distSq (p q : Nat × Nat) : Int :=
  ((p.1 : Int) - q.1) ^ 2 + ((p.2 : Int) - q.2) ^ 2

def specPart2 (trees : List (Nat × Nat)) (result : Nat) : Prop :=
  { s : Finset (Nat × Nat) |
    ∃ p1 p2 p3 p4 : Nat × Nat, ∃ lenSq : Int,
      lenSq ≥ 1 ∧
      s = {p1, p2, p3, p4} ∧
      distSq p1 p2 = lenSq ∧
      distSq p2 p3 = lenSq ∧
      distSq p3 p4 = lenSq ∧
      distSq p4 p1 = lenSq ∧
      distSq p1 p3 = 2 * lenSq ∧
      distSq p2 p4 = 2 * lenSq ∧
      p1 ∈ trees ∧ p2 ∈ trees ∧ p3 ∈ trees ∧ p4 ∈ trees }.ncard = result

def sampleInputPart1 : String :=
  "#.#.#
   .....
   #.#.#
   .....
   #.#.#"

def sampleInputPart2 : String :=
  "#.###
   .##.#
   ##.##
   .#.#.
   .##.#"

/-- Theorem statements to be proved in `AdventOfCode2026/Day03/Proof.lean`. -/
structure Correctness : Prop where
  part1_correct : ∀ trees : List (Nat × Nat), specPart1 trees (solvePart1 trees)
  part2_correct : ∀ trees : List (Nat × Nat), specPart2 trees (solvePart2 trees)
  part1_sample : solvePart1 (parse sampleInputPart1) = 5
  part2_sample : solvePart2 (parse sampleInputPart2) = 5

def dayEntry : DayEntry where
  day := 3
  title := "Day 03"
  modulePrefix := "AdventOfCode2026.Day03"
  part1 := part1
  part2 := part2

end AdventOfCode2026.Day03
