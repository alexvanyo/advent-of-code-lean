import AdventOfCode2026.Day
import Std.Data.HashSet

/-!
# Day 01 — Manual Runtime Code & Theorem Statements

Manually authored: runtime solver, pure specification, and `Correctness`.
LLMs generating proofs must NOT modify this file.
-/

namespace AdventOfCode2026.Day01

/-- Parse newline-separated natural numbers, ignoring empty or non-numeric lines. -/
def parse (input : String) : List Nat :=
  (input.splitOn "\n").filterMap (fun line => line.trimAscii.toString.toNat?)

def solvePart1 (xs : List Nat) : Nat :=
  let keyValues := xs.zip (xs.map xs.count)
  let map := Std.HashMap.ofList keyValues
  let sortedEntries := map.iter.toList.mergeSort (fun ⟨_, count1⟩ ⟨_, count2⟩ => count1 ≤ count2)
  let first3SortedEntries := sortedEntries.reverse.take 3
  first3SortedEntries.foldl (fun acc ⟨key, _⟩ => acc * key) 1

def solvePart2 (xs : List Nat) : Nat :=
  let keyValues := xs.zip (xs.map xs.count)
  let map := Std.HashMap.ofList keyValues
  let sortedEntries := map.iter.toList.mergeSort (fun ⟨_, count1⟩ ⟨_, count2⟩ => count1 ≤ count2)
  let first3SortedEntries := sortedEntries.take 3
  first3SortedEntries.foldl (fun acc ⟨key, _⟩ => acc * key) 1

def part1 (input : String) : String :=
  toString (solvePart1 (parse input))

def part2 (input : String) : String :=
  toString (solvePart2 (parse input))

def hasAtLeastThreeDistinct (xs : List Nat) : Prop :=
  ∃ a b c : Nat, a ∈ xs ∧ b ∈ xs ∧ c ∈ xs ∧ a ≠ b ∧ b ≠ c ∧ a ≠ c

def isMostFrequentExcluding (xs : List Nat) (excluded : List Nat) (x : Nat) : Prop :=
  x ∈ xs ∧ x ∉ excluded ∧ ∀ y ∈ xs, y ∉ excluded → xs.count y ≤ xs.count x

def isLeastFrequentExcluding (xs : List Nat) (excluded : List Nat) (x : Nat) : Prop :=
  x ∈ xs ∧ x ∉ excluded ∧ ∀ y ∈ xs, y ∉ excluded → xs.count y ≥ xs.count x

def specPart1 (xs : List Nat) (result : Nat) : Prop :=
  ∃ first second third : Nat,
    isMostFrequentExcluding xs [] first ∧
    isMostFrequentExcluding xs [first] second ∧
    isMostFrequentExcluding xs [first, second] third ∧
    result = first * second * third

def specPart2 (xs : List Nat) (result : Nat) : Prop :=
  ∃ first second third : Nat,
    isLeastFrequentExcluding xs [] first ∧
    isLeastFrequentExcluding xs [first] second ∧
    isLeastFrequentExcluding xs [first, second] third ∧
    result = first * second * third

def sampleInput : String :=
  "57
   57
   55
   57
   76
   78
   57
   45
   43
   78
   43
   76
   43
   78
   57
   45
   57
   76
   43
   43
   76"

/-- Theorem statements to be proved in `AdventOfCode2026/Day01/Proof.lean`. -/
structure Correctness : Prop where
  part1_correct : ∀ xs : List Nat, hasAtLeastThreeDistinct xs → specPart1 xs (solvePart1 xs)
  part2_correct : ∀ xs : List Nat, hasAtLeastThreeDistinct xs → specPart2 xs (solvePart2 xs)
  part1_sample : solvePart1 (parse sampleInput) = 186276
  part2_sample : solvePart2 (parse sampleInput) = 193050

def dayEntry : DayEntry where
  day := 1
  title := "Day 01"
  modulePrefix := "AdventOfCode2026.Day01"
  part1 := part1
  part2 := part2

end AdventOfCode2026.Day01
