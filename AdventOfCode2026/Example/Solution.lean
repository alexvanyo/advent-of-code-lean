import AdventOfCode2026.Day

/-!
# Example Day — Manual Runtime Code & Theorem Statements

This file demonstrates the split-file workflow:
- **You** write the runtime code (`parse`, `part1`, `part2`), mathematical specifications,
  and the `Correctness` structure containing all theorem statements.
- **An LLM** writes only `Proof.lean` to prove `theorem correctness : Correctness`,
  never modifying this file.
-/

namespace AdventOfCode2026.Example

/-- Parse newline-separated natural numbers, ignoring empty or non-numeric lines. -/
def parse (input : String) : List Nat :=
  (input.splitOn "\n").filterMap (fun line => line.trimAscii.toString.toNat?)

/-- Runtime Part 1: sum of parsed numbers. -/
def solvePart1 (xs : List Nat) : Nat :=
  xs.foldl (· + ·) 0

/-- Runtime Part 2: sum of squares of parsed numbers. -/
def solvePart2 (xs : List Nat) : Nat :=
  xs.foldl (fun acc x => acc + x * x) 0

def part1 (input : String) : String :=
  toString (solvePart1 (parse input))

def part2 (input : String) : String :=
  toString (solvePart2 (parse input))

/-- Pure mathematical specification for Part 1. -/
def specPart1 : List Nat → Nat
  | [] => 0
  | x :: xs => x + specPart1 xs

/-- Pure mathematical specification for Part 2. -/
def specPart2 : List Nat → Nat
  | [] => 0
  | x :: xs => x * x + specPart2 xs

/-- Sample puzzle input for sanity checking. -/
def sampleInput : String :=
  "1\n2\n3\n4"

/-- Sample parsed puzzle input for sanity checking. -/
def sampleParsed : List Nat :=
  [1, 2, 3, 4]

/--
Theorem statements to be proved in `AdventOfCode2026/Example/Proof.lean`.
All fields must be proved without `sorry`, `native_decide`, or custom axioms.
-/
structure Correctness : Prop where
  /-- Runtime `solvePart1` matches the recursive specification for all inputs. -/
  part1_eq_spec : ∀ xs : List Nat, solvePart1 xs = specPart1 xs
  /-- Runtime `solvePart2` matches the recursive specification for all inputs. -/
  part2_eq_spec : ∀ xs : List Nat, solvePart2 xs = specPart2 xs
  /-- Sample input produces the expected Part 1 output. -/
  part1_sample : solvePart1 sampleParsed = 10
  /-- Sample input produces the expected Part 2 output. -/
  part2_sample : solvePart2 sampleParsed = 30

def dayEntry : DayEntry where
  day := 0
  title := "Example"
  modulePrefix := "AdventOfCode2026.Example"
  part1 := part1
  part2 := part2

end AdventOfCode2026.Example
