namespace AdventOfCode2026

/--
Metadata and runtime entry point for an Advent of Code day.

Each day is split into two modules:
- `AdventOfCode2026.DayXX.Solution` (manually written): runtime solver (`part1`, `part2`),
  pure specification, `structure Correctness : Prop`, and `dayEntry : DayEntry`.
- `AdventOfCode2026.DayXX.Proof` (LLM-generated): proves `theorem correctness : Correctness`,
  which `lake exe verify` checks directly against the compiled `.olean` environment
  without needing to link Mathlib into the runtime executables.
-/
structure DayEntry where
  /-- Day number (1–25, or 0 for the starter example). -/
  day : Nat
  /-- Human-readable label, e.g. `"Day 01"`. -/
  title : String
  /-- Module prefix, e.g. `"AdventOfCode2026.Day01"`. -/
  modulePrefix : String
  /-- Runtime solver for Part 1. -/
  part1 : String → String
  /-- Runtime solver for Part 2. -/
  part2 : String → String

end AdventOfCode2026
