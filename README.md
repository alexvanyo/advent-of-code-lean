# Advent of Code 2026 in Lean 4

Solving [Advent of Code 2026](https://adventofcode.com/2026) in **Lean 4** (with [Mathlib](https://github.com/leanprover-community/mathlib4)), formally proving every solution before submitting it.

## Workflow & Design

Each day is strictly split into two modules so that manually authored code and theorem statements stay completely separate from LLM-generated proofs:

- **`AdventOfCode2026/DayXX/Solution.lean`** *(manual)* — Runtime solver (`part1`, `part2`), mathematical specification, `structure Correctness : Prop`, and `dayEntry : DayEntry`. Keeping `Solution.lean` free of heavy `Mathlib.Tactic` imports keeps the `aoc` and `verify` executables fast to link.
- **`AdventOfCode2026/DayXX/Proof.lean`** *(LLM-generated)* — Imports `Mathlib.Tactic` (and any needed Mathlib modules) and proves `theorem correctness : Correctness`.

Before submitting an answer, `lake exe verify` loads each day's compiled `.olean` environment and enforces that:

1. `Correctness` and `dayEntry` are defined in `DayXX.Solution` (not forged in `Proof.lean`).
2. `correctness` is defined in `DayXX.Proof` and has exact type `Correctness`.
3. Both `correctness` and `dayEntry` (including `part1` and `part2`) depend **only** on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`) — rejecting `sorryAx`, `native_decide` (`Lean.ofReduceBool` / `Lean.trustCompiler`), and any custom `axiom`.

See [`AGENTS.md`](AGENTS.md) for the rules given to LLMs generating proofs.

## Project Layout

```text
.
├── AdventOfCode2026/
│   ├── Day.lean              # `DayEntry` structure
│   ├── Registry.lean         # Central registry of day solutions (imports `Solution` only)
│   └── Example/              # Starter example demonstrating the split-file pattern
│       ├── Solution.lean
│       └── Proof.lean
├── AdventOfCode2026.lean     # Root library module (imports all `Proof` modules)
├── Main.lean                 # CLI runner (`lake exe aoc`)
├── Verify.lean               # Proof & axiom verifier (`lake exe verify`)
├── scripts/
│   ├── new_day.sh            # Scaffolds a new day's Solution.lean + Proof.lean
│   └── solve.sh              # Runs build → verify → aoc (refuses to run unverified solutions)
├── inputs/                   # Local puzzle inputs (gitignored)
├── AGENTS.md                 # Proof-generation rules for LLMs
└── lakefile.toml
```

## Quick Start

```bash
# Fetch prebuilt Mathlib oleans (first time after clone)
lake exe cache get

# Build library, runner, and verifier
lake build

# Verify all registered proofs (zero sorry / standard axioms only)
lake exe verify

# Build, verify, and run the starter example (Day 0)
./scripts/solve.sh 0
```

## Solving a New Day

1. Scaffold the day's split files:
   ```bash
   ./scripts/new_day.sh 1
   ```
2. Write the runtime solver, specification, and `Correctness` theorem statements in `AdventOfCode2026/Day01/Solution.lean`.
3. Register the day:
   - Import `AdventOfCode2026.Day01.Solution` and add `Day01.dayEntry` in `AdventOfCode2026/Registry.lean`.
   - Import `AdventOfCode2026.Day01.Proof` in `AdventOfCode2026.lean`.
4. Have an LLM generate the proofs in `AdventOfCode2026/Day01/Proof.lean` (without touching `Solution.lean`).
5. Save your personal puzzle input to `inputs/day01.txt` (gitignored per Advent of Code guidelines) and run the gated pipeline:
   ```bash
   ./scripts/solve.sh 1
   ```
   This builds the project, verifies `Day01.correctness` uses only standard axioms with no `sorry`, and only then runs `lake exe aoc 1` to print your answers.
