#!/usr/bin/env bash
set -euo pipefail

if [[ $# -ne 1 ]] || ! [[ "$1" =~ ^[0-9]+$ ]]; then
  echo "Usage: $0 <day-number>" >&2
  exit 1
fi

DAY_NUM=$((10#$1))
if (( DAY_NUM < 1 || DAY_NUM > 25 )); then
  echo "Error: day number must be between 1 and 25." >&2
  exit 1
fi

DAY_PAD=$(printf "%02d" "$DAY_NUM")
DAY_DIR="AdventOfCode2026/Day${DAY_PAD}"
SOL_FILE="${DAY_DIR}/Solution.lean"
PROOF_FILE="${DAY_DIR}/Proof.lean"

if [[ -e "$DAY_DIR" ]]; then
  echo "Error: ${DAY_DIR} already exists." >&2
  exit 1
fi

mkdir -p "$DAY_DIR"

cat > "$SOL_FILE" <<EOF
import AdventOfCode2026.Day

/-!
# Day ${DAY_PAD} — Manual Runtime Code & Theorem Statements

Manually authored: runtime solver, pure specification, and \`Correctness\`.
LLMs generating proofs must NOT modify this file.
-/

namespace AdventOfCode2026.Day${DAY_PAD}

def parse (input : String) : List String :=
  (input.splitOn "\n").filterMap (fun line =>
    let trimmed := line.trimAscii.toString
    if trimmed.isEmpty then none else some trimmed
  )

def solvePart1 (_xs : List String) : Nat :=
  0

def solvePart2 (_xs : List String) : Nat :=
  0

def part1 (input : String) : String :=
  toString (solvePart1 (parse input))

def part2 (input : String) : String :=
  toString (solvePart2 (parse input))

def specPart1 (_xs : List String) (result : Nat) : Prop :=
  result = 0

def specPart2 (_xs : List String) (result : Nat) : Prop :=
  result = 0

def sampleInputPart1 : String :=
  ""

def sampleInputPart2 : String :=
  ""

/-- Theorem statements to be proved in \`AdventOfCode2026/Day${DAY_PAD}/Proof.lean\`. -/
structure Correctness : Prop where
  part1_correct : ∀ xs, specPart1 xs (solvePart1 xs)
  part2_correct : ∀ xs, specPart2 xs (solvePart2 xs)
  part1_sample : solvePart1 (parse sampleInputPart1) = 0
  part2_sample : solvePart2 (parse sampleInputPart2) = 0

def dayEntry : DayEntry where
  day := ${DAY_NUM}
  title := "Day ${DAY_PAD}"
  modulePrefix := "AdventOfCode2026.Day${DAY_PAD}"
  part1 := part1
  part2 := part2

end AdventOfCode2026.Day${DAY_PAD}
EOF

cat > "$PROOF_FILE" <<EOF
import Mathlib.Tactic
import AdventOfCode2026.Day${DAY_PAD}.Solution

/-!
# Day ${DAY_PAD} — Machine-Checked Proofs

Generated / filled in to prove \`Correctness\` from \`Solution.lean\` without \`sorry\`,
\`native_decide\`, or custom axioms.
-/

namespace AdventOfCode2026.Day${DAY_PAD}

theorem correctness : Correctness where
  part1_correct := fun _ => rfl
  part2_correct := fun _ => rfl
  part1_sample := rfl
  part2_sample := rfl

end AdventOfCode2026.Day${DAY_PAD}
EOF

echo "Created ${SOL_FILE} and ${PROOF_FILE}."
echo "Next steps:"
echo "  1. Implement runtime code and theorem statements in ${SOL_FILE}."
echo "  2. Register Day${DAY_PAD}:"
echo "     - Add \`import AdventOfCode2026.Day${DAY_PAD}.Solution\` and \`Day${DAY_PAD}.dayEntry\` to AdventOfCode2026/Registry.lean"
echo "     - Add \`import AdventOfCode2026.Day${DAY_PAD}.Proof\` to AdventOfCode2026.lean"
echo "  3. Ask an LLM to fill in ${PROOF_FILE} (without touching ${SOL_FILE})."
echo "  4. Build, verify proofs, and run on your input:"
echo "       ./scripts/solve.sh ${DAY_NUM}"
