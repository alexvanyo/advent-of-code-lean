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

def part1 (input : String) : String :=
  ""

def part2 (input : String) : String :=
  ""

/-- Theorem statements to be proved in \`AdventOfCode2026/Day${DAY_PAD}/Proof.lean\`. -/
structure Correctness : Prop where
  part1_correct : True
  part2_correct : True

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
  part1_correct := by sorry
  part2_correct := by sorry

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
