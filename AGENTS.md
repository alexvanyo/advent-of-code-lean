# Agent Instructions for Advent of Code 2026 (Lean 4)

This repository uses a strict separation between **manually written code/specifications** and **LLM-generated proofs**.

## Strict Rules

1. **Never modify `Solution.lean` files.**
   - Files matching `AdventOfCode2026/*/Solution.lean` contain manually authored runtime code, specifications, and theorem statements (`structure Correctness : Prop`).
   - Do **not** edit, weaken, rephrase, or add helpers to any `Solution.lean` file unless the user explicitly asks you to modify it.
   - If a theorem statement in `Solution.lean` appears false or unprovable as written, **stop and report** the issue (with a counterexample or explanation) to the user rather than changing `Solution.lean`.

2. **Write proofs only in `Proof.lean`.**
   - Put all helper lemmas and proofs in `AdventOfCode2026/DayXX/Proof.lean` to prove `theorem correctness : Correctness`.

3. **No soundness escapes.**
   - Do **not** use `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, or `@[implemented_by]`.
   - Every proof must depend exclusively on Lean's standard axioms: `propext`, `Classical.choice`, and `Quot.sound`.

4. **Always verify before finishing.**
   - Run:
     ```bash
     lake build && lake exe verify <day>
     ```
   - Confirm that `git diff AdventOfCode2026/*/Solution.lean` is empty.

5. **Do not volunteer logic catches or algorithm spoilers.**
   - When answering Lean syntax, typechecking, or compiler questions, answer **only** what was asked.
   - Do **not** proactively point out logic bugs, edge cases, or algorithm hints in `Solution.lean` unless explicitly asked (or when a requested proof attempt hits a false/unprovable theorem statement, per Rule 1).
