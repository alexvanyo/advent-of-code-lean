import AdventOfCode2026.Day

/-!
# Day 08 — Manual Runtime Code & Theorem Statements

Manually authored: runtime solver, pure specification, and `Correctness`.
LLMs generating proofs must NOT modify this file.
-/

namespace AdventOfCode2026.Day08

structure Problem where
  seed : String
  start : Nat
  length : Nat
  --
  validSeed : seed.length ≥ 2
  nonEmptyLength : length > 0

instance : Inhabited Problem where
  default := {
    seed := "ab"
    start := 0
    length := 1
    validSeed := by decide
    nonEmptyLength := by decide
  }

def parse (input : String) : Problem :=
  let lines := (input.splitOn "\n").filterMap (fun line =>
    let trimmed := line.trimAscii.toString
    if trimmed.isEmpty then none else some trimmed
  )
  let getField (key : String) : Option String :=
    lines.findSome? fun line =>
      match line.splitOn ": " with
      | [k, v] => if k == key then some v else none
      | _ => none
  let seed := (getField "Seed").getD ""
  let start := ((getField "Password start").bind String.toNat?).getD 0
  let length := ((getField "Password length").bind String.toNat?).getD 0
  if hSeed : seed.length ≥ 2 then
    if hLen : length > 0 then
      { seed, start, length, validSeed := hSeed, nonEmptyLength := hLen }
    else
      panic! "Invalid input: Password length must be > 0"
  else
    panic! "Invalid input: Seed must have length >= 2"

def getCharImpl (currSeed : List Char) (round : Nat) (index : Nat)
    (h : round < currSeed.length) : Char :=
  if hi : index < currSeed.length then
    currSeed[index]'hi
  else
    let nextSlice := ((currSeed.drop round).take (round + 1)).reverse
    have hslice : 0 < nextSlice.length := by
      simp [nextSlice]
      omega
    getCharImpl (currSeed ++ nextSlice) (round + 1) index (by simp; omega)
termination_by index + 1 - currSeed.length
decreasing_by
  simp_wf
  omega

def getChar (seed : String) (index : Nat) : Char :=
  let cs := seed.toList
  if h : 0 < cs.length then
    getCharImpl cs 0 index h
  else
    default

def solvePart1 (prob : Problem) : String := Id.run do
  let mut currSeed := prob.seed.toList
  let mut round := 0
  for _ in [:prob.start + prob.length] do
    if prob.start + prob.length > currSeed.length then
      currSeed := currSeed ++ ((currSeed.drop round).take (round + 1)).reverse
      round := round + 1
    else
      break
  return String.ofList ((currSeed.drop (prob.start - 1)).take prob.length)

def getCharFast (seed : String) (hSeed : seed.length ≥ 2) (index : Nat) : Char :=
  let cs := seed.toList
  if h : index < cs.length then
    cs[index]
  else
    let d := index - cs.length
    let t := Nat.sqrt (2 * d)
    let r := if t * (t + 1) ≤ 2 * d then t else t - 1
    let j := d - r * (r + 1) / 2
    let smallerIndex := 2 * r - j
    getCharFast seed hSeed smallerIndex
termination_by index
decreasing_by
  have hcs : cs.length ≥ 2 := by
    have : cs.length = seed.length := String.length_toList
    omega
  have hr : r * (r + 1) ≤ 2 * d := by
    dsimp only [r]
    split
    · assumption
    · have hsq : t * t ≤ 2 * d := Nat.sqrt_le (2 * d)
      cases ht : t with
      | zero => simp
      | succ k =>
        rw [ht] at hsq
        simp only [Nat.add_sub_cancel]
        exact Nat.le_trans (Nat.mul_le_mul_right (k + 1) (Nat.le_succ k)) hsq
  have h2r : 2 * r + 1 ≤ 2 + r * (r + 1) / 2 := by
    match r with
    | 0 | 1 | 2 => simp
    | r' + 3 =>
      have : 4 * (r' + 3) ≤ (r' + 3) * (r' + 3 + 1) := by
        rw [Nat.mul_comm (r' + 3)]
        exact Nat.mul_le_mul_right (r' + 3) (by omega)
      omega
  change 2 * r - j < index
  omega

def solvePart2 (prob : Problem) : String :=
  let actualStart := prob.start + 100000000000000 - 1
  String.ofList (List.ofFn fun (n : Fin prob.length) =>
    getCharFast prob.seed prob.validSeed (actualStart + n.val))

def part1 (input : String) : String :=
  toString (solvePart1 (parse input))

def part2 (input : String) : String :=
  toString (solvePart2 (parse input))

def specPart1 (prob : Problem) (result : String) : Prop :=
  result.length = prob.length ∧
  result.toList.zipIdx.all (fun ⟨c, idx⟩ => getChar prob.seed (prob.start - 1 + idx) = c)

def specPart2 (prob : Problem) (result : String) : Prop :=
  result.length = prob.length ∧
  result.toList.zipIdx.all (fun ⟨c, idx⟩ => getChar prob.seed (prob.start + 100000000000000 - 1 + idx) = c)

def sampleInputPart1 : String :=
  "Seed: abcde
  Password start: 60
  Password length: 8"

def sampleInputPart2 : String :=
  "Seed: abcde
  Password start: 60
  Password length: 8"

/-- Theorem statements to be proved in `AdventOfCode2026/Day08/Proof.lean`. -/
structure Correctness : Prop where
  part1_correct : ∀ prob : Problem, specPart1 prob (solvePart1 prob)
  part2_correct : ∀ prob : Problem, specPart2 prob (solvePart2 prob)
  part1_sample : solvePart1 (parse sampleInputPart1) = "dceacbed"
  part2_sample : solvePart2 (parse sampleInputPart2) = "edebcaac"

def dayEntry : DayEntry where
  day := 8
  title := "Day 08"
  modulePrefix := "AdventOfCode2026.Day08"
  part1 := part1
  part2 := part2

end AdventOfCode2026.Day08
