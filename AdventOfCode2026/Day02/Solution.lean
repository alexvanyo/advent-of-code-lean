import AdventOfCode2026.Day
import Std.Data.HashMap

/-!
# Day 02 — Manual Runtime Code & Theorem Statements

Manually authored: runtime solver, pure specification, and `Correctness`.
LLMs generating proofs must NOT modify this file.
-/

namespace AdventOfCode2026.Day02

/-- Parse newline-separated natural numbers, ignoring empty or non-numeric lines. -/
def parse (input : String) : List (Fin 6) :=
  input.toList.filterMap (fun char =>
    match char with
      | 'r' => some 0
      | 'o' => some 1
      | 'y' => some 2
      | 'g' => some 3
      | 'b' => some 4
      | 'v' => some 5
      | _ => none
  )

def correctStepLength (currPos : Fin 6) (next : Fin 6) : Nat :=
  if currPos < next then
    next.val - currPos.val
  else
    next.val + 6 - currPos.val

def solvePart1WithPos (xs : List (Fin 6)) (pos : Fin 6) : Nat :=
  match xs with
    | [] => 0
    | x :: xs =>
      let step := correctStepLength pos x
      step + solvePart1WithPos xs (Fin.ofNat 6 (pos + step))

def solvePart1 (xs : List (Fin 6)) : Nat :=
  solvePart1WithPos xs 0

def solvePart2WithPos (map : Std.HashMap (Fin 6) Nat) (pos : Fin 6) : Nat := Id.run do
  for i in [0, 5, 4, 3, 2, 1] do
    let testPos := Fin.ofNat 6 (pos + i)
    match h : map[testPos]? with
    | some (c + 1) =>
      let step := correctStepLength pos testPos
      let updatedMap := map.insert testPos c
      return step + solvePart2WithPos updatedMap (Fin.ofNat 6 (pos + step))
    | _ => continue
  return 0
termination_by
  map.getD 0 0 + map.getD 1 0 + map.getD 2 0 +
  map.getD 3 0 + map.getD 4 0 + map.getD 5 0
decreasing_by
  have hget : map.getD (Fin.ofNat 6 (pos + i)) 0 = c + 1 := by
    rw [Std.HashMap.getD_eq_getD_getElem?, h]; rfl
  simp only [Std.HashMap.getD_insert]
  generalize Fin.ofNat 6 (pos + i) = t at hget ⊢
  match t with
  | 0 | 1 | 2 | 3 | 4 | 5 => simp at *; omega

def solvePart2 (xs : List (Fin 6)) : Nat :=
  solvePart2WithPos ((xs.groupByKey (·)).map (fun _ v => v.length)) 0

def part1 (input : String) : String :=
  toString (solvePart1 (parse input))

def part2 (input : String) : String :=
  toString (solvePart2 (parse input))

def specPart1WithPos (xs : List (Fin 6)) (pos : Fin 6) (result : Nat) : Prop :=
  match xs with
  | [] => result = 0
  | x :: xs =>
    let step := correctStepLength pos x
    ∃ result2 : Nat,
      specPart1WithPos xs (Fin.ofNat 6 (pos + step)) result2 ∧
      result = step + result2

def specPart1 (xs : List (Fin 6)) (result : Nat) : Prop :=
  specPart1WithPos xs 0 result

def specPart2 (xs : List (Fin 6)) (result : Nat) : Prop :=
  (∃ best : List (Fin 6), best.Perm xs ∧ specPart1 best result) ∧
  (∀ other : List (Fin 6), other.Perm xs → ∀ r : Nat, specPart1 other r → result ≥ r)

def sampleInputPart1 : String :=
  "obbvb"

def sampleInputPart2 : String :=
  "roygbvroygbvroygbv"

/-- Theorem statements to be proved in `AdventOfCode2026/Day02/Proof.lean`. -/
structure Correctness : Prop where
  part1_correct : ∀ xs : List (Fin 6), specPart1 xs (solvePart1 xs)
  part2_correct : ∀ xs : List (Fin 6), specPart2 xs (solvePart2 xs)
  part1_sample : solvePart1 (parse sampleInputPart1) = 16
  part2_sample : solvePart2 (parse sampleInputPart2) = 103

def dayEntry : DayEntry where
  day := 2
  title := "Day 02"
  modulePrefix := "AdventOfCode2026.Day02"
  part1 := part1
  part2 := part2

end AdventOfCode2026.Day02
