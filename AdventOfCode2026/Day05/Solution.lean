import AdventOfCode2026.Day
import Std.Data.HashSet

/-!
# Day 05 — Manual Runtime Code & Theorem Statements

Manually authored: runtime solver, pure specification, and `Correctness`.
LLMs generating proofs must NOT modify this file.
-/

namespace AdventOfCode2026.Day05

inductive MicrowaveButton where
  | append (value : Nat)
  | multiply (value : Nat)
  | divide (value : Nat)
  | replace (a : Nat) (b : Nat)
  | octal
  | backspace

/-- Generates all lists of exact length `k` using elements from `xs` (with replacement). -/
def tuplesOfLength {α : Type} (xs : List α) : Nat → List (List α)
  | 0     => [[]]
  | k + 1 =>
    let sub := tuplesOfLength xs k
    xs.flatMap fun x => sub.map (x :: ·)

/-- Generates all lists from length `0` up to `maxLen` using elements from `xs`. -/
def tuplesUpTo {α : Type} (xs : List α) (maxLen : Nat) : List (List α) :=
  (List.range (maxLen + 1)).flatMap (tuplesOfLength xs)

def pressButton (curr : Nat) (button : MicrowaveButton) : Nat :=
  match button with
    | .append value =>
      let nextStr := if curr == 0 then toString value else toString curr ++ toString value
      let next := nextStr.toNat!
      if next < 10000 then next else curr
    | .multiply value =>
      let next := curr * value
      if next < 10000 then next else curr
    | .divide value =>
      curr / value
    | .replace a b =>
      let next := ((toString curr).replace (toString a) (toString b)).toNat!
      if next < 10000 then next else curr
    | .octal =>
      let next := (String.ofList (Nat.toDigits 8 curr)).toNat!
      if next < 10000 then next else curr
    | .backspace =>
      curr / 10

def pressSequence (seq : List MicrowaveButton) : Nat :=
  seq.foldl pressButton 0

def parseButton (token : String) : Option MicrowaveButton := do
  let inner ← (token.trimAscii.toString.dropPrefix? "[").bind fun s => s.dropSuffix? "]"
  let s := inner.toString
  if s == "oct" then
    some .octal
  else if s == "bksp" then
    some .backspace
  else if let some rest := s.dropPrefix? "*" then
    rest.toString.toNat?.map .multiply
  else if let some rest := s.dropPrefix? "/" then
    rest.toString.toNat?.map .divide
  else
    match s.splitOn "->" with
    | [a, b] =>
      let aVal ← a.toNat?
      let bVal ← b.toNat?
      some (.replace aVal bVal)
    | _ =>
      s.toNat?.map .append

def parse (input : String) : List MicrowaveButton :=
  ((input.splitOn "\n").flatMap (·.splitOn " ")).filterMap parseButton

def solvePart1 (buttons : List MicrowaveButton) : Nat :=
  ((tuplesUpTo buttons 3).map pressSequence).eraseDups.sum

def bfsLoop (buttons : List MicrowaveButton) : Nat → List Nat → Std.HashSet Nat → Std.HashSet Nat
  | 0, _, searched => searched
  | _, [], searched => searched
  | fuel + 1, curr :: rest, searched =>
    let (nextRest, nextSearched) := buttons.foldl (fun (q, s) button =>
      let next := pressButton curr button
      if !s.contains next then (next :: q, s.insert next) else (q, s)
    ) (rest, searched)
    bfsLoop buttons fuel nextRest nextSearched

def solvePart2 (buttons : List MicrowaveButton) : Nat :=
  (bfsLoop buttons 10000 [0] (Std.HashSet.emptyWithCapacity.insert 0)).toList.sum

def part1 (input : String) : String :=
  toString (solvePart1 (parse input))

def part2 (input : String) : String :=
  toString (solvePart2 (parse input))

def specPart1 (buttons : List MicrowaveButton) (maxLength : Nat) (result : Nat) : Prop :=
  ∃ reachable : List Nat,
    reachable.Nodup ∧
    (∀ v, v ∈ reachable ↔
      ∃ seq : List MicrowaveButton,
        seq.length ≤ maxLength ∧
        (∀ button ∈ seq, button ∈ buttons) ∧
        pressSequence seq = v) ∧
    result = reachable.sum

def specPart2 (buttons : List MicrowaveButton) (result : Nat) : Prop :=
  ∃ reachable : List Nat,
    reachable.Nodup ∧
    (∀ v, v ∈ reachable ↔
      ∃ seq : List MicrowaveButton,
        (∀ button ∈ seq, button ∈ buttons) ∧
        pressSequence seq = v) ∧
    result = reachable.sum

def sampleInputPart1 : String :=
  "[9] [*9] [/2] [1->9] [oct] [bksp]"

def sampleInputPart2 : String :=
  "[9] [*9] [/2] [1->9] [oct] [bksp]"

/-- Theorem statements to be proved in `AdventOfCode2026/Day05/Proof.lean`. -/
structure Correctness : Prop where
  part1_correct : ∀ buttons, specPart1 buttons 3 (solvePart1 buttons)
  part2_correct : ∀ buttons, specPart2 buttons (solvePart2 buttons)
  part1_sample : solvePart1 (parse sampleInputPart1) = 4268
  part2_sample : solvePart2 (parse sampleInputPart2) = 35332647

def dayEntry : DayEntry where
  day := 5
  title := "Day 05"
  modulePrefix := "AdventOfCode2026.Day05"
  part1 := part1
  part2 := part2

end AdventOfCode2026.Day05
