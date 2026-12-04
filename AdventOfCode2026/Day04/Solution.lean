import AdventOfCode2026.Day
import Mathlib.Algebra.Order.Floor.Defs

/-!
# Day 04 — Manual Runtime Code & Theorem Statements

Manually authored: runtime solver, pure specification, and `Correctness`.
LLMs generating proofs must NOT modify this file.
-/

namespace AdventOfCode2026.Day04

def parse (input : String) : List (List (Option Char)) :=
  (input.splitOn "\n").filterMap (fun line =>
    let trimmed := line.trimAscii.toString
    if trimmed.isEmpty then none else some (trimmed.toList.map (fun | '?' => none | c => some c))
  )

def solveBarcode (barcode : List (Option Char)) : Nat :=
  let results := (List.range' 1 barcode.length).attach.map (fun ⟨sLength, hsLen⟩ => Id.run do
    have hsPos : 0 < sLength := by
      rw [List.mem_range'] at hsLen; omega
    have hsLe : sLength ≤ barcode.length := by
      rw [List.mem_range'] at hsLen; omega
    let mut seq : { l : List (Option Char) // l.length = sLength } :=
      ⟨barcode.take sLength, by simp [hsLe]⟩
    for h : i in [sLength:barcode.length] do
      have hi : i < barcode.length := h.upper
      let barcodeCharOpt := barcode[i]'hi
      have hmod : i % sLength < seq.val.length := by
        rw [seq.property]; exact Nat.mod_lt i hsPos
      let seqCharOpt := seq.val[i % sLength]'hmod
      if barcodeCharOpt = seqCharOpt then
        continue
      else if seqCharOpt.isNone then
        seq := ⟨seq.val.set (i % sLength) barcodeCharOpt, by simp [seq.property]⟩
      else if barcodeCharOpt.isNone then
        continue
      else
        return barcode.length
    return sLength
  )
  results.min?.getD 1

def solvePart1 (barcodes : List (List (Option Char))) : Nat :=
  (barcodes.map solveBarcode).sum

def solvePart2 (barcodes : List (List (Option Char))) : Nat :=
  solveBarcode barcodes.flatten

def part1 (input : String) : String :=
  toString (solvePart1 (parse input))

def part2 (input : String) : String :=
  toString (solvePart2 (parse input))

def sequenceWorksForBarcode (sequence : List Char) (barcode : List (Option Char)) : Prop :=
  !sequence.isEmpty ∧
  barcode.zipIdx.all (fun (optC, i) => match optC with
    | some c => sequence[i % sequence.length]? = some c
    | none => True
  )

def minimumForBarcode (barcode : List (Option Char)) (result : Nat): Prop :=
  ∃ correctSequence : List Char,
    sequenceWorksForBarcode correctSequence barcode ∧
    result = correctSequence.length ∧
    ∀ possibleCorrectSequence : List Char,
      sequenceWorksForBarcode possibleCorrectSequence barcode →
      result <= possibleCorrectSequence.length

def specPart1 (barcodes : List (List (Option Char))) (result : Nat) : Prop :=
  ∃ barcodeResults : List Nat, result = barcodeResults.sum ∧ List.Forall₂ minimumForBarcode barcodes barcodeResults

def specPart2 (barcodes : List (List (Option Char))) (result : Nat) : Prop :=
  specPart1 [barcodes.flatten] result

def sampleInputPart1 : String :=
  "rgbrgbrgbr
   ?rv
   o??v???y
   ??bg?v??
   ??b?????
   ???"

def sampleInputPart2 : String :=
  "rro??
   ?g
   ?g???
   ??r?????
   ??g?
   ??
   yy?v?o
   ???v
   b?g??
   ?y??v?or
   ????r?o
   ??
   ?????
   ?r??v?r"

/-- Theorem statements to be proved in `AdventOfCode2026/Day04/Proof.lean`. -/
structure Correctness : Prop where
  part1_correct : ∀ xs, (∀ b ∈ xs, b ≠ []) → specPart1 xs (solvePart1 xs)
  part2_correct : ∀ xs, (∀ b ∈ xs, b ≠ []) → specPart2 xs (solvePart2 xs)
  part1_sample : solvePart1 (parse sampleInputPart1) = 16
  part2_sample : solvePart2 (parse sampleInputPart2) = 16

def dayEntry : DayEntry where
  day := 4
  title := "Day 04"
  modulePrefix := "AdventOfCode2026.Day04"
  part1 := part1
  part2 := part2

end AdventOfCode2026.Day04
