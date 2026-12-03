import AdventOfCode2026.Registry
import AdventOfCode2026.Example.Solution

open AdventOfCode2026

private def padDay (n : Nat) : String :=
  if n < 10 then s!"0{n}" else s!"{n}"

private def usage : String :=
  String.intercalate "\n" [
    "Usage:",
    "  lake exe aoc --list               List registered days",
    "  lake exe aoc <day> [input-file]   Run Part 1 and Part 2 for <day>",
    "  lake exe aoc <day> -              Read puzzle input from stdin",
    "",
    "If [input-file] is omitted, reads from inputs/dayXX.txt."
  ]

private def readAllStdin : IO String := do
  let stdin ← IO.getStdin
  let mut acc := ""
  while true do
    let chunk ← stdin.getLine
    if chunk.isEmpty then
      break
    acc := acc ++ chunk
  return acc

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--list"] | ["-l"] =>
    for d in allDays do
      IO.println s!"Day {padDay d.day}: {d.title} ({d.modulePrefix})"
    return 0
  | ["--help"] | ["-h"] | [] =>
    IO.println usage
    return 0
  | dayStr :: rest =>
    let some dayNum := dayStr.toNat?
      | do
        IO.eprintln s!"Error: invalid day number '{dayStr}'."
        IO.eprintln usage
        return 1
    let some d := findDay? dayNum
      | do
        IO.eprintln s!"Error: day {dayNum} is not registered in AdventOfCode2026/Registry.lean."
        return 1
    let input ← match rest with
      | ["-"] => readAllStdin
      | [path] => IO.FS.readFile path
      | [] =>
        let defaultPath : System.FilePath := s!"inputs/day{padDay dayNum}.txt"
        if ← defaultPath.pathExists then
          IO.FS.readFile defaultPath
        else if dayNum == 0 then
          pure Example.sampleInput
        else
          IO.eprintln s!"Error: input file '{defaultPath}' not found."
          IO.eprintln s!"Place your puzzle input at '{defaultPath}' or pass a path explicitly."
          return 1
      | _ =>
        IO.eprintln usage
        return 1
    IO.println s!"=== Day {padDay d.day}: {d.title} ==="
    IO.println s!"Part 1: {d.part1 input}"
    IO.println s!"Part 2: {d.part2 input}"
    return 0
