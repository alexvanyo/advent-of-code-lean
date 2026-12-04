import AdventOfCode2026.Registry
import AdventOfCode2026.GenRegistry

open AdventOfCode2026

private def padDay (n : Nat) : String :=
  if n < 10 then s!"0{n}" else s!"{n}"

private def formatDuration (ns : Nat) : String :=
  if ns < 1_000 then
    s!"{ns} ns"
  else if ns < 1_000_000 then
    let us := ns / 1_000
    let frac := (ns % 1_000) / 100
    s!"{us}.{frac} µs"
  else if ns < 1_000_000_000 then
    let ms := ns / 1_000_000
    let frac := (ns % 1_000_000) / 10_000
    let fracStr := if frac < 10 then s!"0{frac}" else s!"{frac}"
    s!"{ms}.{fracStr} ms"
  else
    let s := ns / 1_000_000_000
    let frac := (ns % 1_000_000_000) / 1_000_000
    let fracStr :=
      if frac < 10 then s!"00{frac}"
      else if frac < 100 then s!"0{frac}"
      else s!"{frac}"
    s!"{s}.{fracStr} s"

private def formatSpeedup (baseNs genNs : Nat) : String :=
  if genNs == 0 then "∞×"
  else
    let scaled := (baseNs * 100) / genNs
    let whole := scaled / 100
    let frac := scaled % 100
    let fracStr := if frac < 10 then s!"0{frac}" else s!"{frac}"
    s!"{whole}.{fracStr}×"

private def usage : String :=
  String.intercalate "\n" [
    "Usage:",
    "  lake exe aoc-gen --list                      List days with GenSolution",
    "  lake exe aoc-gen <day> [input-file]          Run GenSolution with timing",
    "  lake exe aoc-gen <day> -                     Read puzzle input from stdin",
    "  lake exe aoc-gen --compare <day> [input]     Compare Solution vs GenSolution with timing",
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

@[noinline]
private def evalInIO (f : String → String) (input : String) : IO String :=
  return f input

private def runTimed (f : String → String) (input : String) : IO (String × Nat) := do
  let t0 ← IO.monoNanosNow
  let ans ← evalInIO f input
  let t1 ← IO.monoNanosNow
  return (ans, t1 - t0)

private def readInput (dayNum : Nat) (rest : List String) : IO (Option String) := do
  match rest with
  | ["-"] => return some (← readAllStdin)
  | [path] => return some (← IO.FS.readFile path)
  | [] =>
    let defaultPath : System.FilePath := s!"inputs/day{padDay dayNum}.txt"
    if ← defaultPath.pathExists then
      return some (← IO.FS.readFile defaultPath)
    else
      IO.eprintln s!"Error: input file '{defaultPath}' not found."
      IO.eprintln s!"Place your puzzle input at '{defaultPath}' or pass a path explicitly."
      return none
  | _ =>
    IO.eprintln usage
    return none

private def runSingle (dayNum : Nat) (rest : List String) : IO UInt32 := do
  let some d := findGenDay? dayNum
    | do
      IO.eprintln s!"Error: day {dayNum} does not have a GenSolution registered in AdventOfCode2026/GenRegistry.lean."
      return 1
  let some input ← readInput dayNum rest
    | return 1
  IO.println s!"=== Day {padDay d.day}: {d.title} ==="
  let (p1, t1) ← runTimed d.part1 input
  IO.println s!"Part 1: {p1}  ({formatDuration t1})"
  let (p2, t2) ← runTimed d.part2 input
  IO.println s!"Part 2: {p2}  ({formatDuration t2})"
  return 0

private def runCompare (dayNum : Nat) (rest : List String) : IO UInt32 := do
  let some dg := findGenDay? dayNum
    | do
      IO.eprintln s!"Error: day {dayNum} does not have a GenSolution registered in AdventOfCode2026/GenRegistry.lean."
      return 1
  let some dm := findDay? dayNum
    | do
      IO.eprintln s!"Error: day {dayNum} is not registered in AdventOfCode2026/Registry.lean."
      return 1
  let some input ← readInput dayNum rest
    | return 1
  IO.println s!"=== Day {padDay dayNum}: Solution vs GenSolution ==="
  let (mp1, mt1) ← runTimed dm.part1 input
  let (gp1, gt1) ← runTimed dg.part1 input
  let match1 := if mp1 == gp1 then "OK" else s!"MISMATCH ({mp1} vs {gp1})"
  IO.println s!"Part 1: {gp1}  [{match1}]"
  IO.println s!"  Solution:    {formatDuration mt1}"
  IO.println s!"  GenSolution: {formatDuration gt1}  ({formatSpeedup mt1 gt1} speedup)"
  let (mp2, mt2) ← runTimed dm.part2 input
  let (gp2, gt2) ← runTimed dg.part2 input
  let match2 := if mp2 == gp2 then "OK" else s!"MISMATCH ({mp2} vs {gp2})"
  IO.println s!"Part 2: {gp2}  [{match2}]"
  IO.println s!"  Solution:    {formatDuration mt2}"
  IO.println s!"  GenSolution: {formatDuration gt2}  ({formatSpeedup mt2 gt2} speedup)"
  return if mp1 == gp1 && mp2 == gp2 then 0 else 1

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--list"] | ["-l"] =>
    for d in allGenDays do
      IO.println s!"Day {padDay d.day}: {d.title} ({d.modulePrefix})"
    return 0
  | ["--help"] | ["-h"] | [] =>
    IO.println usage
    return 0
  | "--compare" :: dayStr :: rest | "-c" :: dayStr :: rest =>
    let some dayNum := dayStr.toNat?
      | do
        IO.eprintln s!"Error: invalid day number '{dayStr}'."
        IO.eprintln usage
        return 1
    runCompare dayNum rest
  | dayStr :: "--compare" :: rest | dayStr :: "-c" :: rest =>
    let some dayNum := dayStr.toNat?
      | do
        IO.eprintln s!"Error: invalid day number '{dayStr}'."
        IO.eprintln usage
        return 1
    runCompare dayNum rest
  | dayStr :: rest =>
    let some dayNum := dayStr.toNat?
      | do
        IO.eprintln s!"Error: invalid day number '{dayStr}'."
        IO.eprintln usage
        return 1
    runSingle dayNum rest
