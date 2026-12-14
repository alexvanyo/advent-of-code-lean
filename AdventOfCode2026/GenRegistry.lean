import AdventOfCode2026.Day
import AdventOfCode2026.Day03.GenSolution
import AdventOfCode2026.Day04.GenSolution
import AdventOfCode2026.Day07.GenSolution
import AdventOfCode2026.Day08.GenSolution

namespace AdventOfCode2026

/-- All registered runtime-optimal (`GenSolution`) days, in order. -/
def allGenDays : List DayEntry := [
  { day := 3
    title := "Day 03 (Gen)"
    modulePrefix := "AdventOfCode2026.Day03.Gen"
    part1 := Day03.Gen.part1
    part2 := Day03.Gen.part2 },
  { day := 4
    title := "Day 04 (Gen)"
    modulePrefix := "AdventOfCode2026.Day04.Gen"
    part1 := Day04.Gen.part1
    part2 := Day04.Gen.part2 },
  { day := 7
    title := "Day 07 (Gen)"
    modulePrefix := "AdventOfCode2026.Day07.Gen"
    part1 := Day07.Gen.part1
    part2 := Day07.Gen.part2 },
  { day := 8
    title := "Day 08 (Gen)"
    modulePrefix := "AdventOfCode2026.Day08.Gen"
    part1 := Day08.Gen.part1
    part2 := Day08.Gen.part2 }
]

/-- Look up a registered `GenSolution` day by number. -/
def findGenDay? (n : Nat) : Option DayEntry :=
  allGenDays.find? (·.day == n)

end AdventOfCode2026
