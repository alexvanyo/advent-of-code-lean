import AdventOfCode2026.Day
import AdventOfCode2026.Example.Solution
import AdventOfCode2026.Day01.Solution
import AdventOfCode2026.Day02.Solution
import AdventOfCode2026.Day03.Solution
import AdventOfCode2026.Day04.Solution
import AdventOfCode2026.Day05.Solution
import AdventOfCode2026.Day06.Solution
import AdventOfCode2026.Day07.Solution
import AdventOfCode2026.Day08.Solution
import AdventOfCode2026.Day09.Solution

namespace AdventOfCode2026

/-- All registered days, in order. Keep this importing only `Solution` modules so `aoc` and `verify` link fast. -/
def allDays : List DayEntry := [
  Example.dayEntry,
  Day01.dayEntry,
  Day02.dayEntry,
  Day03.dayEntry,
  Day04.dayEntry,
  Day05.dayEntry,
  Day06.dayEntry,
  Day07.dayEntry,
  Day08.dayEntry,
  Day09.dayEntry
]

/-- Look up a registered day by number. -/
def findDay? (n : Nat) : Option DayEntry :=
  allDays.find? (·.day == n)

end AdventOfCode2026
