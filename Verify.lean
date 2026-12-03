import Lean
import AdventOfCode2026.Registry

open Lean
open AdventOfCode2026

/-- The only axioms permitted in verified proofs and solutions. -/
private def allowedAxioms : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound]

private def strToName (s : String) : Name :=
  (s.splitOn ".").foldl Name.str .anonymous

private def collectAxiomsOf (env : Environment) (declName : Name) : IO (Array Name) := do
  let ctx : Core.Context := { fileName := "<verify>", fileMap := default }
  let (axioms, _) ← Core.CoreM.toIO (Lean.collectAxioms declName) ctx { env := env }
  return axioms

private def moduleOf? (env : Environment) (declName : Name) : Option Name := do
  let idx ← env.getModuleIdxFor? declName
  env.header.moduleNames[idx.toNat]?

private def checkAxioms (env : Environment) (declName : Name) : IO (List String) := do
  let axioms ← collectAxiomsOf env declName
  let forbidden := axioms.toList.filter (fun ax => !allowedAxioms.contains ax)
  if forbidden.isEmpty then
    return []
  else
    let rendered := String.intercalate ", " (forbidden.map toString)
    return [s!"  - `{declName}` depends on forbidden axiom(s): {rendered}"]

private def verifyDay (d : DayEntry) : IO Bool := do
  let prefixName := strToName d.modulePrefix
  let solutionMod := prefixName ++ `Solution
  let proofMod := prefixName ++ `Proof
  let specName := prefixName ++ `Correctness
  let proofName := prefixName ++ `correctness
  let dayEntryName := prefixName ++ `dayEntry

  let env ← importModules #[{ module := proofMod }] {} (trustLevel := 0)

  let mut errors : List String := []

  -- 1. Check `Correctness` exists and originates from `<Day>.Solution`.
  match env.find? specName with
  | none =>
    errors := errors ++ [s!"  - missing specification `{specName}`"]
  | some _ =>
    match moduleOf? env specName with
    | some modName =>
      if modName != solutionMod then
        errors := errors ++ [s!"  - `{specName}` must be defined in `{solutionMod}`, found `{modName}`"]
    | none =>
      errors := errors ++ [s!"  - could not determine defining module of `{specName}`"]

  -- 2. Check `correctness` exists, originates from `<Day>.Proof`, and has exact type `Correctness`.
  match env.find? proofName with
  | none =>
    errors := errors ++ [s!"  - missing proof `{proofName}`"]
  | some info =>
    match moduleOf? env proofName with
    | some modName =>
      if modName != proofMod then
        errors := errors ++ [s!"  - `{proofName}` must be defined in `{proofMod}`, found `{modName}`"]
    | none =>
      errors := errors ++ [s!"  - could not determine defining module of `{proofName}`"]
    if info.type != Expr.const specName [] then
      errors := errors ++ [s!"  - `{proofName}` does not have exact type `{specName}`"]

  -- 3. Check `dayEntry` exists and originates from `<Day>.Solution`.
  match env.find? dayEntryName with
  | none =>
    errors := errors ++ [s!"  - missing runtime entry `{dayEntryName}`"]
  | some _ =>
    match moduleOf? env dayEntryName with
    | some modName =>
      if modName != solutionMod then
        errors := errors ++ [s!"  - `{dayEntryName}` must be defined in `{solutionMod}`, found `{modName}`"]
    | none =>
      errors := errors ++ [s!"  - could not determine defining module of `{dayEntryName}`"]

  -- 4. Check axioms for both `correctness` (proof) and `dayEntry` (runtime solvers).
  if env.contains proofName then
    errors := errors ++ (← checkAxioms env proofName)
  if env.contains dayEntryName then
    errors := errors ++ (← checkAxioms env dayEntryName)

  if errors.isEmpty then
    let usedAxioms ← collectAxiomsOf env proofName
    let axSummary :=
      if usedAxioms.isEmpty then "no axioms"
      else String.intercalate ", " (usedAxioms.toList.map toString)
    IO.println s!"[PASS] Day {d.day} ({d.title}): `{proofName} : {specName}` verified ({axSummary})"
    return true
  else
    IO.eprintln s!"[FAIL] Day {d.day} ({d.title}):"
    for err in errors do
      IO.eprintln err
    return false

def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let targets ← match args with
    | [] => pure allDays
    | ["--help"] | ["-h"] =>
      IO.println "Usage: lake exe verify [day-number ...]"
      return 0
    | dayStrs =>
      let mut picked : List DayEntry := []
      for s in dayStrs do
        match s.toNat? with
        | none =>
          IO.eprintln s!"Error: invalid day number '{s}'."
          return 1
        | some n =>
          match findDay? n with
          | none =>
            IO.eprintln s!"Error: day {n} is not registered in AdventOfCode2026/Registry.lean."
            return 1
          | some d =>
            picked := picked ++ [d]
      pure picked

  let mut allOk := true
  for d in targets do
    let ok ← verifyDay d
    if !ok then
      allOk := false

  if allOk then
    IO.println s!"All {targets.length} day(s) verified with standard axioms only."
    return 0
  else
    IO.eprintln "Verification failed! Resolve all errors (including `sorry` and non-standard axioms) before submitting."
    return 1
