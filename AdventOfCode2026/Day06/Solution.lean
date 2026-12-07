import AdventOfCode2026.Day
import Mathlib.Data.Nat.Dist
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# Day 06 — Manual Runtime Code & Theorem Statements

Manually authored: runtime solver, pure specification, and `Correctness`.
LLMs generating proofs must NOT modify this file.
-/

namespace AdventOfCode2026.Day06

def parse (input : String) : List (Nat × List Nat) :=
  ((input.splitOn "\n").filterMap (fun line =>
    let trimmed := line.trimAscii.toString
    if trimmed.isEmpty then none else some trimmed
  )).map (fun line =>
    let a := line.splitOn "-"
    let i := a[0]!.toNat!
    let j := (a[1]!.splitOn ",").map String.toNat!
    ⟨i, j⟩
  )

def fullFixed : List (Nat × (Nat × Nat)) := [⟨1, ⟨47, 30⟩⟩, ⟨2, ⟨29, 59⟩⟩, ⟨3, ⟨56, 35⟩⟩]

def bfsFrom (adj : Std.HashMap Nat (List Nat)) (start : Nat) :
    Std.HashMap Nat Nat × Std.HashMap Nat Nat := Id.run do
  let mut dist : Std.HashMap Nat Nat := Std.HashMap.emptyWithCapacity.insert start 0
  let mut parent : Std.HashMap Nat Nat := {}
  let mut frontier : List Nat := [start]
  for d in List.range adj.size do
    if frontier.isEmpty then
      return (dist, parent)
    let mut nextFrontier : List Nat := []
    for u in frontier do
      for v in adj.getD u [] do
        if !dist.contains v then
          dist := dist.insert v (d + 1)
          parent := parent.insert v u
          nextFrontier := v :: nextFrontier
    frontier := nextFrontier
  return (dist, parent)

def normEdge (u v : Nat) : Nat × Nat :=
  if u ≤ v then (u, v) else (v, u)

def middleNodes (nodes : List Nat) (dirAdj : Std.HashMap Nat (List Nat)) : Std.HashSet Nat := Id.run do
  let mut maxDist : Nat := 0
  let mut bfsResults : List (Std.HashMap Nat Nat × Std.HashMap Nat Nat) := []
  for u in nodes do
    if (dirAdj.getD u []).length ≤ 1 then
      let res := bfsFrom dirAdj u
      bfsResults := res :: bfsResults
      for (_, d) in res.1.toList do
        if d > maxDist then
          maxDist := d
  let mut mids : Std.HashSet Nat := {}
  for (dist, parent) in bfsResults do
    for (v, d) in dist.toList do
      if d == maxDist then
        let mut curr := v
        for _ in List.range (maxDist / 2) do
          curr := parent.getD curr curr
        mids := mids.insert curr
  return mids

def solvePart1 (xs : List (Nat × List Nat)) : Nat := Id.run do
  let mut dualEdges : Std.HashMap Nat (List Nat) := {}
  for ⟨a, b⟩ in xs do
    if !dualEdges.contains a then
      dualEdges := dualEdges.insert a []
    for c in b do
      let aNbrs := dualEdges.getD a []
      if !aNbrs.contains c then
        dualEdges := dualEdges.insert a (c :: aNbrs)
      let cNbrs := dualEdges.getD c []
      if !cNbrs.contains a then
        dualEdges := dualEdges.insert c (a :: cNbrs)
  /- based on all 2x2 squares, please sort the edges into orthogonal sets. -/
  /- then, following each set of orthogonal edges only, find the two size dimensions (without loss of generality) -/
  /- then, find the nodes that lie in the middle of all paths that match the size dimension, for both directions -/
  /- the node that is in both middle sets is the node we want, return it -/
  let nodes := dualEdges.keys
  let mut allEdges : List (Nat × Nat) := []
  for (u, nbrs) in dualEdges.toList do
    for v in nbrs do
      if u < v then
        allEdges := (u, v) :: allEdges
  let mut edgeRel : Std.HashMap (Nat × Nat) (List ((Nat × Nat) × Bool)) := {}
  for (u, nbrs) in dualEdges.toList do
    for v in nbrs do
      for w in nbrs do
        if v != w then
          let e1 := normEdge u v
          let e2 := normEdge u w
          let isOrtho := (dualEdges.getD v []).any (fun z => z != u && (dualEdges.getD w []).contains z)
          edgeRel := edgeRel.insert e1 ((e2, isOrtho) :: edgeRel.getD e1 [])
  let mut edgeDir : Std.HashMap (Nat × Nat) Bool := {}
  if let some startEdge := allEdges.head? then
    edgeDir := edgeDir.insert startEdge false
    let mut frontier : List (Nat × Nat) := [startEdge]
    for _ in List.range allEdges.length do
      if !frontier.isEmpty then
        let mut nextFrontier : List (Nat × Nat) := []
        for e in frontier do
          let dir := edgeDir.getD e false
          for (e', isOrtho) in edgeRel.getD e [] do
            if !edgeDir.contains e' then
              edgeDir := edgeDir.insert e' (xor dir isOrtho)
              nextFrontier := e' :: nextFrontier
        frontier := nextFrontier
  let mut dir0Adj : Std.HashMap Nat (List Nat) := {}
  let mut dir1Adj : Std.HashMap Nat (List Nat) := {}
  for u in nodes do
    dir0Adj := dir0Adj.insert u []
    dir1Adj := dir1Adj.insert u []
  for (u, v) in allEdges do
    if edgeDir.getD (u, v) false then
      dir1Adj := dir1Adj.insert u (v :: dir1Adj.getD u [])
      dir1Adj := dir1Adj.insert v (u :: dir1Adj.getD v [])
    else
      dir0Adj := dir0Adj.insert u (v :: dir0Adj.getD u [])
      dir0Adj := dir0Adj.insert v (u :: dir0Adj.getD v [])
  let mids0 := middleNodes nodes dir0Adj
  let mids1 := middleNodes nodes dir1Adj
  return (mids0.toList.find? (fun u => mids1.contains u)).getD (nodes.headD 0)

def applySym (sym : Nat) (p : Nat × Nat) : Int × Int :=
  let x : Int := p.1
  let y : Int := p.2
  match sym with
  | 0 => (x, y)
  | 1 => (-x, y)
  | 2 => (x, -y)
  | 3 => (-x, -y)
  | 4 => (y, x)
  | 5 => (-y, x)
  | 6 => (y, -x)
  | 7 => (-y, -x)
  | _ => (x, y)

def solvePart2 (xs : List (Nat × List Nat)) (fixed : List (Nat × (Nat × Nat))) (resultIndex : Nat) : Nat × Nat := Id.run do
  /- like part 1, figure out the grid, but this time figure out the whole grid -/
  /- then, there are 8 different rotations/tranpositions that they could be in, so try each to see which one works -/
  let mut dualEdges : Std.HashMap Nat (List Nat) := {}
  for ⟨a, b⟩ in xs do
    if !dualEdges.contains a then
      dualEdges := dualEdges.insert a []
    for c in b do
      let aNbrs := dualEdges.getD a []
      if !aNbrs.contains c then
        dualEdges := dualEdges.insert a (c :: aNbrs)
      let cNbrs := dualEdges.getD c []
      if !cNbrs.contains a then
        dualEdges := dualEdges.insert c (a :: cNbrs)
  let nodes := dualEdges.keys
  let mut allEdges : List (Nat × Nat) := []
  for (u, nbrs) in dualEdges.toList do
    for v in nbrs do
      if u < v then
        allEdges := (u, v) :: allEdges
  let mut edgeRel : Std.HashMap (Nat × Nat) (List ((Nat × Nat) × Bool)) := {}
  for (u, nbrs) in dualEdges.toList do
    for v in nbrs do
      for w in nbrs do
        if v != w then
          let e1 := normEdge u v
          let e2 := normEdge u w
          let isOrtho := (dualEdges.getD v []).any (fun z => z != u && (dualEdges.getD w []).contains z)
          edgeRel := edgeRel.insert e1 ((e2, isOrtho) :: edgeRel.getD e1 [])
  let mut edgeDir : Std.HashMap (Nat × Nat) Bool := {}
  if let some startEdge := allEdges.head? then
    edgeDir := edgeDir.insert startEdge false
    let mut frontier : List (Nat × Nat) := [startEdge]
    for _ in List.range allEdges.length do
      if !frontier.isEmpty then
        let mut nextFrontier : List (Nat × Nat) := []
        for e in frontier do
          let dir := edgeDir.getD e false
          for (e', isOrtho) in edgeRel.getD e [] do
            if !edgeDir.contains e' then
              edgeDir := edgeDir.insert e' (xor dir isOrtho)
              nextFrontier := e' :: nextFrontier
        frontier := nextFrontier
  let mut dir0Adj : Std.HashMap Nat (List Nat) := {}
  let mut dir1Adj : Std.HashMap Nat (List Nat) := {}
  for u in nodes do
    dir0Adj := dir0Adj.insert u []
    dir1Adj := dir1Adj.insert u []
  for (u, v) in allEdges do
    if edgeDir.getD (u, v) false then
      dir1Adj := dir1Adj.insert u (v :: dir1Adj.getD u [])
      dir1Adj := dir1Adj.insert v (u :: dir1Adj.getD v [])
    else
      dir0Adj := dir0Adj.insert u (v :: dir0Adj.getD u [])
      dir0Adj := dir0Adj.insert v (u :: dir0Adj.getD v [])
  -- Find a corner (degree ≤ 1 in both directions) and assign relative coordinates (x, y)
  let corner := (nodes.find? (fun u => (dir0Adj.getD u []).length ≤ 1 && (dir1Adj.getD u []).length ≤ 1)).getD (nodes.headD 0)
  let rowDist := (bfsFrom dir0Adj corner).1
  let mut coords : Std.HashMap Nat (Nat × Nat) := {}
  let mut maxX : Nat := 0
  let mut maxY : Nat := 0
  for (u, x) in rowDist.toList do
    if x > maxX then maxX := x
    let colDist := (bfsFrom dir1Adj u).1
    for (v, y) in colDist.toList do
      if y > maxY then maxY := y
      coords := coords.insert v (x, y)
  match fixed with
  | [] => return coords.getD resultIndex (0, 0)
  | (k0, (fx0, fy0)) :: _ =>
    let p0 := coords.getD k0 (0, 0)
    let corners : List (Nat × Nat) := [(0, 0), (maxX, 0), (0, maxY), (maxX, maxY)]
    for sym in List.range 8 do
      let s0 := applySym sym p0
      let dx : Int := (fx0 : Int) - s0.1
      let dy : Int := (fy0 : Int) - s0.2
      let okFixed := fixed.all (fun (k, (fx, fy)) =>
        let s := applySym sym (coords.getD k (0, 0))
        s.1 + dx == (fx : Int) && s.2 + dy == (fy : Int))
      let okNonNeg := corners.all (fun c =>
        let s := applySym sym c
        s.1 + dx ≥ 0 && s.2 + dy ≥ 0)
      if okFixed && okNonNeg then
        let sr := applySym sym (coords.getD resultIndex (0, 0))
        return ((sr.1 + dx).toNat, (sr.2 + dy).toNat)
    return (0, 0)

def part1 (input : String) : String :=
  toString (solvePart1 (parse input))

def part2 (input : String) : String :=
  let r := solvePart2 (parse input) fullFixed 2026
  toString r.fst ++ "," ++ toString r.snd

def specPart1 (xs : List (Nat × List Nat)) (result : Nat) : Prop :=
  ∃ grid : List (Nat × (Nat × Nat)),
    (∀ k, (k ∈ xs.map Prod.fst ∨ ∃ p ∈ xs, k ∈ p.snd) ↔ ∃ a ∈ grid, a.fst = k) ∧
    (∀ a ∈ grid, ∀ b ∈ grid, a.fst = b.fst ↔ a = b) ∧
    (∀ a ∈ grid, ∀ b ∈ grid, a.snd = b.snd ↔ a = b) ∧
    (∀ a ∈ grid, ∀ b ∈ grid,
      Nat.dist a.snd.fst b.snd.fst + Nat.dist a.snd.snd b.snd.snd = 1 ↔
        (∃ p ∈ xs, p.fst = a.fst ∧ b.fst ∈ p.snd) ∨
        (∃ p ∈ xs, p.fst = b.fst ∧ a.fst ∈ p.snd)) ∧
    (∃ left ∈ grid, ∃ right ∈ grid, ∃ top ∈ grid, ∃ bottom ∈ grid, ∃ middle ∈ grid,
      left.snd.fst = 0 ∧
      top.snd.snd = 0 ∧
      right.snd.fst % 2 = 0 ∧
      bottom.snd.snd % 2 = 0 ∧
      (∀ a ∈ grid, a.snd.fst ≤ right.snd.fst ∧ a.snd.snd ≤ bottom.snd.snd) ∧
      (∀ x ≤ right.snd.fst, ∀ y ≤ bottom.snd.snd, ∃ a ∈ grid, a.snd = (x, y)) ∧
      middle.snd.fst = right.snd.fst / 2 ∧
      middle.snd.snd = bottom.snd.snd / 2 ∧
      result = middle.fst)

def specPart2 (xs : List (Nat × List Nat)) (fixed : List (Nat × (Nat × Nat))) (resultIndex : Nat) (result : Nat × Nat) : Prop :=
  ∃ grid : List (Nat × (Nat × Nat)),
      (∀ k, (k ∈ xs.map Prod.fst ∨ ∃ p ∈ xs, k ∈ p.snd) ↔ ∃ a ∈ grid, a.fst = k) ∧
      (∀ a ∈ grid, ∀ b ∈ grid, a.fst = b.fst ↔ a = b) ∧
      (∀ a ∈ grid, ∀ b ∈ grid, a.snd = b.snd ↔ a = b) ∧
      (∀ a ∈ grid, ∀ b ∈ grid,
        Nat.dist a.snd.fst b.snd.fst + Nat.dist a.snd.snd b.snd.snd = 1 ↔
          (∃ p ∈ xs, p.fst = a.fst ∧ b.fst ∈ p.snd) ∨
          (∃ p ∈ xs, p.fst = b.fst ∧ a.fst ∈ p.snd)) ∧
      (∃ left ∈ grid, ∃ right ∈ grid, ∃ top ∈ grid, ∃ bottom ∈ grid,
        (∀ a ∈ grid, a.snd.fst ≥ left.snd.fst ∧ a.snd.fst ≤ right.snd.fst ∧ a.snd.snd ≤ bottom.snd.snd ∧ a.snd.snd ≥ top.snd.snd) ∧
        (∀ x, ∀ y, (x ≤ right.snd.fst ∧ x ≥ left.snd.fst ∧ y ≤ bottom.snd.snd ∧ y ≥ top.snd.snd) → ∃ a ∈ grid, a.snd = (x, y))) ∧
      (∀ a ∈ fixed, a ∈ grid) ∧
      (∃ r ∈ grid, r.fst = resultIndex ∧ r.snd = result)

def sampleInputPart1 : String :=
  "7-8
   6-9,8
   1-4,6
   5-7,6,2
   9-2,4
   3-1
   8-3"

def sampleInputPart2 : String :=
  "7-8
   6-9,8
   1-4,6
   5-7,6,2
   9-2,4
   3-1
   8-3"

/-- Theorem statements to be proved in `AdventOfCode2026/Day06/Proof.lean`. -/
structure Correctness : Prop where
  part1_correct : ∀ xs, (∃ r, specPart1 xs r) → specPart1 xs (solvePart1 xs)
  part2_correct : ∀ xs, (∃ r, specPart2 xs fullFixed 2026 r) → specPart2 xs fullFixed 2026 (solvePart2 xs fullFixed 2026)
  part1_sample : solvePart1 (parse sampleInputPart1) = 6
  part2_sample : solvePart2 (parse sampleInputPart2) [⟨1, ⟨11, 20⟩⟩, ⟨2, ⟨10, 22⟩⟩, ⟨3, ⟨12, 20⟩⟩] 7 = ⟨12, 22⟩

def dayEntry : DayEntry where
  day := 6
  title := "Day 06"
  modulePrefix := "AdventOfCode2026.Day06"
  part1 := part1
  part2 := part2

end AdventOfCode2026.Day06
