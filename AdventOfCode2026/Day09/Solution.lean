import AdventOfCode2026.Day
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Nat.Count
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Day 09 — Manual Runtime Code & Theorem Statements

Manually authored: runtime solver, pure specification, and `Correctness`.
LLMs generating proofs must NOT modify this file.
-/

inductive TraceCell
  | obstruction
  | damaged
  | vertical
  | horizontal
  | down_and_right
  | down_and_left
  | up_and_right
  | up_and_left
deriving DecidableEq, Inhabited

namespace AdventOfCode2026.Day09

structure Grid where
  rows : Nat
  cols : Nat
  rowsNeZero : NeZero rows
  colsNeZero : NeZero cols
  cells : Matrix (Fin rows) (Fin cols) TraceCell

attribute [instance] Grid.rowsNeZero Grid.colsNeZero

def parseCell (c : Char) : TraceCell :=
  match c with
  | '#' => .obstruction
  | '.' => .damaged
  | '|' => .vertical
  | '-' => .horizontal
  | 'F' => .down_and_right
  | '7' => .down_and_left
  | 'L' => .up_and_right
  | 'J' => .up_and_left
  | _ => .damaged

def parse (input : String) : Grid :=
  let lines := (input.splitOn "\n").filterMap (fun line =>
    let trimmed := line.trimAscii.toString
    if trimmed.isEmpty then none else some trimmed.toList
  )
  let rowArr := lines.toArray
  if hRows : 0 < rowArr.size then
    let cols := (rowArr[0]'hRows).length
    if hCols : 0 < cols then
      { rows := rowArr.size
        cols := cols
        rowsNeZero := ⟨Nat.ne_of_gt hRows⟩
        colsNeZero := ⟨Nat.ne_of_gt hCols⟩
        cells := fun y x =>
          match (rowArr[y.val]'y.isLt)[x.val]? with
          | some c => parseCell c
          | none => .damaged }
    else
      { rows := 1, cols := 1, rowsNeZero := ⟨by decide⟩, colsNeZero := ⟨by decide⟩,
        cells := fun _ _ => .damaged }
  else
    { rows := 1, cols := 1, rowsNeZero := ⟨by decide⟩, colsNeZero := ⟨by decide⟩,
      cells := fun _ _ => .damaged }

/-- Count the number of entries in matrix `M` satisfying boolean predicate `p`. -/
def Matrix.count {m n α : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n α) (p : α → Bool) : ℕ :=
  ((Finset.univ ×ˢ Finset.univ).filter (fun ij => p (M ij.1 ij.2))).card

/--
Total printing cost of all cells in `solution`:
each cell contributes `(1 + row + 1000 * col)` multiplied by its trace-type weight
(`|` → 2, `-` → 3, `F` → 5, `7` → 7, `L` → 11, `J` → 13; `.damaged`/`.obstruction` → 0).
-/
def printingCost (a b : Nat) [NeZero a] [NeZero b] (solution : Matrix (Fin a) (Fin b) TraceCell) : Nat :=
  (Finset.univ ×ˢ Finset.univ).sum (fun ij =>
    (1 + ij.1 + 1000 * ij.2) * match solution ij.1 ij.2 with
      | .obstruction => 0
      | .damaged => 0
      | .vertical => 2
      | .horizontal => 3
      | .down_and_right => 5
      | .down_and_left => 7
      | .up_and_right => 11
      | .up_and_left => 13)

/-- Requirement of a single cell on one of its 4 incident grid edges. -/
inductive EdgeReq
  | on
  | off
  | free
deriving DecidableEq, Inhabited

inductive Direction
  | up
  | down
  | left
  | right
deriving DecidableEq, Inhabited

def cellEdgeReq (c : TraceCell) (dir : Direction) : EdgeReq :=
  match c, dir with
  | .damaged, _ => .free
  | .obstruction, _ => .off
  | .vertical, .up | .vertical, .down => .on
  | .horizontal, .left | .horizontal, .right => .on
  | .down_and_right, .down | .down_and_right, .right => .on
  | .down_and_left, .down | .down_and_left, .left => .on
  | .up_and_right, .up | .up_and_right, .right => .on
  | .up_and_left, .up | .up_and_left, .left => .on
  | _, _ => .off

def pipeFromDirs (u d l r : Bool) : TraceCell :=
  match u, d, l, r with
  | true,  true,  false, false => .vertical
  | false, false, true,  true  => .horizontal
  | false, true,  false, true  => .down_and_right
  | false, true,  true,  false => .down_and_left
  | true,  false, false, true  => .up_and_right
  | true,  false, true,  false => .up_and_left
  | _,     _,     _,     _     => .damaged

/--
Standard Edmonds' Blossom augmenting-path search from unmatched vertex `root`.
Optionally skips vertices with `blocked[v] = true` and the single forbidden edge `(forbU, forbV)`.
Returns `some matchOf'` if an augmenting path is found, or `none` otherwise.
-/
def edmondsAugment (n : Nat) (adj : Array (Array Nat)) (matchInit : Array Int)
    (root : Nat) (blocked : Array Bool) (forbU : Int := -1) (forbV : Int := -1) :
    Option (Array Int) := Id.run do
  let mut matchOf := matchInit
  let mut p : Array Int := Array.replicate n (-1)
  let mut base : Array Nat := Array.ofFn (n := n) (fun i => i.val)
  let mut used : Array Bool := Array.replicate n false
  let mut q : Array Nat := #[root]
  used := used.set! root true
  let mut qh : Nat := 0
  for _ in [:n] do
    if hq : qh < q.size then
      let v := q[qh]
      qh := qh + 1
      let nbrs := adj[v]!
      for idx in [:nbrs.size] do
        let w := nbrs[idx]!
        if blocked[w]! then
          continue
        if (v == forbU && w == forbV) || (v == forbV && w == forbU) then
          continue
        if base[v]! == base[w]! || matchOf[v]! == (w : Int) then
          continue
        if w == root || (matchOf[w]! != -1 && p[matchOf[w]!.toNat]! != -1) then
          -- Blossom found: compute LCA of `v` and `w` in the alternating tree.
          let mut usedLca : Array Bool := Array.replicate n false
          let mut a := v
          for _ in [:n + 1] do
            a := base[a]!
            usedLca := usedLca.set! a true
            if matchOf[a]! == -1 then
              break
            a := p[matchOf[a]!.toNat]!.toNat
          let mut b := w
          let mut curBase := root
          for _ in [:n + 1] do
            b := base[b]!
            if usedLca[b]! then
              curBase := b
              break
            if matchOf[b]! == -1 then
              curBase := b
              break
            b := p[matchOf[b]!.toNat]!.toNat
          -- Mark both paths up to `curBase`.
          let mut blossom : Array Bool := Array.replicate n false
          let mut x := v
          let mut child : Int := w
          for _ in [:n + 1] do
            if base[x]! == curBase then
              break
            let mx := matchOf[x]!.toNat
            blossom := blossom.set! base[x]! true
            blossom := blossom.set! base[mx]! true
            p := p.set! x child
            child := mx
            x := p[mx]!.toNat
          let mut y := w
          let mut child2 : Int := v
          for _ in [:n + 1] do
            if base[y]! == curBase then
              break
            let my := matchOf[y]!.toNat
            blossom := blossom.set! base[y]! true
            blossom := blossom.set! base[my]! true
            p := p.set! y child2
            child2 := my
            y := p[my]!.toNat
          -- Contract blossom into `curBase`.
          for i in [:n] do
            if blossom[base[i]!]! then
              base := base.set! i curBase
              if !used[i]! then
                used := used.set! i true
                q := q.push i
        else if p[w]! == -1 then
          p := p.set! w v
          if matchOf[w]! == -1 then
            -- Augmenting path found: flip edges back to `root`.
            let mut cur : Int := w
            for _ in [:n + 1] do
              if cur == -1 then
                break
              let pv := p[cur.toNat]!.toNat
              let ppv := matchOf[pv]!
              matchOf := matchOf.set! cur.toNat pv
              matchOf := matchOf.set! pv cur.toNat
              cur := ppv
            return some matchOf
          else
            let m := matchOf[w]!.toNat
            if !used[m]! then
              used := used.set! m true
              q := q.push m
    else
      break
  return none

/--
Solve Part 1 using the reduction from `{0, 2}`-factor to Perfect Matching and
Edmonds' Blossom algorithm:
1. Build the Tutte/Cornuéjols gadget graph `G'` whose perfect matchings correspond
   to valid complete solutions of `grid`.
2. Find one perfect matching `M` via Edmonds' Blossom algorithm.
3. For each free edge `e`, run a single augmenting-path search to test whether `e`
   can take the opposite state in another perfect matching.
4. Fill every `.damaged` cell whose 4 incident edges are all forced (2 ON, 2 OFF)
   and return its `printingCost`.
-/
def solvePart1 (grid : Grid) : Nat := Id.run do
  let R := grid.rows
  let C := grid.cols
  let numCells := R * C
  -- Edge indexing:
  --   horizontal edge (y, x) -- (y, x+1): id = y * C + x           (0 ≤ y < R, 0 ≤ x < C-1)
  --   vertical   edge (y, x) -- (y+1, x): id = numCells + y * C + x (0 ≤ y < R-1, 0 ≤ x < C)
  let totalEdgeSlots := 2 * numCells
  -- Classify each grid edge: 0 = forced OFF, 1 = forced ON, 2 = free
  let mut edgeState : Array UInt8 := Array.replicate totalEdgeSlots 0
  let mut forcedDeg : Array Nat := Array.replicate numCells 0
  let mut freeCount : Array Nat := Array.replicate numCells 0
  let mut freeEdgeList : Array (Nat × Nat × Nat) := #[] -- (edgeSlot, cellU, cellV)

  let combineReq (r1 r2 : EdgeReq) : Option UInt8 :=
    match r1, r2 with
    | .free, .free => some 2
    | .on, .on | .on, .free | .free, .on => some 1
    | .off, .off | .off, .free | .free, .off => some 0
    | .on, .off | .off, .on => none

  -- Horizontal edges
  for y in [:R] do
    for x in [:C - 1] do
      if hy : y < R then
        if hx : x < C then
          if hx1 : x + 1 < C then
            let c1 := grid.cells ⟨y, hy⟩ ⟨x, hx⟩
            let c2 := grid.cells ⟨y, hy⟩ ⟨x + 1, hx1⟩
            match combineReq (cellEdgeReq c1 .right) (cellEdgeReq c2 .left) with
            | none => return 0
            | some st =>
              let slot := y * C + x
              let u := y * C + x
              let v := y * C + (x + 1)
              edgeState := edgeState.set! slot st
              if st == 1 then
                forcedDeg := forcedDeg.set! u (forcedDeg[u]! + 1)
                forcedDeg := forcedDeg.set! v (forcedDeg[v]! + 1)
              else if st == 2 then
                freeCount := freeCount.set! u (freeCount[u]! + 1)
                freeCount := freeCount.set! v (freeCount[v]! + 1)
                freeEdgeList := freeEdgeList.push (slot, u, v)

  -- Vertical edges
  for y in [:R - 1] do
    for x in [:C] do
      if hy : y < R then
        if hy1 : y + 1 < R then
          if hx : x < C then
            let c1 := grid.cells ⟨y, hy⟩ ⟨x, hx⟩
            let c2 := grid.cells ⟨y + 1, hy1⟩ ⟨x, hx⟩
            match combineReq (cellEdgeReq c1 .down) (cellEdgeReq c2 .up) with
            | none => return 0
            | some st =>
              let slot := numCells + y * C + x
              let u := y * C + x
              let v := (y + 1) * C + x
              edgeState := edgeState.set! slot st
              if st == 1 then
                forcedDeg := forcedDeg.set! u (forcedDeg[u]! + 1)
                forcedDeg := forcedDeg.set! v (forcedDeg[v]! + 1)
              else if st == 2 then
                freeCount := freeCount.set! u (freeCount[u]! + 1)
                freeCount := freeCount.set! v (freeCount[v]! + 1)
                freeEdgeList := freeEdgeList.push (slot, u, v)

  -- Build gadget graph G':
  --   Assign gadget vertex IDs to each `.damaged` cell.
  let mut cellVerts : Array (Array Nat) := Array.replicate numCells #[]
  let mut nVerts : Nat := 0
  let mut adj : Array (Array Nat) := #[]
  let addVert := fun (a : Array (Array Nat)) => (a.size, a.push #[])
  let addEdge := fun (a : Array (Array Nat)) (u v : Nat) =>
    let a := a.set! u (a[u]!.push v)
    a.set! v (a[v]!.push u)

  for y in [:R] do
    for x in [:C] do
      if hy : y < R then
        if hx : x < C then
          if grid.cells ⟨y, hy⟩ ⟨x, hx⟩ == .damaged then
            let cid := y * C + x
            let k := forcedDeg[cid]!
            if k == 0 then
              let (v1, adj1) := addVert adj
              let (v2, adj2) := addVert adj1
              adj := adj2
              cellVerts := cellVerts.set! cid #[v1, v2]
              nVerts := adj.size
            else if k == 1 then
              let (v1, adj1) := addVert adj
              adj := adj1
              cellVerts := cellVerts.set! cid #[v1]
              nVerts := adj.size
            else if k == 2 then
              -- 0 gadget vertices; all free edges at `cid` are forced OFF.
              pure ()
            else
              return 0

  -- Add edge gadgets (e_u, e_v) for each free edge.
  let mut freeEdgeVerts : Array (Nat × Nat × Nat) := #[] -- (edgeSlot, e_u, e_v)
  for idx in [:freeEdgeList.size] do
    let (slot, u, v) := freeEdgeList[idx]!
    let (eu, adj1) := addVert adj
    let (ev, adj2) := addVert adj1
    let mut adjCur := addEdge adj2 eu ev
    for gv in cellVerts[u]! do
      adjCur := addEdge adjCur eu gv
    for gv in cellVerts[v]! do
      adjCur := addEdge adjCur ev gv
    adj := adjCur
    nVerts := adj.size
    freeEdgeVerts := freeEdgeVerts.push (slot, eu, ev)

  -- Find initial perfect matching via greedy pass + Edmonds' Blossom algorithm.
  let mut matchOf : Array Int := Array.replicate nVerts (-1)
  for u in [:nVerts] do
    if matchOf[u]! == -1 then
      for v in adj[u]! do
        if matchOf[v]! == -1 then
          matchOf := matchOf.set! u v
          matchOf := matchOf.set! v u
          break

  let noBlocked : Array Bool := Array.replicate nVerts false
  for u in [:nVerts] do
    if matchOf[u]! == -1 then
      match edmondsAugment nVerts adj matchOf u noBlocked with
      | none => return 0
      | some m' => matchOf := m'

  -- Determine which free edges are forced ON (1), forced OFF (0), or ambiguous (2).
  -- Track edges already witnessed in both states to skip redundant searches.
  let mut ambiguous : Array Bool := Array.replicate totalEdgeSlots false
  let mut finalEdge : Array UInt8 := edgeState

  for idx in [:freeEdgeVerts.size] do
    let (slot, eu, ev) := freeEdgeVerts[idx]!
    if ambiguous[slot]! then
      finalEdge := finalEdge.set! slot 2
      continue
    if matchOf[eu]! == (ev : Int) then
      -- Currently OFF in `matchOf`; test if it can be turned ON.
      let mut mTest := matchOf.set! eu (-1)
      mTest := mTest.set! ev (-1)
      match edmondsAugment nVerts adj mTest eu noBlocked eu ev with
      | none =>
        -- Forced OFF
        finalEdge := finalEdge.set! slot 0
      | some mAlt =>
        -- Ambiguous; mark all free edges that flipped between `matchOf` and `mAlt`
        finalEdge := finalEdge.set! slot 2
        ambiguous := ambiguous.set! slot true
        for j in [:freeEdgeVerts.size] do
          let (s2, u2, v2) := freeEdgeVerts[j]!
          if !ambiguous[s2]! then
            let off1 := matchOf[u2]! == (v2 : Int)
            let off2 := mAlt[u2]! == (v2 : Int)
            if off1 != off2 then
              ambiguous := ambiguous.set! s2 true
    else
      -- Currently ON in `matchOf`; test if it can be turned OFF.
      let mu := matchOf[eu]!.toNat
      let mv := matchOf[ev]!.toNat
      let mut mTest := matchOf.set! eu ev
      mTest := mTest.set! ev eu
      mTest := mTest.set! mu (-1)
      mTest := mTest.set! mv (-1)
      let mut blk := noBlocked.set! eu true
      blk := blk.set! ev true
      match edmondsAugment nVerts adj mTest mu blk with
      | none =>
        -- Forced ON
        finalEdge := finalEdge.set! slot 1
      | some mAlt =>
        -- Ambiguous; mark all free edges that flipped between `matchOf` and `mAlt`
        finalEdge := finalEdge.set! slot 2
        ambiguous := ambiguous.set! slot true
        for j in [:freeEdgeVerts.size] do
          let (s2, u2, v2) := freeEdgeVerts[j]!
          if !ambiguous[s2]! then
            let off1 := matchOf[u2]! == (v2 : Int)
            let off2 := mAlt[u2]! == (v2 : Int)
            if off1 != off2 then
              ambiguous := ambiguous.set! s2 true

  -- Reconstruct the forced partial solution and sum its printing cost over all cells.
  let mut totalCost : Nat := 0
  for y in [:R] do
    for x in [:C] do
      if hy : y < R then
        if hx : x < C then
          let orig := grid.cells ⟨y, hy⟩ ⟨x, hx⟩
          let cell :=
            if orig == .damaged then
              let sUp    : UInt8 := if y > 0     then finalEdge[numCells + (y - 1) * C + x]! else 0
              let sDown  : UInt8 := if y + 1 < R then finalEdge[numCells + y * C + x]!       else 0
              let sLeft  : UInt8 := if x > 0     then finalEdge[y * C + (x - 1)]!            else 0
              let sRight : UInt8 := if x + 1 < C then finalEdge[y * C + x]!                  else 0
              if sUp != 2 && sDown != 2 && sLeft != 2 && sRight != 2 then
                pipeFromDirs (sUp == 1) (sDown == 1) (sLeft == 1) (sRight == 1)
              else
                .damaged
            else
              orig
          let weight : Nat := match cell with
            | .obstruction => 0
            | .damaged => 0
            | .vertical => 2
            | .horizontal => 3
            | .down_and_right => 5
            | .down_and_left => 7
            | .up_and_right => 11
            | .up_and_left => 13
          totalCost := totalCost + (1 + y + 1000 * x) * weight
  return totalCost

/-- All 6 pipe (non-obstruction, non-damaged) cell types. -/
def allPipes : List TraceCell :=
  [.vertical, .horizontal, .down_and_right, .down_and_left, .up_and_right, .up_and_left]

/--
Whether pipe `c` is locally compatible with the 4 immediate neighbors of `(y, x)` in `sol`:
`c` must be one of the 6 pipe types, must not point out-of-bounds or into `.obstruction`,
and must agree with any already-determined pipe neighbor on their shared edge.
-/
def isLocallyCompatible (a b : Nat) [NeZero a] [NeZero b]
    (sol : Matrix (Fin a) (Fin b) TraceCell) (y : Fin a) (x : Fin b) (c : TraceCell) : Bool :=
  let checkDir (want : Bool) (nbr : Option TraceCell) (opp : Direction) : Bool :=
    match nbr with
    | none => !want
    | some nc =>
      match cellEdgeReq nc opp with
      | .free => true
      | .on => want
      | .off => !want
  match c with
  | .obstruction | .damaged => false
  | _ =>
    let uNbr := if h : y.val > 0 then some (sol ⟨y.val - 1, by omega⟩ x) else none
    let dNbr := if h : y.val + 1 < a then some (sol ⟨y.val + 1, h⟩ x) else none
    let lNbr := if h : x.val > 0 then some (sol y ⟨x.val - 1, by omega⟩) else none
    let rNbr := if h : x.val + 1 < b then some (sol y ⟨x.val + 1, h⟩) else none
    checkDir (cellEdgeReq c .up == .on) uNbr .down &&
    checkDir (cellEdgeReq c .down == .on) dNbr .up &&
    checkDir (cellEdgeReq c .left == .on) lNbr .right &&
    checkDir (cellEdgeReq c .right == .on) rNbr .left

/--
Solve Part 1 using iterative local propagation (worklist/queue):
repeatedly fill any `.damaged` cell that has a unique locally compatible pipe,
pushing its `.damaged` neighbors back onto the queue, until a fixed point is reached.
Runs in $O(R \cdot C)$ time.
-/
def solvePart1Partial (grid : Grid) : Nat := Id.run do
  let R := grid.rows
  let C := grid.cols
  let numCells := R * C
  let mut cells : Array TraceCell := Array.ofFn (n := numCells) fun i =>
    let y := i.val / C
    let x := i.val % C
    if hy : y < R then
      if hx : x < C then grid.cells ⟨y, hy⟩ ⟨x, hx⟩ else .damaged
    else .damaged

  let checkCell (arr : Array TraceCell) (y x : Nat) : Option TraceCell := Id.run do
    let checkNbr (want : Bool) (ny nx : Int) (opp : Direction) : Bool :=
      if ny < 0 || ny ≥ R || nx < 0 || nx ≥ C then !want
      else
        let nc := arr[ny.toNat * C + nx.toNat]!
        match cellEdgeReq nc opp with
        | .free => true
        | .on => want
        | .off => !want
    let mut found : Option TraceCell := none
    let mut count : Nat := 0
    for c in allPipes do
      let ok :=
        checkNbr (cellEdgeReq c .up == .on) ((y : Int) - 1) x .down &&
        checkNbr (cellEdgeReq c .down == .on) ((y : Int) + 1) x .up &&
        checkNbr (cellEdgeReq c .left == .on) y ((x : Int) - 1) .right &&
        checkNbr (cellEdgeReq c .right == .on) y ((x : Int) + 1) .left
      if ok then
        found := some c
        count := count + 1
    if count == 1 then found else none

  -- Initialize queue with all `.damaged` cells.
  let mut q : Array Nat := #[]
  let mut inQ : Array Bool := Array.replicate numCells false
  for i in [:numCells] do
    if cells[i]! == .damaged then
      q := q.push i
      inQ := inQ.set! i true

  let mut qh : Nat := 0
  for _ in [:5 * numCells + 1] do
    if hq : qh < q.size then
      let idx := q[qh]
      qh := qh + 1
      inQ := inQ.set! idx false
      if cells[idx]! == .damaged then
        let y := idx / C
        let x := idx % C
        match checkCell cells y x with
        | none => pure ()
        | some c =>
          cells := cells.set! idx c
          -- Push `.damaged` neighbors back onto the queue.
          if y > 0 then
            let ni := (y - 1) * C + x
            if cells[ni]! == .damaged && !inQ[ni]! then
              q := q.push ni; inQ := inQ.set! ni true
          if y + 1 < R then
            let ni := (y + 1) * C + x
            if cells[ni]! == .damaged && !inQ[ni]! then
              q := q.push ni; inQ := inQ.set! ni true
          if x > 0 then
            let ni := y * C + (x - 1)
            if cells[ni]! == .damaged && !inQ[ni]! then
              q := q.push ni; inQ := inQ.set! ni true
          if x + 1 < C then
            let ni := y * C + (x + 1)
            if cells[ni]! == .damaged && !inQ[ni]! then
              q := q.push ni; inQ := inQ.set! ni true
    else
      break

  let mut totalCost : Nat := 0
  for y in [:R] do
    for x in [:C] do
      let weight : Nat := match cells[y * C + x]! with
        | .obstruction => 0
        | .damaged => 0
        | .vertical => 2
        | .horizontal => 3
        | .down_and_right => 5
        | .down_and_left => 7
        | .up_and_right => 11
        | .up_and_left => 13
      totalCost := totalCost + (1 + y + 1000 * x) * weight
  return totalCost

/-- State for Part 2 edge-level propagation with $O(1)$ path-endpoint tracking. -/
structure Part2State where
  edge : Array UInt8
  onDeg : Array Nat
  freeDeg : Array Nat
  otherEnd : Array Nat
  pathLen : Array Nat
  q : Array Nat
  qh : Nat
  contradiction : Bool

def combineReqPart2 (r1 r2 : EdgeReq) : Option UInt8 :=
  match r1, r2 with
  | .free, .free => some 2
  | .on, .on | .on, .free | .free, .on => some 1
  | .off, .off | .off, .free | .free, .off => some 0
  | .on, .off | .off, .on => none

/-- Grid edge slot for two cell indices `u, v` if they are 4-adjacent, else `none`. -/
def gridEdgeSlot? (R C u v : Nat) : Option Nat :=
  if u < R * C && v < R * C then
    let uy := u / C; let ux := u % C
    let vy := v / C; let vx := v % C
    if uy == vy then
      if ux + 1 == vx then some (uy * C + ux)
      else if vx + 1 == ux then some (vy * C + vx)
      else none
    else if ux == vx then
      if uy + 1 == vy then some (R * C + uy * C + ux)
      else if vy + 1 == uy then some (R * C + vy * C + vx)
      else none
    else none
  else none

/-- Force edge `(slot, u, v)` OFF (`0`) and enqueue its endpoints. -/
def p2SetOff (st : Part2State) (slot u v : Nat) : Part2State :=
  if st.contradiction then st
  else
    let cur := st.edge[slot]!
    if cur == 0 then st
    else if cur == 1 then { st with contradiction := true }
    else
      let edge' := st.edge.set! slot 0
      let fu := st.freeDeg[u]! - 1
      let fv := st.freeDeg[v]! - 1
      let freeDeg' := (st.freeDeg.set! u fu).set! v fv
      let q' := (st.q.push u).push v
      let bad := st.onDeg[u]! + fu < 2 || st.onDeg[v]! + fv < 2
      { st with edge := edge', freeDeg := freeDeg', q := q', contradiction := bad }

/--
Mark edge `(slot, u, v)` ON (`1`), increment `onDeg`, and merge the `on`-paths at `u` and `v`.
Returns the updated state and, if two distinct paths merged into a path of length `< totalNonObs`,
the new endpoints `(a, b)` for $O(1)$ subtour checking.
-/
def p2MergeOn (totalNonObs : Nat) (st : Part2State) (slot u v : Nat) :
    Part2State × Option (Nat × Nat) :=
  if st.contradiction then (st, none)
  else
    let ou := st.onDeg[u]!
    let ov := st.onDeg[v]!
    if ou >= 2 || ov >= 2 then
      ({ st with contradiction := true }, none)
    else
      let edge' := st.edge.set! slot 1
      let onDeg' := (st.onDeg.set! u (ou + 1)).set! v (ov + 1)
      let a := st.otherEnd[u]!
      if a == v then
        let len := st.pathLen[u]!
        let bad := len < totalNonObs
        ({ st with edge := edge', onDeg := onDeg', contradiction := bad }, none)
      else
        let b := st.otherEnd[v]!
        let newLen := st.pathLen[u]! + st.pathLen[v]!
        let otherEnd' := (st.otherEnd.set! a b).set! b a
        let pathLen' := (st.pathLen.set! a newLen).set! b newLen
        let st' := { st with edge := edge', onDeg := onDeg', otherEnd := otherEnd', pathLen := pathLen' }
        if newLen < totalNonObs then (st', some (a, b)) else (st', none)

/-- Force free edge `(slot, u, v)` ON (`1`), merge paths, and forbid any newly closed subtour. -/
def p2SetOn (R C totalNonObs : Nat) (st : Part2State) (slot u v : Nat) : Part2State :=
  if st.contradiction then st
  else
    let cur := st.edge[slot]!
    if cur == 1 then st
    else if cur == 0 then { st with contradiction := true }
    else
      let fu := st.freeDeg[u]! - 1
      let fv := st.freeDeg[v]! - 1
      let freeDeg' := (st.freeDeg.set! u fu).set! v fv
      let q' := (st.q.push u).push v
      let st0 := { st with freeDeg := freeDeg', q := q' }
      let (st1, merged?) := p2MergeOn totalNonObs st0 slot u v
      match merged? with
      | none => st1
      | some (a, b) =>
        match gridEdgeSlot? R C a b with
        | none => st1
        | some s =>
          if st1.edge[s]! == 2 then p2SetOff st1 s a b else st1

/-- Process one cell `u` popped from the propagation worklist. -/
def p2ProcessCell (R C totalNonObs : Nat) (st : Part2State) (u : Nat) : Part2State :=
  if st.contradiction || !(u < R * C) then st
  else
    let fd := st.freeDeg[u]!
    if fd == 0 then st
    else
      let od := st.onDeg[u]!
      if od > 2 || od + fd < 2 then
        { st with contradiction := true }
      else if od == 2 then
        let y := u / C; let x := u % C
        let st := if y > 0 then
            let s := R * C + (y - 1) * C + x
            if st.edge[s]! == 2 then p2SetOff st s u ((y - 1) * C + x) else st
          else st
        let st := if y + 1 < R then
            let s := R * C + y * C + x
            if st.edge[s]! == 2 then p2SetOff st s u ((y + 1) * C + x) else st
          else st
        let st := if x > 0 then
            let s := y * C + (x - 1)
            if st.edge[s]! == 2 then p2SetOff st s u (y * C + (x - 1)) else st
          else st
        let st := if x + 1 < C then
            let s := y * C + x
            if st.edge[s]! == 2 then p2SetOff st s u (y * C + (x + 1)) else st
          else st
        st
      else if od + fd == 2 then
        let y := u / C; let x := u % C
        let st := if y > 0 then
            let s := R * C + (y - 1) * C + x
            if st.edge[s]! == 2 then p2SetOn R C totalNonObs st s u ((y - 1) * C + x) else st
          else st
        let st := if y + 1 < R then
            let s := R * C + y * C + x
            if st.edge[s]! == 2 then p2SetOn R C totalNonObs st s u ((y + 1) * C + x) else st
          else st
        let st := if x > 0 then
            let s := y * C + (x - 1)
            if st.edge[s]! == 2 then p2SetOn R C totalNonObs st s u (y * C + (x - 1)) else st
          else st
        let st := if x + 1 < C then
            let s := y * C + x
            if st.edge[s]! == 2 then p2SetOn R C totalNonObs st s u (y * C + (x + 1)) else st
          else st
        st
      else st

def p2PropagateLoop (R C totalNonObs : Nat) : Nat → Part2State → Part2State
  | 0, st => st
  | fuel + 1, st =>
    if st.contradiction then st
    else if hq : st.qh < st.q.size then
      let u := st.q[st.qh]
      let st1 := { st with qh := st.qh + 1 }
      p2PropagateLoop R C totalNonObs fuel (p2ProcessCell R C totalNonObs st1 u)
    else st

def p2Propagate (R C totalNonObs : Nat) (st : Part2State) : Part2State :=
  p2PropagateLoop R C totalNonObs (5 * R * C + 1) st

def p2CountNonObsLoop (grid : Grid) (u acc : Nat) : Nat → Nat
  | 0 => acc
  | fuel + 1 =>
    let y := u / grid.cols
    let x := u % grid.cols
    let acc' :=
      if hy : y < grid.rows then
        if hx : x < grid.cols then
          if grid.cells ⟨y, hy⟩ ⟨x, hx⟩ != .obstruction then acc + 1 else acc
        else acc
      else acc
    p2CountNonObsLoop grid (u + 1) acc' fuel

def p2InitEdgesLoop (grid : Grid) (totalNonObs : Nat) (slot : Nat) :
    Nat → Part2State → Part2State
  | 0, st => st
  | fuel + 1, st =>
    if st.contradiction then st
    else
      let R := grid.rows
      let C := grid.cols
      let N := R * C
      let st' :=
        if slot < N then
          let y := slot / C; let x := slot % C
          if hy : y < R then
            if hx : x < C then
              if hx1 : x + 1 < C then
                let c1 := grid.cells ⟨y, hy⟩ ⟨x, hx⟩
                let c2 := grid.cells ⟨y, hy⟩ ⟨x + 1, hx1⟩
                match combineReqPart2 (cellEdgeReq c1 .right) (cellEdgeReq c2 .left) with
                | none => { st with contradiction := true }
                | some 0 => st
                | some 1 => (p2MergeOn totalNonObs st slot slot (slot + 1)).1
                | some _ =>
                  let u := slot; let v := slot + 1
                  let fu := st.freeDeg[u]! + 1
                  let fv := st.freeDeg[v]! + 1
                  { st with
                    edge := st.edge.set! slot 2
                    freeDeg := (st.freeDeg.set! u fu).set! v fv }
              else st
            else st
          else st
        else
          let k := slot - N
          let y := k / C; let x := k % C
          if hy : y < R then
            if hy1 : y + 1 < R then
              if hx : x < C then
                let c1 := grid.cells ⟨y, hy⟩ ⟨x, hx⟩
                let c2 := grid.cells ⟨y + 1, hy1⟩ ⟨x, hx⟩
                match combineReqPart2 (cellEdgeReq c1 .down) (cellEdgeReq c2 .up) with
                | none => { st with contradiction := true }
                | some 0 => st
                | some 1 => (p2MergeOn totalNonObs st slot k (k + C)).1
                | some _ =>
                  let u := k; let v := k + C
                  let fu := st.freeDeg[u]! + 1
                  let fv := st.freeDeg[v]! + 1
                  { st with
                    edge := st.edge.set! slot 2
                    freeDeg := (st.freeDeg.set! u fu).set! v fv }
              else st
            else st
          else st
      p2InitEdgesLoop grid totalNonObs (slot + 1) fuel st'

def p2InitSubtourLoop (R C totalNonObs : Nat) (u : Nat) : Nat → Part2State → Part2State
  | 0, st => st
  | fuel + 1, st =>
    if st.contradiction then st
    else
      let st' :=
        if st.onDeg[u]! == 1 && st.pathLen[u]! < totalNonObs then
          let a := st.otherEnd[u]!
          match gridEdgeSlot? R C u a with
          | none => st
          | some s => if st.edge[s]! == 2 then p2SetOff st s u a else st
        else st
      p2InitSubtourLoop R C totalNonObs (u + 1) fuel st'

def p2InitQueueLoop (u : Nat) : Nat → Part2State → Part2State
  | 0, st => st
  | fuel + 1, st =>
    let st' := if st.freeDeg[u]! > 0 then { st with q := st.q.push u } else st
    p2InitQueueLoop (u + 1) fuel st'

def p2InitState (grid : Grid) : Nat × Part2State :=
  let R := grid.rows
  let C := grid.cols
  let N := R * C
  let totalNonObs := p2CountNonObsLoop grid 0 0 N
  let st0 : Part2State := {
    edge := Array.replicate (2 * N) 0
    onDeg := Array.replicate N 0
    freeDeg := Array.replicate N 0
    otherEnd := Array.ofFn (n := N) (fun i => i.val)
    pathLen := Array.replicate N 1
    q := #[]
    qh := 0
    contradiction := false
  }
  let st1 := p2InitEdgesLoop grid totalNonObs 0 (2 * N) st0
  let st2 := p2InitSubtourLoop R C totalNonObs 0 N st1
  let st3 := p2InitQueueLoop 0 N st2
  (totalNonObs, st3)

def p2FindFreeEdgeFrom (R C : Nat) (edge : Array UInt8) (slot : Nat) :
    Nat → Option (Nat × Nat × Nat)
  | 0 => none
  | fuel + 1 =>
    let N := R * C
    if edge[slot]! == 2 then
      if slot < N then
        if slot % C + 1 < C then some (slot, slot, slot + 1)
        else p2FindFreeEdgeFrom R C edge (slot + 1) fuel
      else
        let k := slot - N
        if k / C + 1 < R then some (slot, k, k + C)
        else p2FindFreeEdgeFrom R C edge (slot + 1) fuel
    else
      p2FindFreeEdgeFrom R C edge (slot + 1) fuel

def p2FindFreeEdge (R C : Nat) (edge : Array UInt8) : Option (Nat × Nat × Nat) :=
  p2FindFreeEdgeFrom R C edge 0 (2 * R * C)

def p2Reconstruct (grid : Grid) (edge : Array UInt8) : Array TraceCell :=
  let R := grid.rows
  let C := grid.cols
  let N := R * C
  Array.ofFn (n := N) fun i =>
    let y := i.val / C
    let x := i.val % C
    if hy : y < R then
      if hx : x < C then
        if grid.cells ⟨y, hy⟩ ⟨x, hx⟩ == .obstruction then .obstruction
        else
          let u := y > 0 && edge[N + (y - 1) * C + x]! == 1
          let d := y + 1 < R && edge[N + y * C + x]! == 1
          let l := x > 0 && edge[y * C + (x - 1)]! == 1
          let r := x + 1 < C && edge[y * C + x]! == 1
          pipeFromDirs u d l r
      else .damaged
    else .damaged

def p2VerifyCell (grid : Grid) (sol : Array TraceCell) (u : Nat) : Bool :=
  let R := grid.rows
  let C := grid.cols
  let y := u / C
  let x := u % C
  if hy : y < R then
    if hx : x < C then
      let c := sol[u]!
      let extOk := match grid.cells ⟨y, hy⟩ ⟨x, hx⟩ with
        | .damaged => c != .obstruction
        | orig => c == orig
      let noDam := c != .damaged
      let upOk := !(cellEdgeReq c .up == .on) ||
        (y > 0 && cellEdgeReq sol[(y - 1) * C + x]! .down == .on)
      let downOk := !(cellEdgeReq c .down == .on) ||
        (y + 1 < R && cellEdgeReq sol[(y + 1) * C + x]! .up == .on)
      let leftOk := !(cellEdgeReq c .left == .on) ||
        (x > 0 && cellEdgeReq sol[y * C + (x - 1)]! .right == .on)
      let rightOk := !(cellEdgeReq c .right == .on) ||
        (x + 1 < C && cellEdgeReq sol[y * C + (x + 1)]! .left == .on)
      extOk && noDam && upOk && downOk && leftOk && rightOk
    else false
  else false

def p2VerifyCellsLoop (grid : Grid) (sol : Array TraceCell) (u : Nat) : Nat → Bool
  | 0 => true
  | fuel + 1 =>
    if p2VerifyCell grid sol u then p2VerifyCellsLoop grid sol (u + 1) fuel else false

def p2BfsVisit (visited : Array Bool) (q : Array Nat) (visCount : Nat) (v : Nat) :
    Array Bool × Array Nat × Nat :=
  if visited[v]! then (visited, q, visCount)
  else (visited.set! v true, q.push v, visCount + 1)

def p2BfsLoop (R C : Nat) (sol : Array TraceCell) :
    Nat → Array Bool → Array Nat → Nat → Nat → Nat
  | 0, _, _, _, visCount => visCount
  | fuel + 1, visited, q, qh, visCount =>
    if hq : qh < q.size then
      let u := q[qh]
      let y := u / C
      let x := u % C
      let c := sol[u]!
      let (visited, q, visCount) :=
        if y > 0 && cellEdgeReq c .up == .on &&
            cellEdgeReq sol[(y - 1) * C + x]! .down == .on then
          p2BfsVisit visited q visCount ((y - 1) * C + x)
        else (visited, q, visCount)
      let (visited, q, visCount) :=
        if y + 1 < R && cellEdgeReq c .down == .on &&
            cellEdgeReq sol[(y + 1) * C + x]! .up == .on then
          p2BfsVisit visited q visCount ((y + 1) * C + x)
        else (visited, q, visCount)
      let (visited, q, visCount) :=
        if x > 0 && cellEdgeReq c .left == .on &&
            cellEdgeReq sol[y * C + (x - 1)]! .right == .on then
          p2BfsVisit visited q visCount (y * C + (x - 1))
        else (visited, q, visCount)
      let (visited, q, visCount) :=
        if x + 1 < C && cellEdgeReq c .right == .on &&
            cellEdgeReq sol[y * C + (x + 1)]! .left == .on then
          p2BfsVisit visited q visCount (y * C + (x + 1))
        else (visited, q, visCount)
      p2BfsLoop R C sol fuel visited q (qh + 1) visCount
    else visCount

def p2FindStartLoop (sol : Array TraceCell) (u : Nat) (first? : Option Nat) (cnt : Nat) :
    Nat → Option Nat × Nat
  | 0 => (first?, cnt)
  | fuel + 1 =>
    if sol[u]! != .obstruction then
      let first?' := match first? with | none => some u | some s => some s
      p2FindStartLoop sol (u + 1) first?' (cnt + 1) fuel
    else
      p2FindStartLoop sol (u + 1) first? cnt fuel

def p2VerifySolution (grid : Grid) (sol : Array TraceCell) : Bool :=
  let R := grid.rows
  let C := grid.cols
  let N := R * C
  if sol.size != N then false
  else if !p2VerifyCellsLoop grid sol 0 N then false
  else
    let (first?, totalNonObs) := p2FindStartLoop sol 0 none 0 N
    match first? with
    | none => true
    | some start =>
      let visited := (Array.replicate N false).set! start true
      let reached := p2BfsLoop R C sol N visited #[start] 0 1
      reached == totalNonObs

def p2Search (grid : Grid) (totalNonObs : Nat) : Nat → Part2State → Option (Array TraceCell)
  | 0, st =>
    let st' := p2Propagate grid.rows grid.cols totalNonObs st
    if st'.contradiction then none
    else
      match p2FindFreeEdge grid.rows grid.cols st'.edge with
      | none =>
        let sol := p2Reconstruct grid st'.edge
        if p2VerifySolution grid sol then some sol else none
      | some _ => none
  | fuel + 1, st =>
    let st' := p2Propagate grid.rows grid.cols totalNonObs st
    if st'.contradiction then none
    else
      match p2FindFreeEdge grid.rows grid.cols st'.edge with
      | none =>
        let sol := p2Reconstruct grid st'.edge
        if p2VerifySolution grid sol then some sol else none
      | some (slot, u, v) =>
        let stCleared := { st' with q := #[], qh := 0 }
        match p2Search grid totalNonObs fuel
            (p2SetOn grid.rows grid.cols totalNonObs stCleared slot u v) with
        | some sol => some sol
        | none =>
          p2Search grid totalNonObs fuel (p2SetOff stCleared slot u v)

/--
Solve Part 2 using $O(R \cdot C)$ edge-level degree + subtour propagation (with $O(1)$ path-endpoint
tracking) paired with a complete branch-and-propagate fallback and $O(R \cdot C)$ single-loop
BFS verification.
-/
def solvePart2 (grid : Grid) : Nat :=
  let R := grid.rows
  let C := grid.cols
  let (totalNonObs, st0) := p2InitState grid
  match p2Search grid totalNonObs (2 * R * C) st0 with
  | none => 0
  | some sol => Id.run do
    let mut totalCost : Nat := 0
    for y in [:R] do
      for x in [:C] do
        let weight : Nat := match sol[y * C + x]! with
          | .obstruction => 0
          | .damaged => 0
          | .vertical => 2
          | .horizontal => 3
          | .down_and_right => 5
          | .down_and_left => 7
          | .up_and_right => 11
          | .up_and_left => 13
        totalCost := totalCost + (1 + y + 1000 * x) * weight
    return totalCost

def part1 (input : String) : String :=
  toString (solvePart1 (parse input))

def part1Partial (input : String) : String :=
  toString (solvePart1Partial (parse input))

def part2 (input : String) : String :=
  toString (solvePart2 (parse input))

/--
Check that a trace exiting upward from `(y, x)` stays in bounds and connects to a compatible
neighbor above (`|`, `F`, `7`, or `.damaged` when `allowDamaged = true`).
-/
def isUpValid (a b : Nat) [NeZero a] [NeZero b] (allowDamaged : Bool) (x : Fin b) (y : Fin a)
    (solution : Matrix (Fin a) (Fin b) TraceCell) : Prop :=
  y > 0 ∧ match solution (y - 1) x with
    | .obstruction => False
    | .damaged => allowDamaged = true
    | .vertical => True
    | .horizontal => False
    | .down_and_right => True
    | .down_and_left => True
    | .up_and_right => False
    | .up_and_left => False

/--
Check that a trace exiting downward from `(y, x)` stays in bounds and connects to a compatible
neighbor below (`|`, `L`, `J`, or `.damaged` when `allowDamaged = true`).
-/
def isDownValid (a b : Nat) [NeZero a] [NeZero b] (allowDamaged : Bool) (x : Fin b) (y : Fin a)
    (solution : Matrix (Fin a) (Fin b) TraceCell) : Prop :=
  y.val + 1 < a ∧ match solution (y + 1) x with
    | .obstruction => False
    | .damaged => allowDamaged = true
    | .vertical => True
    | .horizontal => False
    | .down_and_right => False
    | .down_and_left => False
    | .up_and_right => True
    | .up_and_left => True

/--
Check that a trace exiting leftward from `(y, x)` stays in bounds and connects to a compatible
neighbor to the left (`-`, `F`, `L`, or `.damaged` when `allowDamaged = true`).
-/
def isLeftValid (a b : Nat) [NeZero a] [NeZero b] (allowDamaged : Bool) (x : Fin b) (y : Fin a)
    (solution : Matrix (Fin a) (Fin b) TraceCell) : Prop :=
  x > 0 ∧ match solution y (x - 1) with
    | .obstruction => False
    | .damaged => allowDamaged = true
    | .vertical => False
    | .horizontal => True
    | .down_and_right => True
    | .down_and_left => False
    | .up_and_right => True
    | .up_and_left => False

/--
Check that a trace exiting rightward from `(y, x)` stays in bounds and connects to a compatible
neighbor to the right (`-`, `7`, `J`, or `.damaged` when `allowDamaged = true`).
-/
def isRightValid (a b : Nat) [NeZero a] [NeZero b] (allowDamaged : Bool) (x : Fin b) (y : Fin a)
    (solution : Matrix (Fin a) (Fin b) TraceCell) : Prop :=
  x.val + 1 < b ∧ match solution y (x + 1) with
    | .obstruction => False
    | .damaged => allowDamaged = true
    | .vertical => False
    | .horizontal => True
    | .down_and_right => False
    | .down_and_left => True
    | .up_and_right => False
    | .up_and_left => True

/--
`solution` is a valid extension of `input` (with `allowDamaged` controlling whether traces may
point into `.damaged` cells):
1. Every non-damaged cell of `input` is preserved unchanged; `.damaged` cells cannot become `.obstruction`.
2. Every trace cell in `solution` has valid connections in both of its directions.
-/
def isValidSolution (a b : Nat) [NeZero a] [NeZero b] (allowDamaged : Bool)
    (input solution : Matrix (Fin a) (Fin b) TraceCell) : Prop :=
  ∀ (x : Fin b) (y : Fin a),
    -- Clause 1: `solution` extends `input` without overwriting existing cells or placing new obstructions.
    (match input y x with
      | .damaged => solution y x ≠ TraceCell.obstruction
      | c => solution y x = c) ∧
    -- Clause 2: Every trace cell in `solution` connects validly in both of its endpoints.
    (match solution y x with
      | .obstruction => True
      | .damaged => allowDamaged = true
      | .vertical => isUpValid a b allowDamaged x y solution ∧ isDownValid a b allowDamaged x y solution
      | .horizontal => isLeftValid a b allowDamaged x y solution ∧ isRightValid a b allowDamaged x y solution
      | .down_and_right => isDownValid a b allowDamaged x y solution ∧ isRightValid a b allowDamaged x y solution
      | .down_and_left => isDownValid a b allowDamaged x y solution ∧ isLeftValid a b allowDamaged x y solution
      | .up_and_right => isUpValid a b allowDamaged x y solution ∧ isRightValid a b allowDamaged x y solution
      | .up_and_left => isUpValid a b allowDamaged x y solution ∧ isLeftValid a b allowDamaged x y solution)

/-- A valid partial solution extending `input`: traces may still point into unfilled `.damaged` cells. -/
def isValidPartialSolution (a b : Nat) [NeZero a] [NeZero b]
    (input solution : Matrix (Fin a) (Fin b) TraceCell) : Prop :=
  isValidSolution a b true input solution

/-- A valid complete solution extending `input`: no trace cell may point into a `.damaged` cell. -/
def isValidCompleteSolution (a b : Nat) [NeZero a] [NeZero b]
    (input solution : Matrix (Fin a) (Fin b) TraceCell) : Prop :=
  isValidSolution a b false input solution

/-- Number of cells still marked `.damaged` in `solution`. -/
def damagedCount (a b : Nat) [NeZero a] [NeZero b]
  (solution : Matrix (Fin a) (Fin b) TraceCell) : Nat :=
    Matrix.count solution (fun c => c == .damaged)

/-- Set of all valid complete solutions extending both `input` and the partial `solution`. -/
def completeSolutions (a b : Nat) [NeZero a] [NeZero b]
  (input solution : Matrix (Fin a) (Fin b) TraceCell) : Set (Matrix (Fin a) (Fin b) TraceCell) :=
  { completeSolution : Matrix (Fin a) (Fin b) TraceCell |
    -- Must be a valid complete extension of the original input grid.
    isValidCompleteSolution a b input completeSolution ∧
    -- Must also agree with all additions already made in `solution`.
    isValidCompleteSolution a b solution completeSolution }

/--
Part 1 specification: `result` is the printing cost of a valid partial solution `solution` that
fills in all fully deducible cells—i.e., it preserves every valid complete solution of `grid`
while minimizing the number of remaining `.damaged` cells.
-/
def specPart1 (grid : Grid) (result : Nat) : Prop :=
  ∃ solution : Matrix (Fin grid.rows) (Fin grid.cols) TraceCell,
    -- 1. `solution` is a valid partial extension of the input grid.
    isValidPartialSolution grid.rows grid.cols grid.cells solution ∧
    -- 2. `result` equals the printing cost of all cells in `solution`.
    result = printingCost grid.rows grid.cols solution ∧
    -- 3. `solution` does not eliminate any valid complete solution of the input grid.
    Nat.card (completeSolutions grid.rows grid.cols grid.cells solution) =
      Nat.card (completeSolutions grid.rows grid.cols grid.cells grid.cells) ∧
    -- 4. Among all valid partial solutions preserving all complete solutions, `solution`
    --    leaves the fewest `.damaged` cells (i.e., fills every fully deducible cell).
    ∀ possibleSolution : Matrix (Fin grid.rows) (Fin grid.cols) TraceCell,
      isValidPartialSolution grid.rows grid.cols grid.cells possibleSolution →
      Nat.card (completeSolutions grid.rows grid.cols grid.cells possibleSolution) =
        Nat.card (completeSolutions grid.rows grid.cols grid.cells grid.cells) →
      damagedCount grid.rows grid.cols solution ≤ damagedCount grid.rows grid.cols possibleSolution

/-- `s2` extends `s1` if every non-damaged cell of `s1` is preserved unchanged in `s2`. -/
def extendsGrid (a b : Nat) [NeZero a] [NeZero b]
    (s1 s2 : Matrix (Fin a) (Fin b) TraceCell) : Prop :=
  ∀ (y : Fin a) (x : Fin b), s1 y x ≠ .damaged → s2 y x = s1 y x

/--
`c` is locally deducible at `(y, x)` in `sol` if `(y, x)` is currently `.damaged` and `c` is the
unique pipe cell locally compatible with the 4 immediate neighbors of `(y, x)` in `sol`.
-/
def isLocallyDeducible (a b : Nat) [NeZero a] [NeZero b]
    (sol : Matrix (Fin a) (Fin b) TraceCell) (y : Fin a) (x : Fin b) (c : TraceCell) : Prop :=
  sol y x = .damaged ∧
  isLocallyCompatible a b sol y x c = true ∧
  ∀ c' : TraceCell, isLocallyCompatible a b sol y x c' = true → c' = c

/--
`sol` is closed under local deduction (a local fixed point) if no `.damaged` cell in `sol`
has a unique locally compatible pipe.
-/
def isLocalFixedPoint (a b : Nat) [NeZero a] [NeZero b]
    (sol : Matrix (Fin a) (Fin b) TraceCell) : Prop :=
  ∀ (y : Fin a) (x : Fin b) (c : TraceCell), ¬ isLocallyDeducible a b sol y x c

/--
`localReachable a b s1 s2` means `s2` is obtained from `s1` by a finite sequence of
single-cell local deductions (each step filling one `.damaged` cell `(y, x)` with its
unique locally compatible pipe `c`).
-/
inductive localReachable (a b : Nat) [NeZero a] [NeZero b] :
    Matrix (Fin a) (Fin b) TraceCell → Matrix (Fin a) (Fin b) TraceCell → Prop
  | refl (s : Matrix (Fin a) (Fin b) TraceCell) : localReachable a b s s
  | step {s1 s2 : Matrix (Fin a) (Fin b) TraceCell} (y : Fin a) (x : Fin b) (c : TraceCell) :
      localReachable a b s1 s2 →
      isLocallyDeducible a b s2 y x c →
      localReachable a b s1 (fun y' x' => if y' = y ∧ x' = x then c else s2 y' x')

/--
Part 1 (local-deduction) specification: `result` is the printing cost of a partial solution
reachable from `grid.cells` by a finite sequence of local cell-by-cell deductions that has
reached a local fixed point (no further local deduction is possible).
-/
def specPart1Partial (grid : Grid) (result : Nat) : Prop :=
  ∃ solution : Matrix (Fin grid.rows) (Fin grid.cols) TraceCell,
    -- 1. `solution` is obtained from `grid.cells` solely by valid local deductions.
    localReachable grid.rows grid.cols grid.cells solution ∧
    -- 2. No further local cell-by-cell deduction is possible in `solution`.
    isLocalFixedPoint grid.rows grid.cols solution ∧
    -- 3. `result` equals the printing cost of all cells in `solution`.
    result = printingCost grid.rows grid.cols solution

/-- Two adjacent cells `p1` and `p2` are connected by an active pipe edge in `sol`. -/
def pipeAdj (a b : Nat) [NeZero a] [NeZero b] (sol : Matrix (Fin a) (Fin b) TraceCell)
    (p1 p2 : Fin a × Fin b) : Prop :=
  (p2.1.val + 1 = p1.1.val ∧ p2.2 = p1.2 ∧
    cellEdgeReq (sol p1.1 p1.2) .up = .on ∧ cellEdgeReq (sol p2.1 p2.2) .down = .on) ∨
  (p1.1.val + 1 = p2.1.val ∧ p2.2 = p1.2 ∧
    cellEdgeReq (sol p1.1 p1.2) .down = .on ∧ cellEdgeReq (sol p2.1 p2.2) .up = .on) ∨
  (p1.1 = p2.1 ∧ p2.2.val + 1 = p1.2.val ∧
    cellEdgeReq (sol p1.1 p1.2) .left = .on ∧ cellEdgeReq (sol p2.1 p2.2) .right = .on) ∨
  (p1.1 = p2.1 ∧ p1.2.val + 1 = p2.2.val ∧
    cellEdgeReq (sol p1.1 p1.2) .right = .on ∧ cellEdgeReq (sol p2.1 p2.2) .left = .on)

/--
All pipe cells in `sol` form a single connected loop (Hamiltonian cycle on all non-obstruction
cells): since every pipe cell in a valid complete solution has degree 2, connectivity via
`Relation.ReflTransGen (pipeAdj a b sol)` is equivalent to forming a single closed loop.
-/
def isSingleLoop (a b : Nat) [NeZero a] [NeZero b] (sol : Matrix (Fin a) (Fin b) TraceCell) : Prop :=
  ∀ p1 p2 : Fin a × Fin b,
    sol p1.1 p1.2 ≠ .obstruction → sol p1.1 p1.2 ≠ .damaged →
    sol p2.1 p2.2 ≠ .obstruction → sol p2.1 p2.2 ≠ .damaged →
    Relation.ReflTransGen (pipeAdj a b sol) p1 p2

/--
Part 2 specification: `result` is the printing cost of the unique single-loop complete solution
of the input grid.
-/
def specPart2 (grid : Grid) (result : Nat) : Prop :=
  ∃! solution : Matrix (Fin grid.rows) (Fin grid.cols) TraceCell,
    -- 1. `solution` is a complete solution of the input grid.
    isValidCompleteSolution grid.rows grid.cols grid.cells solution ∧
    -- 2. All pipe cells in `solution` form a single closed loop.
    isSingleLoop grid.rows grid.cols solution ∧
    -- 3. `result` equals the printing cost of all cells in `solution`.
    result = printingCost grid.rows grid.cols solution

def sampleInputPart1 : String :=
  "..........
   .|.F..|...
   ..|....-..
   ...L.F-..J
   L...#...-.
   .....-...|
   ..7#L..|..
   |.........
   ..||..-.-.
   .........."

def sampleInputPart2 : String :=
  "..........
   .|.F..|...
   ..|....-..
   ...L.F-..J
   L...#...-.
   .....-...|
   ..7#L..|..
   |.........
   ..||..-.-.
   .........."

/-- Theorem statements to be proved in `AdventOfCode2026/Day09/Proof.lean`. -/
structure Correctness : Prop where
  part1_correct : ∀ (grid : Grid),
    isValidPartialSolution grid.rows grid.cols grid.cells grid.cells →
    (completeSolutions grid.rows grid.cols grid.cells grid.cells).Nonempty →
    specPart1 grid (solvePart1 grid)
  part1Partial_correct : ∀ (grid : Grid),
    specPart1Partial grid (solvePart1Partial grid)
  part2_correct : ∀ (grid : Grid),
    isValidPartialSolution grid.rows grid.cols grid.cells grid.cells →
    (∃! solution, isValidCompleteSolution grid.rows grid.cols grid.cells solution ∧
      isSingleLoop grid.rows grid.cols solution) →
    specPart2 grid (solvePart2 grid)
  part1_sample : solvePart1 (parse sampleInputPart1) = 2080566
  part1Partial_sample : solvePart1Partial (parse sampleInputPart1) = 1853455
  part2_sample : solvePart2 (parse sampleInputPart2) = 2663193

def dayEntry : DayEntry where
  day := 9
  title := "Day 09"
  modulePrefix := "AdventOfCode2026.Day09"
  part1 := part1
  part2 := part2

end AdventOfCode2026.Day09
