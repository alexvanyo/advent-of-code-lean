import Mathlib.Tactic
import Std.Data.String.ToNat
import Init.Data.String.Lemmas.Basic
import Init.Data.String.Lemmas.Slice
import Init.Data.String.Lemmas.Pattern.TakeDrop.Pred
import Init.Data.String.Lemmas.Pattern.String
import AdventOfCode2026.Day05.Solution

/-!
# Day 05 — Machine-Checked Proofs

Generated / filled in to prove `Correctness` from `Solution.lean` without `sorry`,
`native_decide`, or custom axioms.
-/

namespace AdventOfCode2026.Day05

open String.Slice.Pattern

/-! ### Part 1 Correctness Proof -/

private lemma mem_tuplesOfLength {α : Type} (xs : List α) :
    ∀ (k : Nat) (seq : List α),
      seq ∈ tuplesOfLength xs k ↔ seq.length = k ∧ ∀ x ∈ seq, x ∈ xs
  | 0, seq => by
    simp [tuplesOfLength]
    rintro rfl
    simp
  | k + 1, seq => by
    simp only [tuplesOfLength, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨x, hx, rest, hrest, rfl⟩
      rw [mem_tuplesOfLength xs k rest] at hrest
      refine ⟨by simp [hrest.1], ?_⟩
      intro y hy
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact hx
      · exact hrest.2 y hy
    · rintro ⟨hlen, hmem⟩
      cases seq with
      | nil => simp at hlen
      | cons x rest =>
        refine ⟨x, hmem x (by simp), rest, ?_, rfl⟩
        rw [mem_tuplesOfLength xs k rest]
        exact ⟨by simpa using hlen, fun y hy => hmem y (by simp [hy])⟩

private lemma mem_tuplesUpTo {α : Type} (xs : List α) (maxLen : Nat) (seq : List α) :
    seq ∈ tuplesUpTo xs maxLen ↔ seq.length ≤ maxLen ∧ ∀ x ∈ seq, x ∈ xs := by
  simp only [tuplesUpTo, List.mem_flatMap, List.mem_range, mem_tuplesOfLength]
  constructor
  · rintro ⟨k, hk, hlen, hmem⟩
    exact ⟨by omega, hmem⟩
  · rintro ⟨hlen, hmem⟩
    exact ⟨seq.length, by omega, rfl, hmem⟩

private lemma eraseDupsBy_loop_nodup (as bs : List Nat) (hbs : bs.Nodup) :
    (List.eraseDupsBy.loop (fun x1 x2 => x1 == x2) as bs).Nodup := by
  induction as generalizing bs with
  | nil =>
    simpa [List.eraseDupsBy.loop] using List.nodup_reverse.mpr hbs
  | cons a as ih =>
    simp only [List.eraseDupsBy.loop]
    split
    · exact ih bs hbs
    · rename_i h
      apply ih (a :: bs)
      rw [List.nodup_cons]
      refine ⟨?_, hbs⟩
      intro ha
      simp at h
      exact h a ha rfl

private lemma eraseDups_nodup (l : List Nat) : l.eraseDups.Nodup :=
  eraseDupsBy_loop_nodup l [] List.nodup_nil

private lemma part1_correct_proof (buttons : List MicrowaveButton) :
    specPart1 buttons 3 (solvePart1 buttons) := by
  refine ⟨((tuplesUpTo buttons 3).map pressSequence).eraseDups, eraseDups_nodup _, ?_, rfl⟩
  intro v
  simp only [List.mem_eraseDups, List.mem_map, mem_tuplesUpTo]
  constructor
  · rintro ⟨seq, ⟨hlen, hmem⟩, rfl⟩
    exact ⟨seq, hlen, hmem, rfl⟩
  · rintro ⟨seq, hlen, hmem, rfl⟩
    exact ⟨seq, ⟨hlen, hmem⟩, rfl⟩

/-! ### Part 2 Correctness Proof -/

private lemma pressButton_lt (curr : Nat) (b : MicrowaveButton) (h : curr < 10000) :
    pressButton curr b < 10000 := by
  cases b with
  | append v =>
    simp only [pressButton]
    split <;> split <;> omega
  | multiply v =>
    simp only [pressButton]
    split <;> omega
  | divide v =>
    simp only [pressButton]
    exact lt_of_le_of_lt (Nat.div_le_self curr v) h
  | replace a b =>
    simp only [pressButton]
    split <;> omega
  | octal =>
    simp only [pressButton]
    split <;> omega
  | backspace =>
    simp only [pressButton]
    exact lt_of_le_of_lt (Nat.div_le_self curr 10) h

private def Reachable (buttons : List MicrowaveButton) (v : Nat) : Prop :=
  ∃ seq : List MicrowaveButton, (∀ b ∈ seq, b ∈ buttons) ∧ pressSequence seq = v

private lemma reachable_zero (buttons : List MicrowaveButton) : Reachable buttons 0 :=
  ⟨[], by simp, rfl⟩

private lemma reachable_step {buttons : List MicrowaveButton} {v : Nat} {b : MicrowaveButton}
    (hv : Reachable buttons v) (hb : b ∈ buttons) :
    Reachable buttons (pressButton v b) := by
  rcases hv with ⟨seq, hseq, rfl⟩
  refine ⟨seq ++ [b], ?_, ?_⟩
  · intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hseq x hx
    · exact hb
  · simp [pressSequence, List.foldl_append]

private lemma pressSequence_lt (seq : List MicrowaveButton) : pressSequence seq < 10000 := by
  unfold pressSequence
  suffices ∀ init, init < 10000 → seq.foldl pressButton init < 10000 from this 0 (by omega)
  induction seq with
  | nil => intro init h; exact h
  | cons b bs ih =>
    intro init h
    exact ih (pressButton init b) (pressButton_lt init b h)

private lemma reachable_lt {buttons : List MicrowaveButton} {v : Nat}
    (hv : Reachable buttons v) : v < 10000 := by
  rcases hv with ⟨seq, _, rfl⟩
  exact pressSequence_lt seq

private lemma hashSet_toList_nodup (s : Std.HashSet Nat) : s.toList.Nodup := by
  have h := s.distinct_toList
  exact h.imp (fun {a b} hab hEq => by subst hEq; simp at hab)

private lemma hashSet_size_le_10000 (s : Std.HashSet Nat) (h : ∀ x ∈ s, x < 10000) :
    s.size ≤ 10000 := by
  rw [← s.length_toList]
  have hnodup := hashSet_toList_nodup s
  have hsub : s.toList ⊆ List.range 10000 := by
    intro x hx
    rw [List.mem_range]
    exact h x (s.mem_toList.mp hx)
  have hle := hnodup.length_le_of_subset hsub
  simpa using hle

private lemma bfsStep_inv (buttons : List MicrowaveButton) (curr : Nat)
    (bs : List MicrowaveButton) (hbs : ∀ b ∈ bs, b ∈ buttons)
    (hcurr : Reachable buttons curr)
    (q : List Nat) (s : Std.HashSet Nat)
    (hsound : ∀ x ∈ s, Reachable buttons x)
    (hqsub : ∀ x ∈ q, x ∈ s)
    (hclosed : ∀ x ∈ s, x ∉ curr :: q → ∀ b ∈ buttons, pressButton x b ∈ s)
    (h0 : 0 ∈ s)
    (hcurr_done : ∀ b ∈ buttons, b ∉ bs → pressButton curr b ∈ s) :
    let res := bs.foldl (fun (p : List Nat × Std.HashSet Nat) button =>
      let next := pressButton curr button
      if !p.2.contains next then (next :: p.1, p.2.insert next) else p
    ) (q, s)
    (∀ x ∈ res.2, Reachable buttons x) ∧
    (∀ x ∈ res.1, x ∈ res.2) ∧
    (∀ x ∈ res.2, x ∉ res.1 → ∀ b ∈ buttons, pressButton x b ∈ res.2) ∧
    (0 ∈ res.2) ∧
    (res.2.size + q.length = s.size + res.1.length) := by
  induction bs generalizing q s with
  | nil =>
    dsimp only
    simp only [List.foldl_nil]
    refine ⟨hsound, hqsub, ?_, h0, trivial⟩
    intro x hx hxq b hb
    by_cases hxc : x = curr
    · subst hxc; exact hcurr_done b hb (by simp)
    · exact hclosed x hx (by simp [hxc, hxq]) b hb
  | cons btn rest ih =>
    simp only [List.foldl_cons]
    have hbtn : btn ∈ buttons := hbs btn (by simp)
    have hrest : ∀ b ∈ rest, b ∈ buttons := fun b hb => hbs b (by simp [hb])
    by_cases hmem : pressButton curr btn ∈ s
    · have hcont : (!s.contains (pressButton curr btn)) = false := by
        simp [Std.HashSet.contains_iff_mem.mpr hmem]
      simp only [hcont, Bool.false_eq_true, ↓reduceIte]
      apply ih hrest q s hsound hqsub hclosed h0
      intro b hb hnb
      by_cases hbb : b = btn
      · subst hbb; exact hmem
      · exact hcurr_done b hb (by simp [hbb, hnb])
    · have hcont : (!s.contains (pressButton curr btn)) = true := by
        cases hc : s.contains (pressButton curr btn)
        · rfl
        · exact absurd (Std.HashSet.contains_iff_mem.mp hc) hmem
      simp only [hcont, ↓reduceIte]
      set next := pressButton curr btn
      have hnext_reach : Reachable buttons next := reachable_step hcurr hbtn
      have hsound' : ∀ x ∈ s.insert next, Reachable buttons x := by
        intro x hx
        rw [Std.HashSet.mem_insert] at hx
        rcases hx with heq | hx
        · simp at heq; subst heq; exact hnext_reach
        · exact hsound x hx
      have hqsub' : ∀ x ∈ next :: q, x ∈ s.insert next := by
        intro x hx
        rw [Std.HashSet.mem_insert]
        rcases List.mem_cons.mp hx with rfl | hx
        · left; simp
        · right; exact hqsub x hx
      have hclosed' : ∀ x ∈ s.insert next, x ∉ curr :: next :: q →
          ∀ b ∈ buttons, pressButton x b ∈ s.insert next := by
        intro x hx hxq b hb
        rw [Std.HashSet.mem_insert] at hx ⊢
        rcases hx with heq | hx
        · simp at heq; subst heq
          simp at hxq
        · right
          exact hclosed x hx (by intro h; apply hxq; rcases List.mem_cons.mp h with rfl | h <;> simp [h]) b hb
      have h0' : 0 ∈ s.insert next := by
        rw [Std.HashSet.mem_insert]; right; exact h0
      have hcurr_done' : ∀ b ∈ buttons, b ∉ rest → pressButton curr b ∈ s.insert next := by
        intro b hb hnb
        rw [Std.HashSet.mem_insert]
        by_cases hbb : b = btn
        · subst hbb; left; simp [next]
        · right; exact hcurr_done b hb (by simp [hbb, hnb])
      have hres := ih hrest (next :: q) (s.insert next) hsound' hqsub' hclosed' h0' hcurr_done'
      refine ⟨hres.1, hres.2.1, hres.2.2.1, hres.2.2.2.1, ?_⟩
      have h5 := hres.2.2.2.2
      have hsize : (s.insert next).size = s.size + 1 := by
        rw [Std.HashSet.size_insert]; simp [hmem]
      have hlen : (next :: q).length = q.length + 1 := rfl
      dsimp only at h5 ⊢
      omega

private lemma bfsLoop_inv (buttons : List MicrowaveButton) :
    ∀ (fuel : Nat) (q : List Nat) (s : Std.HashSet Nat),
      (∀ x ∈ s, Reachable buttons x) →
      (∀ x ∈ q, x ∈ s) →
      (∀ x ∈ s, x ∉ q → ∀ b ∈ buttons, pressButton x b ∈ s) →
      (0 ∈ s) →
      (10000 + q.length ≤ fuel + s.size) →
      let out := bfsLoop buttons fuel q s
      (∀ x ∈ out, Reachable buttons x) ∧
      (0 ∈ out) ∧
      (∀ x ∈ out, ∀ b ∈ buttons, pressButton x b ∈ out)
  | 0, q, s, hsound, _, hclosed, h0, hfuel => by
    have hsize : s.size ≤ 10000 :=
      hashSet_size_le_10000 s (fun x hx => reachable_lt (hsound x hx))
    have hqnil : q = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hqnil
    refine ⟨hsound, h0, ?_⟩
    intro x hx b hb
    exact hclosed x hx (by simp) b hb
  | fuel + 1, [], s, hsound, _, hclosed, h0, _ => by
    refine ⟨hsound, h0, ?_⟩
    intro x hx b hb
    exact hclosed x hx (by simp) b hb
  | fuel + 1, curr :: rest, s, hsound, hqsub, hclosed, h0, hfuel => by
    simp only [bfsLoop]
    have hcurr_mem : curr ∈ s := hqsub curr (by simp)
    have hcurr_reach : Reachable buttons curr := hsound curr hcurr_mem
    have hstep := bfsStep_inv buttons curr buttons (fun _ h => h) hcurr_reach rest s
      hsound (fun x hx => hqsub x (by simp [hx])) hclosed h0 (fun b hb hnb => absurd hb hnb)
    set res := buttons.foldl (fun (p : List Nat × Std.HashSet Nat) button =>
      let next := pressButton curr button
      if !p.2.contains next then (next :: p.1, p.2.insert next) else p
    ) (rest, s)
    apply bfsLoop_inv buttons fuel res.1 res.2 hstep.1 hstep.2.1 hstep.2.2.1 hstep.2.2.2.1
    have hlen : (curr :: rest).length = rest.length + 1 := rfl
    omega

private lemma part2_correct_proof (buttons : List MicrowaveButton) :
    specPart2 buttons (solvePart2 buttons) := by
  set init : Std.HashSet Nat := Std.HashSet.emptyWithCapacity.insert 0
  have h0_init : 0 ∈ init := by simp [init]
  have hsound_init : ∀ x ∈ init, Reachable buttons x := by
    intro x hx
    simp [init] at hx
    subst hx
    exact reachable_zero buttons
  have hqsub_init : ∀ x ∈ ([0] : List Nat), x ∈ init := by
    intro x hx
    simp at hx
    subst hx
    exact h0_init
  have hclosed_init : ∀ x ∈ init, x ∉ ([0] : List Nat) → ∀ b ∈ buttons, pressButton x b ∈ init := by
    intro x hx hnx
    simp [init] at hx
    subst hx
    simp at hnx
  have hsize_init : init.size = 1 := by
    simp only [init]
    rw [Std.HashSet.size_insert]
    simp
  have hinv := bfsLoop_inv buttons 10000 [0] init hsound_init hqsub_init hclosed_init h0_init (by simp [hsize_init])
  set out := bfsLoop buttons 10000 [0] init
  refine ⟨out.toList, hashSet_toList_nodup out, ?_, rfl⟩
  intro v
  rw [Std.HashSet.mem_toList]
  constructor
  · exact hinv.1 v
  · rintro ⟨seq, hseq, rfl⟩
    unfold pressSequence
    suffices ∀ initVal, initVal ∈ out → seq.foldl pressButton initVal ∈ out from this 0 hinv.2.1
    induction seq with
    | nil => intro initVal hi; exact hi
    | cons b bs ih =>
      intro initVal hi
      exact ih (fun x hx => hseq x (by simp [hx])) (pressButton initVal b)
        (hinv.2.2 initVal hi b (hseq b (by simp)))

private lemma specPart2_unique {buttons : List MicrowaveButton} {r1 r2 : Nat}
    (h1 : specPart2 buttons r1) (h2 : specPart2 buttons r2) : r1 = r2 := by
  rcases h1 with ⟨l1, hnd1, hm1, rfl⟩
  rcases h2 with ⟨l2, hnd2, hm2, rfl⟩
  have hperm : l1.Perm l2 := (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr (fun x => (hm1 x).trans (hm2 x).symm)
  exact hperm.sum_eq

/-! ### Sample Parsing Proof -/

private def sampleButtons : List MicrowaveButton :=
  [.append 9, .multiply 9, .divide 2, .replace 1 9, .octal, .backspace]

private def stepSplitOnAux (fuel : Nat) (s sep : String)
    (b i j : String.Pos.Raw) (r : List String) :
    Sum (String.Pos.Raw × String.Pos.Raw × String.Pos.Raw × List String) (List String) :=
  match fuel with
  | 0 => Sum.inl (b, i, j, r)
  | fuel + 1 =>
    if String.Pos.Raw.atEnd s i then
      Sum.inr (String.Pos.Raw.extract s b i :: r).reverse
    else if (String.Pos.Raw.get s i == String.Pos.Raw.get sep j) then
      let i' := String.Pos.Raw.next s i
      let j' := String.Pos.Raw.next sep j
      if String.Pos.Raw.atEnd sep j' then
        stepSplitOnAux fuel s sep i' i' 0 (String.Pos.Raw.extract s b (i'.unoffsetBy j') :: r)
      else
        stepSplitOnAux fuel s sep b i' j' r
    else
      stepSplitOnAux fuel s sep b (String.Pos.Raw.next s (i.unoffsetBy j)) 0 r

private lemma splitOnAux_eq_of_step {fuel s sep b i j r} :
    match stepSplitOnAux fuel s sep b i j r with
    | Sum.inl (b', i', j', r') => String.splitOnAux s sep b i j r = String.splitOnAux s sep b' i' j' r'
    | Sum.inr out => String.splitOnAux s sep b i j r = out := by
  induction fuel generalizing b i j r with
  | zero => rfl
  | succ fuel ih =>
    unfold stepSplitOnAux
    rw [String.splitOnAux.eq_def]
    by_cases h1 : String.Pos.Raw.atEnd s i = true
    · simp [h1]
    · simp only [h1]
      by_cases h2 : (String.Pos.Raw.get s i == String.Pos.Raw.get sep j) = true
      · simp only [h2, ↓reduceIte]
        by_cases h3 : String.Pos.Raw.atEnd sep (String.Pos.Raw.next sep j) = true
        · simp only [h3, ↓reduceIte]; exact ih
        · simp only [h3]; exact ih
      · simp only [h2]; exact ih

private lemma splitOn_eq (s sep : String) (fuel : Nat) (out : List String)
    (hne : (sep == "") = false)
    (hstep : stepSplitOnAux fuel s sep 0 0 0 [] = Sum.inr out) :
    s.splitOn sep = out := by
  unfold String.splitOn
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  have hm := splitOnAux_eq_of_step (fuel := fuel) (s := s) (sep := sep) (b := 0) (i := 0) (j := 0) (r := [])
  rw [hstep] at hm
  exact hm

private lemma trimAscii_eq_self (s : String)
    (h1 : Option.any Char.isWhitespace s.toList.head? = false)
    (h2 : Option.any Char.isWhitespace s.toList.getLast? = false) :
    s.trimAscii.toString = s := by
  have hs1 : s.toSlice.startsWith Char.isWhitespace = false := by
    rw [String.Slice.startsWith_bool_eq_head?, String.copy_toSlice]; exact h1
  have hs2 : s.toSlice.endsWith Char.isWhitespace = false := by
    rw [String.Slice.endsWith_bool_eq_getLast?, String.copy_toSlice]; exact h2
  have hd1 : s.toSlice.dropWhile Char.isWhitespace = s.toSlice :=
    String.Slice.dropWhile_eq_self hs1
  have hd2 : s.toSlice.dropEndWhile Char.isWhitespace = s.toSlice :=
    String.Slice.dropEndWhile_eq_self hs2
  change (s.toSlice.dropWhile Char.isWhitespace |>.dropEndWhile Char.isWhitespace).copy = s
  rw [hd1, hd2, String.copy_toSlice]

private lemma dropPrefix_copy (p r : String) :
    ∃ sl, (p ++ r).dropPrefix? p = some sl ∧ sl.copy = r := by
  cases h : (p ++ r).dropPrefix? p with
  | none =>
    rw [← String.dropPrefix?_toSlice, String.Slice.dropPrefix?_eq_none_iff] at h
    have hs : (p ++ r).toSlice.startsWith p = true := by
      rw [String.startsWith_toSlice]; simp
    simp [hs] at h
  | some sl =>
    refine ⟨sl, rfl, ?_⟩
    rw [← String.dropPrefix?_toSlice] at h
    simp [String.Slice.dropPrefix?] at h
    rcases h with ⟨pos, ⟨t, ht⟩, rfl⟩
    have hcopy : p ++ r = p ++ t := by simpa using ht.eq_append
    have hrt : r = t := by simpa using hcopy
    subst hrt
    rw [← String.toByteArray_inj, String.Slice.toByteArray_copy]
    have hoff : pos.offset = p.rawEndPos := ht.offset_eq_rawEndPos
    have hstart : ((p ++ r).toSlice.sliceFrom pos).startInclusive.offset.byteIdx = p.utf8ByteSize := by
      simp [String.Slice.sliceFrom, hoff]
    have hend : ((p ++ r).toSlice.sliceFrom pos).endExclusive.offset.byteIdx = p.utf8ByteSize + r.utf8ByteSize := by
      simp [String.Slice.sliceFrom, String.utf8ByteSize_append]
    have hstr : ((p ++ r).toSlice.sliceFrom pos).str = p ++ r := rfl
    rw [hstart, hend, hstr, String.toByteArray_append]
    apply ByteArray.ext
    apply Array.ext
    · simp
    · intro i hi1 hi2
      simp

private lemma dropSuffix_copy (sl : String.Slice) (l s : String) (hsl : sl.copy = l ++ s) :
    ∃ sl', sl.dropSuffix? s = some sl' ∧ sl'.copy = l := by
  cases h : sl.dropSuffix? s with
  | none =>
    simp [String.Slice.dropSuffix?] at h
    have hsuf : s.toList <:+ sl.copy.toList := by
      rw [hsl, String.toList_append]
      exact ⟨l.toList, rfl⟩
    exact absurd hsuf h
  | some sl' =>
    refine ⟨sl', rfl, ?_⟩
    simp [String.Slice.dropSuffix?] at h
    rcases h with ⟨pos, ⟨t, ht⟩, rfl⟩
    have hcopy : l ++ s = t ++ s := by rw [← hsl]; exact ht.eq_append
    have hlt : l = t := by simpa using hcopy
    subst hlt
    rw [← String.toByteArray_inj, String.Slice.toByteArray_copy]
    have hoff : pos.offset = l.rawEndPos := ht.offset_eq_rawEndPos
    have hba := congrArg String.toByteArray hsl
    rw [String.Slice.toByteArray_copy, String.toByteArray_append] at hba
    have hvalid : sl.endExclusive.offset.byteIdx ≤ sl.str.toByteArray.size :=
      sl.endExclusive.isValid.le_utf8ByteSize
    have hle : sl.startInclusive.offset.byteIdx ≤ sl.endExclusive.offset.byteIdx :=
      sl.startInclusive_le_endExclusive
    have hlen : sl.endExclusive.offset.byteIdx - sl.startInclusive.offset.byteIdx = l.utf8ByteSize + s.utf8ByteSize := by
      have h1 := congrArg ByteArray.size hba
      simp only [ByteArray.size_extract, ByteArray.size_append] at h1
      have hmin : min sl.endExclusive.offset.byteIdx sl.str.toByteArray.size = sl.endExclusive.offset.byteIdx :=
        Nat.min_eq_left hvalid
      rw [hmin] at h1
      exact h1
    have hstart : (sl.sliceTo pos).startInclusive.offset.byteIdx = sl.startInclusive.offset.byteIdx := rfl
    have hend : (sl.sliceTo pos).endExclusive.offset.byteIdx = sl.startInclusive.offset.byteIdx + l.utf8ByteSize := by
      change sl.startInclusive.offset.byteIdx + pos.offset.byteIdx = _
      rw [hoff]; rfl
    have hstr : (sl.sliceTo pos).str = sl.str := rfl
    rw [hstart, hend, hstr]
    have hszL : sl.startInclusive.offset.byteIdx + l.utf8ByteSize ≤ sl.str.toByteArray.size := by
      change sl.startInclusive.offset.byteIdx + l.toByteArray.size ≤ sl.str.toByteArray.size
      change sl.endExclusive.offset.byteIdx - sl.startInclusive.offset.byteIdx = l.toByteArray.size + s.toByteArray.size at hlen
      omega
    apply ByteArray.ext
    apply Array.ext
    · change (sl.str.toByteArray.extract sl.startInclusive.offset.byteIdx (sl.startInclusive.offset.byteIdx + l.utf8ByteSize)).size = l.toByteArray.size
      rw [ByteArray.size_extract]
      have hmin : min (sl.startInclusive.offset.byteIdx + l.utf8ByteSize) sl.str.toByteArray.size =
          sl.startInclusive.offset.byteIdx + l.utf8ByteSize := Nat.min_eq_left hszL
      rw [hmin]
      change sl.startInclusive.offset.byteIdx + l.toByteArray.size - sl.startInclusive.offset.byteIdx = l.toByteArray.size
      omega
    · intro i hi1 hi2
      have hi3 : i < l.toByteArray.size := hi2
      have hget := congrArg (fun ba => ba.data[i]?) hba
      have hsz1 : i < (sl.str.toByteArray.extract sl.startInclusive.offset.byteIdx sl.endExclusive.offset.byteIdx).data.size := by
        change i < (sl.str.toByteArray.extract sl.startInclusive.offset.byteIdx sl.endExclusive.offset.byteIdx).size
        rw [ByteArray.size_extract]
        have hmin : min sl.endExclusive.offset.byteIdx sl.str.toByteArray.size = sl.endExclusive.offset.byteIdx :=
          Nat.min_eq_left hvalid
        rw [hmin]
        change sl.endExclusive.offset.byteIdx - sl.startInclusive.offset.byteIdx = l.toByteArray.size + s.toByteArray.size at hlen
        omega
      have hsz2 : i < (l.toByteArray ++ s.toByteArray).data.size := by
        change i < (l.toByteArray ++ s.toByteArray).size
        rw [ByteArray.size_append]; omega
      rw [Array.getElem?_eq_getElem hsz1, Array.getElem?_eq_getElem hsz2] at hget
      have h3 := Option.some.inj hget
      have hidx : sl.startInclusive.offset.byteIdx + i < sl.str.toByteArray.size := by
        change sl.startInclusive.offset.byteIdx + l.toByteArray.size ≤ sl.str.toByteArray.size at hszL
        omega
      have hL : (sl.str.toByteArray.extract sl.startInclusive.offset.byteIdx (sl.startInclusive.offset.byteIdx + l.utf8ByteSize)).data[i]'hi1 =
          sl.str.toByteArray.data[sl.startInclusive.offset.byteIdx + i]'hidx :=
        ByteArray.getElem_extract (b := sl.str.toByteArray) (start := sl.startInclusive.offset.byteIdx)
          (stop := sl.startInclusive.offset.byteIdx + l.utf8ByteSize) (i := i) (h := hi1)
      have hM : (sl.str.toByteArray.extract sl.startInclusive.offset.byteIdx sl.endExclusive.offset.byteIdx).data[i]'hsz1 =
          sl.str.toByteArray.data[sl.startInclusive.offset.byteIdx + i]'hidx :=
        ByteArray.getElem_extract (b := sl.str.toByteArray) (start := sl.startInclusive.offset.byteIdx)
          (stop := sl.endExclusive.offset.byteIdx) (i := i) (h := hsz1)
      have hR : (l.toByteArray ++ s.toByteArray).data[i]'hsz2 = l.toByteArray.data[i]'hi3 :=
        ByteArray.getElem_append_left hi3
      rw [hL, ← hM, h3, hR]

private lemma dropPrefix?_none_of_not_prefix (s p : String) (h : ¬ p.toList <+: s.toList) :
    s.dropPrefix? p = none := by
  rw [← String.dropPrefix?_toSlice]
  simp [String.Slice.dropPrefix?]
  exact h

private lemma toNat?_digit (s : String) (n : Nat)
    (hne : s ≠ "")
    (hdig : ∀ c ∈ s.toList, c.isDigit = true)
    (hval : Nat.ofDigitChars 10 (s.toList.filter (fun x => x != '_')) 0 = n) :
    s.toNat? = some n := by
  rw [String.toNat?_eq_some_ofDigitChars (String.isNat_of_isDigit hne hdig), hval]

private lemma parseButton_bracket (inner : String)
    (h1 : Option.any Char.isWhitespace ("[" ++ inner ++ "]").toList.head? = false)
    (h2 : Option.any Char.isWhitespace ("[" ++ inner ++ "]").toList.getLast? = false) :
    parseButton ("[" ++ inner ++ "]") =
      if inner == "oct" then some .octal
      else if inner == "bksp" then some .backspace
      else if let some rest := inner.dropPrefix? "*" then rest.toString.toNat?.map .multiply
      else if let some rest := inner.dropPrefix? "/" then rest.toString.toNat?.map .divide
      else match inner.splitOn "->" with
        | [a, b] => do let aVal ← a.toNat?; let bVal ← b.toNat?; some (.replace aVal bVal)
        | _ => inner.toNat?.map .append := by
  unfold parseButton
  rw [trimAscii_eq_self ("[" ++ inner ++ "]") h1 h2]
  have hassoc : "[" ++ inner ++ "]" = "[" ++ (inner ++ "]") := by simp [String.append_assoc]
  rw [hassoc]
  obtain ⟨sl1, hsl1, hcopy1⟩ := dropPrefix_copy "[" (inner ++ "]")
  obtain ⟨sl2, hsl2, hcopy2⟩ := dropSuffix_copy sl1 inner "]" hcopy1
  simp only [hsl1, hsl2, Option.bind_some]
  have hto : sl2.copy = inner := hcopy2
  change ((if sl2.copy == "oct" then some .octal
      else if sl2.copy == "bksp" then some .backspace
      else if let some rest := sl2.copy.dropPrefix? "*" then rest.toString.toNat?.map .multiply
      else if let some rest := sl2.copy.dropPrefix? "/" then rest.toString.toNat?.map .divide
      else match sl2.copy.splitOn "->" with
        | [a, b] => do let aVal ← a.toNat?; let bVal ← b.toNat?; some (.replace aVal bVal)
        | _ => sl2.copy.toNat?.map .append) : Option MicrowaveButton) = _
  rw [hto]

private lemma parse_sample_eq : parse sampleInputPart1 = sampleButtons := by
  unfold parse sampleInputPart1 sampleButtons
  rw [splitOn_eq "[9] [*9] [/2] [1->9] [oct] [bksp]" "\n" 40
    ["[9] [*9] [/2] [1->9] [oct] [bksp]"] (by decide) (by decide)]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [splitOn_eq "[9] [*9] [/2] [1->9] [oct] [bksp]" " " 40
    ["[9]", "[*9]", "[/2]", "[1->9]", "[oct]", "[bksp]"] (by decide) (by decide)]
  have hb1 : parseButton "[9]" = some (.append 9) := by
    have h := parseButton_bracket "9" (by decide) (by decide)
    change parseButton ("[" ++ "9" ++ "]") = _
    rw [h]
    rw [dropPrefix?_none_of_not_prefix "9" "*" (by decide)]
    rw [dropPrefix?_none_of_not_prefix "9" "/" (by decide)]
    rw [splitOn_eq "9" "->" 10 ["9"] (by decide) (by decide)]
    have h9 : "9".toNat? = some 9 := toNat?_digit "9" 9 (by decide) (by decide) (by decide)
    simp [h9]
  have hb2 : parseButton "[*9]" = some (.multiply 9) := by
    have h := parseButton_bracket "*9" (by decide) (by decide)
    change parseButton ("[" ++ "*9" ++ "]") = _
    rw [h]
    obtain ⟨sl, hsl, hcopy⟩ := dropPrefix_copy "*" "9"
    have hsl' : "*9".dropPrefix? "*" = some sl := hsl
    simp only [hsl']
    change (if false then _ else if false then _ else Option.map MicrowaveButton.multiply sl.copy.toNat?) = _
    rw [hcopy]
    have h9 : "9".toNat? = some 9 := toNat?_digit "9" 9 (by decide) (by decide) (by decide)
    simp [h9]
  have hb3 : parseButton "[/2]" = some (.divide 2) := by
    have h := parseButton_bracket "/2" (by decide) (by decide)
    change parseButton ("[" ++ "/2" ++ "]") = _
    rw [h]
    rw [dropPrefix?_none_of_not_prefix "/2" "*" (by decide)]
    obtain ⟨sl, hsl, hcopy⟩ := dropPrefix_copy "/" "2"
    have hsl' : "/2".dropPrefix? "/" = some sl := hsl
    simp only [hsl']
    change (if false then _ else if false then _ else Option.map MicrowaveButton.divide sl.copy.toNat?) = _
    rw [hcopy]
    have h2 : "2".toNat? = some 2 := toNat?_digit "2" 2 (by decide) (by decide) (by decide)
    simp [h2]
  have hb4 : parseButton "[1->9]" = some (.replace 1 9) := by
    have h := parseButton_bracket "1->9" (by decide) (by decide)
    change parseButton ("[" ++ "1->9" ++ "]") = _
    rw [h]
    rw [dropPrefix?_none_of_not_prefix "1->9" "*" (by decide)]
    rw [dropPrefix?_none_of_not_prefix "1->9" "/" (by decide)]
    rw [splitOn_eq "1->9" "->" 10 ["1", "9"] (by decide) (by decide)]
    have h1 : "1".toNat? = some 1 := toNat?_digit "1" 1 (by decide) (by decide) (by decide)
    have h9 : "9".toNat? = some 9 := toNat?_digit "9" 9 (by decide) (by decide) (by decide)
    simp [h1, h9]
  have hb5 : parseButton "[oct]" = some .octal := by
    have h := parseButton_bracket "oct" (by decide) (by decide)
    change parseButton ("[" ++ "oct" ++ "]") = _
    rw [h]; simp
  have hb6 : parseButton "[bksp]" = some .backspace := by
    have h := parseButton_bracket "bksp" (by decide) (by decide)
    change parseButton ("[" ++ "bksp" ++ "]") = _
    rw [h]; simp
  simp [hb1, hb2, hb3, hb4, hb5, hb6]

/-! ### Fast Pure-Nat Equivalence for Sample Buttons -/

private def octalFast (n : Nat) : Nat :=
  if n < 4096 then
    (n / 512) * 1000 + ((n / 64) % 8) * 100 + ((n / 8) % 8) * 10 + (n % 8)
  else
    n

private def repDigit19 (d : Nat) : Nat := if d == 1 then 9 else d

private def replace19Fast (n : Nat) : Nat :=
  repDigit19 (n / 1000) * 1000 +
  repDigit19 ((n / 100) % 10) * 100 +
  repDigit19 ((n / 10) % 10) * 10 +
  repDigit19 (n % 10)

private def pressButtonFast (curr : Nat) (b : MicrowaveButton) : Nat :=
  match b with
  | .append 9 => if curr == 0 then 9 else let nxt := curr * 10 + 9; if nxt < 10000 then nxt else curr
  | .multiply 9 => let nxt := curr * 9; if nxt < 10000 then nxt else curr
  | .divide 2 => curr / 2
  | .replace 1 9 => replace19Fast curr
  | .octal => octalFast curr
  | .backspace => curr / 10
  | _ => pressButton curr b

private lemma toNat!_eq_of_toNat? (s : String) (n : Nat) (h : s.toNat? = some n) :
    s.toNat! = n := by
  have his : s.isNat = true := by
    unfold String.toNat? String.Slice.toNat? at h
    unfold String.isNat
    cases hc : s.toSlice.isNat <;> simp [hc] at h
    rfl
  unfold String.toNat! String.Slice.toNat!
  unfold String.toNat? String.Slice.toNat? at h
  unfold String.isNat at his
  simp only [his, ↓reduceIte, Option.some.injEq] at h ⊢
  exact h

private lemma toNat!_ofList_digits (cs : List Char) (hne : cs ≠ [])
    (hdig : ∀ c ∈ cs, c.isDigit = true) :
    (String.ofList cs).toNat! = Nat.ofDigitChars 10 cs 0 := by
  apply toNat!_eq_of_toNat?
  have hsne : String.ofList cs ≠ "" := by
    intro h
    have := congrArg String.toList h
    simp at this
    exact hne this
  have hdig' : ∀ c ∈ (String.ofList cs).toList, c.isDigit = true := by
    simpa using hdig
  rw [String.toNat?_eq_some_ofDigitChars (String.isNat_of_isDigit hsne hdig')]
  have hfilt : (String.ofList cs).toList.filter (fun x => x != '_') = cs := by
    rw [String.toList_ofList, List.filter_eq_self]
    intro c hc
    have hd := hdig c hc
    cases hc' : c == '_'
    · simp at hc' ⊢; exact hc'
    · simp at hc'; subst hc'; simp [Char.isDigit] at hd
  rw [hfilt]

private lemma digitChar_isDigit (d : Nat) (hd : d < 10) : (Nat.digitChar d).isDigit = true := by
  have : ∀ n < 10, (Nat.digitChar n).isDigit = true := by decide
  exact this d hd

private lemma ofDigitChars_cons_digitChar (d : Nat) (hd : d < 10) (rest : List Char) (acc : Nat) :
    Nat.ofDigitChars 10 (Nat.digitChar d :: rest) acc = Nat.ofDigitChars 10 rest (acc * 10 + d) := by
  have hval : d.digitChar.toNat - '0'.toNat = d := by
    have : ∀ n < 10, n.digitChar.toNat - '0'.toNat = n := by decide
    exact this d hd
  simp only [Nat.ofDigitChars, List.foldl_cons, hval]
  rw [Nat.mul_comm]

private lemma ofDigitChars_nil (acc : Nat) : Nat.ofDigitChars 10 [] acc = acc := rfl

private lemma ofDigitChars_1 (d0 : Nat) (h0 : d0 < 10) :
    Nat.ofDigitChars 10 [Nat.digitChar d0] 0 = d0 := by
  rw [ofDigitChars_cons_digitChar d0 h0, ofDigitChars_nil]; omega

private lemma ofDigitChars_2 (d1 d0 : Nat) (h1 : d1 < 10) (h0 : d0 < 10) :
    Nat.ofDigitChars 10 [Nat.digitChar d1, Nat.digitChar d0] 0 = d1 * 10 + d0 := by
  rw [ofDigitChars_cons_digitChar d1 h1, ofDigitChars_cons_digitChar d0 h0, ofDigitChars_nil]; omega

private lemma ofDigitChars_3 (d2 d1 d0 : Nat) (h2 : d2 < 10) (h1 : d1 < 10) (h0 : d0 < 10) :
    Nat.ofDigitChars 10 [Nat.digitChar d2, Nat.digitChar d1, Nat.digitChar d0] 0 =
      d2 * 100 + d1 * 10 + d0 := by
  rw [ofDigitChars_cons_digitChar d2 h2, ofDigitChars_cons_digitChar d1 h1,
      ofDigitChars_cons_digitChar d0 h0, ofDigitChars_nil]; omega

private lemma ofDigitChars_4 (d3 d2 d1 d0 : Nat) (h3 : d3 < 10) (h2 : d2 < 10) (h1 : d1 < 10) (h0 : d0 < 10) :
    Nat.ofDigitChars 10 [Nat.digitChar d3, Nat.digitChar d2, Nat.digitChar d1, Nat.digitChar d0] 0 =
      d3 * 1000 + d2 * 100 + d1 * 10 + d0 := by
  rw [ofDigitChars_cons_digitChar d3 h3, ofDigitChars_cons_digitChar d2 h2,
      ofDigitChars_cons_digitChar d1 h1, ofDigitChars_cons_digitChar d0 h0, ofDigitChars_nil]; omega

private lemma ofDigitChars_5 (d4 d3 d2 d1 d0 : Nat)
    (h4 : d4 < 10) (h3 : d3 < 10) (h2 : d2 < 10) (h1 : d1 < 10) (h0 : d0 < 10) :
    Nat.ofDigitChars 10 [Nat.digitChar d4, Nat.digitChar d3, Nat.digitChar d2, Nat.digitChar d1, Nat.digitChar d0] 0 =
      d4 * 10000 + d3 * 1000 + d2 * 100 + d1 * 10 + d0 := by
  rw [ofDigitChars_cons_digitChar d4 h4, ofDigitChars_cons_digitChar d3 h3,
      ofDigitChars_cons_digitChar d2 h2, ofDigitChars_cons_digitChar d1 h1,
      ofDigitChars_cons_digitChar d0 h0, ofDigitChars_nil]; omega

private lemma toDigitsCore_step (base fuel n : Nat) (ds : List Char) (hb : base ≥ 2) (hpos : n ≥ base) :
    Nat.toDigitsCore base (fuel + 1) n ds =
      Nat.toDigitsCore base fuel (n / base) (Nat.digitChar (n % base) :: ds) := by
  rw [Nat.toDigitsCore]
  have h : ¬ (base = 0 ∨ n < base) := by omega
  simp [h]

private lemma toDigitsCore_base (base fuel n : Nat) (ds : List Char) (hlt : n < base) :
    Nat.toDigitsCore base (fuel + 1) n ds = Nat.digitChar n :: ds := by
  rw [Nat.toDigitsCore]
  simp [hlt, Nat.mod_eq_of_lt hlt]

private lemma toDigits10_eq (n : Nat) (hn : n < 10000) :
    Nat.toDigits 10 n =
      if n < 10 then [Nat.digitChar n]
      else if n < 100 then [Nat.digitChar (n / 10), Nat.digitChar (n % 10)]
      else if n < 1000 then [Nat.digitChar (n / 100), Nat.digitChar ((n / 10) % 10), Nat.digitChar (n % 10)]
      else [Nat.digitChar (n / 1000), Nat.digitChar ((n / 100) % 10), Nat.digitChar ((n / 10) % 10), Nat.digitChar (n % 10)] := by
  unfold Nat.toDigits
  by_cases h1 : n < 10
  · simp [h1, toDigitsCore_base 10 n n [] h1]
  · simp only [h1, ↓reduceIte]
    rw [toDigitsCore_step 10 n n [] (by omega) (by omega)]
    by_cases h2 : n < 100
    · simp only [h2, ↓reduceIte]
      have hn1 : n = (n - 1) + 1 := by omega
      rw [hn1, toDigitsCore_base 10 (n - 1) ((n - 1 + 1) / 10) _ (by omega)]
    · simp only [h2, ↓reduceIte]
      have hn1 : n = (n - 1) + 1 := by omega
      rw [hn1, toDigitsCore_step 10 (n - 1) ((n - 1 + 1) / 10) _ (by omega) (by omega)]
      simp only [← hn1, Nat.div_div_eq_div_mul]
      by_cases h3 : n < 1000
      · simp only [h3, ↓reduceIte]
        have hn2 : n - 1 = (n - 2) + 1 := by omega
        rw [hn2, toDigitsCore_base 10 (n - 2) (n / 100) _ (by omega)]
      · simp only [h3, ↓reduceIte]
        have hn2 : n - 1 = (n - 2) + 1 := by omega
        rw [hn2, toDigitsCore_step 10 (n - 2) (n / 100) _ (by omega) (by omega)]
        simp only [Nat.div_div_eq_div_mul]
        have hn3 : n - 2 = (n - 3) + 1 := by omega
        rw [hn3, toDigitsCore_base 10 (n - 3) (n / 1000) _ (by omega)]

private lemma toDigits8_eq (n : Nat) (hn : n < 10000) :
    Nat.toDigits 8 n =
      if n < 8 then [Nat.digitChar n]
      else if n < 64 then [Nat.digitChar (n / 8), Nat.digitChar (n % 8)]
      else if n < 512 then [Nat.digitChar (n / 64), Nat.digitChar ((n / 8) % 8), Nat.digitChar (n % 8)]
      else if n < 4096 then [Nat.digitChar (n / 512), Nat.digitChar ((n / 64) % 8), Nat.digitChar ((n / 8) % 8), Nat.digitChar (n % 8)]
      else [Nat.digitChar (n / 4096), Nat.digitChar ((n / 512) % 8), Nat.digitChar ((n / 64) % 8), Nat.digitChar ((n / 8) % 8), Nat.digitChar (n % 8)] := by
  unfold Nat.toDigits
  by_cases h1 : n < 8
  · simp [h1, toDigitsCore_base 8 n n [] h1]
  · simp only [h1, ↓reduceIte]
    rw [toDigitsCore_step 8 n n [] (by omega) (by omega)]
    by_cases h2 : n < 64
    · simp only [h2, ↓reduceIte]
      have hn1 : n = (n - 1) + 1 := by omega
      rw [hn1, toDigitsCore_base 8 (n - 1) ((n - 1 + 1) / 8) _ (by omega)]
    · simp only [h2, ↓reduceIte]
      have hn1 : n = (n - 1) + 1 := by omega
      rw [hn1, toDigitsCore_step 8 (n - 1) ((n - 1 + 1) / 8) _ (by omega) (by omega)]
      simp only [← hn1, Nat.div_div_eq_div_mul]
      by_cases h3 : n < 512
      · simp only [h3, ↓reduceIte]
        have hn2 : n - 1 = (n - 2) + 1 := by omega
        rw [hn2, toDigitsCore_base 8 (n - 2) (n / 64) _ (by omega)]
      · simp only [h3, ↓reduceIte]
        have hn2 : n - 1 = (n - 2) + 1 := by omega
        rw [hn2, toDigitsCore_step 8 (n - 2) (n / 64) _ (by omega) (by omega)]
        simp only [Nat.div_div_eq_div_mul]
        by_cases h4 : n < 4096
        · simp only [h4, ↓reduceIte]
          have hn3 : n - 2 = (n - 3) + 1 := by omega
          rw [hn3, toDigitsCore_base 8 (n - 3) (n / 512) _ (by omega)]
        · simp only [h4, ↓reduceIte]
          have hn3 : n - 2 = (n - 3) + 1 := by omega
          rw [hn3, toDigitsCore_step 8 (n - 3) (n / 512) _ (by omega) (by omega)]
          simp only [Nat.div_div_eq_div_mul]
          have hn4 : n - 3 = (n - 4) + 1 := by omega
          rw [hn4, toDigitsCore_base 8 (n - 4) (n / 4096) _ (by omega)]

private lemma pressButton_append9 (curr : Nat) (h : curr < 10000) :
    pressButton curr (.append 9) = pressButtonFast curr (.append 9) := by
  simp only [pressButton, pressButtonFast]
  by_cases h0 : curr = 0
  · subst h0
    have h9 : (Nat.repr 9).toNat! = 9 := by
      have : Nat.repr 9 = String.ofList [Nat.digitChar 9] := rfl
      rw [this, toNat!_ofList_digits _ (by simp) (by simp)]
      exact ofDigitChars_1 9 (by omega)
    simp [h9]
  · simp only [beq_iff_eq, h0, ↓reduceIte]
    have hval : (toString curr ++ toString (9 : Nat)).toNat! = curr * 10 + 9 := by
      have hstr : toString curr ++ toString (9 : Nat) = String.ofList (Nat.toDigits 10 curr ++ [Nat.digitChar 9]) := by
        change String.ofList (Nat.toDigits 10 curr) ++ String.ofList [Nat.digitChar 9] = _
        rw [← String.ofList_append]
      rw [hstr, toDigits10_eq curr h]
      split_ifs with h1 h2 h3
      · rw [toNat!_ofList_digits _ (by simp) (by
          intro c hc; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl <;> exact digitChar_isDigit _ (by omega))]
        simp only [List.cons_append, List.nil_append]
        rw [ofDigitChars_2 _ _ (by omega) (by omega)]
      · rw [toNat!_ofList_digits _ (by simp) (by
          intro c hc; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with (rfl | rfl) | rfl <;> exact digitChar_isDigit _ (by omega))]
        simp only [List.cons_append, List.nil_append]
        rw [ofDigitChars_3 _ _ _ (by omega) (by omega) (by omega)]; omega
      · rw [toNat!_ofList_digits _ (by simp) (by
          intro c hc; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with (rfl | rfl | rfl) | rfl <;> exact digitChar_isDigit _ (by omega))]
        simp only [List.cons_append, List.nil_append]
        rw [ofDigitChars_4 _ _ _ _ (by omega) (by omega) (by omega) (by omega)]; omega
      · rw [toNat!_ofList_digits _ (by simp) (by
          intro c hc; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with (rfl | rfl | rfl | rfl) | rfl <;> exact digitChar_isDigit _ (by omega))]
        simp only [List.cons_append, List.nil_append]
        rw [ofDigitChars_5 _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)]; omega
    rw [hval]

private lemma pressButton_octal (curr : Nat) (h : curr < 10000) :
    pressButton curr .octal = octalFast curr := by
  simp only [pressButton, octalFast]
  by_cases h4 : curr < 4096
  · simp only [h4, ↓reduceIte]
    have hval : (String.ofList (Nat.toDigits 8 curr)).toNat! =
        (curr / 512) * 1000 + ((curr / 64) % 8) * 100 + ((curr / 8) % 8) * 10 + (curr % 8) := by
      rw [toDigits8_eq curr h]
      by_cases h1 : curr < 8
      · simp only [h1, ↓reduceIte]
        rw [toNat!_ofList_digits _ (by simp) (by intro c hc; simp at hc; subst hc; exact digitChar_isDigit _ (by omega))]
        rw [ofDigitChars_1 _ (by omega)]; omega
      · simp only [h1, ↓reduceIte]
        by_cases h2 : curr < 64
        · simp only [h2, ↓reduceIte]
          rw [toNat!_ofList_digits _ (by simp) (by
            intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl <;> exact digitChar_isDigit _ (by omega))]
          rw [ofDigitChars_2 _ _ (by omega) (by omega)]; omega
        · simp only [h2, ↓reduceIte]
          by_cases h3 : curr < 512
          · simp only [h3, ↓reduceIte]
            rw [toNat!_ofList_digits _ (by simp) (by
              intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
              rcases hc with rfl | rfl | rfl <;> exact digitChar_isDigit _ (by omega))]
            rw [ofDigitChars_3 _ _ _ (by omega) (by omega) (by omega)]; omega
          · simp only [h3, h4, ↓reduceIte]
            rw [toNat!_ofList_digits _ (by simp) (by
              intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
              rcases hc with rfl | rfl | rfl | rfl <;> exact digitChar_isDigit _ (by omega))]
            rw [ofDigitChars_4 _ _ _ _ (by omega) (by omega) (by omega) (by omega)]
    rw [hval]
    have hlt : (curr / 512) * 1000 + ((curr / 64) % 8) * 100 + ((curr / 8) % 8) * 10 + (curr % 8) < 10000 := by omega
    simp [hlt]
  · simp only [h4, ↓reduceIte]
    have hval : (String.ofList (Nat.toDigits 8 curr)).toNat! =
        (curr / 4096) * 10000 + ((curr / 512) % 8) * 1000 + ((curr / 64) % 8) * 100 + ((curr / 8) % 8) * 10 + (curr % 8) := by
      rw [toDigits8_eq curr h]
      have h1 : ¬ curr < 8 := by omega
      have h2 : ¬ curr < 64 := by omega
      have h3 : ¬ curr < 512 := by omega
      simp only [h1, h2, h3, h4, ↓reduceIte]
      rw [toNat!_ofList_digits _ (by simp) (by
        intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl | rfl <;> exact digitChar_isDigit _ (by omega))]
      rw [ofDigitChars_5 _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)]
    rw [hval]
    have hge : ¬ ((curr / 4096) * 10000 + ((curr / 512) % 8) * 1000 + ((curr / 64) % 8) * 100 + ((curr / 8) % 8) * 10 + (curr % 8) < 10000) := by omega
    simp [hge]

private lemma h1pos : (0 : String.Pos.Raw) < "1".toSlice.rawEndPos := by decide

private lemma ascii_isUTF8FirstByte (b : UInt8) (h : b.toNat < 128) : b.IsUTF8FirstByte := by
  left
  apply UInt8.toNat_inj.mp
  rw [UInt8.toNat_and]
  have h128 : ∀ n < 128, n &&& 128 = 0 := by decide
  exact h128 b.toNat h

private lemma ascii_isValidForSlice (s : String)
    (hascii : ∀ i (h : i < s.utf8ByteSize), (s.getUTF8Byte ⟨i⟩ h).toNat < 128)
    (k : Nat) (hk : k ≤ s.utf8ByteSize) :
    String.Pos.Raw.IsValidForSlice s.toSlice ⟨k⟩ := by
  rw [String.Pos.Raw.isValidForSlice_toSlice_iff, String.Pos.Raw.isValid_iff_isUTF8FirstByte]
  by_cases hlt : k < s.utf8ByteSize
  · right
    exact ⟨hlt, ascii_isUTF8FirstByte _ (hascii k hlt)⟩
  · left
    have heq : k = s.utf8ByteSize := by omega
    subst heq
    rfl

private lemma posGT_ascii (s : String)
    (hascii : ∀ i (h : i < s.utf8ByteSize), (s.getUTF8Byte ⟨i⟩ h).toNat < 128)
    (k : Nat) (hk : k < s.utf8ByteSize) :
    s.toSlice.posGT ⟨k⟩ hk = s.toSlice.pos ⟨k + 1⟩ (ascii_isValidForSlice s hascii (k + 1) (by omega)) := by
  unfold String.Slice.posGT
  exact String.Slice.posGE_eq_pos (ascii_isValidForSlice s hascii (k + 1) (by omega))

private lemma toByteArray_copy_slice_single (s : String)
    (hascii : ∀ i (h : i < s.utf8ByteSize), (s.getUTF8Byte ⟨i⟩ h).toNat < 128)
    (k : Nat) (hk : k < s.utf8ByteSize) :
    (s.toSlice.slice! (s.toSlice.pos! ⟨k⟩) (s.toSlice.posGT ⟨k⟩ hk)).copy.toByteArray =
      ByteArray.mk #[s.getUTF8Byte ⟨k⟩ hk] := by
  rw [String.Slice.pos!_eq_pos (ascii_isValidForSlice s hascii k (by omega))]
  rw [posGT_ascii s hascii k hk]
  have hle : s.toSlice.pos ⟨k⟩ (ascii_isValidForSlice s hascii k (by omega)) ≤
      s.toSlice.pos ⟨k + 1⟩ (ascii_isValidForSlice s hascii (k + 1) (by omega)) := by
    change k ≤ k + 1; omega
  simp only [String.Slice.slice!, hle, ↓reduceDIte]
  rw [String.Slice.toByteArray_copy]
  change s.toByteArray.extract (0 + k) (0 + (k + 1)) = ByteArray.mk #[s.getUTF8Byte ⟨k⟩ hk]
  simp only [Nat.zero_add]
  apply ByteArray.ext
  apply Array.ext
  · simp; omega
  · intro i hi1 hi2
    have hi0 : i = 0 := by simp at hi2; omega
    subst hi0
    simp [String.getUTF8Byte]
    rfl

private def mkIt (s : String) (k : Nat) : Std.Iter (α := ForwardSliceSearcher s.toSlice) (SearchStep s.toSlice) :=
  { internalState := ForwardSliceSearcher.proper "1".toSlice
      (ForwardSliceSearcher.buildTable "1".toSlice) rfl ⟨k⟩ 0 h1pos }

private lemma step_mkIt_done (s : String) :
    (mkIt s s.utf8ByteSize).step.val = Std.IterStep.done := by
  dsimp only [mkIt, Std.Iter.step, Std.IterM.step, Std.Iterator.step, Std.Iter.toIterM]
  have h1 : ¬ (({ byteIdx := s.utf8ByteSize } : String.Pos.Raw).unoffsetBy 0).increaseBy "1".toSlice.utf8ByteSize ≤ s.toSlice.rawEndPos := by
    change ¬ (s.utf8ByteSize - 0 + 1 ≤ s.utf8ByteSize); omega
  have h2 : ¬ ({ byteIdx := s.utf8ByteSize } : String.Pos.Raw).unoffsetBy 0 < s.toSlice.rawEndPos := by
    change ¬ (s.utf8ByteSize - 0 < s.utf8ByteSize); omega
  rw [dite_eq_right h1, ite_eq_right h2]
  simp [pure, Id.run, Std.Shrink.inflate_deflate]

private lemma step_mkIt_match (s : String) (k : Nat) (hlt : k < s.utf8ByteSize)
    (heq : s.getUTF8Byte ⟨k⟩ hlt = (49 : UInt8)) :
    (mkIt s k).step.val = Std.IterStep.yield (mkIt s (k + 1))
      (SearchStep.matched (s.toSlice.pos! (({ byteIdx := k } : String.Pos.Raw).inc.unoffsetBy (String.Pos.Raw.inc 0)))
        (s.toSlice.pos! ({ byteIdx := k } : String.Pos.Raw).inc)) := by
  dsimp only [mkIt, Std.Iter.step, Std.IterM.step, Std.Iterator.step, Std.Iter.toIterM]
  have h1 : (({ byteIdx := k } : String.Pos.Raw).unoffsetBy 0).increaseBy "1".toSlice.utf8ByteSize ≤ s.toSlice.rawEndPos := by
    change k - 0 + 1 ≤ s.utf8ByteSize; omega
  rw [dite_eq_left h1]
  have hpat : "1".toSlice.getUTF8Byte 0 h1pos = (49 : UInt8) := by decide
  have hstack : s.toSlice.getUTF8Byte ⟨k⟩ (by change k < s.utf8ByteSize; omega) = s.getUTF8Byte ⟨k⟩ hlt := by
    simp [String.Slice.getUTF8Byte]
  rw [ite_eq_left (by rw [hstack, hpat, heq])]
  have h3 : String.Pos.Raw.inc 0 = "1".toSlice.rawEndPos := by decide
  rw [dite_eq_left h3]
  simp [pure, Id.run, Std.Shrink.inflate_deflate]
  rfl

private lemma step_mkIt_reject (s : String)
    (hascii : ∀ i (h : i < s.utf8ByteSize), (s.getUTF8Byte ⟨i⟩ h).toNat < 128)
    (k : Nat) (hlt : k < s.utf8ByteSize)
    (hne : s.getUTF8Byte ⟨k⟩ hlt ≠ (49 : UInt8)) :
    (mkIt s k).step.val = Std.IterStep.yield (mkIt s (k + 1))
      (SearchStep.rejected (s.toSlice.pos! ⟨k⟩) (s.toSlice.posGT ⟨k⟩ hlt)) := by
  dsimp only [mkIt, Std.Iter.step, Std.IterM.step, Std.Iterator.step, Std.Iter.toIterM]
  have h1 : (({ byteIdx := k } : String.Pos.Raw).unoffsetBy 0).increaseBy "1".toSlice.utf8ByteSize ≤ s.toSlice.rawEndPos := by
    change k - 0 + 1 ≤ s.utf8ByteSize; omega
  rw [dite_eq_left h1]
  have hpat : "1".toSlice.getUTF8Byte 0 h1pos = (49 : UInt8) := by decide
  have hstack : s.toSlice.getUTF8Byte ⟨k⟩ (by change k < s.utf8ByteSize; omega) = s.getUTF8Byte ⟨k⟩ hlt := by
    simp [String.Slice.getUTF8Byte]
  rw [ite_eq_right (by rw [hstack, hpat]; exact hne)]
  rw [dite_eq_left rfl]
  have hpos : (s.toSlice.posGT ⟨k⟩ hlt).offset = ⟨k + 1⟩ := by
    rw [posGT_ascii s hascii k hlt]; rfl
  simp only [pure, Id.run, Std.Shrink.inflate_deflate, hpos]
  rfl

private lemma replace_1_9_loop (s : String)
    (hascii : ∀ i (h : i < s.utf8ByteSize), (s.getUTF8Byte ⟨i⟩ h).toNat < 128)
    [Std.IteratorLoop (ForwardSliceSearcher s.toSlice) Id Id]
    [Std.LawfulIteratorLoop (ForwardSliceSearcher s.toSlice) Id Id]
    (f : String → SearchStep s.toSlice → String)
    (hf_match : ∀ sofar a b, f sofar (SearchStep.matched a b) = (sofar ++ String.ToSlice.toSlice "9" : String))
    (hf_rej : ∀ sofar a b, f sofar (SearchStep.rejected a b) = (sofar ++ s.toSlice.slice! a b : String)) :
    ∀ (rem : Nat) (k : Nat) (_hk : k + rem = s.utf8ByteSize) (acc : String),
      (Std.Iter.fold f acc (mkIt s k)).toByteArray.data.toList =
      acc.toByteArray.data.toList ++
        ((s.toByteArray.data.toList.drop k).map (fun b => if b = (49 : UInt8) then (57 : UInt8) else b))
  | 0, k, hk, acc => by
    have hkeq : k = s.utf8ByteSize := by omega
    subst hkeq
    rw [Std.Iter.fold_eq_match_step]
    have hstep := step_mkIt_done s
    cases hst : (mkIt s s.utf8ByteSize).step with
    | mk v hp =>
      simp only [hst] at hstep
      subst hstep
      have hlen : s.toByteArray.data.toList.length = s.utf8ByteSize := rfl
      rw [List.drop_eq_nil_of_le (by omega)]
      simp
  | rem + 1, k, hk, acc => by
    rw [Std.Iter.fold_eq_match_step]
    have hlt : k < s.utf8ByteSize := by omega
    have hdrop : s.toByteArray.data.toList.drop k = s.getUTF8Byte ⟨k⟩ hlt :: s.toByteArray.data.toList.drop (k + 1) := by
      rw [List.drop_eq_getElem_cons (by exact hlt)]
      rfl
    by_cases heq : s.getUTF8Byte ⟨k⟩ hlt = (49 : UInt8)
    · have hstep := step_mkIt_match s k hlt heq
      cases hst : (mkIt s k).step with
      | mk v hp =>
        simp only [hst] at hstep
        subst hstep
        dsimp only
        rw [hf_match]
        have ih := replace_1_9_loop s hascii f hf_match hf_rej rem (k + 1) (by omega) (acc ++ String.ToSlice.toSlice "9")
        rw [ih, hdrop]
        have h9 : (acc ++ String.ToSlice.toSlice "9").toByteArray.data.toList =
            acc.toByteArray.data.toList ++ [(57 : UInt8)] := by
          change (acc ++ (String.ToSlice.toSlice "9").copy).toByteArray.data.toList = _
          rw [String.toByteArray_append]
          have : (String.ToSlice.toSlice "9").copy.toByteArray.data.toList = [(57 : UInt8)] := by decide
          simp [Array.toList_append, this]
        rw [h9]
        simp [heq]
    · have hstep := step_mkIt_reject s hascii k hlt heq
      cases hst : (mkIt s k).step with
      | mk v hp =>
        simp only [hst] at hstep
        subst hstep
        dsimp only
        rw [hf_rej]
        have ih := replace_1_9_loop s hascii f hf_match hf_rej rem (k + 1) (by omega)
          (acc ++ s.toSlice.slice! (s.toSlice.pos! ⟨k⟩) (s.toSlice.posGT ⟨k⟩ hlt))
        rw [ih, hdrop]
        have hslice : (acc ++ s.toSlice.slice! (s.toSlice.pos! ⟨k⟩) (s.toSlice.posGT ⟨k⟩ hlt)).toByteArray.data.toList =
            acc.toByteArray.data.toList ++ [s.getUTF8Byte ⟨k⟩ hlt] := by
          change (acc ++ (s.toSlice.slice! (s.toSlice.pos! ⟨k⟩) (s.toSlice.posGT ⟨k⟩ hlt)).copy).toByteArray.data.toList = _
          rw [String.toByteArray_append, toByteArray_copy_slice_single s hascii k hlt]
          simp
        rw [hslice]
        simp [heq]

private lemma isDigit_toNat_lt_128 (c : Char) (h : c.isDigit = true) : c.toNat < 128 := by
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at h
  have hle : c.val.toNat ≤ ('9' : Char).val.toNat := h.2
  have h9 : ('9' : Char).val.toNat = 57 := rfl
  change c.val.toNat < 128
  omega

private lemma utf8EncodeChar_ascii (c : Char) (h : c.toNat < 128) :
    String.utf8EncodeChar c = [UInt8.ofNat c.toNat] := by
  unfold String.utf8EncodeChar
  simp
  intro hgt
  omega

private lemma utf8Encode_digits (cs : List Char) (hdig : ∀ c ∈ cs, c.isDigit = true) :
    (String.ofList cs).toByteArray.data.toList = cs.map (fun c => UInt8.ofNat c.toNat) := by
  rw [String.toByteArray_ofList]
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have hlt : c.toNat < 128 := isDigit_toNat_lt_128 c (hdig c (by simp))
    have h1 : [c].utf8Encode.data.toList = [UInt8.ofNat c.toNat] := by
      have : [c].utf8Encode = (String.utf8EncodeChar c).toByteArray := by
        simp [List.utf8Encode]
      rw [this, utf8EncodeChar_ascii c hlt]
      rfl
    rw [List.utf8Encode_cons, ByteArray.data_append, Array.toList_append, h1,
        ih (fun x hx => hdig x (by simp [hx]))]
    rfl

private lemma utf8Encode_digits_rep19 (cs : List Char) (hdig : ∀ c ∈ cs, c.isDigit = true) :
    (String.ofList (cs.map (fun c => if c = '1' then '9' else c))).toByteArray.data.toList =
      (cs.map (fun c => UInt8.ofNat c.toNat)).map (fun b => if b = (49 : UInt8) then (57 : UInt8) else b) := by
  have hdig' : ∀ c ∈ cs.map (fun c => if c = '1' then '9' else c), c.isDigit = true := by
    intro c hc
    rw [List.mem_map] at hc
    rcases hc with ⟨x, hx, rfl⟩
    split
    · decide
    · exact hdig x hx
  rw [utf8Encode_digits _ hdig']
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have hlt : c.toNat < 128 := isDigit_toNat_lt_128 c (hdig c (by simp))
    simp only [List.map_cons]
    congr 1
    · by_cases h1 : c = '1'
      · subst h1; decide
      · have hne : UInt8.ofNat c.toNat ≠ (49 : UInt8) := by
          intro heq
          have h := congrArg UInt8.toNat heq
          simp only [UInt8.toNat_ofNat] at h
          change c.val.toNat < 128 at hlt
          have hval : c.val.toNat = 49 := by
            change c.val.toNat % 256 = 49 % 2 ^ 8 at h
            omega
          exact h1 (Char.ext (UInt32.toNat_inj.mp hval))
        simp [h1, hne]
    · exact ih (fun x hx => hdig x (by simp [hx])) (fun x hx => hdig' x (by simp [hx]))

private lemma replace_1_9_ofList_digits (cs : List Char) (hdig : ∀ c ∈ cs, c.isDigit = true) :
    (String.ofList cs).replace "1" "9" =
      String.ofList (cs.map (fun c => if c = '1' then '9' else c)) := by
  have hba_src := utf8Encode_digits cs hdig
  have hascii : ∀ i (h : i < (String.ofList cs).utf8ByteSize),
      ((String.ofList cs).getUTF8Byte ⟨i⟩ h).toNat < 128 := by
    intro i hi
    have hmem : (String.ofList cs).getUTF8Byte ⟨i⟩ hi ∈ (String.ofList cs).toByteArray.data.toList := by
      have : (String.ofList cs).getUTF8Byte ⟨i⟩ hi = (String.ofList cs).toByteArray.data.toList[i]'(by exact hi) := rfl
      rw [this]
      exact List.getElem_mem _
    rw [hba_src, List.mem_map] at hmem
    rcases hmem with ⟨c, hc, hceq⟩
    rw [← hceq]
    have hlt : c.toNat < 128 := isDigit_toNat_lt_128 c (hdig c hc)
    simp
    omega
  have hba_dst := utf8Encode_digits_rep19 cs hdig
  rw [← String.toByteArray_inj]
  apply ByteArray.ext
  rw [← Array.toList_inj]
  rw [hba_dst, ← hba_src]
  unfold String.replace String.Slice.replace
  have hit : ToForwardSearcher.toSearcher "1" (String.ofList cs).toSlice = mkIt (String.ofList cs) 0 := by
    simp [ToForwardSearcher.toSearcher, ForwardSliceSearcher.iter, mkIt]
  rw [hit]
  have hempty : "".toByteArray.data.toList = [] := by decide
  rw [← List.nil_append (List.map _ _), ← hempty,
      ← List.drop_zero (l := (String.ofList cs).toByteArray.data.toList)]
  exact replace_1_9_loop (String.ofList cs) hascii _ (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (String.ofList cs).utf8ByteSize 0 (by omega) ""

private lemma repDigit19_digitChar (d : Nat) (hd : d < 10) :
    (if Nat.digitChar d = '1' then '9' else Nat.digitChar d) = Nat.digitChar (repDigit19 d) := by
  have : ∀ n < 10, (if Nat.digitChar n = '1' then '9' else Nat.digitChar n) = Nat.digitChar (repDigit19 n) := by decide
  exact this d hd

private lemma repDigit19_lt (d : Nat) (hd : d < 10) : repDigit19 d < 10 := by
  unfold repDigit19; split <;> omega

private lemma pressButton_replace19 (curr : Nat) (h : curr < 10000) :
    pressButton curr (.replace 1 9) = replace19Fast curr := by
  simp only [pressButton]
  have h1s : toString (1 : Nat) = "1" := rfl
  have h9s : toString (9 : Nat) = "9" := rfl
  rw [h1s, h9s]
  have hval : ((toString curr).replace "1" "9").toNat! = replace19Fast curr := by
    change ((String.ofList (Nat.toDigits 10 curr)).replace "1" "9").toNat! = replace19Fast curr
    unfold replace19Fast
    rw [toDigits10_eq curr h]
    split_ifs with h1 h2 h3
    · rw [replace_1_9_ofList_digits _ (by intro c hc; simp at hc; subst hc; exact digitChar_isDigit _ (by omega))]
      simp only [List.map_cons, List.map_nil]
      rw [repDigit19_digitChar _ (by omega)]
      rw [toNat!_ofList_digits _ (by simp) (by intro c hc; simp at hc; subst hc; exact digitChar_isDigit _ (repDigit19_lt _ (by omega)))]
      rw [ofDigitChars_1 _ (repDigit19_lt _ (by omega))]
      have h0 : repDigit19 0 = 0 := rfl
      have hd1 : curr / 1000 = 0 := by omega
      have hd2 : curr / 100 % 10 = 0 := by omega
      have hd3 : curr / 10 % 10 = 0 := by omega
      have hd4 : curr % 10 = curr := by omega
      rw [hd1, hd2, hd3, hd4, h0]; omega
    · rw [replace_1_9_ofList_digits _ (by
        intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl <;> exact digitChar_isDigit _ (by omega))]
      simp only [List.map_cons, List.map_nil]
      rw [repDigit19_digitChar _ (by omega), repDigit19_digitChar _ (by omega)]
      rw [toNat!_ofList_digits _ (by simp) (by
        intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl <;> exact digitChar_isDigit _ (repDigit19_lt _ (by omega)))]
      rw [ofDigitChars_2 _ _ (repDigit19_lt _ (by omega)) (repDigit19_lt _ (by omega))]
      have h0 : repDigit19 0 = 0 := rfl
      have hd1 : curr / 1000 = 0 := by omega
      have hd2 : curr / 100 % 10 = 0 := by omega
      have hd3 : curr / 10 % 10 = curr / 10 := by omega
      rw [hd1, hd2, hd3, h0]; omega
    · rw [replace_1_9_ofList_digits _ (by
        intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl <;> exact digitChar_isDigit _ (by omega))]
      simp only [List.map_cons, List.map_nil]
      rw [repDigit19_digitChar _ (by omega), repDigit19_digitChar _ (by omega), repDigit19_digitChar _ (by omega)]
      rw [toNat!_ofList_digits _ (by simp) (by
        intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl <;> exact digitChar_isDigit _ (repDigit19_lt _ (by omega)))]
      rw [ofDigitChars_3 _ _ _ (repDigit19_lt _ (by omega)) (repDigit19_lt _ (by omega)) (repDigit19_lt _ (by omega))]
      have h0 : repDigit19 0 = 0 := rfl
      have hd1 : curr / 1000 = 0 := by omega
      have hd2 : curr / 100 % 10 = curr / 100 := by omega
      rw [hd1, hd2, h0]; omega
    · rw [replace_1_9_ofList_digits _ (by
        intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl <;> exact digitChar_isDigit _ (by omega))]
      simp only [List.map_cons, List.map_nil]
      rw [repDigit19_digitChar _ (by omega), repDigit19_digitChar _ (by omega),
          repDigit19_digitChar _ (by omega), repDigit19_digitChar _ (by omega)]
      rw [toNat!_ofList_digits _ (by simp) (by
        intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl | rfl <;> exact digitChar_isDigit _ (repDigit19_lt _ (by omega)))]
      rw [ofDigitChars_4 _ _ _ _ (repDigit19_lt _ (by omega)) (repDigit19_lt _ (by omega))
          (repDigit19_lt _ (by omega)) (repDigit19_lt _ (by omega))]
  have hlt : replace19Fast curr < 10000 := by
    unfold replace19Fast
    have hr1 := repDigit19_lt (curr / 1000) (by omega)
    have hr2 := repDigit19_lt (curr / 100 % 10) (by omega)
    have hr3 := repDigit19_lt (curr / 10 % 10) (by omega)
    have hr4 := repDigit19_lt (curr % 10) (by omega)
    omega
  rw [hval]
  simp [hlt]

private lemma pressButton_sample_eq (curr : Nat) (h : curr < 10000) (b : MicrowaveButton)
    (hb : b ∈ sampleButtons) :
    pressButton curr b = pressButtonFast curr b := by
  simp only [sampleButtons, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · exact pressButton_append9 curr h
  · rfl
  · rfl
  · exact pressButton_replace19 curr h
  · exact pressButton_octal curr h
  · rfl

private lemma pressSequence_sample_eq (seq : List MicrowaveButton)
    (hseq : ∀ b ∈ seq, b ∈ sampleButtons) :
    pressSequence seq = seq.foldl pressButtonFast 0 := by
  unfold pressSequence
  suffices ∀ init, init < 10000 → seq.foldl pressButton init = seq.foldl pressButtonFast init from
    this 0 (by omega)
  induction seq with
  | nil => intro init _; rfl
  | cons b bs ih =>
    intro init hinit
    simp only [List.foldl_cons]
    have hb : b ∈ sampleButtons := hseq b (by simp)
    rw [pressButton_sample_eq init hinit b hb]
    have hlt : pressButtonFast init b < 10000 := by
      rw [← pressButton_sample_eq init hinit b hb]
      exact pressButton_lt init b hinit
    exact ih (fun x hx => hseq x (by simp [hx])) _ hlt

/-! ### Part 1 Sample Proof -/

private lemma part1_sample_proof : solvePart1 (parse sampleInputPart1) = 4268 := by
  rw [parse_sample_eq]
  unfold solvePart1
  have hmap : (tuplesUpTo sampleButtons 3).map pressSequence =
      (tuplesUpTo sampleButtons 3).map (fun seq => seq.foldl pressButtonFast 0) := by
    apply List.map_congr_left
    intro seq hseq
    exact pressSequence_sample_eq seq ((mem_tuplesUpTo sampleButtons 3 seq).mp hseq).2
  rw [hmap]
  decide

/-! ### Part 2 Sample Proof (Certificate Verification) -/

private def sampleReachMask : Nat := 0xff7ffff7fdff7fdff7fdc03fdffffdff7fdff7fdff7fd807ffff7fdff7fdff7fdff7fd80bfdff7fdff7fdff7fdff7ff813fdff7fdff7fdff7fdffffd823fdff7fdff7fdff7ffff7fd843fdff7fdff7fdffffdff7fd883fdff7fdff7ffff7fdff7fd903fdc020180a048221088240a0300ff7ffff7fdff7fdff7fdc03fdc0e04832188c260b038080603812088422090280c020180a048321088240a030080602812088622090280c020180a04822108c240a030080602812088422098280c020180a048221088240b030080602812088422090280e020180a048221088240a030080602812088422090280c020180e048221088240a030080602bf60cbf6fdbd6fdff7fd80afd8321088240a03008060281208bf620bdad2efeffbeedebfebfbf640bbfffbfeffbfeffbfeffbb280ffeffbfedfbfefdab27fbf700bfef7bf6ffbfeffbfef8ff601bfeffbfeffbfeffbffffff602bfeffbfeffbfeffffeff80a04bfeffbdeffbffffbfeffbf608bfeffbfeffffeffbfeffbf618bf27dbf7fdff6ff812fd8622090280c020180a0482210bf640bffffbfeffbfeffbfeffbf680ffeffbfeffb7effbfefbbf700bfeffbfeefbeefebfeffff6019feffbfeffbfeffbffffff602bfeffbfeffbdeffffeffbfe04bfeffbfeffbffffbfeff81208bf27fbfeffffeffbfeffb7610bfeffbffffbfeffb7effbf630bf6fdff7fdbfefd822fd8c240a0300806028120884220bf680ffeffbfeffbfeffbfeffbf700bfeff9feffbfeffbfefffd601b7ef7bf694afedfbdfffff602bfeffbfeffbc2ffffeffbfe04bfeffbfe7fbffffbfeffbf608bfeffbfeffffeffbfeff82210bfeffbffffbfeffbfeffbf620bfeffffeff9feffbfefffffffffffffffffffffffffffffffffffff8fffffffffffe5fffffffffffbfffffffffffeffffffffffffbffffffffffffffff632bfeffffffffffffffeffbfe56bffffbfeffbffffbfeffbf698ffef7bfeffffeffbfeffbf710bfeffbffffbfeffbfeffc4231bfefffffffbfeffbffffff652bffffbdeffbfeffffeffffffffffffffffdff7fd8c7ffff7fdfffffffff8ffffffffffff7ffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffffffffffffffffffffdffffffbfeffffeffbfeffff7ffffffffffffffffffffffff7fffffffffffffffffffffffc7fffffffffffffffffffffffffdfffffffffffffffffffffff7fffffffffffdff7fd94bfdff7fffffffffff0ffffffffffff7fffffffffffffffffffffffffffffffffffffffffffffffff7fffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffff7ffffffffffffffffffffffffbffffffffffffffffffffffff7ffffffffffffffffffffffffffffffffaffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
private def sampleCert0 : Nat := 0x3191818c8603a99818896061a2cdba96038a10f808b35f2c80dc700311d81789605da58174a43d9a581707b33625816c720369ecc9276055998164ab318a90f4276057a5815c76056a480d87b2f7a6cbda90030218150960539acb8a960529d8148820359d8144743c1ad81408002f9d0efa8604e9d81388604da080d48604ca2ca649b294a9812c8002f1d81288b282a1812472034a181208604795811c8b263250eb28002e99811496044a080d0860439d810c860429d8108843a3a581048603c9581007603fa580fc7b215a180f88603da10e6894399210e608002da080cc8b1e9a90e50cb1e0a90e4a84391a10e408438f250e389002d1ec702760359d80d486034a180d08b1a5250e18843852480c8961bd96c62cab186a2c606a437fa1865c9437da9865892031918654861b8a50de294377a90ddaab14c250dd29b1432480c47b135a10dc0a002ba2c4a09436da6c47c9436ba90daa84369990da284367aac3fe861aea50d9094363a6c3b6943612480c08435f250d7a9435da10d709002a9d0d689435926c2f0b202f9ec2ba94355a10d529b0a1250d4a8002a26c24e7b08f2880bc7b081a10d30ab078aac1d0ab06fa6c1aca00299d0d1a9202e9ac1527b050250d0aab047250d029433f250cf880029210cf27b027a90cea84339a90ce294337a50cda94335250cd270028910cc89aff6250cc29afed290cba8432da90cb08afdb2880b476190990ca2a4327a50c9a94325a50c9294323290c8ab202c950c82a00279d859ca6166a9859896165a6be1a96164a10c629431729858c90027210c52a4313a50c4a6af58a10c429202ba10c3aa430d250c32a430ba50c2aa80ffa603fc980fe9ebc7a9af19a6bc529af11a603f0743019ebc0cbaefea90bfa9202a9ebbba880f99a03e4842f922bb62800259d0bd8980f7a203dc9aebfa603d89aeb6a10bc2842ef9e03d0900251d0bb0a20299e03cc8ae8e250ba2980f1a10b9a880f0a50b90a616d9c80a48ae659a03bc980eea50b7a8ae512a03b4942db9a03b09202892b8e2880eb9d0b58980eaa10b52980e9a603a4980e8a603a070023990b3a980e7a6b7f6842cba2b7d2880e59e0394920279eb77a8615ea10b12aadd1210b0a880e2a10b02aadbba20384780e09d0af2961359d84d4942b9a50ae0a6133a584cc842b526b612942b3ad84c49002226b5ca942afa50aba8ad65288098842aba50aaaaad4ea90aa0a614f9d0a9a942a5a50a92980de9ab4aa980dda50a82980dc990a7a80021210a70980dba48094742999a03688acf4a10a5aaaceca90a50900209d0a4a820249eb342680d6a6b31e9428da6b2faa80d4a6035094289a080906aca3a2034c980d2a90a12842839a0344880d0a60340920239909f89ac71a2033c880cea509ea880cda6b160880cc9ab13e9001f1d09d0a80cba6b0ea842719e0328880c9a6b09a920229e03207001e9909aa880c7a109a094267a20318780c5a50990980c4a109888001e190980b425fa2af62a425d2109729abcba2af0aa4259a20300942579aaec286102a5840896101a4808486100a184009ab8ca6ae208001d1d09328424b250928a20209d0922a4247a1091a942452909128001ca6ad36842412509028423fa2ace28423d2602f49ab28a908ea861189d08e2aab17a2ac3a980baa508d084233a108ca980b89a02e08001b9c807c780b7a202dc980b6a202d86aacfa6ab2c980b4aa02d06201e9aaad2880b3a2aaaea80b2a50882680b1a50878980b0a48078661099eaa0ca80afa202bc9421799085a942152a02b49201d99084a86104a508409420fa9083a7420d2108329420b208074780a8a1082080019a6a880a80a7a2029c8aa10a10808880a59e0294841ffa20290800191907f0980a3a2028c980a2a202886a9d3a60284980a0a107d2941f39507ca741f1a583409201b9d833c8a9a5a507b0841eb2107a8841e99d07a08a984a0806c7a979a50792941e39d078a8a969a2a582960eb9ea5648201aa2a5429a948a5076a8a93da20274841d79aa4be900171d0750941d3a2a47a8809aa1074268099a107389a904a60260800169aa3ca88097a507229a8e3a90718880959d0710980949c8064660dc990702941bfa6024c941bd96024898091a202449201896024080015a106d8aa88ca106d2741b326a1f29a877aaa1c28a86ba60230800152106b2a41aba2a1529808aa106a088089a2022488088a6022080014a1068a7a82822021c88086a0805c78085a2021488084a2021080014169fe2a8083a29fc28201699065278081a29f6eaa7d5a10642600139e9f26aa7c5a480586609da18274841891d062294187a69e7e960bea29e60a2015a29e34a41812106028417f2905fa8417d9d05f29417ba080548a75daa01fc8807e9e01f884175a29d189807c9e9ce890012169cc27807b9e01ec8416d9d05b258079a201e488078a48050541679d059898077a1059288076a1058a98075a10582920139d057a80011229b36a8073a601cc88072a29ae69a6b4a69aca98070a201c0860a59d0548a41519e01bc7414f9e01b872012a299f67806c9a01b0700101d05207a6661e99868806a9c804854143a601a4841419e9910a413f9e98e498067a2019c9413b9e0198780659e019488064a104da8000f1d04d2980639c80448a5f5a697ca78061a297a09a5e4a697768000e9a97589606c9981b07412725049a8606a9d04928a5b21d81a4841212480407a59da5047aa411d2504728411ba696149a580a504627000d9e95ba941151e9594941131d044a7a558a104407805ca50438760829d04329410b9e016c741099e01687a5269d041a9200e9a01608000c9d040a94101a6015c7a4fea503fa780559903f078054a103ea9000c1a9370a80539a933e780529e931e8200d9e0144740f1a292ce7000b9e92aa9804f9e927e940eb9d03aa8804da103a07804ca291fe7000b1e91dc9a472a2012c8804a9d03827a45ca1037a6a451a503726000a9d0368880479480306a43625035a980459a909298044a2906a7000a1903409200b9e010c880429d03326804199032a780409e0100700099903187a3d9a503128a3d09e8f30840c1a503009a3bea102fa800091a8eb2840bba28e8e940b9a102e2640b7a102d8640b5248028600089e8dec9803fa600fc740afa28da66803da28d768803c968d56800081d02a08803b968cf88803a9a8cd2740a3a1028868038a28c86700079a8c629a3129a00dc780369e00d87a3019e00d488034a28bbe700071902527a2e1268b6e64091a28b42780319200c478030a200c08000695022a8802f9e00bc720079a00b87a2999a00b47802c95020a700061a8a0e6407f20801c6802a9d01f27407b9d01ea880289200a0700059101da8200696891e8a240a101ca880259e00947406f1e0090600051880186a2179901aa7a20e9d01a274067a10198740659d0192800048d80246a1e99d80207600799801c660069580186405b1c8014660289286e4840571d0158940559901528405399014a720048e86426602399013a7a1812285f67801e9a00786801d9880105404796857a800031901128a1519d010a740419901007a13f9e0064680189500f2500029500ea68017a284627801698800c6a1099d00d288014a20050500021283c68a0eb9d00ba620029500b2580119d00aa740299d00a240001990098840251c80084800e99008a7a0a59e82886401f1d007a60001168240820019a820a740191900625800999005a6a06c99005050000948004580079a814e6800696811e580059280f2580048e0010500000a80a24400799001a540059100123a0121500084a0059000001
private def sampleCert1 : Nat := 0x639c81bc747cd2d1f32b47cb2d1f2ab47c9a91f22a47c7ad1f1aa0063211f12b47c3291f0aa47c1291f02747bf311efaa47bd2c81b8747bba51eeaa47b9291ee0b47b7a91edaa47b5291ed0b206da11ec8d0062251ec0c47af251ebaa47ad291eb0947abb081b4947a9b11ea0d0061a00000047a5ac0000047a3311e8ab206c991e80b479fa51e7ac0061251e70b479b311e68c47993481b074797311e58c4795b11e50c0060a91e4ab47912d1e40c478f291e3ab478d291e32a478b311e2aa4789a91e22a4787a881aca4785351e12a4783a91e0ae4781a800000005fa51df8c206a9d1df2c477bb11deaa4779291de294777251dd8b005f251dd0a47732d1dc8d4771311dc2b476fa91db8a476d2d1db09005e9d1daaa4769311da0d4767351d9aa4765b11d90c4763ac81a48005e251d82c475fa91d7ab475da91d72a475ba51d6ab20689d1d60a005da51d5ab4755a91d50a4753a91d4aa47512881a0a474fa91d38a474da91d30c474ba91d2ab4749a91d22b2067a11d1894745251d10b005ca51d08947412d1d00c473fb0819c9473d311cf2a473b311ce89005c1d1ce2d47372d1cdad2066a11cd284733351cca74731311cc27005ba51cb8b472d2481987472bb11caaa4729b11ca2b4727a91c9ab005b1d1c92b20659d1c88b4721b51c827471fa91c7a8471d351c728005aa8819484719ad1c62b4717251c5aa4715a91c50c4713311c48c005a1d1c40c470fb11c38c470d311c327470bad1c2884709ad1c2080059a11c1ad4705a91c10b4703a51c0aa4701b11c00b20639d1bfa946fda91bf2b46fba51be8946f9251be2a46f7ac818c846f5311bd0d0058a91bc8b81ffa11bc2946ef251bbab81fda607f4c81fca607f090058211ba2981fbaa07eca46e5a48188981f9aa07e4a81f8aa07e090057a51b78c46dda51b70a2061a11b6aa46d9aa07d4981f4a607d0a00571d1b50c81f39607cc981f29e07c8a81f1a607c4a81f0a607c090056a51b28b2060aa07bc881eea207b8a81eda91b12a46c32607b080056248180a46bf2607ac881eaa207a8881e99d1aea946b9a607a080055991ad8a81e7aa079c881e6aa0798881e5aa0794a81e4a4817c90055251ab2e81e39d1aa8a81e2a20788981e1a207848205e9e078090054a11a88a46a1b11a80a469f2d1a78b469dac81789469b2d1a6ab4699a51a6294697a51a58b4695291a529205da51a48c4691b11a42a0053991a3aa81dfa2077c981dea20778981dda60774981dca60770a0053251a10b46832a076c981daa11a02881d9a607648467d9d19f2700529d19e8981d7988170781d6aa0758981d59e0754a81d4a60750900522119c2981d3a2074c981d2a20748981d1a919a8881d09919a070051a4816c781cfaa073c881cea6073894661a20734a81cca60730900511d1970b81cba6072c94659a9196274657a91958981c8a5195070050a51948d4651a6071ca81c6a20718881c5a2071492059a207109005021192284647aa070c981c2a91910a81c1991908a81c0a51900a004f9d18faa463da800000463b2d18eaa46392518e294637a918dab4635a918d0a4633a518ca94631a081608462f2d18ba9462d2918b09004e9d18aa981bfa606fca4627a1189a981bd9606f4981bcaa06f0a004e211882b461fa4815c7461d251872a81b9aa06e4881b8a51862b004da11858a81b7a51852a461329184aa81b5ae06d4981b49e06d09004d2081589460baa06cc981b2aa06c8a81b1aa06c4a81b0aa06c09205599180a981afaa06bca81aea517faa81ada206b4a81aca881549004c2517e2b81aba117da945f5a517d2981a9a917ca72054a206a08004ba517ba981a7ae069c881a6a517aab45e9a88150981a4a91798b004b211792981a3a2068ca81a29e0688820539a0684b45dda20680a004a9d1768845d9a91760945d72d1758945d5a91750b45d3ad174ac004a211740a45cf2d1738b20529d1732945cb31172aa45c92d1722945c7a91718a819fa881488819ea60678845c1aa0674945bfa60670a00491d16f2b2051a516eaa819aaa0668881999516da98198aa0660a0048a4814478197ae065c945afad16ba845adae0654881949e0650b00482116a2a8193a9169a98192a9169298191ad1688b819098814080047951678b818fa116709459ba60638a818daa0634a204f9e0630a0047211650b4593ad164aa818aa51642a8189aa062478188a60620a0046a51628a8187a51620a8186aa0618b204e9e0614b8184aa0610a004625160298183a115f8a8182a8813888181aa060488180a115e2c00459915dac45752915d2c204da115caa45712d15c29456f3115ba900452515b0b456b24813484569ad15a2b4567a9159ab4565251592a0044a11588b204ca205fca817ea205f89817d9e05f49817ca51568900442115628817ba1155a9817aa5155298179a9154898178a605e0900439d1538d8177a205dca8176a1152a98175a1152098174a8812c80043211510a4543a605cc94541a205c8b8171a205c49204a9e05c0a00429d14eab4539a514e2845372914da945359c81288816c9605b0900422114c0a816ba114ba9816aa514b298169aa05a4a8168a914a28004199149a781679d1490a452328812474521a6059498164a20590a004121147098163a2058c92048a51462a8161a5145a98160a51452a00409d144aa4511ac81208450f31143ab450dad1430b450bad1428a00401d142092047951418a4505a9141294503a1140ab4501a91400a003fa4811c8815fa6057c8815ea113ea9815da20574a44f7a913daa003f1d13d0a44f3a6056c944f12913c2944efa913b898158a913b09003ea113aa944e9aa055c944e7a60558944e5291392a204599138aa003e211382b8153a1137a944dd2a0548a81519c811498150aa0540a003da1135aa814f9e053c9814ea5134a92044a20534844cf9e05309003d251332a814ba51328a44c9248110844c7a1131a98148a205207003c951308944c12a051ca20439d12fa98145a912f2a44bba605107003c2112e2b8143a4810c844b5a60508944b39e0504944b1a60500a003b9512baa20429d12b2944ab2d12aa944a9ad12a2944a72d1298b003b248108844a3a9128aa44a1a91282a449fa5127a9449d291270b003a991268b813f9e04fca813ea5125a8813daa04f494493a081048003a251242a813b9d123a9813aa112329448ba91228920409d12229448725121a944852a04dca8136a204d8881359c81007447f9e04d0a00392511f2a8133a604cc844792604c8a8131a604c4981309d11d2b0038a111ca8812fa511c29812ea480fc7812da511b0b446ba604b0a00382111a27812b9e04ac9203ea1119294463a1118a88128a5118280037a11178b8127a9117288126a1116a84459aa0494b4457a1115ab00371d11529203da2048ca4451a5114288121aa04849444da91130900369c80f494449351120d4447ad111894445a51110a444331110ab203c9511029443fa910faa443d2d10f28443b2d10ea94439a880f0800359d10d89811fa6047c94433a60478a4431a604749203b9510b8a00352110b2a811ba510aa9811aaa046898119a5109a981189d109290034a11088b8117a2045c88116a5107a9203a9a045478114a9106a70034211060a44172a044c781129e044898111a5104aa8110aa044070033a5103ab810faa043ca440b2604387810da110229810ca5101a900332110127810b9c80e494401ad1002881099d0ffa943fda90ff2a0032a10fe8b43f9a2041c88106a50fda943f526041488104a60410900322480e088103a90fb898102a50fb298101a50fa8843e92204009
private def sampleCert2 : Nat := 0x959d2edab4bb5a596c876421a52ecaa6420a52ec28000001907ca6446a8829886445a59114b6444b19110a4ba7a9910cc4ba5ad9108c20a59d910496440a52e829643fa92e7aa643ea990f8a4b9bac8294800942190f0c4b97ad90ecb643aa590e8a6439a990e4a20a4a190e096433a590dcb6436ad90d896435a92e2aa6434a8829084b87ad90cc900932590c8c6431a590c4b6430a92e02a20a3a190bca00000190b8a0092a12deab642ca990b0d642ba8828c9642aa590a8a00000190a4c6424a590a0a6427a9909cc20a2a12db2b6425a99094b0000019090a0091a000000000000828860000012d8ab000000000004b5fa800000641a9d9078c20a1a99074a641cad2d62a641bad2d5ac0000019068b0090a8828496580a52d42b657fad2d3aa4b4da195f8a00000195f4b0090212d22b4b47ad2d1ac4b45b12d12a4b43312d0ab4b41ad2d00b4b3fa52cfab4b3da92cf2a4b3ba12ceaa4b39ad2ce28209fa12cdab008f2d2cd2b4b33292ccaa4b31a92cc2b4b2fb12cb8a4b2dad2cb0a008ea92caad4b29ad2ca2a4b27a92c9aa209ea52c90c4b23312c8ab008e252c80b4b1f312c7ad4b1d2d2c70a00000000000000000000004b17a12c58a4b15312c529209da12c4aa4b11a52c4094b0fad2c3a9008d292c30c4b0b28827484b09312c22a4b07b12c1ad4b05a52c12b4b03a92c0ac209ca12c00a4affa92bfab4afdb52bf294afbb12beaa008c20827094af72d2bd8c4af5292bd2a4af3ad2bcab4af1ad2bc2c008ba1953cb4aedad9538d654da52baa9654cad9530c0000012b989656ea52b92a4ae3312b8aa4ae1a12b82b4adf2d2b7ab209aa12b72b008aa12b6ac4ad9a92b62a82fea52b5a84ad5a92b50882fcaa0bf0c6564a92b42c4acfa60beca82faaa0be8a2099a20be4882f8a60be090089a12b1ab82f7aa0bdca4ac3a92b0a882f5a92b00c82f4ae0bd0a0089212af0c82f3ad2ae8b82f2a52ae2982f1a60bc4b82f0a12ad280088a52acab82ef9c8260882eea60bb8b82eda20bb494aabaa0bb0a0088212aa0c2097a60baca82eaad2a92882e9b12a8aa82e8a60ba0b0087a8825ca82e7b20b9cc82e6a20b98a4a99aa0b94b4a97aa0b90a0087212a50b82e3ad2a48a82e2ad2a42882e1aa0b84982e0ac825896541a12a2ac651cb1947094a87a1946ca651aad9468b20959d9464a0086292a02c4a7f2d29fab4a7da929f2b4a7bb48254a4a79b529e2d0085a129daa82dfaa0b7cb82dea129cab20949d29c2b82dcae0b70900852129b2a82db9a0b6ca82daac8250882d9aa0b64882d8b20b60a0084a1298ab4a61320b5c92093aa0b58982d5a12972c82d4a5296a90084212960c82d3ac824c982d2ae0b48a82d1b20b44c82d09e0b4090083a12938c82cf9a0b3cc82cea5292a982cda92922982ccad291a90083288248982cba20b2cb82caa52902b4a3fa928f8a82c8a928f2b00829d28eac82c7ae0b1c882c6a928da982c5a928d2a82c4a88244900822528c0b4a2f2d28baa82c2a128b2a4a2baa0b04b4a29a60b00a0081a193ace64eaa52892b64e9a9288ac64e8a882408000001939cb0081292870d4a1ba92868c4a19bd2862a4a17a9285ac4a15a9285290080a92848b82bfa5284284a0f2a0af894a0d2a0af4982bca52828b0080212820b82bb9d281ab4a05a92812a82b9a60ae4b82b8b12802949ffa927faa49fda08238982b6a927eaa82b5aa0ad4949f7a927dab007f2127d0c208da927cab82b2a927c2b82b1a527bab82b0a60ac0b007e9d27a8a82afa527a2982aea20ab8a49e5aa0ab4a82aca60ab09007e212780c82aba60aaca82aaa92772849dbaa0aa4a82a8a882308007da52758d82a7a12752c49d3a60a98b82a5a60a94a208ba12738a64e2a92730b82a3ae0a8c982a2a52722b49c7a60a84a82a0a52710b49c39d270ab49c1a92700a49bf2926fa9208aa126f0a49bba926e8949b9a926e0949b72926d8a49b5b08228a49b3a926c8a49b1a926c2b007b9d26bad829fa60a7ca2089a126aa9829da126a0a829ca9269a8007b212690c829bac82248829aa20a6898299992678a8298a52672a007aa1266ad8297a52660a8296aa0a58a4995ad2650949932926488007a248220882939e0a4c88292a12632a498bae0a4488290aa0a40a0079a1261ab828fa526128828ea5260a9828da60a34a828ca8821c800792000000497ba925eaa4979a60a28b8289a20a24b2086a20a2090078a525cab49712925c2a496f2925b89496d2925b098284a20a10a4969a125a0b8283992598a49652a0a08a2085a12588b8280ad258290077a1921c96486a52570b6485ac821484959212560b4957a9920ca4955a12552c495329254ac2084a125429494f2d253aa494dad2532a0076a1252ab827fa8821084947a609f89827da609f4a827ca5250aa4941a52502b2083a124f8b493da124f2a8279a924e894939ae09e0a0075a124daa49352e09dca4933aa09d8a8275a609d4a492fa609d0a20829d24b2a8273aa09cca49292d24a2a82719e09c4b8270a4820890074a5248ab826fa609bca491f2d247a8826da209b4a2081a12468b00742124629826ba5245aa826aa1245284913a88204a4911a209a090073a5243a88267a12432a8266a9242a949092a0994b49072a09909007321241298263a52408a8262a60988882619923f8a48fda923f2a48fba123eab6454a59150b48f72923da96452b123d2b00000123ca800722923c0a48efa881fc848edad23b2b48eba923aaa48e9a923a0c0071a52398b207e9e097ca48e3a9238aa48e1a123808825ca52378b48dda081f8848db2a096c948d9aa0968a8259a20964a8258a92352a0070a1234aa8257992342a8256a1233a848cd2e0954a48cbae0950a6460a12320b48c79d2318c48c59e0948948c3260944b207c9e0940b645ba522faa48bdaa093ca824ead22e8b824d9c81f0b824ca122dab006f1d22d2b48b3a6092c948b12922c2a207b9e092498248a922b2b48aba922a8a8247a122a2a8246a481ec848a5ad2292a8244a1228aa006e1d2280a489f2a090ca207aa12272a8241a5226a98240a209008006da12258b4895ac81e89489339224ac4891b12240c488fa800000006d25223282079a1222aa4889ad2222948872d2218b4885292210b006c9881e48823fa208fcb487fa521fab487da521f29487b2921e8a006c1d21e2b4877a921daa823aa121d298239a608e498238a921c28006ba921baa486daa08dc8486ba521aaa4869a521a292077a208d08006b292192b8233a1218aa8232a608c8a8231a608c498230aa08c09006a9d216ab822fa608bcc4857a608b892076a12152948532d214ab4851a921429822ba52138b822aa12130a8229a52128a4849a1212294847a1211ac4845aa089ca2075a1210aa8225a121029483f3920fa900692120f0b483b2881d498222a920e2a4837a920dac82209920d2a00689d8fc4b2074a58fc0963efb120ba963eead8fb8900000120a884829a881d0848272d209ac4825a52092a4823a9208aa4821ad2080a0067a12078c481d292072b481bae0878948192a0874a4817a881cc80067252052b821ba1204a94811a12042a8219a9203aa2072a20860a0066a1202ab82179a085cb8216a5201aa8215aa0854a4803aa0850a00661d2002d8213aa084ca8212a20848a2071a51fe8c8210a60840900659d1fda9820faa083ca820e9e08388820dad1fc2847efa51fbab0065211fb0b47eb2a082c8820aa11fa288209a91f9a88208ad1f9280064a11f8aa8207a881c088206ae0818b47dd2a081488204a51f6aa0064211f60c206fa6080ca47d5a11f5278201a11f4a747d1311f429
private def sampleCert3 : Nat := 0xc7a1985cb663ea88378a6615a99854a6614a99850b4f97b1984ca67c6a998e8d20dda598e496638a53e42b6637a998dcb4f8da598d8b6631a08374a6634a998d0a6633a53e1a96632a53e1294f833998c4920dc9998c0b662fb198bcb662ea53df2a662dad98b4a4f79b998b096627a198acb662aa598a8b6629a93dca94f713198a0a20dba5989c900c5259898d6625ad989496624a99890a6623ac836cb0000019888c00c4a19884c6620ad9880b661fa53d7a820daa59878b00000198749661ca93d628661bad986cb661aa4836886619ad9864f0000019860c00c3a8000000000000000020d9a93d2ac000000000000000013d1ab6612a99848c6611b08364a6610a99840a660fa1983cc4f3dad9838c00c2a59dd4b4f39a99dd0a6773b59dccb6772b53cd2b0000019dc4c4f31ac836094f2fb13cb8b4f2db13cb2b4f2b2d3ca8d0000013ca2b4f27a53c9ab4f25a93c92b4f23313c8aa4f21353c82b4f1fb53c7a9678aa93c72a4f1b313c6a94f19a53c62a4f172d3c58b20d6a53c52900c0a53c4ae4f11a53c42b4f0fa53c3a94f0dac8358b4f0bb53c28c00c0253c22d4f07a53c1ab4f05353c12d20d5a4000000000000000000bfad3bfaa4efdb13bf0b4efbb08354a4ef9ad3be2b4ef7ad3bdad00bf253bd2b4ef3ad3bca94ef1a13bc2a4eefb13bba84eedb53bb2a00bea13baaa4ee9b0835094ee7b13b9aa4ee5313b92c4ee32d3b8ab00be293b82c4edf253b7aa4edd313b7294edbad3b6aa4ed92d3b6286743a4834c96742a59d0896741b13b4ab4ed1b19d00c0000019cfcc00bd253b30d4ecbad3b28c4ec92d3b22b4ec7a93b1ab4ec52c83489675da93b08b4ec1ae0ffcb83fea60ff8b83fdaa0ff4d20d1a60ff0a00bc253ae0a83fba13ada84eb5293ad2a83f9a08344883f8b20fe0900bba13abac83f7a93ab2c83f6a53aaab20d0a60fd4983f4a60fd094ea5a53a92b83f3ae0fcc983f2b08340983f1a60fc4b83f0ae0fc0900baa53a6aa83efb13a62b20cfa60fb8983edaa0fb4b83eca53a4aa00ba293a40d83eba8833c883eaa60fa8883e9a60fa484e89b20fa0a00b9a13a18b83e7a20f9c84e83ad3a0aa83e5b13a00b4e7fad39fab00b9288338983e3b20f8cb83e2a539e2c83e1ae0f84b83e0ae0f80800b8999c44c4e71b19c40c670fb139baa670eb19c38c00000139a8967309d39a0c4e67353998c4e65993992b4e63b5398ab20cc993982a00b7a13978a4e5d313972a4e5b2e0f78883dda93960b83dcae0f70c00b7253952b83dbae0f6cb4e51293942b20cba53938b83d8aa0f60d00b6a1392ac83d7aa0f5cb83d6ac832c94e45b20f54a4e43b13908d00b6193900b83d3a538f8b20ca9d38f2983d1b60f44c83d09d38e284e37a538dab83cfa88328883cea938cab4e312938c0c4e2f2a0f30800b52538b2a20c9a538aab4e29ad38a2b4e272d389ab4e252d3890b00b4a93888b83c7ad3882b83c6ae0f18b4e1d2e0f14b4e1bae0f10b00b4193860a4e17293858a4e1531385274e13a9384aa83c0ac8320700b3a19b7ce66deb19b78c4e0ba59b74a66dcb19b70a20c7a19b6ca66fea53810d4e032d380ac4e01ad3802a4dffb537f8a4dfda137f0e00b2a537e8c83bfa937e0b83bea137daa20c6a937d2883bcad37ca800b22537c2a83bba937b8a83baa88318783b9b137aab4de93537a2c4de7a5379ab83b7ad3792a20c5a60ed8a83b5a20ed4b83b4b5377a800b1293772b83b3b8831494dd9353762c83b1b20ec4983b0aa0ec0d00b0a5374ab20c4a20ebcc4dcfa5373aa83ada93730a83aca20eb0b00b0293720a83aba9371ab83aaae0ea8b4dc3aa0ea4b83a8ae0ea0b00afa136f8d83a7ae0e9cb4dbba136ea983a5ad36e0983a4ad36d8900af2536d2a83a3a60e8ca83a2a936c2b83a1aa0e84a20c2a536b0c4daba536aaa4da9ad36a0b66aba99aac966aab59aa8a4da3b19aa4a00ae2d3682b4d9fa5367ac0000013672b20c1a5366ac4d992d3660d66c7a53658b4d95b60e7ca4d9331364aa4d91ae0e74a839ca13638d00ad253630d4d8bad3628c839aa60e6894d87ae0e6484d85320e60800aca4000008397a8830098396aa0e5888395b60e54b4d7bae0e50c00ac28000008393ad35dab8392a135d2b8391a135ca98390ba0e40800aba882fc9838fae0e3c9838eba0e3894d69a20e349838cb20e30c20bea000000838baa0e2cb838aad3582a8389b60e24d8388a13570a00aaa4000008387b60e1cd4d57a60e1888385b20e14920bda60e10900aa24000008383a5353aa8382ad3532c8381a882f498380b60e00c00a9a199ecc667aad99e896679ad99e4b4d412d99e0900000199dca4d3dad34f2a4d3ba934eab4d39b082f094d37a934d8a4d352934d2b00a8a134c8c837fa20dfca20bba134baa837daa0df4a837ca934aa900a82134a0a4d27b20dec9837ab53492b4d232e0de4c8378a60de0a00a7a1347ab20baa53472a8376a9346aa8375aa0dd4a8374a60dd0a00a72082e8a8373ae0dccb8372aa0dc8a4d0faa0dc4b8370ae0dc0a20b9a1342aa836fa93422a836ea9341a9836da53412b4d03ac82e4a667c9d3402c836baa0dacb836aa133f2a83699a0da4a20b89a0da0b00a59d33dab8367a933d288366aa0d98a8365a882e088364ae0d90900a52133b2a8363a60d8cb8362ad33a2b20b7a20d8498360a93390b00a4a19924b6648a19920c6647a882dc96646a99918b0000019914b4cd9a13360a4cd735335ad20b6a1335274cd3b5334aa4cd1a93342600a3a13338b835fa882d86835ea60d789835da20d74a4cc7a60d70900a3253310f835b9d330ab835aae0d6894cbf2a0d6494cbd2e0d60b00a2a082d498357aa0d5ca8356a932dab8355a20d54b8354a60d50a00a21932c2a8353a60d4c98352a132b288351a60d44b8350b482d064ca7a53298c4ca5320d3cc4ca3a20d38a4ca1b13282c20b3a1327aa00a1253272a834ba93268b4c99aa0d28a8349a882cca4c95b53252b00a0a1324aa83479e0d1cb8346a5323aa8345a53232a8344aa0d10a6640a9322298343a9321aa8342a882c894c832e0d04a8340a532029009fa131fab4c7d2531f0c20b1a531eab0000000000000000131daa4c75a531d2c4c73a931ca84c71a131c2a4c6fa531b8a4c6da931b0a009ea531a8b20b0a60cfc9833ea20cf88833da13192a833c9e0cf08009e2882c0a833bae0ceca833aa13172a8339a9316898338a53160820afa1315aa4c55220cdca8336a5314a94c51ae0cd4983349e0cd08009d213132c8333aa0ccc84c49a60cc898331aa0cc4a8330a60cc0b009ca13108b832fa93102a832ea130fa9832da930f2a4c3bad30ea84c39a530e0b4c37aa0caca4c35220ca888329a930cae4c31aa0ca0b009ba530baa8327a60c9c98326a482b498325a60c94a8324a5309a9009b253092b4c23ae0c8ca20aca53082983219d3078b8320a93070b4c1ba19794a65e4a482b0a65e3a5305aa65e2b19788b4c13ad9784b009a293042a4c0f29303ab0000013032b4c0b31302ab4c09293022a0099a13018a831fa20c7cb4c03ad300a94c01293002a4bffa60c70a20aaa52ff0c4bfba92fe8b4bf9292fe2b4bf7aa0c64a8318a60c60965f5a52fca94bf1aa0c5ca4befa60c58a8315a20c54a20a9a20c50b4be9a12fa2d8313a60c4ca83129a0c48a8311ae0c44b8310a60c40c0097a52f7aa4bdda20c3c8830eaa0c38b20a8a20c349830ca92f5ac4bd5a92f52b830ba52f48b830aa882a084bcfad2f3ab4bcd320c20a4bcba12f2a98307a20c1ca20a7a20c18a4bc5ae0c14a8304ad2f0aa0096252f02c8303ac829c88302ae0c08a83019d2eeaa4bb92e0c00b
private def sampleCert4 : Nat := 0xf9994e1a95385a94e10b2115a5a0c4a6998a94e009537fad4dfa900f9214df29537b2884547682ca9a0b095377a54ddaa5375a9a0a885373a54dc8c5371a9a0a086827ad4dba9536d294db09536bada094d5369a94da0a5367254d9ab6822a94d9095363a54d8aa536129a080a00f7a1a07cb681eb1a078c681db14d6a95359a94d60a53572c844c769a6a1a068c6819a9a064a5351a54d4296817a94d3ac21129da058a6811a14d2ac6814ada050b6813ad4d1ab6812a4844895343a94d08d00f6254d02d533f2da03cb680ea94cf292111a54ceaa5339254ce0900f5a54cd895335314cd0d5333354cca95331a54cc09532f294cb8a532da5a018b6805a9a014e2110a94ca286803a94c9895325294c9276969a14c88a532128844076967a1a59ca531d2da598a531b29a594a00f4254c62a210fa94c5ab53152d4c5295313314c48b5311314c40b00f3a4843ca530da94c30b530b314c2a953099d4c2295307ad4c18b00f3214c10a5303a94c08c5301294c02952ff294bf8a52fda4843876979a4000000000000000052f7a54bda952f5a54bd2a210da14bc8b00f2294bc2b52ef294bbaa52ed2d4bb2b52ebad4ba8b52e9ad4ba0c00f1a14b9aa52e5a94b92b52e3314b8a9210ca54b80a52df294b78900f1254b72852db2d4b6a952d92d4b62852d7a94b5aa52d5294b50952d39d4b48a52d12d4b42a210b9d4b3a952cd2d4b30952cb2d4b2896960a400000000000842ca0000014b10a52c32d4b08c52c1a14b00c00efa14af8a6936a9a4d8b6935b14aeaa52b9ad4ae0a52b72d4ad8b52b5a48428a52b3a94aca752b1314ac2a52af254abab52ad294ab0d21099d4aaab84ffae13fcb84fea54a9a984fdae13f4b84fcac8424952a1a14a82c529fad4a7aa84faa54a72a529ba94a6ab5299254a60a6947a40000084f7a94a52a84f6a94a4aa84f5a14a429528fa213d0a00ed254a32b84f3a54a2a984f2ad4a22a84f1a94a1a984f0a54a10b693da14a0a884efaa13bcb84eeac841c884edad49f0a527b9e13b095279a549e0b84eba949d8a2106a549d2884e9a949c8b84e8a949c2a00eb9d49baa84e7a48418a84e6ad49aaa5269321394a5267254998c00eb28000002105a6138cb84e2a94982a84e1a1497a9525d2a1380b00eaa0841486904a5a410a6903a9495ab525529a408a5253b1a404a2104a54942a524fa9493a9524d2d4930a524ba94928b52492c8410900e9a5491aa5245a94912a84dea5490a984ddad4902a2103aa1370a523d9d48f0a84dbad48ea952392d48e2a5237a948d8b84d8ad48d0a00e8a40000084d7a2135ce84d6a948baa522d261354a84d4a61350b00e81d48a2a5227a6134c95225254892952239e1344984d0a61340a00e7a54878a84cf9d4872a2101a5486a984cda54860b84cca9485aa5215a14850b52132c840495211314842a520faa13249520da613209520ba5482a984c7a2131c984c6a5481aa5205ae131495203a94808900e6248400984c3a6130cc84c2aa1308951fba61304a51f9a61300b00e59da34cb68d2a9a348b68d1b1a344a68d0a9a340b00000083fc968f2a0000000000000000051e9a947a2e0000000000020fe9c0000000e4a80000084bfae12fc984bea5477aa84bdac83f8a84bcaa12f0c00e4280000084bba612ecc84baa54752a20fda612e4c84b8ae12e0b68e3a9473ab84b7ae12dca84b6ad4728a84b5a612d4b84b4a612d0c51c5a54712a84b39d4708a20fca54702784b1a546f8a51bd2d46f0a51bb9d46e8b84afa483f0784aea946da951b5ae12b4984aca546c8b68d4a946c2a20fba946ba851ad2546b2a51ab2546aa984a8a546a0900e1a083eca51a5254692a51a32d4688984a5a54680a519fa61290900e11c0000084a3aa128ca84a2a94660a84a1a94658b84a0a883e8a68c59c0000068a0ada280a518f99a27ca689eb1a278b20f999a274a00e02800000000001461a80000014612c00000083e485181a80000000dfa800000849fa6127cc849ea61278b20f8aa1274a849cb21270b00df2945d2a849ba6126cb849ab145c0a8499ae1264b8498aa1260b00de98000008497aa125cb20f7a1459aa8495ae1254b8494b1458a95161a4000008493a083dc98492aa1248a8491aa1244c8490aa1240b00dda40000020f6aa123c9848ea61238b848da54542b848ca61230a00dd2883d89848baa122cb848aa6122895147ae1224b8488a61220a00dc98000008487aa121c98486a544fa98485ae1214a8484ac83d496898a4000008483ae120ca5135a21208a8481aa1204b20f4a212009686ba400000686ea9a1b8a686da944aab686cb483d09000001a1acd5125ac000005123ac000000000014482b511f24000000000000000000daa5446ab847f9e11fcb847eac83cc8847da611f4c847caa11f0c00da2000000847bae11eca20f2a94432a00000211e498478ad4422a687fa4000008477ae11dc98476b1440aa8475ae11d4b50ffa211d0d00d9280000020f1a143eaa8472a143e2b8471ad43da98470a611c0950f3ac83c49846faa11bcc846ea611b8950eda611b4a846cae11b0b6870a000000846ba611acb846aad4392a8469a611a4b84689d4380a50dfa8000008467a6119c950dba5436ab8465b21194b20efa21190c00d724000008463a1434a98462a21188a8461a883bc98460a21180c50cba40000050c929a0f0b683bada0eca20eea5a0e8b000001a0e4b00d62d4302a0000000000000000083b8a00000000000000000000006857a400000845faa117cb50b32942caa845db21174c845ca142ba950ada800000845ba483b49845aa142a2b8459aa1164a50a5aa1160b00d4a4000008457a2115ca8456ad427aa8455ad4272a8454a61150b00d42483b095097aa114c98452b14252950939e1144b8450a21140b20eb9c00000844fae113cb844ea5422a9844daa1134a844ca61130900d32400000844ba6112cc5081a21128a8449be1124d20eaa21120d00d2a8000008447ad41e2a8446aa111898445a483a8a8444b21110a00d22400000506fa6110cc8442ae1108c84419e110498440a61100c5067a5419a90000000000000000083a49000000000000000000000000d120000000000000000020e8a541628000000000000000014152700d0a400000843fa883a07843eaa10f8a843dae10f4b843ca210f0c00d0240000050472610ecb843aa610e8a8439a9410aa8438ae10e0900cfa4839ca8437ae10dcb8436ae10d895039aa10d4b8434aa10d0a00cf2140d2b8433a610cc98432ad40c298431a610c4b8430a88398900cea400000842faa10bca5027a9409aa842da210b4c20e59e10b0d00ce2400000842baa10aca842aa610a8a8429b0839498428ae10a0a00cda4000008427aa109cc8426a61098b8425aa1094b8424a61090a00cd254032a8423a6108cd8422ad402298421a61084b8420a61080a5003999f64d67d8b19f60c67d7a93ffab67d6a99f58d0000013fea967f8a800000000000838c90000013fd2b000000000004ff1a40000000cba40000020e2a2107ca841ea53faaa841dae1074a841cae1070b00cb248388a841bae106cd841a9d3f82a8419a21064c8418aa1060a00ca9c000008417b6105ca8416b13f5a9000002105498414ac838474fd19c000008413b2104cd4fcd9e1048b8411ae1044b20e09e1040b00c9a400000840fa53f12a840ead3f0ab840db08380a840cae1030b67daa8000004fbbaa102c9840aa93ee2b8409a61024a8408a61020b00c8a53ecac8407ae101cb8406a4837ca8405a61014c84049e1010c4fa998000008403aa100cb20de9a1008b8401ae1004b8400a13e82b
private def sampleCert5 : Nat := 0x12b9c0000069fea9a7f8e69fda0853486b8ca5a7f0b000001a7ecb012b240000000000000000214c9da880a0000000000000000000000012aa8000006a1cb4853096a1ba9a86cd6a1abda868c000001a864f6a14a400000214ba5a85ca6a16b1a858d6a15a9a854d000001a850d0129a8852cb6a12ada848b6a11a9a844c6a10a1a840c000001a83ca012925a838b6a0db1a834a6a0cb9a830c6a0ba9a82cd0000008528a0128a4000006a08b1a820b6a07a9a81ce6a06ada818b2149a1a814a6a00a4000006a03b5a80cb6a02b5a808c6a01b885249000001a800b0127a80000000000000000000000000002148a000000000000000000127240000069f9b5a7e4b69f8b08520769f7a9a7dcd000001a7d8d0126a000000000000000002147a9ad6cb000000000000000000000001262400000000000851ca0000000000000000000000000000000000125a8000002146a80000000000000000000000000000000000000001252c8518b000000000000000000000000000000000000000000000124a0000000000000000000000000000000000000000000008514a6b68a8000000000000000000000000000000000000002144a4000000123a400000000000000000000000000000000085107000000000000123280000000000000000000000000002143a400000000000000000122ac0000000000000000000000850ca000000000000000000000001222400000000000000002142ac0000000000000000000000000006b27a8000006b2ab4850896b29adaca4c6b28a9aca0b000001ac9cc0121240000021419c000000000000000000000000000000000000000120a88504985ffaa17fcb85feaa17f8d85fdae17f4c85fcae17f0c0120240000085fbae17ecb85faaa17e8a85f9aa17e4a85f8ac8500a6b3ba00000085f7aa17dcb85f6a617d8b85f5a617d4c213f9e17d0e011f240000085f3aa17ccb85f29e17c8b85f1b084fca85f0aa17c0d011ea80000085efaa17bcb85eea617b89213ea617b4c85eca617b0a011e280000085ebae17acd85eaac84f8985e9aa17a4c85e8ae17a09011dac0000085e7b2179cc213daa1798b85e5a61794a85e4a61790b011d240000085e3a484f4985e2b21788b85e1b21784b85e0aa1780d011ca000000213ca9abe0a6af7b5abdcb6af6b1abd8c000001abd4a011c2c84f0900000000000000000000000000000000000000000000213b9c0000085dfb2177c985deb21778b85dda21774b85dcb084eca6b0ea40000085dba2176cc85daaa1768885d9aa1764b213aa217609011aa800000000002175cb85d6ae1758985d5a884e8b85d4b61750b011a240000085d3ae174cd85d2b21748d85d1a21744a85d0aa1740a0119a40000085cfae173cb85ceac84e4985cdb21734985cca61730d6afaa80000085cbb2172cc2138a21728b85c9ae1724b85c8a61720a01189c0000085c7a884e0985c6b21718a85c5ae1714b85c4ae17109011824000002137aa170ca85c2aa1708d85c1aa1704c85c0ae1700b0117a084dca6ac6adab18c6ac5a9ab14c000001ab10d000001ab0cd2136a00000000000000000000000000000000000000000000084d886ae1a00000085bfa616fcb00000216f8b85bda616f4c21359e16f0e0116280000085bbae16eca85baaa16e8b00000084d4985b8aa16e0b0115a40000085b7ae16dcd85b6a616d8c2134a616d4c00000216d0b01151c0000085b3a40000000000216c8700000216c4c000000000000114a80000085afac0000085aea216b8d85adae16b4b85acb216b0b0114280000085abb084cc800000216a8c85a9ae16a4a85a8aa16a0c0113ac000002132aa169cb85a6a61698b0000021694c85a4a61690c01131c84c8a85a3b2168cd85a2b61688b85a1b61684c85a0b21680c01129daa54c6a94b5aa50b6a93b1aa4ce6a92b1aa48a00000084c496ab4a00000000000000000000000000000000000000021309c000000111a400000859faa167cc859eae1678b859da61674b859cb21670901112c00000859ba6166cc859ab21668c212fa61664b8598ae1660c0110a8000008597b6165cb8596b21658b8595ae1654e8594b21650b01101c000008593ae164cb212ea61648d8591b61644c8590aa1640c010fa800000858fb484b8a858eb21638b0000000000000000000000010f2800000858ba6162cb858ab61628a8589a61624b8588aa1620a010ea884b4b8587b2161ca8586ae1618d8585ae161498584b61610b010e1c000008583b6160ce8582aa1608c8581ae1604d8580a484b0a6a87a0000006a62ada988c6a61b1a984c6a60a9a980a212b9da97ca010d2c00000000000000000000000000000000084ac900000000000010ca400000857fae15fcc857eba15f8a212aaa15f4b857ca615f0a010c2800000857bb215ecd857aac84a8a8579b215e4c8578b215e0d010b9c000008577a615dcc2129aa15d8e8575aa15d4a8574b215d0d010b280000000000084a498572aa15c8b8571b615c4b8570a615c0c010aac000002128a615bcc856ea615b8c856da615b4d856cae15b0b010a2884a0a856baa15ac9856aae15a898569ae15a4d8568ae15a0d01099c000008567aa159cb8566ae1598b8565a6159498564a8849c9010924000008563a6158cc8562ae1588b8561ae158492126a21580d0108a8000006a30b1a8c0b6a2fb5a8bcb6a2ea884989000001a8b4b0108280000000000000000000000000002125a800000000000000000107ac00000855fb2157cb855ea48494b855db21574c855caa1570a01072000000855baa156cc2124a2156898559aa1564c8558a2156090106a4000008557a88490b8556a61558a8555ae1554b8554a61550d010628000002123a6154cb8552b2154898551b61544b8550aa1540c0105a4848ca854fae153cb854eb61538d854da61534b854cae1530c01052000000854bae152cb854aa61528c8549b21524b8548b2152090104a4000008547ae151ca8546b21518a8545a61514d2121aa1510a010424000008543a6150cb8542b21508c8541a0848498540ae1500d0103a80000000000000000000000000002120a8000000000000000001032c00000000000000000000008480900000000000000000000000102a400000853fb214fcc211fa614f8c853dba14f4b853cba14f0e01022400000853ba4847c9853aae14e8c8539a614e4c8538a214e0c0101a400000211eaa14dca8536a614d8b85359e14d4b8534b214d090101248478a8533ae14cc98532b614c8b8531a614c4c8530b614c0a0100a000000852fae14bca852ea614b8d852daa14b4a852ca48474901002400000852bb214aca852ab214a8b8529b614a4d211ca214a0a00ffa4000008527a6149cd85269e1498d8525aa1494a8524ae1490a00ff24000008523b2148ca8522ae1488a211ba61484c8520aa1480c00fe9c0000069ccb1a730b69cbb0846ca69caa9a728d000001a724d00fe280000000000000000211aa800000000000000000000000000000fda400000851fac84689851eae1478c851da21474d851cb21470900fd28000002119a6146ca851aae1468b8519ae1464a8518aa1460c00fca48464a8517b2145cb8516a61458b8515ae1454c8514aa1450b21189c000008513a6144cf8512aa1448c8511ae1444d8510ac8460969d3a400000000002143cc850eae1438e850dae1434d2117a21430b00fb2800000850bae142cd850aae1428a8509ac845c88508aa1420900faa4000008507ae141ca8506ae1418a2116a61414c8504a61410c00fa28000008503a2140cc8502ac8458a8501aa1404c8500b61400a
private def sampleCert6 : Nat := 0x15da0000006bf2a5afc8a6bf1a9afc4e2184a9afc0a000001afbcb015d2800000000000000000000008610a6c13ac00000000000000006c11a8000006c10a9b040d2183a1b03ca6c0eadb038d000000000006c08a800000000000860ca6c0aadb028e6c09b1b024a000001b020c015ba8000002182a9b018a6c05b1b014c6c04adb010d000001b00cb015b248608a6c01a9b004a6c00a9b000c6bffa5affca000001aff8c015aa9aff4c6bfcb5aff0c6bfba9afecc6bfab1afe8b000000860486d84a4000006bf7a9afdcc6bf6a9afd8c6bf5adafd4b2180a1afd0b0159b00000000000000000000000000000000008600c00000000000015928000006bedb1afb4c6becadafb0d6beba9afacb000001afa8c0158a8000000000000000000000085fca6d4ea800000000000000000158280000000000000000217ea00000000000000000000000000000157a80000000000085f8900000000000000000000000000000000001572400000217d9c000000000000000000000000000000000000000156ac85f4900000000000000000000000000000000000000000000217ca40000000000000000000000000000000000000000000085f096d57a400000000000000000000000000000000000000217ba00000001552c00000000000000000000000000000000085eca000000000000154ac000000000000000000000000000217aa4000000000000000001542c000000000000000000000085e8a00000000000000000000000153a0000006d1eadb478c2179a9b474a6d1ca9b470d000001b46cc0153280000000000085e4a0000000000000000000000000000000000152a8000002178a61bfcb86fea61bf8f86fdaa1bf4d86fcae1bf0c01522885e0986fba61becb86faae1be8986f9b21be4986f8aa1be0b01519c0000086f7ae1bdcb86f6ae1bd8886f5b61bd4c86f4b885dca6d2aa40000086f3aa1bccc86f2b21bc8b86f1aa1bc4b2176a21bc0c0150a80000086efba1bbc986eeae1bb8c86edbe1bb4a86ecba1bb0d0150280000086ebb61baca86eaae1ba8e2175a21ba4c86e8a61ba0d014f9c0000086e7aa1b9cb86e6ac85d4986e5a61b94c86e4ae1b90b014f240000086e3ae1b8cc2174aa1b88c86e1ae1b84c86e0b21b80c014ea4000006ceca885d0a6cebadb3acf6ceab5b3a8e000001b3a4b014e28000002173a400000000000000000000000000000000000000014da885cc986dfa61b7ce86deb21b78c86dda61b74a86dcb21b70a014d200000086dbb21b6ca86daaa1b68b86d9aa1b64b86d8ac85c8b014c9c0000086d7ae1b5cb86d6aa1b58d86d5aa1b54b2171a21b50c014c240000086d3ae1b4ca86d2ba1b48b86d1b485c4986d0b21b40c014ba40000086cfaa1b3cd0000021b38c21709e1b34d86ccb21b30e014b2c0000086cbaa1b2cc86cab885c0a86c9b61b24b86c8b21b20b014aac0000086c7a61b1ce216faa1b18e86c5b21b14d86c4aa1b10a014a280000086c3b21b0c986c2b61b08986c1a80000086c0ae1b00a0149a000000216eadb2e8b6cb9b5b2e4e6cb8b1b2e0b000001b2dce01492485b8a00000000000000000000000000000000000000000000216d9c0000086bfae1afc986beba1af8c86bdb21af4d86bcac85b4a6cd0980000086bbb21aecc86baa61ae8c86b9a61ae4a216c961ae090147a80000086b7ae1adca86b6b21ad8a86b5bc85b0986b4a61ad0a0147280000086b3b61accd86b2a400000216ba21ac4c86b0b21ac0b0146a80000086afba1abce86aea485aca86ada80000086acba1ab0e6cbcac0000086abaa1aac9216aa61aa8a86a9aa1aa4a86a8a8000000145a80000086a7a885a8a86a6b21a98d86a5ae1a94a86a4ba1a90d0145280000086a3a61a8cd86a2b21a88a86a1b21a84c86a0b21a80a0144a485a4a6c88a5b220d6c87b5b21cc6c86a9b218c000001b214c01441c0000000000000000000000000000000000000000000085a086ca3a0000000000021a7cb869eb21a78b869dae1a74c21679e1a70a6c9ea800000869bae1a6cb869aae1a68c8699a4859ca8698a61a60b6c99a8000008697a61a5cb8696ae1a58b2166aa1a54a8694a61a50b014224000008693b61a4ca8692b8859898691b21a44d8690aa1a40b01419c00000868fa61a3cc2165a61a38b868dae1a34b868cae1a30b01412400000868ba885949868aa61a28b8689b21a24c8688ae1a20b0140a8000002164a21a1cc8686b21a18b8685a61a14b8684ae1a10b6c80a48590a8683ae1a0ca8682aa1a08c8681b21a04b8680a21a00d013f9db15c96c56a9b158d6c55b1b15486c54adb150b000000858c96c76a8000000000000000000000000000000000000002162a4000006c71a000000867fae19fcc867ea619f8b867d9c8588b867c9e19f0c013e2400000867ba219ecc867aae19e892161a619e4b8678ae19e09013da8000008677b219dca8676a4858498675aa19d4c8674b219d0c013d24000008673a619cca2160a619c8c8671a619c4c8670a619c0d013ca800000866fae19bca866eae19b8c00000219b4c866ca619b0b013c2400000215fa619ace866aa619a888669ba19a4b8668ae19a07013b9c857c88667a6199cc8666ae199878665aa1994a8664a61990b215ea0000008663aa198ca8662aa198908661a21984c8660b08578a013aa0000006c24adb090c6c23adb08cc6c22b1b088c215da1b084b013a2c0000000000000000000000000000000008574a000000000000139a800000865fae197ca865eb21978c865da61974a865cae1970b6c3aa000000865bae196cc865aa48570b8659aa1964b86589e1960b0138a0000008657aa195ca8656a6195898655aa1954c8654ba19507013824000008653a8856c98652b61948d8651a61944b8650b61940d0137a800000864fa6193cb864eaa1938b864dae1934c864cae1930b6c26a48568a864bae192cb864aba1928c8649a61924b8648a21920c0136a0000008647aa191cb8646aa1918b8645ae1914b8644ae1910a013620000008643ae190cb8642ae1908a8641b21904b2158aa1900a01359c0000000000000000000000000000000008560a000000000000135240000000000000000000000000002157a800000000000000000134a400000863fa618fcc863ea8855c9863daa18f4c000000000000134280000000000218ecb863aaa18e8d8639ae18e498638a618e0b0133a4000008637a8855898636ae18d8b8635aa18d4c8634aa18d0a013320000008633a618cc98632a618c8b8631a218c498630ae18c0b0132a88554b862fb218bcb862ea618b8b862dae18b4a862caa18b0901322800000862ba618acb862aa618a8b8629aa18a4a8628b218a0a0131a4000008627a2189c98626a61898d8625ae189492153a21890a013124000008623ae188cb8622aa1888c8621a4854ca8620ae1880b01309c000006bc0b1af00d000001aefcd2152a9aef8b000001aef4c01303000000000000000000000008548a0000000000000000000000012fa400000861fa6187ca21519e1878b861db218749861caa1870c012f2c00000861bac8544a861aa6186898619ae1864f8618ae1860c012ea4000002150aa185cb8616aa1858a8615aa1854a8614aa1850b012e288540a8613aa184ca8612aa1848c8611b21844b8610aa1840a214f9c00000860fa2183cc860eae1838c860da61834b860ca8853c96bc2a800000860baa182cb860ab61828c8609b21824c214ea61820b012ca4000008607ae181cc0000021818c8605b48538a8604ae1810b012c28000008603a6180cb8602a61808c214daa1804a8600ae1800b
private def sampleCert7 : Nat := 0x6e0fa0000006de6adb798d6de5b1b794f6de4a886f0a000001b78cb018f2c00000000000000000000000000021bbadb81cc000000000006e01ac000006e04b5b810d6e03b086ecb6e02b1b808d000001b804e018e28000006dffb5b7fcd21baa9b7f8a6dfda1b7f4e000001b7f0e6df7a4000006dfab886e8a6df9adb7e4e000001b7e0b000001b7dce6df2a00000021b9a9b7d4b6df4a1b7d0d6df3bdb7ccd000001b7c8c018ca486e486df0a9b7c0c6defb9b7bcc6deeb5b7b8a000001b7b4d21b8a5b7b0b6debb5b7ace6deaadb7a8d6de9b5b7a4d00000086e0b018bac0000000000000000000000000000000000000021b7a4000006ddea0000006de1b5b784b6de0b9b780c6ddfb886dca000001b778d018aa400000000000000000000000000021b6a9bd08b00000000000018a2c000000000000000000000086d8a00000000000000000000000189a8000000000000000021b5ac00000000000000000000000000001891c0000000000086d490000000000000000000000000000000000188a40000021b49c0000000000000000000000000000000000000001882886d09000000000000000000000000000000000000000000000187a40000000000000000000000000000000000000000000086cc96f46ac0000000000000000000000000000000000000021b2a8000000186a800000000000000000000000000000000086c8a0000000000001862c00000000000000000000000000021b1a800000000000000006f0fa4000006f12b9bc48f6f11a486c4a6f10adbc40d000001bc3cd01852c000000000000000021b0a80000000000000000000000000000184a80000087ffac86c0987feae1ff8e0000021ff4a87fcac000000184280000021afaa1feca0000021fe8c0000000000087f8a8000000183a086bca87f7a80000087f6a61fd8b87f5aa1fd4b87f4b21fd0b6f1ea40000087f3b21fccc87f2aa1fc8b87f1b21fc4e87f0a086b8a6f19a40000087efa61fbcd87eeae1fb8b87eda00000021ada21fb0b6f14a40000087ebb61faca0000021fa8a87e9b21fa4887e8a0000000181a80000087e7b61f9ce87e6a21f98c21acaa1f94c87e4a21f90c0181200000087e3a80000087e2aa1f88b87e1b21f84c87e0b61f80b0180a0000006ee0b1bb80d21aba1bb7c96edea9bb78c000001bb74c0180300000000000086aca000000000000000000000000000000000017fac0000021aaa61f7cc87deac0000087ddae1f74a87dcae1f70c017f2886a8a87dbaa1f6cb87daaa1f68c87d9aa1f64d87d8b21f60c017ea00000087d7aa1f5cb87d6aa1f58d87d5a21f54d87d49c86a49017e240000087d3ae1f4cc87d29e1f48c87d1b21f44c87d0a61f40c017d9c0000087cfa61f3cc87ceae1f38b87cdac86a0887ccae1f30c017d240000087cbb61f2cb87caae1f28e87c9aa1f24a87c8aa1f20c017ca40000087c7ae1f1cc87c6a8869c887c5a61f14b87c4ae1f10b6ed8a00000087c3aa1f0ca21a6a61f08a87c1be1f04a87c09e1f00c017ba0000006eaeb08698b6eadac000006eacb1bab0e00000000000017b280000021a5ac00000000000000000000000000000000000000017aa48694b87bfb61efcc87beaa1ef8b87bdb21ef4b87bcbe1ef0a21a4a80000087bba61eecc87baaa1ee8c87b9ae1ee4a87b8b48690b6ebfa40000087b7aa1edca87b6aa1ed8e87b5b21ed4a21a3a21ed0b0179280000087b3b21eccc0000021ec8d87b1a4868ca87b0b21ec0c0178a40000087afaa1ebc987aeaa1eb8c21a29e1eb4a87acae1eb090178240000087abb21eacc87aaa88688887a9b21ea500000021ea0d0177a00000087a7ac0000021a1a80000087a5ae1e94d00000000000017728000000000008684b87a2ae1e88d87a1b61e84b87a0ae1e80b0176a00000021a0a9b9f0b6e7bb5b9ecd6e7abdb9e8e000001b9e4f01762c8680a000000000000000000000000000000000000000000000175a000000879fa61e7cd879eb21e78d879daa1e74c879cac867c901752400000879bba1e6cc879aba1e68c0000021e64d219ea61e60a0174a8000008797b61e5cc8796b61e58c8795b0867880000021e50c017428000008793aa1e4cc8792ae1e48c219dae1e44b8790ba1e40c0173a400000878fba1e3ca878eac86749878db61e34a878caa1e30b01732400000878bb21e2cc878aaa1e28a8789aa1e24f8788aa1e20c0172a8000008787aa1e1ca8786b21e18c8785ba1e14d8784aa1e10e01722c00000219baa1e0cc8782ba1e08e8781a800000000000000000171a0866ca6e4ab1b928e6e49adb924f6e48b5b920e000001b91cd01712400000000000000000000000000000000000000000000866886e659800000877fb21dfcb877eb61df8c877db61df4b2199961df0c01702800000877bb21dece877aaa1de8c8779b21de4a8778a61de0b016fa8000008777b61ddc98776ba1dd8b8775a61dd4b8774b61dd0a016f24000008773b61dccb8772b48660a8771b21dc4c8770ae1dc0d016eac00000876faa1dbcb2197ae1db8a876db21db4b876cb21db09016e2800000876ba8865c9876aaa1da8a8769b61da4c8768b61da0d016d9c000002196ae1d9cd8766aa1d98e8765b21d94d8764b21d90c016d28865898763ae1d8cc8762b21d88a8761ae1d84c8760b21d80c016c95b864d6e18b1b860a6e17adb85ca6e16adb858a000000865486e38a00000000000000000000000000000000000000021949c00000016ba000000875faa1d7cc875eae1d78e875da88650b875caa1d70b016b2800000875ba61d6c9875aae1d68b8759a61d6498758b61d60a016aa4000008757a61d5cd8756ac864ca8755aa1d54c8754aa1d50a016a28000008753aa1d4ca2192aa1d48c8751b21d44a8750b61d40a0169a800000874fa88648a874eb21d38a874daa1d34b874cb61d30c01692800000874baa1d2ca874aae1d28c8749aa1d24b8748ae1d20e0168a88644c8747ae1d1c98746aa1d1898745aa1d1498744b61d10b219098000008743a61d0cc8742a61d0898741b21d04b8740b48640b01679c00000000000000000000000000000000000000218fa000000016728000000000000000000000000000000000863cb000000000000166a800000873fb21cfcc873eae1cf8a218eae1cf4c873caa1cf0d01662400000873bb21cecc873ab21ce8987399e1ce4d8738b61ce0d0165a4000008737b61cdcb218daa1cd8d0000021cd4a8734a21cd0d016524000008733b88634a87329e1cc8c8731ba1cc4c87309e1cc0b0164a000000218ca61cbcb872eb61cb8b872db21cb49872cae1cb0c0164288630a872bb21cacd872aaa1ca8c8729b21ca4c8728ae1ca0c0163a0000008727aa1c9cc8726ae1c98e8725a61c94d8724ac862ca016324000008723b21c8ca8722b61c88b8721b61c84e87209e1c80c0162a4000006db4a9b6d106db3b9b6cce6db2ac8628b000001b6c4c01622c0000000000000000000000000002189a800000000000000006dcfa400000871faa1c7cc871ea086247871dba1c74d871ca21c70901612400000871baa1c6cc2188a61c6898719ae1c64c8718ae1c60d0160a4000008717ae1c5c98716aa1c58b8715aa1c54c8714b21c50c01602c000002187a61c4cc8712b21c48c8711ae1c44c8710b21c40c6dbba0861cb870fb21c3cc870eb21c38c870db21c34c870c9e1c30b015f2000000870bae1c2cb870ab61c2888709ae1c24b8708b21c208015ea0000008707a61c1cf8706b61c18d8705aa1c14b2185aa1c10b015e28000008703a61c0cb8702aa1c08e8701b08614b8700b21c00b
private def sampleCert8 : Nat := 0x700399bf6ca00000000000000000000000000000000021f395c59c96ffaa400000000000000000000000000000000087cc90000000000001c0a400000000000000000000000000021f29dbfd89000000000006ff4ac000000000000000000000087c8a6ff1a4000000000000000001bfa4000000000000000021f1a5bfb4a000000000000000000000001bf280000000000087c4a6fe8a800000000000000000000000000001beac0000021f0a5bf90a00000000000000000000000000000000001be2887c096fdfac0000000000000000000000000000000000000001bd940000000000000000000000000000000000000000000087bc801bd240000000000000000000000000000000000000021eea1bf48b7135a000000000000000000000000000000000087b8a0000000000001bc2800000000000000000000000000021eda8000000000000000001bbac000000000000000000000087b4b000000000000000000000001bb2c000000000000000021eca800000000000000000000000000001baa80000000000087b0800000000000000000000000000000000001ba280000021eba80000000000000000000000000000000000000001b9a887ac80000000000000000000000000000000000000000000001b9200000000000000000000000000000000000000000000087a8801b8a40000000000000000000000000000000000000021e99c0000001b82c00000000000000000000000000000000087a4b0000000000001b7a400000000000000000000000000021e8adc410b0000000000001b728000000000000000000000087a08000000000000000000000001b6a8000000000000000021e7a800000000000000000000000000001b62800000000000879c800000000000000000000000000000000001b5ac0000021e6a80000000000000000000000000000000000000001b524879880000000000000000000000000000000000000000000001b49c000000000000000000000000000000000000000000008794a01b4240000000000000000000000000000000000000021e4a40000001b3ac0000000000000000000000000000000008790a0000000000001b32400000000000000000000000000021e39c000000000000000001b2a80000000000000000000000878ca70d2a4000000000000000001b228000000000000000021e2a000000000000000000000000000001b1a8000000000008788900000000000000000000000000000000001b1280000021e1a00000000000000000000000000000000000000001b0a8878480000000000000000000000000000000000000000000001b024000000000000000000000000000000000000000000008780970dba40000000000000000000000000000000000000021dfa00000001af28000000000000000000000000000000000877c90000000000001aea400000000000000000000000000021dea0000000000000000001ae28000000000000000000000087789000000000000000000000001ada0000000000000000021dda5c2849000000000000000000000001ad28000000000008774900000000000000000000000000000000001aca80000021dca40000000000000000000000000000000000000001ac308770a0000000000000000000000000000000000000000000001aba000000000000000000000000000000000000000000000876c970aea40000000000000000000000000000000000000021daa00000001aaa4000000000000000000000000000000000876890000000000001aa2800000000000000000000000000021d9a4000000000000000001a9a8000000000000000000000087648000000000000000000000001a924000000000000000021d8a400000000000000000000000000001a8a80000000000087609706fa400000000000000000000000000001a8200000021d7980000000000000000000000000000000000000001a7ac875c90000000000000000000000000000000000000000000001a72000000000000000000000000000000000000000000000875897081a00000000000000000000000000000000000000021d59c0000001a62c0000000000000000000000000000000008754a0000000000001a5ac00000000000000000000000000021d4a4000000000000000001a52c000000000000000000000087509000000000000000000000001a4a8000000000000000021d3a000000000000000000000000000001a42c00000000000874c900000000000000000000000000000000001a3a00000021d2a1c0f8a00000000000000000000000000000000001a328874890000000000000000000000000000000000000000000001a29c000000000000000000000000000000000000000000008744970549c0000000000000000000000000000000000000021d0980000001a1a8000000000000000000000000000000000874080000000000001a12c00000000000000000000000000021cfa8000000000000000001a0a80000000000000000000000873c8000000000000000000000001a028000000000000000021cea4000000000000000000000000000019fa80000000000087389000000000000000000000000000000000019f240000021cda400000000000000000000000000000000000000019ea48734a700ca800000000000000000000000000000000000000019e2000000000000000000000000000000000000000000000873097027a80000000000000000000000000000000000000021cba400000019d24000000000000000000000000000000000872c900000000000019cac00000000000000000000000000021caac0000000000000000019c2800000000000000000000008728d0000000000000000000000019ba8000000000000000021c9ac000000000000000000000000000019b280000000000087249000000000000000000000000000000000019aa80000021c8a400000000000000000000000000000000000000019a20872090000000000000000000000000000000000000000000001999400000000000000000000000000000000000000000000871ca0199280000000000000000000000000000000000000021c6a0000000198a8000000000000000000000000000000000871880000000000001982800000000000000000000000000021c5a000000000000000000197ac0000000000000000000000871490000000000000000000000019724000000000000000021c4a40000000000000000000000000000196ac00000000000871090000000000000000000000000000000000196240000021c3a8000000000000000000000000000000000000000195ac870c900000000000000000000000000000000000000000000019520000000000000000000000000000000000000000000008708a6fa9980000000000000000000000000000000000000021c199be94a01942c0000000000000000000000000000000008704b000000000000193a800000000000000000000000000021c0a4000000000000000001932800000000000000000000008700b00000000000000000000000192a8000000000000000021bfa40000000000000000000000000000192280000000000086fca0000000000000000000000000000000000191ac0000021beac0000000000000000000000000000000000000001913086f8a0000000000000000000000000000000000000000000021bd940000000000000000000000000000000000000000000086f496fa0ac0000000000000000000000000000000000000021bca800000
private def sampleCert9 : Nat := 0x1f3958f9c863bea188b89622da588b4963e4ad8950a0000018f8cb737ea58948963e1ad8944b63e0ad8f808624fa9893ca222aa18f78801f29d8f74b624ca18930b624ba9892c963daac88a8a000001892496244a18920b6247a1891ca6246a58918a2229a58914a0000018910a623fa1890ca6242ad8908b6241a58904963d09d8900800000188fcb623aa188f8b623da988f49623ca98f308623ba988eca00000188e8c01f0a588e496238a888a096237a988dc86236a98f18b0000018f14b6234a588d086233a188cca6232a588c8a6231a588c4900000188c0901efb0889ca0000000000000000000000000000000000000000000001ef21c728a6229a588a4b6228a988a096227ad889ca0000018ed8a63b5a18e349638cb18e30c638ba98eccb638aad8e28d2225a18ec4963aca18ec0d63afad8ebcc63aead8eb8b63ada88894a0000018eb0b01eda98eacc63aaad8ea8b63a9ad8ea4b63a8ad8ea0b0000018e9cb63a2a98e98d63a5ad8e94c63a4ad8e90c63a3a58e8ca0000018e88c63a1a98e84a63a0b18e80d2223b18e7ca639eb58e78b0000018e74a01ec218e70e639bb0888ca639aa58e6896399b98e6480000018e6086397a98e5cc6396a98e5886395b58e54b6394b58e50c0000018e4cc01eb208888b6391a18e44c6390b98e408638fad8e3c90000018e38901eaa0000000000000000000000000000000000000000000008884c73249d8e20d6387b58e1cd6386b58e1886385b18e1492220998e10901e99d8d6cb6382ad8d6896381a98d6496358ac8880a0000018dfca01e92d8df8c637da98df4a637ca98df0b221fad8dec90000018de8e6375a98de4c6378a58de0a6377a8887cb6376a98dd8d0000018dd4a01e8218dd0a6373ad8dccb6372a98dc8a6371ad8dc4b0000018dc0a01e7a98dbcd636ea888789636da58db4b636cad8db0a0000018dacb01e7218da8d6369998da4a6368a18da0b6367a98d9cb0000018d98a01e6a88874a6364ad8d9096363a58d8cb6362ad8d88b0000018d84901e6218d80b635fa98d7c9635ea58d789635da18d74a0000018d70901e5a800000000000000000000000000000000000000221ba0000006352a18d58f6355a18d54b6354a58d50a6353a58d4c90000018d48a6325a58d44b6328a98ca0b6327a58c9c96326a58c98a0000018c94a01e4298d30a634ba98d2cc634aac8868a6349a98d24d0000018d20b01e39d8d1cb6346a58d18a6345a58d14a6344a98d10a0000018d0cb633ea18d08c6341ad8d04a6340a58d009633fa98cfc90000018cf8801e2a18cf4a633c9d8cf08633bad8ceca633aa18ce8b0000018ce4a63349d8ce0a6337a58cdca6336a58cd8a6335ad8cd490000018cd082217998ccc86332ad8cc896331a98cc4a6330a58cc0b0000018cbca01e1218cb8c632da98cb4a632cad8cb08632bad8caca2216a58ca8801e0b00000000000000000000000000000000008858b0000000000001e0258c9096323ad8c8ca6322ad8c88b63219d8c84b0000018c80b631fa18bdca631ead8bd8962f5a88854a7294a98c70a0000018bccc01df258c68b6319a98c64a6318a58c6096317b18c5ca0000018c58a01dea18c54a6314a88850a6313a58c4ca6312998c48a0000018c44b01de258c40c2213a98c3c8630ea98c38b630dad8c3490000018c30c6307a0884ca630aa98c28b6309ad8c24b6308b18c20a0000018c1ca2212a18c18a6305ad8c14a6304ad8c10b6303ad8c0cb0000018c08a63019d8c04a6300ad8c00b62ffa98bfcb62fea58bf8b2211a58bf4a62f8a58bf0c62fba58beca62faa98be8a62f9ad8be480000018be0901dbac0000000000000000000000000002210a4000000000000000062eea58bc8a62f1a58bc4b62f0a18bc0962ef9d8bbcc0000018bb8b62eda18bb4962c4a98bb0a220fa9c98c962c2a18ba8c0000018b04b01da258ba0b62e7b0883ca62e6a18b98a62e5b58b94b0000018b90a01d9a58b8cb220e9d8b88962e1a98b84962e0ad8b80a0000018b7cb01d9208838862dda98b74b62dcad8b70962db998b6ca0000018b68b62d5a18b64862d8b18b60a62d7b18b5c962d6b18b5890000008834862d09d8b50b62d3ad8b4ca62d2ad8b48a62d1b18b44c220ca58b40901d7998b3cc62cea58b38a62cda98b34b62ccad8b30b0000018b2cb01d7258b28c62c9b18b24b62c8a98b20b62c7ad8b1c80000018b18b01d6a80000000000000000000000882c8000000000000000000000062bca58b00a62bfa58afcb220aa18af8962bdad8af490000018af0d62939d8a4c86292a08828a62b9a58a4486290a98ae0a0000018adca01d5298ad8c62b5a98ad4962b4b18ad0c62b3ad8accc0000018ac8b01d4a48824b62b0a58ac0b62afa58abca62aea18ab8a0000018ab4a62aca58ab0962aba58aaca62aaa98aa8a62a9ad8aa4a0000008820801d3a18a9ce62a6a58a98b62a5a58a94a62a4a58a90a2207a98a8c9629ea18a88b62a1a98a84a62a0a58a80c629fa58a7ca0000018a78b6299998a74c629ca98a709629bad8a6ca629aa18a6890000018a64a01d2258a60b6297a58a5ca6296a98a58a6295ad8a54b0000018a50901d1a800000000000000002205a800000000000000000000000000001d1258a38a628da488148628ca98a30b628ba98a2ca0000018a28b01d0998984a2204a58a209625fa1897ca625ead8978b0000018974801d0208810a6283998a0cb6282ad8a08a6281a58a04c0000018a00b2203a989fc9627ea989f89627da589f4a627ca589f0b000000880ca01cf2189e8b6279a989e4a6278ad89e0a6277ad89dca2202a589d8a62719d89d4a6274ad89d0a6273a989cca6272ac8808800000189c4b01ce2589c0c626fa589bca626ead89b8b2201a189b4a00000189b0b6267a189acb626aa189a8a6269a88804a6268a589a09000001899ca6262a58998b6265a98994b6264a9899096263a5898ca0000018988801cca40000000000088009000000000000000000000000000000000625ca58970c21ffa1896c9625aa98968a6259a18964a0000018960b01cba487fca0000000000000000000000000000000000000000000001cb240000000000000000000000000000000000000000000087f8b01caac0000000000000000000000000000000000000021fda40000001ca3400000000000000000000000000000000087f4c0000000000001c9ac00000000000000000000000000021fca4000000000000000001c924000000000000000000000087f09000000000000000000000001c8a4000000000000000021fba800000000000000000000000000001c8240000000000087eca00000000000000000000000000000000001c7a80000021faa80000000000000000000000000000000000000001c72887e89000000000000000000000000000000000000000000006225a18894a61fca587f0961fba987eca6222a987e8900000087e4a6220998880a621fad887cb621eb188789621db18874a21f8a988709621799886ca621aa98868a6219a98864b6218a887e09000001885cb6212a18858b6215a98854a6214ad8850a6213a9884ca0000018848a01c4a58844c6210a588409620fa887dca620e9d883880000018834801c4258830b620bad882c8620aa18828a6209a98824b000001882086207a9881cc6206ac87d8a6205a9881486204a58810a000001880ca6202a5880886201a18804a6200b18800961ffa187fca00000187f8b01c2a887d490000000000000000000000000000000000000000000021f4a587e0961f7ad87dca61f6a987d8a61f5a987d4900000087d0a

private def getCertChunk (c : Nat) : Nat :=
  match c with
  | 0 => sampleCert0
  | 1 => sampleCert1
  | 2 => sampleCert2
  | 3 => sampleCert3
  | 4 => sampleCert4
  | 5 => sampleCert5
  | 6 => sampleCert6
  | 7 => sampleCert7
  | 8 => sampleCert8
  | _ => sampleCert9

private def getCertEntry (v : Nat) : Nat :=
  (getCertChunk (v / 1000) >>> (22 * (v % 1000))) &&& 4194303

private def certDist (v : Nat) : Nat := getCertEntry v &&& 31
private def certPrev (v : Nat) : Nat := (getCertEntry v >>> 5) &&& 16383
private def certBtn (v : Nat) : Nat := (getCertEntry v >>> 19) &&& 7

private def sampleBtnOfIdx (i : Nat) : MicrowaveButton :=
  match i with
  | 0 => .append 9
  | 1 => .multiply 9
  | 2 => .divide 2
  | 3 => .replace 1 9
  | 4 => .octal
  | _ => .backspace

private lemma sampleBtnOfIdx_mem (i : Nat) : sampleBtnOfIdx i ∈ sampleButtons := by
  unfold sampleBtnOfIdx sampleButtons
  match i with
  | 0 | 1 | 2 | 3 | 4 | _ + 5 => simp

private def maskBit (v : Nat) : Bool :=
  (sampleReachMask >>> v) &&& 1 == 1

private def checkSoundOne (v : Nat) : Bool :=
  let d := certDist v
  let m := maskBit v
  if !m then d == 0
  else if v == 0 then d == 1
  else
    let p := certPrev v
    let b := certBtn v
    d ≥ 2 && p < 10000 && certDist p + 1 == d &&
      pressButtonFast p (sampleBtnOfIdx b) == v

private def checkSoundRange (lo : Nat) : Nat → Bool
  | 0 => true
  | k + 1 => if checkSoundOne (lo + k) then checkSoundRange lo k else false

private lemma checkSoundRange_spec (lo : Nat) :
    ∀ (len : Nat), checkSoundRange lo len = true →
      ∀ v, lo ≤ v → v < lo + len → checkSoundOne v = true
  | 0, _, _, h1, h2 => by omega
  | k + 1, h, v, h1, h2 => by
    unfold checkSoundRange at h
    split at h
    · rename_i hcur
      by_cases hv : v = lo + k
      · subst hv; exact hcur
      · exact checkSoundRange_spec lo k h v h1 (by omega)
    · simp at h

private def checkClosureOne (curr : Nat) : Bool :=
  if !maskBit curr then true
  else
    maskBit (pressButtonFast curr (.append 9)) &&
    maskBit (pressButtonFast curr (.multiply 9)) &&
    maskBit (pressButtonFast curr (.divide 2)) &&
    maskBit (pressButtonFast curr (.replace 1 9)) &&
    maskBit (pressButtonFast curr .octal) &&
    maskBit (pressButtonFast curr .backspace)

private def checkClosureRange (lo : Nat) : Nat → Bool
  | 0 => true
  | k + 1 => if checkClosureOne (lo + k) then checkClosureRange lo k else false

private lemma checkClosureRange_spec (lo : Nat) :
    ∀ (len : Nat), checkClosureRange lo len = true →
      ∀ v, lo ≤ v → v < lo + len → checkClosureOne v = true
  | 0, _, _, h1, h2 => by omega
  | k + 1, h, v, h1, h2 => by
    unfold checkClosureRange at h
    split at h
    · rename_i hcur
      by_cases hv : v = lo + k
      · subst hv; exact hcur
      · exact checkClosureRange_spec lo k h v h1 (by omega)
    · simp at h

set_option maxRecDepth 4000 in
private lemma sound_chunk0 : checkSoundRange 0 1000 = true := by decide
set_option maxRecDepth 4000 in
private lemma sound_chunk1 : checkSoundRange 1000 1000 = true := by decide
set_option maxRecDepth 4000 in
private lemma sound_chunk2 : checkSoundRange 2000 1000 = true := by decide
set_option maxRecDepth 4000 in
private lemma sound_chunk3 : checkSoundRange 3000 1000 = true := by decide
set_option maxRecDepth 4000 in
private lemma sound_chunk4 : checkSoundRange 4000 1000 = true := by decide
set_option maxRecDepth 4000 in
private lemma sound_chunk5 : checkSoundRange 5000 1000 = true := by decide
set_option maxRecDepth 4000 in
private lemma sound_chunk6 : checkSoundRange 6000 1000 = true := by decide
set_option maxRecDepth 4000 in
private lemma sound_chunk7 : checkSoundRange 7000 1000 = true := by decide
set_option maxRecDepth 4000 in
private lemma sound_chunk8 : checkSoundRange 8000 1000 = true := by decide
set_option maxRecDepth 4000 in
private lemma sound_chunk9 : checkSoundRange 9000 1000 = true := by decide

private lemma sound_all (v : Nat) (hv : v < 10000) : checkSoundOne v = true := by
  by_cases h0 : v < 1000
  · exact checkSoundRange_spec 0 1000 sound_chunk0 v (by omega) (by omega)
  · by_cases h1 : v < 2000
    · exact checkSoundRange_spec 1000 1000 sound_chunk1 v (by omega) (by omega)
    · by_cases h2 : v < 3000
      · exact checkSoundRange_spec 2000 1000 sound_chunk2 v (by omega) (by omega)
      · by_cases h3 : v < 4000
        · exact checkSoundRange_spec 3000 1000 sound_chunk3 v (by omega) (by omega)
        · by_cases h4 : v < 5000
          · exact checkSoundRange_spec 4000 1000 sound_chunk4 v (by omega) (by omega)
          · by_cases h5 : v < 6000
            · exact checkSoundRange_spec 5000 1000 sound_chunk5 v (by omega) (by omega)
            · by_cases h6 : v < 7000
              · exact checkSoundRange_spec 6000 1000 sound_chunk6 v (by omega) (by omega)
              · by_cases h7 : v < 8000
                · exact checkSoundRange_spec 7000 1000 sound_chunk7 v (by omega) (by omega)
                · by_cases h8 : v < 9000
                  · exact checkSoundRange_spec 8000 1000 sound_chunk8 v (by omega) (by omega)
                  · exact checkSoundRange_spec 9000 1000 sound_chunk9 v (by omega) (by omega)

set_option maxRecDepth 4000 in
private lemma closure_chunk0 : checkClosureRange 0 1000 = true := by decide
set_option maxRecDepth 4000 in
private lemma closure_chunk1 : checkClosureRange 1000 1000 = true := by decide
set_option maxRecDepth 4000 in
private lemma closure_chunk2 : checkClosureRange 2000 1000 = true := by decide
set_option maxRecDepth 4000 in
private lemma closure_chunk3 : checkClosureRange 3000 1000 = true := by decide
set_option maxRecDepth 4000 in
private lemma closure_chunk4 : checkClosureRange 4000 1000 = true := by decide
set_option maxRecDepth 4000 in
private lemma closure_chunk5 : checkClosureRange 5000 1000 = true := by decide
set_option maxRecDepth 4000 in
private lemma closure_chunk6 : checkClosureRange 6000 1000 = true := by decide
set_option maxRecDepth 4000 in
private lemma closure_chunk7 : checkClosureRange 7000 1000 = true := by decide
set_option maxRecDepth 4000 in
private lemma closure_chunk8 : checkClosureRange 8000 1000 = true := by decide
set_option maxRecDepth 4000 in
private lemma closure_chunk9 : checkClosureRange 9000 1000 = true := by decide

private lemma closure_all (v : Nat) (hv : v < 10000) : checkClosureOne v = true := by
  by_cases h0 : v < 1000
  · exact checkClosureRange_spec 0 1000 closure_chunk0 v (by omega) (by omega)
  · by_cases h1 : v < 2000
    · exact checkClosureRange_spec 1000 1000 closure_chunk1 v (by omega) (by omega)
    · by_cases h2 : v < 3000
      · exact checkClosureRange_spec 2000 1000 closure_chunk2 v (by omega) (by omega)
      · by_cases h3 : v < 4000
        · exact checkClosureRange_spec 3000 1000 closure_chunk3 v (by omega) (by omega)
        · by_cases h4 : v < 5000
          · exact checkClosureRange_spec 4000 1000 closure_chunk4 v (by omega) (by omega)
          · by_cases h5 : v < 6000
            · exact checkClosureRange_spec 5000 1000 closure_chunk5 v (by omega) (by omega)
            · by_cases h6 : v < 7000
              · exact checkClosureRange_spec 6000 1000 closure_chunk6 v (by omega) (by omega)
              · by_cases h7 : v < 8000
                · exact checkClosureRange_spec 7000 1000 closure_chunk7 v (by omega) (by omega)
                · by_cases h8 : v < 9000
                  · exact checkClosureRange_spec 8000 1000 closure_chunk8 v (by omega) (by omega)
                  · exact checkClosureRange_spec 9000 1000 closure_chunk9 v (by omega) (by omega)

private lemma maskBit_implies_reachable :
    ∀ (d : Nat) (v : Nat), v < 10000 → maskBit v = true → certDist v ≤ d →
      Reachable sampleButtons v
  | 0, v, hv, hm, hd => by
    have hs := sound_all v hv
    unfold checkSoundOne at hs
    simp only [hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hs
    by_cases hv0 : v = 0
    · subst hv0; exact reachable_zero sampleButtons
    · simp only [beq_iff_eq, hv0, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hs
      omega
  | d + 1, v, hv, hm, hd => by
    have hs := sound_all v hv
    unfold checkSoundOne at hs
    simp only [hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hs
    by_cases hv0 : v = 0
    · subst hv0; exact reachable_zero sampleButtons
    · simp only [beq_iff_eq, hv0, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hs
      rcases hs with ⟨⟨⟨hdge, hp_lt⟩, hdp⟩, hstep⟩
      have hp_mask : maskBit (certPrev v) = true := by
        have hps := sound_all (certPrev v) hp_lt
        unfold checkSoundOne at hps
        cases hpm : maskBit (certPrev v)
        · simp only [hpm, Bool.not_false, ↓reduceIte, beq_iff_eq] at hps
          omega
        · rfl
      have hp_reach := maskBit_implies_reachable d (certPrev v) hp_lt hp_mask (by omega)
      have hb_mem := sampleBtnOfIdx_mem (certBtn v)
      have hbtn_eq : pressButton (certPrev v) (sampleBtnOfIdx (certBtn v)) = v := by
        rw [pressButton_sample_eq (certPrev v) hp_lt _ hb_mem]
        exact hstep
      rw [← hbtn_eq]
      exact reachable_step hp_reach hb_mem

private lemma reachable_implies_maskBit (v : Nat) (hr : Reachable sampleButtons v) :
    maskBit v = true := by
  rcases hr with ⟨seq, hseq, rfl⟩
  unfold pressSequence
  have h0 : maskBit 0 = true := by decide
  suffices ∀ init, init < 10000 → maskBit init = true →
      maskBit (seq.foldl pressButton init) = true from this 0 (by omega) h0
  induction seq with
  | nil => intro init _ hm; exact hm
  | cons b bs ih =>
    intro init hinit hm
    simp only [List.foldl_cons]
    have hb : b ∈ sampleButtons := hseq b (by simp)
    have hlt : pressButton init b < 10000 := pressButton_lt init b hinit
    have hnext_mask : maskBit (pressButton init b) = true := by
      rw [pressButton_sample_eq init hinit b hb]
      have hc := closure_all init hinit
      unfold checkClosureOne at hc
      simp only [hm, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hc
      simp only [sampleButtons, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hc.1.1.1.1.1
      · exact hc.1.1.1.1.2
      · exact hc.1.1.1.2
      · exact hc.1.1.2
      · exact hc.1.2
      · exact hc.2
    exact ih (fun x hx => hseq x (by simp [hx])) _ hlt hnext_mask

private def sumRangeAux (lo : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc => sumRangeAux lo k (acc + (if maskBit (lo + k) then lo + k else 0))

private def sumRange (lo len : Nat) : Nat := sumRangeAux lo len 0

private lemma sumRangeAux_eq (lo : Nat) :
    ∀ (len acc : Nat), sumRangeAux lo len acc = acc + ((List.range' lo len).filter maskBit).sum
  | 0, acc => by simp [sumRangeAux]
  | k + 1, acc => by
    have hr : List.range' lo (k + 1) = List.range' lo k ++ [lo + k] := by
      rw [← List.range'_append]
      simp [List.range']
    rw [hr, List.filter_append, List.sum_append]
    simp only [sumRangeAux, sumRangeAux_eq lo k, List.filter_cons, List.filter_nil]
    cases maskBit (lo + k) <;> simp
    omega

private lemma sumRange_eq_filter_sum (lo len : Nat) :
    sumRange lo len = ((List.range' lo len).filter maskBit).sum := by
  simp [sumRange, sumRangeAux_eq]

set_option maxRecDepth 10000 in
private lemma sum_chunk0 : sumRange 0 1000 = 499500 := by decide
set_option maxRecDepth 10000 in
private lemma sum_chunk1 : sumRange 1000 1000 = 1492070 := by decide
set_option maxRecDepth 10000 in
private lemma sum_chunk2 : sumRange 2000 1000 = 2438691 := by decide
set_option maxRecDepth 10000 in
private lemma sum_chunk3 : sumRange 3000 1000 = 3397455 := by decide
set_option maxRecDepth 10000 in
private lemma sum_chunk4 : sumRange 4000 1000 = 4091216 := by decide
set_option maxRecDepth 10000 in
private lemma sum_chunk5 : sumRange 5000 1000 = 4009339 := by decide
set_option maxRecDepth 10000 in
private lemma sum_chunk6 : sumRange 6000 1000 = 4776254 := by decide
set_option maxRecDepth 10000 in
private lemma sum_chunk7 : sumRange 7000 1000 = 5391188 := by decide
set_option maxRecDepth 10000 in
private lemma sum_chunk8 : sumRange 8000 1000 = 1840239 := by decide
set_option maxRecDepth 10000 in
private lemma sum_chunk9 : sumRange 9000 1000 = 7396695 := by decide

private lemma range'_append_chunk (a b c : Nat) (h : a + b = c) :
    List.range' 0 a ++ List.range' a b = List.range' 0 c := by
  subst h
  simpa using (List.range'_append (s := 0) (m := a) (n := b) (step := 1))

private lemma filter_range_sum_eq :
    ((List.range 10000).filter maskBit).sum = 35332647 := by
  have hsplit : List.range 10000 =
      List.range' 0 1000 ++ List.range' 1000 1000 ++ List.range' 2000 1000 ++
      List.range' 3000 1000 ++ List.range' 4000 1000 ++ List.range' 5000 1000 ++
      List.range' 6000 1000 ++ List.range' 7000 1000 ++ List.range' 8000 1000 ++
      List.range' 9000 1000 := by
    rw [List.range_eq_range']
    rw [range'_append_chunk 1000 1000 2000 rfl,
        range'_append_chunk 2000 1000 3000 rfl,
        range'_append_chunk 3000 1000 4000 rfl,
        range'_append_chunk 4000 1000 5000 rfl,
        range'_append_chunk 5000 1000 6000 rfl,
        range'_append_chunk 6000 1000 7000 rfl,
        range'_append_chunk 7000 1000 8000 rfl,
        range'_append_chunk 8000 1000 9000 rfl,
        range'_append_chunk 9000 1000 10000 rfl]
  rw [hsplit]
  simp only [List.filter_append, List.sum_append, ← sumRange_eq_filter_sum]
  rw [sum_chunk0, sum_chunk1, sum_chunk2, sum_chunk3, sum_chunk4,
      sum_chunk5, sum_chunk6, sum_chunk7, sum_chunk8, sum_chunk9]

private lemma part2_sample_proof : solvePart2 (parse sampleInputPart2) = 35332647 := by
  change solvePart2 (parse sampleInputPart1) = 35332647
  rw [parse_sample_eq]
  have hspec1 : specPart2 sampleButtons (solvePart2 sampleButtons) := part2_correct_proof sampleButtons
  have hspec2 : specPart2 sampleButtons 35332647 := by
    refine ⟨(List.range 10000).filter maskBit, (List.nodup_range).filter _, ?_, filter_range_sum_eq.symm⟩
    intro v
    simp only [List.mem_filter, List.mem_range]
    constructor
    · rintro ⟨hv, hm⟩
      exact maskBit_implies_reachable (certDist v) v hv hm le_rfl
    · intro hr
      exact ⟨reachable_lt hr, reachable_implies_maskBit v hr⟩
  exact specPart2_unique hspec1 hspec2

theorem correctness : Correctness where
  part1_correct := part1_correct_proof
  part2_correct := part2_correct_proof
  part1_sample := part1_sample_proof
  part2_sample := part2_sample_proof

end AdventOfCode2026.Day05
