import Mathlib.Tactic
import Init.Data.String.Lemmas.Pattern.TakeDrop.Pred
import AdventOfCode2026.Day04.Solution

/-!
# Day 04 — Machine-Checked Proofs

Proves `AdventOfCode2026.Day04.Correctness` without `sorry`, `native_decide`, or custom axioms.
-/

namespace AdventOfCode2026.Day04

/-! ### Part 1: Correctness of `solveBarcode` and `solvePart1` -/

private theorem sequenceWorksForBarcode_iff (sequence : List Char) (barcode : List (Option Char)) :
    sequenceWorksForBarcode sequence barcode ↔
      0 < sequence.length ∧
      ∀ (i : Nat) (hi : i < barcode.length) (c : Char),
        barcode[i] = some c → sequence[i % sequence.length]? = some c := by
  unfold sequenceWorksForBarcode
  rw [Bool.not_eq_true', List.isEmpty_eq_false_iff_exists_mem, List.all_eq_true]
  constructor
  · rintro ⟨⟨x, hx⟩, hall⟩
    have hpos : 0 < sequence.length := List.length_pos_of_mem hx
    refine ⟨hpos, ?_⟩
    intro i hi c hbi
    have hmem : (barcode[i], i) ∈ barcode.zipIdx := by
      rw [List.mem_zipIdx_iff_getElem?]
      simp [hi]
    have h := hall (barcode[i], i) hmem
    simp only [hbi, decide_eq_true_eq] at h
    exact h
  · rintro ⟨hpos, hall⟩
    have hne : ∃ x, x ∈ sequence := by
      cases sequence with
      | nil => simp at hpos
      | cons x _ => exact ⟨x, List.mem_cons_self ..⟩
    refine ⟨hne, ?_⟩
    intro ⟨optC, i⟩ hmem
    rw [List.mem_zipIdx_iff_getElem?] at hmem
    cases optC with
    | none => simp
    | some c =>
      simp only [decide_eq_true_eq]
      have hi : i < barcode.length := by
        by_contra hge
        rw [List.getElem?_eq_none (by omega)] at hmem
        cases hmem
      rw [List.getElem?_eq_getElem hi] at hmem
      exact hall i hi c (Option.some.inj hmem)

/-- Loop invariant for `solveBarcode` after scanning indices `0 .. bound - 1`. -/
private def SeqInv (barcode : List (Option Char)) (sLength bound : Nat)
    (seq : List (Option Char)) : Prop :=
  seq.length = sLength ∧
  (∀ (j : Nat) (hj : j < barcode.length) (c : Char),
    j < bound → barcode[j] = some c → seq[j % sLength]? = some (some c)) ∧
  (∀ (r : Nat) (c : Char),
    seq[r]? = some (some c) →
    ∃ (j : Nat) (hj : j < barcode.length), j < bound ∧ j % sLength = r ∧ barcode[j] = some c)

private theorem seqInv_init (barcode : List (Option Char)) (sLength : Nat)
    (hsLe : sLength ≤ barcode.length) :
    SeqInv barcode sLength sLength (barcode.take sLength) := by
  refine ⟨by simp [hsLe], ?_, ?_⟩
  · intro j hj c hlt hbj
    have hmod : j % sLength = j := Nat.mod_eq_of_lt hlt
    rw [hmod, List.getElem?_take_of_lt hlt, List.getElem?_eq_getElem hj, hbj]
  · intro r c hget
    by_cases hr : r < sLength
    · rw [List.getElem?_take_of_lt hr] at hget
      have hrb : r < barcode.length := lt_of_lt_of_le hr hsLe
      rw [List.getElem?_eq_getElem hrb] at hget
      exact ⟨r, hrb, hr, Nat.mod_eq_of_lt hr, Option.some.inj hget⟩
    · have hlen : (barcode.take sLength).length ≤ r := by simp [hsLe]; omega
      rw [List.getElem?_eq_none hlen] at hget
      contradiction

private theorem no_sequence_of_conflict (barcode : List (Option Char)) (sLength : Nat)
    (i j : Nat) (hi : i < barcode.length) (hj : j < barcode.length)
    (c1 c2 : Char) (hmod : j % sLength = i % sLength)
    (hbj : barcode[j] = some c1) (hbi : barcode[i] = some c2) (hne : c1 ≠ c2) :
    ¬ ∃ s : List Char, s.length = sLength ∧ sequenceWorksForBarcode s barcode := by
  rintro ⟨s, rfl, hworks⟩
  rw [sequenceWorksForBarcode_iff] at hworks
  have h1 := hworks.2 j hj c1 hbj
  have h2 := hworks.2 i hi c2 hbi
  rw [hmod, h2] at h1
  exact hne (Option.some.inj h1).symm

private theorem sequence_of_seqInv_end (barcode : List (Option Char)) (sLength : Nat)
    (hsPos : 0 < sLength) {seq : List (Option Char)}
    (hinv : SeqInv barcode sLength barcode.length seq) :
    ∃ s : List Char, s.length = sLength ∧ sequenceWorksForBarcode s barcode := by
  refine ⟨seq.map (fun o => o.getD 'a'), by simp [hinv.1], ?_⟩
  rw [sequenceWorksForBarcode_iff]
  refine ⟨by simp [hinv.1, hsPos], ?_⟩
  intro i hi c hbi
  have hget := hinv.2.1 i hi c hi hbi
  simp only [List.length_map, hinv.1, List.getElem?_map, hget, Option.map_some, Option.getD_some]

private theorem exists_sequence_full (barcode : List (Option Char)) (hne : barcode ≠ []) :
    ∃ s : List Char, s.length = barcode.length ∧ sequenceWorksForBarcode s barcode := by
  have hpos : 0 < barcode.length := List.length_pos_of_ne_nil hne
  refine ⟨barcode.map (fun o => o.getD 'a'), by simp, ?_⟩
  rw [sequenceWorksForBarcode_iff]
  refine ⟨by simp [hpos], ?_⟩
  intro i hi c hbi
  simp only [List.length_map, Nat.mod_eq_of_lt hi, List.getElem?_map, List.getElem?_eq_getElem hi,
    hbi, Option.map_some, Option.getD_some]

/-- Single candidate check inside `solveBarcode`. -/
private def checkLength (barcode : List (Option Char)) (sLength : Nat)
    (hsLen : sLength ∈ List.range' 1 barcode.length) : Nat :=
  Id.run do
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

private theorem forIn'_range'_step (barcode : List (Option Char)) (sLength : Nat)
    (hsPos : 0 < sLength) (start count : Nat) (hbound : start + count ≤ barcode.length)
    (seq : { l : List (Option Char) // l.length = sLength })
    (hinv : SeqInv barcode sLength start seq.val)
    (hmem_le : ∀ a ∈ List.range' start count 1, a < barcode.length) :
    let res : Option Nat × { l : List (Option Char) // l.length = sLength } :=
      Id.run (forIn' (m := Id) (List.range' start count 1) (none, seq) fun i hi __s =>
        let seq := __s.2
        have hi' : i < barcode.length := hmem_le i hi
        let barcodeCharOpt := barcode[i]'hi'
        have hmod : i % sLength < seq.val.length := by
          rw [seq.property]; exact Nat.mod_lt i hsPos
        let seqCharOpt := seq.val[i % sLength]'hmod
        if barcodeCharOpt = seqCharOpt then pure (ForInStep.yield (none, seq))
        else if seqCharOpt.isNone = true then
          pure (ForInStep.yield (none, ⟨seq.val.set (i % sLength) barcodeCharOpt, by simp [seq.property]⟩))
        else if barcodeCharOpt.isNone = true then pure (ForInStep.yield (none, seq))
        else pure (ForInStep.done (some barcode.length, seq)))
    (res.1 = none ∧ SeqInv barcode sLength (start + count) res.2.val) ∨
    (res.1 = some barcode.length ∧
      ¬ ∃ s : List Char, s.length = sLength ∧ sequenceWorksForBarcode s barcode) := by
  induction count generalizing start seq with
  | zero =>
    left
    simp only [List.range', List.forIn'_nil, pure, Id.run]
    exact ⟨trivial, by simpa using hinv⟩
  | succ k ih =>
    have hstart_lt : start < barcode.length := by omega
    have hstep_eq : List.range' start (k + 1) 1 = start :: List.range' (start + 1) k 1 := by
      simp [List.range']
    have hmod_lt : start % sLength < seq.val.length := by
      rw [seq.property]; exact Nat.mod_lt start hsPos
    have hfor_cons : ∀ (α β : Type) (a : α) (as : List α) (init : β)
        (f : (x : α) → x ∈ a :: as → β → Id (ForInStep β)),
        Id.run (forIn' (m := Id) (a :: as) init f) =
          match Id.run (f a (List.mem_cons_self ..) init) with
          | ForInStep.done b => b
          | ForInStep.yield b => Id.run (forIn' (m := Id) as b (fun x hx => f x (List.mem_cons_of_mem a hx))) := by
      intro α β a as init f
      rw [List.forIn'_cons]
      change (match Id.run (f a (List.mem_cons_self ..) init) with
        | ForInStep.done b => b
        | ForInStep.yield b => Id.run (forIn' (m := Id) as b (fun x hx => f x (List.mem_cons_of_mem a hx)))) = _
      rfl
    have hmem_tail : ∀ a ∈ List.range' (start + 1) k 1, a < barcode.length := by
      intro a ha
      rw [List.mem_range'_1] at ha
      omega
    have hstep_rew :
        Id.run (forIn' (m := Id) (List.range' start (k + 1) 1) (none, seq) fun i hi __s =>
          let seq := __s.2
          have hi' : i < barcode.length := hmem_le i hi
          let barcodeCharOpt := barcode[i]'hi'
          have hmod : i % sLength < seq.val.length := by
            rw [seq.property]; exact Nat.mod_lt i hsPos
          let seqCharOpt := seq.val[i % sLength]'hmod
          if barcodeCharOpt = seqCharOpt then pure (ForInStep.yield (none, seq))
          else if seqCharOpt.isNone = true then
            pure (ForInStep.yield (none, ⟨seq.val.set (i % sLength) barcodeCharOpt, by simp [seq.property]⟩))
          else if barcodeCharOpt.isNone = true then pure (ForInStep.yield (none, seq))
          else pure (ForInStep.done (some barcode.length, seq))) =
        Id.run (forIn' (m := Id) (start :: List.range' (start + 1) k 1) (none, seq) fun i hi __s =>
          let seq := __s.2
          have hi' : i < barcode.length := by
            rcases List.mem_cons.mp hi with rfl | ht
            · exact hstart_lt
            · exact hmem_tail i ht
          let barcodeCharOpt := barcode[i]'hi'
          have hmod : i % sLength < seq.val.length := by
            rw [seq.property]; exact Nat.mod_lt i hsPos
          let seqCharOpt := seq.val[i % sLength]'hmod
          if barcodeCharOpt = seqCharOpt then pure (ForInStep.yield (none, seq))
          else if seqCharOpt.isNone = true then
            pure (ForInStep.yield (none, ⟨seq.val.set (i % sLength) barcodeCharOpt, by simp [seq.property]⟩))
          else if barcodeCharOpt.isNone = true then pure (ForInStep.yield (none, seq))
          else pure (ForInStep.done (some barcode.length, seq))) := by
      cases hstep_eq
      rfl
    dsimp only
    rw [hstep_rew, hfor_cons]
    dsimp only
    set bChar := barcode[start]'hstart_lt
    set sChar := seq.val[start % sLength]'hmod_lt
    by_cases h1 : bChar = sChar
    · simp only [h1, ↓reduceIte, pure, Id.run]
      have hinv' : SeqInv barcode sLength (start + 1) seq.val := by
        refine ⟨hinv.1, ?_, ?_⟩
        · intro j hj c hlt hbj
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | rfl
          · exact hinv.2.1 j hj c hlt' hbj
          · rw [List.getElem?_eq_getElem hmod_lt]
            change some sChar = some (some c)
            rw [← h1]
            exact congrArg some hbj
        · intro r c hget
          obtain ⟨j, hj, hlt, hmod, hbj⟩ := hinv.2.2 r c hget
          exact ⟨j, hj, by omega, hmod, hbj⟩
      have hih := ih (start + 1) (by omega) seq hinv' hmem_tail
      rw [show start + 1 + k = start + (k + 1) by omega] at hih
      exact hih
    · by_cases h2 : sChar.isNone = true
      · simp only [h1, h2, ↓reduceIte, pure, Id.run]
        have hsNone : sChar = none := Option.isNone_iff_eq_none.mp h2
        set seq' : { l : List (Option Char) // l.length = sLength } :=
          ⟨seq.val.set (start % sLength) bChar, by simp [seq.property]⟩
        have hinv' : SeqInv barcode sLength (start + 1) seq'.val := by
          refine ⟨seq'.property, ?_, ?_⟩
          · intro j hj c hlt hbj
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | rfl
            · have hold := hinv.2.1 j hj c hlt' hbj
              have hne_idx : start % sLength ≠ j % sLength := by
                intro heq
                rw [← heq, List.getElem?_eq_getElem hmod_lt] at hold
                change some sChar = some (some c) at hold
                rw [hsNone] at hold
                cases hold
              dsimp only [seq']
              rw [List.getElem?_set_ne hne_idx]
              exact hold
            · dsimp only [seq']
              rw [List.getElem?_set_self hmod_lt]
              exact congrArg some hbj
          · intro r c hget
            dsimp only [seq'] at hget
            by_cases hr : r = start % sLength
            · subst hr
              rw [List.getElem?_set_self hmod_lt] at hget
              exact ⟨start, hstart_lt, by omega, rfl, Option.some.inj hget⟩
            · rw [List.getElem?_set_ne (Ne.symm hr)] at hget
              obtain ⟨j, hj, hlt, hmod, hbj⟩ := hinv.2.2 r c hget
              exact ⟨j, hj, by omega, hmod, hbj⟩
        have hih := ih (start + 1) (by omega) seq' hinv' hmem_tail
        rw [show start + 1 + k = start + (k + 1) by omega] at hih
        exact hih
      · by_cases h3 : bChar.isNone = true
        · simp only [h1, h2, h3, ↓reduceIte, pure, Id.run]
          have hbNone : bChar = none := Option.isNone_iff_eq_none.mp h3
          have hinv' : SeqInv barcode sLength (start + 1) seq.val := by
            refine ⟨hinv.1, ?_, ?_⟩
            · intro j hj c hlt hbj
              rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | rfl
              · exact hinv.2.1 j hj c hlt' hbj
              · change bChar = some c at hbj
                rw [hbNone] at hbj
                contradiction
            · intro r c hget
              obtain ⟨j, hj, hlt, hmod, hbj⟩ := hinv.2.2 r c hget
              exact ⟨j, hj, by omega, hmod, hbj⟩
          have hih := ih (start + 1) (by omega) seq hinv' hmem_tail
          rw [show start + 1 + k = start + (k + 1) by omega] at hih
          exact hih
        · simp only [h1, h2, h3, ↓reduceIte, pure, Id.run]
          right
          refine ⟨rfl, ?_⟩
          cases hsChar : sChar with
          | none => simp [hsChar] at h2
          | some c1 =>
            cases hbChar : bChar with
            | none => simp [hbChar] at h3
            | some c2 =>
              have hne : c1 ≠ c2 := fun heq => h1 (by rw [hbChar, hsChar, heq])
              have hget : seq.val[start % sLength]? = some (some c1) := by
                rw [List.getElem?_eq_getElem hmod_lt]
                exact congrArg some hsChar
              obtain ⟨j, hj, _, hmod, hbj⟩ := hinv.2.2 (start % sLength) c1 hget
              exact no_sequence_of_conflict barcode sLength start j hstart_lt hj c1 c2 hmod hbj hbChar hne

private theorem forIn'_congr_list {α β : Type} {l₁ l₂ : List α} (hl : l₁ = l₂) (init : β)
    (f : (a : α) → a ∈ l₂ → β → Id (ForInStep β)) :
    forIn' (m := Id) l₁ init (fun a h b => f a (hl ▸ h) b) = forIn' (m := Id) l₂ init f := by
  subst hl; rfl

private theorem checkLength_spec (barcode : List (Option Char)) (sLength : Nat)
    (hsLen : sLength ∈ List.range' 1 barcode.length) :
    (checkLength barcode sLength hsLen = sLength ∧
      ∃ s : List Char, s.length = sLength ∧ sequenceWorksForBarcode s barcode) ∨
    (checkLength barcode sLength hsLen = barcode.length ∧
      ¬ ∃ s : List Char, s.length = sLength ∧ sequenceWorksForBarcode s barcode) := by
  have hsPos : 0 < sLength := by rw [List.mem_range'_1] at hsLen; omega
  have hsLe : sLength ≤ barcode.length := by rw [List.mem_range'_1] at hsLen; omega
  unfold checkLength
  dsimp only [bind, Id.run]
  rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
  have hr_eq :
      List.range' ([sLength:barcode.length] : Std.Legacy.Range).start
        ([sLength:barcode.length] : Std.Legacy.Range).size
        ([sLength:barcode.length] : Std.Legacy.Range).step =
      List.range' sLength (barcode.length - sLength) 1 := by
    simp [Std.Legacy.Range.size]
  have hmem_le : ∀ a ∈ List.range' sLength (barcode.length - sLength) 1, a < barcode.length := by
    intro a ha; rw [List.mem_range'_1] at ha; omega
  have hstep := forIn'_range'_step barcode sLength hsPos sLength (barcode.length - sLength)
    (by omega) ⟨barcode.take sLength, by simp [hsLe]⟩ (seqInv_init barcode sLength hsLe) hmem_le
  have hrew := forIn'_congr_list hr_eq
    (none, (⟨barcode.take sLength, by simp [hsLe]⟩ : { l : List (Option Char) // l.length = sLength }))
    (fun i hi __s =>
      let seq := __s.2
      have hi' : i < barcode.length := hmem_le i hi
      let barcodeCharOpt := barcode[i]'hi'
      have hmod : i % sLength < seq.val.length := by
        rw [seq.property]; exact Nat.mod_lt i hsPos
      let seqCharOpt := seq.val[i % sLength]'hmod
      if barcodeCharOpt = seqCharOpt then pure (ForInStep.yield (none, seq))
      else if seqCharOpt.isNone = true then
        pure (ForInStep.yield (none, ⟨seq.val.set (i % sLength) barcodeCharOpt, by simp [seq.property]⟩))
      else if barcodeCharOpt.isNone = true then pure (ForInStep.yield (none, seq))
      else pure (ForInStep.done (some barcode.length, seq)))
  dsimp only [Id.run] at hstep
  rw [hrew]
  rcases hstep with ⟨hnone, hinv_end⟩ | ⟨hsome, hno⟩
  · left
    rw [hnone]
    rw [show sLength + (barcode.length - sLength) = barcode.length by omega] at hinv_end
    exact ⟨rfl, sequence_of_seqInv_end barcode sLength hsPos hinv_end⟩
  · right
    rw [hsome]
    exact ⟨rfl, hno⟩

private theorem solveBarcode_correct (barcode : List (Option Char)) :
    minimumForBarcode barcode (solveBarcode barcode) := by
  by_cases hne : barcode = []
  · subst hne
    have hval : solveBarcode [] = 1 := by
      simp [solveBarcode, List.range']
    rw [hval]
    refine ⟨['a'], by unfold sequenceWorksForBarcode; decide, rfl, fun s hs => ?_⟩
    exact ((sequenceWorksForBarcode_iff s []).mp hs).1
  have hpos : 0 < barcode.length := List.length_pos_of_ne_nil hne
  unfold solveBarcode
  dsimp only
  set results := (List.range' 1 barcode.length).attach.map fun ⟨sLength, hsLen⟩ =>
    checkLength barcode sLength hsLen
  change minimumForBarcode barcode (results.min?.getD 1)
  have hresults_ne : results ≠ [] := by
    simp only [results, ne_eq, List.map_eq_nil_iff, List.attach_eq_nil_iff]
    cases h : barcode.length with
    | zero => omega
    | succ k => simp [List.range']
  obtain ⟨m, hm⟩ : ∃ m, results.min? = some m := Option.ne_none_iff_exists'.mp (by
    rw [ne_eq, List.min?_eq_none_iff]; exact hresults_ne)
  rw [hm, Option.getD_some]
  obtain ⟨hm_mem, hm_le⟩ := List.min?_eq_some_iff.mp hm
  have hm_exists : ∃ s : List Char, s.length = m ∧ sequenceWorksForBarcode s barcode := by
    simp only [results, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hm_mem
    obtain ⟨sLength, hsLen, rfl⟩ := hm_mem
    rcases checkLength_spec barcode sLength hsLen with ⟨heq, hex⟩ | ⟨heq, _⟩
    · rw [heq]; exact hex
    · rw [heq]; exact exists_sequence_full barcode hne
  obtain ⟨correctSeq, hlen_eq, hworks⟩ := hm_exists
  refine ⟨correctSeq, hworks, hlen_eq.symm, ?_⟩
  intro possible hpos_works
  have hpos_len : 0 < possible.length := ((sequenceWorksForBarcode_iff possible barcode).mp hpos_works).1
  by_cases hle : possible.length ≤ barcode.length
  · have hmem_r : possible.length ∈ List.range' 1 barcode.length := by
      rw [List.mem_range'_1]; omega
    have hcheck_mem : checkLength barcode possible.length hmem_r ∈ results := by
      simp only [results, List.mem_map, List.mem_attach, true_and, Subtype.exists]
      exact ⟨possible.length, hmem_r, rfl⟩
    have hcheck_eq : checkLength barcode possible.length hmem_r = possible.length := by
      rcases checkLength_spec barcode possible.length hmem_r with ⟨heq, _⟩ | ⟨_, hno⟩
      · exact heq
      · exact False.elim (hno ⟨possible, rfl, hpos_works⟩)
    rw [← hcheck_eq]
    exact hm_le _ hcheck_mem
  · have hmem_full : barcode.length ∈ List.range' 1 barcode.length := by
      rw [List.mem_range'_1]; omega
    have hcheck_mem : checkLength barcode barcode.length hmem_full ∈ results := by
      simp only [results, List.mem_map, List.mem_attach, true_and, Subtype.exists]
      exact ⟨barcode.length, hmem_full, rfl⟩
    have hcheck_eq : checkLength barcode barcode.length hmem_full = barcode.length := by
      rcases checkLength_spec barcode barcode.length hmem_full with ⟨heq, _⟩ | ⟨heq, _⟩
      · exact heq
      · exact heq
    have hm_le_full : m ≤ barcode.length := hcheck_eq ▸ hm_le _ hcheck_mem
    omega

theorem part1_correct : ∀ xs, (∀ b ∈ xs, b ≠ []) → specPart1 xs (solvePart1 xs) := by
  intro xs _
  refine ⟨xs.map solveBarcode, rfl, ?_⟩
  rw [List.forall₂_map_right_iff]
  exact List.forall₂_same.mpr (fun b _ => solveBarcode_correct b)

theorem part2_correct : ∀ xs, (∀ b ∈ xs, b ≠ []) → specPart2 xs (solvePart2 xs) := by
  intro xs _
  refine ⟨[solveBarcode xs.flatten], by simp [solvePart2], ?_⟩
  exact List.Forall₂.cons (solveBarcode_correct xs.flatten) List.Forall₂.nil

/-! ### Part 1 Sample Proof (via Spec Uniqueness) -/

private theorem minimumForBarcode_unique {barcode : List (Option Char)} {r1 r2 : Nat}
    (h1 : minimumForBarcode barcode r1) (h2 : minimumForBarcode barcode r2) : r1 = r2 := by
  obtain ⟨s1, hw1, rfl, hmin1⟩ := h1
  obtain ⟨s2, hw2, rfl, hmin2⟩ := h2
  exact Nat.le_antisymm (hmin1 s2 hw2) (hmin2 s1 hw1)

private theorem forall₂_minimumForBarcode_unique {bs : List (List (Option Char))} {rs1 rs2 : List Nat}
    (h1 : List.Forall₂ minimumForBarcode bs rs1) (h2 : List.Forall₂ minimumForBarcode bs rs2) :
    rs1 = rs2 := by
  induction h1 generalizing rs2 with
  | nil => cases h2; rfl
  | cons hb1 _ ih =>
    cases h2 with
    | cons hb2 hrest2 => rw [minimumForBarcode_unique hb1 hb2, ih hrest2]

private theorem specPart1_unique {barcodes : List (List (Option Char))} {r1 r2 : Nat}
    (h1 : specPart1 barcodes r1) (h2 : specPart1 barcodes r2) : r1 = r2 := by
  obtain ⟨rs1, rfl, hf1⟩ := h1
  obtain ⟨rs2, rfl, hf2⟩ := h2
  rw [forall₂_minimumForBarcode_unique hf1 hf2]

private theorem list_dropWhile_eq_of_append {α : Type} (p : α → Bool)
    {a b w d : List α} (happ : a ++ b = w ++ d)
    (ha : a.all p = true) (hw : w.all p = true)
    (hb : Option.any p b.head? = false) (hd : Option.any p d.head? = false) :
    b = d := by
  have hdrop : ∀ {x y : List α}, x.all p = true → Option.any p y.head? = false →
      (x ++ y).dropWhile p = y := by
    intro x y hx hy
    induction x with
    | nil =>
      cases y with
      | nil => simp
      | cons c cs =>
        simp only [List.head?_cons, Option.any_some] at hy
        simp [hy]
    | cons c cs ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hx
      simp [hx.1, ih hx.2]
  calc
    b = (a ++ b).dropWhile p := (hdrop ha hb).symm
    _ = (w ++ d).dropWhile p := by rw [happ]
    _ = d := hdrop hw hd

private theorem toList_eq_of_append_eq {t u w d : String} (h : t ++ u = w ++ d) :
    t.toList ++ u.toList = w.toList ++ d.toList := by
  have := congrArg String.toList h
  simpa only [String.toList_append] using this

private theorem trimAscii_toString_eq (s w d : String)
    (hs : s = w ++ d)
    (hw : w.toList.all Char.isWhitespace = true)
    (hd_head : Option.any Char.isWhitespace d.toList.head? = false)
    (hd_end : Option.any Char.isWhitespace d.toList.getLast? = false) :
    s.trimAscii.toString = d := by
  have hdrop : (s.toSlice.dropWhile Char.isWhitespace).copy = d := by
    have hsplit : (s.toSlice.takeWhile Char.isWhitespace).copy ++
        (s.toSlice.dropWhile Char.isWhitespace).copy = w ++ d := by
      have h := String.Slice.takeWhile_append_dropWhile
        (pat := Char.isWhitespace) (s := s.toSlice)
      rw [String.copy_toSlice] at h
      exact h.trans hs
    have ha : (s.toSlice.takeWhile Char.isWhitespace).copy.toList.all Char.isWhitespace = true := by
      rw [← String.Slice.all_bool_eq]
      exact String.Slice.all_takeWhile
    have hb : Option.any Char.isWhitespace (s.toSlice.dropWhile Char.isWhitespace).copy.toList.head? = false := by
      rw [← String.Slice.startsWith_bool_eq_head?]
      exact String.Slice.startsWith_dropWhile
    exact String.toList_injective
      (list_dropWhile_eq_of_append Char.isWhitespace (toList_eq_of_append_eq hsplit) ha hw hb hd_head)
  change ((s.toSlice.dropWhile Char.isWhitespace).dropEndWhile Char.isWhitespace).copy = d
  rw [← String.Slice.dropEndWhile_copy, hdrop, String.dropEndWhile_eq_dropEndWhile_toSlice]
  have hend : d.toSlice.endsWith Char.isWhitespace = false := by
    rw [String.Slice.endsWith_bool_eq_getLast?, String.copy_toSlice]
    exact hd_end
  rw [String.Slice.dropEndWhile_eq_self hend, String.copy_toSlice]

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

private theorem splitOnAux_eq_of_step {fuel s sep b i j r} :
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
        · simp only [h3, ↓reduceIte]
          exact ih
        · simp only [h3]
          exact ih
      · simp only [h2]
        exact ih

private theorem splitOnAux_step_inr {fuel s sep b i j r out}
    (h : stepSplitOnAux fuel s sep b i j r = Sum.inr out) :
    String.splitOnAux s sep b i j r = out := by
  have hm := splitOnAux_eq_of_step (fuel := fuel) (s := s) (sep := sep) (b := b) (i := i) (j := j) (r := r)
  rw [h] at hm
  exact hm

private def sampleBarcodes1 : List (List (Option Char)) :=
  [ [some 'r', some 'g', some 'b', some 'r', some 'g', some 'b', some 'r', some 'g', some 'b', some 'r'],
    [none, some 'r', some 'v'],
    [some 'o', none, none, some 'v', none, none, none, some 'y'],
    [none, none, some 'b', some 'g', none, some 'v', none, none],
    [none, none, some 'b', none, none, none, none, none],
    [none, none, none] ]

set_option maxRecDepth 2000 in
private theorem splitOn_sampleInputPart1 :
    sampleInputPart1.splitOn "\n" =
      ["rgbrgbrgbr", "   ?rv", "   o??v???y", "   ??bg?v??", "   ??b?????", "   ???"] := by
  unfold sampleInputPart1 String.splitOn
  simp only [show ("\n" == "") = false by decide, Bool.false_eq_true, ↓reduceIte]
  exact splitOnAux_step_inr (fuel := 100) (by decide)

private theorem parse_sampleInputPart1 : parse sampleInputPart1 = sampleBarcodes1 := by
  unfold parse sampleBarcodes1
  rw [splitOn_sampleInputPart1]
  have h1 : ("rgbrgbrgbr").trimAscii.toString = "rgbrgbrgbr" :=
    trimAscii_toString_eq "rgbrgbrgbr" "" "rgbrgbrgbr" (by decide) (by decide) (by decide) (by decide)
  have h2 : ("   ?rv").trimAscii.toString = "?rv" :=
    trimAscii_toString_eq "   ?rv" "   " "?rv" (by decide) (by decide) (by decide) (by decide)
  have h3 : ("   o??v???y").trimAscii.toString = "o??v???y" :=
    trimAscii_toString_eq "   o??v???y" "   " "o??v???y" (by decide) (by decide) (by decide) (by decide)
  have h4 : ("   ??bg?v??").trimAscii.toString = "??bg?v??" :=
    trimAscii_toString_eq "   ??bg?v??" "   " "??bg?v??" (by decide) (by decide) (by decide) (by decide)
  have h5 : ("   ??b?????").trimAscii.toString = "??b?????" :=
    trimAscii_toString_eq "   ??b?????" "   " "??b?????" (by decide) (by decide) (by decide) (by decide)
  have h6 : ("   ???").trimAscii.toString = "???" :=
    trimAscii_toString_eq "   ???" "   " "???" (by decide) (by decide) (by decide) (by decide)
  simp only [List.filterMap_cons, List.filterMap_nil, h1, h2, h3, h4, h5, h6]
  decide

theorem part1_sample : solvePart1 (parse sampleInputPart1) = 16 := by
  rw [parse_sampleInputPart1]
  have hspec_actual := part1_correct sampleBarcodes1 (by decide)
  have hspec_expected : specPart1 sampleBarcodes1 16 := by
    refine ⟨[3, 2, 5, 4, 1, 1], rfl, ?_⟩
    unfold sampleBarcodes1
    refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_
      (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil)))))
    · -- rgbrgbrgbr -> 3
      refine ⟨['r', 'g', 'b'], by unfold sequenceWorksForBarcode; decide, rfl, fun s hs => ?_⟩
      have hpos := ((sequenceWorksForBarcode_iff s _).mp hs).1
      by_contra hlt
      have hcases : s.length = 1 ∨ s.length = 2 := by omega
      rcases hcases with h | h
      · exact no_sequence_of_conflict _ 1 1 0 (by decide) (by decide) 'r' 'g' (by decide) rfl rfl (by decide) ⟨s, h, hs⟩
      · exact no_sequence_of_conflict _ 2 2 0 (by decide) (by decide) 'r' 'b' (by decide) rfl rfl (by decide) ⟨s, h, hs⟩
    · -- ?rv -> 2
      refine ⟨['v', 'r'], by unfold sequenceWorksForBarcode; decide, rfl, fun s hs => ?_⟩
      have hpos := ((sequenceWorksForBarcode_iff s _).mp hs).1
      by_contra hlt
      have h : s.length = 1 := by omega
      exact no_sequence_of_conflict _ 1 2 1 (by decide) (by decide) 'r' 'v' (by decide) rfl rfl (by decide) ⟨s, h, hs⟩
    · -- o??v???y -> 5
      refine ⟨['o', 'a', 'y', 'v', 'a'], by unfold sequenceWorksForBarcode; decide, rfl, fun s hs => ?_⟩
      have hpos := ((sequenceWorksForBarcode_iff s _).mp hs).1
      by_contra hlt
      have hcases : s.length = 1 ∨ s.length = 2 ∨ s.length = 3 ∨ s.length = 4 := by omega
      rcases hcases with h | h | h | h
      · exact no_sequence_of_conflict _ 1 3 0 (by decide) (by decide) 'o' 'v' (by decide) rfl rfl (by decide) ⟨s, h, hs⟩
      · exact no_sequence_of_conflict _ 2 7 3 (by decide) (by decide) 'v' 'y' (by decide) rfl rfl (by decide) ⟨s, h, hs⟩
      · exact no_sequence_of_conflict _ 3 3 0 (by decide) (by decide) 'o' 'v' (by decide) rfl rfl (by decide) ⟨s, h, hs⟩
      · exact no_sequence_of_conflict _ 4 7 3 (by decide) (by decide) 'v' 'y' (by decide) rfl rfl (by decide) ⟨s, h, hs⟩
    · -- ??bg?v?? -> 4
      refine ⟨['a', 'v', 'b', 'g'], by unfold sequenceWorksForBarcode; decide, rfl, fun s hs => ?_⟩
      have hpos := ((sequenceWorksForBarcode_iff s _).mp hs).1
      by_contra hlt
      have hcases : s.length = 1 ∨ s.length = 2 ∨ s.length = 3 := by omega
      rcases hcases with h | h | h
      · exact no_sequence_of_conflict _ 1 3 2 (by decide) (by decide) 'b' 'g' (by decide) rfl rfl (by decide) ⟨s, h, hs⟩
      · exact no_sequence_of_conflict _ 2 5 3 (by decide) (by decide) 'g' 'v' (by decide) rfl rfl (by decide) ⟨s, h, hs⟩
      · exact no_sequence_of_conflict _ 3 5 2 (by decide) (by decide) 'b' 'v' (by decide) rfl rfl (by decide) ⟨s, h, hs⟩
    · -- ??b????? -> 1
      refine ⟨['b'], by unfold sequenceWorksForBarcode; decide, rfl, fun s hs => ?_⟩
      have hpos := ((sequenceWorksForBarcode_iff s _).mp hs).1
      omega
    · -- ??? -> 1
      refine ⟨['a'], by unfold sequenceWorksForBarcode; decide, rfl, fun s hs => ?_⟩
      have hpos := ((sequenceWorksForBarcode_iff s _).mp hs).1
      omega
  exact specPart1_unique hspec_actual hspec_expected

/-! ### Part 2 Sample Proof (via Spec Uniqueness) -/

private def sampleFlat2 : List (Option Char) :=
  [ some 'r', some 'r', some 'o', none, none,
    none, some 'g',
    none, some 'g', none, none, none,
    none, none, some 'r', none, none, none, none, none,
    none, none, some 'g', none,
    none, none,
    some 'y', some 'y', none, some 'v', none, some 'o',
    none, none, none, some 'v',
    some 'b', none, some 'g', none, none,
    none, some 'y', none, none, some 'v', none, some 'o', some 'r',
    none, none, none, none, some 'r', none, some 'o',
    none, none,
    none, none, none, none, none,
    none, some 'r', none, none, some 'v', none, some 'r' ]

set_option maxRecDepth 4000 in
private theorem splitOn_sampleInputPart2 :
    sampleInputPart2.splitOn "\n" =
      ["rro??", "   ?g", "   ?g???", "   ??r?????", "   ??g?", "   ??",
       "   yy?v?o", "   ???v", "   b?g??", "   ?y??v?or", "   ????r?o",
       "   ??", "   ?????", "   ?r??v?r"] := by
  unfold sampleInputPart2 String.splitOn
  simp only [show ("\n" == "") = false by decide, Bool.false_eq_true, ↓reduceIte]
  exact splitOnAux_step_inr (fuel := 200) (by decide)

private theorem parse_sampleInputPart2_flatten :
    (parse sampleInputPart2).flatten = sampleFlat2 := by
  unfold parse sampleFlat2
  rw [splitOn_sampleInputPart2]
  have h1 : ("rro??").trimAscii.toString = "rro??" :=
    trimAscii_toString_eq "rro??" "" "rro??" (by decide) (by decide) (by decide) (by decide)
  have h2 : ("   ?g").trimAscii.toString = "?g" :=
    trimAscii_toString_eq "   ?g" "   " "?g" (by decide) (by decide) (by decide) (by decide)
  have h3 : ("   ?g???").trimAscii.toString = "?g???" :=
    trimAscii_toString_eq "   ?g???" "   " "?g???" (by decide) (by decide) (by decide) (by decide)
  have h4 : ("   ??r?????").trimAscii.toString = "??r?????" :=
    trimAscii_toString_eq "   ??r?????" "   " "??r?????" (by decide) (by decide) (by decide) (by decide)
  have h5 : ("   ??g?").trimAscii.toString = "??g?" :=
    trimAscii_toString_eq "   ??g?" "   " "??g?" (by decide) (by decide) (by decide) (by decide)
  have h6 : ("   ??").trimAscii.toString = "??" :=
    trimAscii_toString_eq "   ??" "   " "??" (by decide) (by decide) (by decide) (by decide)
  have h7 : ("   yy?v?o").trimAscii.toString = "yy?v?o" :=
    trimAscii_toString_eq "   yy?v?o" "   " "yy?v?o" (by decide) (by decide) (by decide) (by decide)
  have h8 : ("   ???v").trimAscii.toString = "???v" :=
    trimAscii_toString_eq "   ???v" "   " "???v" (by decide) (by decide) (by decide) (by decide)
  have h9 : ("   b?g??").trimAscii.toString = "b?g??" :=
    trimAscii_toString_eq "   b?g??" "   " "b?g??" (by decide) (by decide) (by decide) (by decide)
  have h10 : ("   ?y??v?or").trimAscii.toString = "?y??v?or" :=
    trimAscii_toString_eq "   ?y??v?or" "   " "?y??v?or" (by decide) (by decide) (by decide) (by decide)
  have h11 : ("   ????r?o").trimAscii.toString = "????r?o" :=
    trimAscii_toString_eq "   ????r?o" "   " "????r?o" (by decide) (by decide) (by decide) (by decide)
  have h12 : ("   ?????").trimAscii.toString = "?????" :=
    trimAscii_toString_eq "   ?????" "   " "?????" (by decide) (by decide) (by decide) (by decide)
  have h13 : ("   ?r??v?r").trimAscii.toString = "?r??v?r" :=
    trimAscii_toString_eq "   ?r??v?r" "   " "?r??v?r" (by decide) (by decide) (by decide) (by decide)
  simp only [List.filterMap_cons, List.filterMap_nil,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]
  decide

theorem part2_sample : solvePart2 (parse sampleInputPart2) = 16 := by
  unfold solvePart2
  rw [parse_sampleInputPart2_flatten]
  have hmin_actual := solveBarcode_correct sampleFlat2
  have hmin_expected : minimumForBarcode sampleFlat2 16 := by
    refine ⟨['r', 'r', 'o', 'v', 'b', 'r', 'g', 'o', 'g', 'a', 'y', 'y', 'a', 'v', 'r', 'o'],
      by unfold sequenceWorksForBarcode sampleFlat2; decide, rfl, fun s hs => ?_⟩
    have hpos := ((sequenceWorksForBarcode_iff s sampleFlat2).mp hs).1
    by_contra hlt
    have hcases :
        s.length = 1 ∨ s.length = 2 ∨ s.length = 3 ∨ s.length = 4 ∨ s.length = 5 ∨
        s.length = 6 ∨ s.length = 7 ∨ s.length = 8 ∨ s.length = 9 ∨ s.length = 10 ∨
        s.length = 11 ∨ s.length = 12 ∨ s.length = 13 ∨ s.length = 14 ∨ s.length = 15 := by omega
    rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact no_sequence_of_conflict sampleFlat2 1 2 0 (by decide) (by decide) 'r' 'o' (by decide) rfl rfl (by decide) ⟨s, h, hs⟩
    · exact no_sequence_of_conflict sampleFlat2 2 2 0 (by decide) (by decide) 'r' 'o' (by decide) rfl rfl (by decide) ⟨s, h, hs⟩
    · exact no_sequence_of_conflict sampleFlat2 3 6 0 (by decide) (by decide) 'r' 'g' (by decide) rfl rfl (by decide) ⟨s, h, hs⟩
    · exact no_sequence_of_conflict sampleFlat2 4 8 0 (by decide) (by decide) 'r' 'g' (by decide) rfl rfl (by decide) ⟨s, h, hs⟩
    · exact no_sequence_of_conflict sampleFlat2 5 35 0 (by decide) (by decide) 'r' 'v' (by decide) rfl rfl (by decide) ⟨s, h, hs⟩
    · exact no_sequence_of_conflict sampleFlat2 6 6 0 (by decide) (by decide) 'r' 'g' (by decide) rfl rfl (by decide) ⟨s, h, hs⟩
    · exact no_sequence_of_conflict sampleFlat2 7 35 0 (by decide) (by decide) 'r' 'v' (by decide) rfl rfl (by decide) ⟨s, h, hs⟩
    · exact no_sequence_of_conflict sampleFlat2 8 8 0 (by decide) (by decide) 'r' 'g' (by decide) rfl rfl (by decide) ⟨s, h, hs⟩
    · exact no_sequence_of_conflict sampleFlat2 9 27 0 (by decide) (by decide) 'r' 'y' (by decide) rfl rfl (by decide) ⟨s, h, hs⟩
    · exact no_sequence_of_conflict sampleFlat2 10 31 1 (by decide) (by decide) 'r' 'o' (by decide) rfl rfl (by decide) ⟨s, h, hs⟩
    · exact no_sequence_of_conflict sampleFlat2 11 22 0 (by decide) (by decide) 'r' 'g' (by decide) rfl rfl (by decide) ⟨s, h, hs⟩
    · exact no_sequence_of_conflict sampleFlat2 12 36 0 (by decide) (by decide) 'r' 'b' (by decide) rfl rfl (by decide) ⟨s, h, hs⟩
    · exact no_sequence_of_conflict sampleFlat2 13 26 0 (by decide) (by decide) 'r' 'y' (by decide) rfl rfl (by decide) ⟨s, h, hs⟩
    · exact no_sequence_of_conflict sampleFlat2 14 42 0 (by decide) (by decide) 'r' 'y' (by decide) rfl rfl (by decide) ⟨s, h, hs⟩
    · exact no_sequence_of_conflict sampleFlat2 15 45 0 (by decide) (by decide) 'r' 'v' (by decide) rfl rfl (by decide) ⟨s, h, hs⟩
  exact minimumForBarcode_unique hmin_actual hmin_expected

/-! ### Top-Level Correctness Bundle -/

theorem correctness : Correctness where
  part1_correct := Day04.part1_correct
  part2_correct := Day04.part2_correct
  part1_sample := Day04.part1_sample
  part2_sample := Day04.part2_sample

end AdventOfCode2026.Day04
