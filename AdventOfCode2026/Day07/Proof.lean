import Mathlib.Tactic
import Std.Data.String.ToNat
import Init.Data.String.Lemmas
import AdventOfCode2026.Day07.Solution

/-!
# Day 07 — Machine-Checked Proofs

Proves `Correctness` for Day 07 (both Part 1 and Part 2, and `part1_sample`)
using only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace AdventOfCode2026.Day07

/-! ## Section 1: Unified Specification & Basic Loop Lemmas -/

private def appearsIn (name : String) (instructions : List Instruction) : Prop :=
  ∃ instruction ∈ instructions, match instruction with
    | .fixed n _ _ => n = name
    | .relative n fn _ _ => n = name ∨ fn = name
    | .between n a b => n = name ∨ a = name ∨ b = name

private def specFor (instructions : List Instruction) (target : String) (result : Int × Int) : Prop :=
  ∃ solution : Std.HashMap String (Int × Int),
    (∀ name, name ∈ solution ↔ appearsIn name instructions) ∧
    (∀ instruction ∈ instructions, match instruction with
      | .fixed n x y => solution[n]! = ⟨x, y⟩
      | .relative n fn δx δy => solution[n]! = ⟨solution[fn]!.1 + δx, solution[fn]!.2 + δy⟩
      | .between n a b =>
          2 * solution[n]!.1 = solution[a]!.1 + solution[b]!.1 ∧
          2 * solution[n]!.2 = solution[a]!.2 + solution[b]!.2) ∧
    solution[target]? = some result

private lemma hm_getElem!_of_getElem?_eq_some {α β : Type} [BEq α] [Hashable α] [EquivBEq α]
    [LawfulHashable α] [Inhabited β] (m : Std.HashMap α β) (k : α) (v : β) (h : m[k]? = some v) :
    m[k]! = v := by
  have hm : k ∈ m := Std.HashMap.mem_iff_isSome_getElem?.mpr (by simp [h])
  rw [getElem!_pos m k hm]
  have hget : m[k]? = some (m[k]'hm) := Std.HashMap.getElem?_eq_some_getElem hm
  rw [hget] at h
  exact Option.some.inj h

private lemma forIn_list_id_eq_foldl {α β : Type} (l : List α) (init : β) (f : α → β → β) :
    (forIn (m := Id) l init (fun a b => pure (ForInStep.yield (f a b)))).run =
      l.foldl (fun b a => f a b) init := by
  induction l generalizing init with
  | nil => rfl
  | cons a as ih =>
    simp only [List.forIn_cons, List.foldl_cons, bind, pure, Id.run]
    exact ih (f a init)

private lemma forIn_array_id_eq_foldl {α β : Type} (arr : Array α) (init : β) (f : α → β → β) :
    (forIn (m := Id) arr init (fun a b => pure (ForInStep.yield (f a b)))).run =
      arr.toList.foldl (fun b a => f a b) init := by
  rw [← Array.forIn_toList]
  exact forIn_list_id_eq_foldl arr.toList init f

/-! ## Section 2: `collectNames` Specification -/

private def addNameStep (st : Array String × Std.HashMap String Nat) (s : String) :
    Array String × Std.HashMap String Nat :=
  if st.2.contains s then st
  else (st.1.push s, st.2.insert s st.1.size)

private def collectNamesStep (st : Array String × Std.HashMap String Nat) (inst : Instruction) :
    Array String × Std.HashMap String Nat :=
  match inst with
  | .fixed n _ _ => addNameStep st n
  | .relative n fn _ _ => addNameStep (addNameStep st n) fn
  | .between n a b => addNameStep (addNameStep (addNameStep st n) a) b

private lemma collectNames_eq_foldl (instructions : List Instruction) :
    collectNames instructions = instructions.foldl collectNamesStep (#[], ∅) := by
  unfold collectNames
  dsimp only [Id.run, bind, pure]
  have hf : ∀ (l : List Instruction) (st : Array String × Std.HashMap String Nat),
      forIn (m := Id) l st (fun inst st =>
        let addName := fun (names : Array String) (idx : Std.HashMap String Nat) (s : String) =>
          if idx.contains s = true then (names, idx) else (names.push s, idx.insert s names.size)
        match inst with
        | .fixed n _ _ => ForInStep.yield (addName st.1 st.2 n)
        | .relative n fn _ _ =>
          let p := addName st.1 st.2 n
          ForInStep.yield (addName p.1 p.2 fn)
        | .between n a b =>
          let p := addName st.1 st.2 n
          let q := addName p.1 p.2 a
          ForInStep.yield (addName q.1 q.2 b)) =
      l.foldl collectNamesStep st := by
    intro l
    induction l with
    | nil => intro st; rfl
    | cons inst ls ih =>
      intro st
      simp only [List.forIn_cons, List.foldl_cons, bind]
      cases inst <;> exact ih _
  exact hf instructions (#[], ∅)

private structure NameBijection (st : Array String × Std.HashMap String Nat) : Prop where
  mem_iff_lt : ∀ (s : String) (j : Nat), st.2[s]? = some j → j < st.1.size ∧ st.1[j]? = some s
  get_inv : ∀ (j : Nat) (hj : j < st.1.size), st.2[st.1[j]'hj]? = some j

private lemma addNameStep_inv (st : Array String × Std.HashMap String Nat)
    (h : NameBijection st) (s : String) :
    NameBijection (addNameStep st s) ∧
    (∀ t, t ∈ (addNameStep st s).2 ↔ t ∈ st.2 ∨ t = s) := by
  unfold addNameStep
  by_cases hc : st.2.contains s = true
  · simp only [hc, ↓reduceIte]
    refine ⟨h, fun t => ⟨Or.inl, ?_⟩⟩
    rintro (ht | rfl)
    · exact ht
    · exact Std.HashMap.contains_iff_mem.mp hc
  · have hcf : st.2.contains s = false := by cases h' : st.2.contains s <;> simp_all
    simp only [hcf, Bool.false_eq_true, ↓reduceIte]
    have hnot : s ∉ st.2 := fun hm => hc (Std.HashMap.contains_iff_mem.mpr hm)
    constructor
    · refine ⟨?_, ?_⟩
      · intro t j hget
        rw [Std.HashMap.getElem?_insert] at hget
        by_cases hst : s = t
        · subst hst
          simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hget
          subst hget
          exact ⟨by simp, by simp⟩
        · have hbeq : (s == t) = false := beq_false_of_ne hst
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hget
          obtain ⟨hjt, hget_arr⟩ := h.mem_iff_lt t j hget
          refine ⟨by simp; omega, ?_⟩
          rw [Array.getElem?_push_lt hjt]
          rw [Array.getElem?_eq_getElem hjt] at hget_arr
          exact hget_arr
      · intro j hj
        rw [Array.size_push] at hj
        by_cases hlt : j < st.1.size
        · rw [Array.getElem_push_lt hlt]
          have hne : s ≠ st.1[j]'hlt := by
            intro heq
            have hm := h.get_inv j hlt
            rw [← heq] at hm
            exact hnot (Std.HashMap.mem_iff_isSome_getElem?.mpr (by simp [hm]))
          rw [Std.HashMap.getElem?_insert]
          have hbeq : (s == st.1[j]'hlt) = false := beq_false_of_ne hne
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
          exact h.get_inv j hlt
        · have hjeq : j = st.1.size := by omega
          subst hjeq
          rw [Array.getElem_push_eq, Std.HashMap.getElem?_insert]
          simp
    · intro t
      rw [Std.HashMap.mem_insert]
      by_cases hst : s = t
      · subst hst; simp
      · have hbeq : (s == t) = false := beq_false_of_ne hst
        simp [hbeq, Ne.symm hst]

private lemma collectNames_spec (instructions : List Instruction) :
    let res := collectNames instructions
    NameBijection res ∧ ∀ s, s ∈ res.2 ↔ appearsIn s instructions := by
  rw [collectNames_eq_foldl]
  have hgen : ∀ (is : List Instruction) (st : Array String × Std.HashMap String Nat),
      NameBijection st →
      let res := is.foldl collectNamesStep st
      NameBijection res ∧ ∀ s, s ∈ res.2 ↔ s ∈ st.2 ∨ appearsIn s is := by
    intro is
    induction is with
    | nil =>
      intro st hst
      refine ⟨hst, fun s => ⟨Or.inl, fun h => h.elim id (fun ⟨_, hmem, _⟩ => absurd hmem (by simp))⟩⟩
    | cons inst is ih =>
      intro st hst
      simp only [List.foldl_cons]
      have hstep : NameBijection (collectNamesStep st inst) ∧
          ∀ s, s ∈ (collectNamesStep st inst).2 ↔ s ∈ st.2 ∨ match inst with
            | .fixed n _ _ => n = s
            | .relative n fn _ _ => n = s ∨ fn = s
            | .between n a b => n = s ∨ a = s ∨ b = s := by
        cases inst with
        | fixed n x y =>
          have h1 := addNameStep_inv st hst n
          exact ⟨h1.1, fun s => by dsimp only [collectNamesStep]; rw [h1.2]; exact ⟨fun h => h.elim Or.inl (fun e => Or.inr e.symm), fun h => h.elim Or.inl (fun e => Or.inr e.symm)⟩⟩
        | relative n fn dx dy =>
          have h1 := addNameStep_inv st hst n
          have h2 := addNameStep_inv _ h1.1 fn
          refine ⟨h2.1, fun s => ?_⟩
          dsimp only [collectNamesStep]; rw [h2.2, h1.2]
          constructor
          · rintro ((hs | rfl) | rfl)
            · exact Or.inl hs
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
          · rintro (hs | rfl | rfl)
            · exact Or.inl (Or.inl hs)
            · exact Or.inl (Or.inr rfl)
            · exact Or.inr rfl
        | between n a b =>
          have h1 := addNameStep_inv st hst n
          have h2 := addNameStep_inv _ h1.1 a
          have h3 := addNameStep_inv _ h2.1 b
          refine ⟨h3.1, fun s => ?_⟩
          dsimp only [collectNamesStep]; rw [h3.2, h2.2, h1.2]
          constructor
          · rintro (((hs | rfl) | rfl) | rfl)
            · exact Or.inl hs
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr rfl))
          · rintro (hs | rfl | rfl | rfl)
            · exact Or.inl (Or.inl (Or.inl hs))
            · exact Or.inl (Or.inl (Or.inr rfl))
            · exact Or.inl (Or.inr rfl)
            · exact Or.inr rfl
      have hrec := ih (collectNamesStep st inst) hstep.1
      refine ⟨hrec.1, fun s => ?_⟩
      rw [hrec.2, hstep.2]
      constructor
      · rintro ((hs | hinst) | ⟨i, hi, hmatch⟩)
        · exact Or.inl hs
        · exact Or.inr ⟨inst, List.mem_cons_self, hinst⟩
        · exact Or.inr ⟨i, List.mem_cons_of_mem inst hi, hmatch⟩
      · rintro (hs | ⟨i, hi, hmatch⟩)
        · exact Or.inl (Or.inl hs)
        · rcases List.mem_cons.mp hi with rfl | hi'
          · exact Or.inl (Or.inr hmatch)
          · exact Or.inr ⟨i, hi', hmatch⟩
  have h0 : NameBijection (#[], (∅ : Std.HashMap String Nat)) :=
    ⟨fun _ _ h => by simp at h, fun _ hj => by simp at hj⟩
  have h := hgen instructions (#[], ∅) h0
  exact ⟨h.1, fun s => by rw [h.2]; simp⟩

/-! ## Section 3: `buildMatrix` Specification & Rational Uniqueness -/

private lemma sum_fin_ite_eq {n : Nat} (k : Nat) (hk : k < n) (c : Rat) (v : Fin n → Rat) :
    (∑ j : Fin n, (if j.val == k then c else (0 : Rat)) * v j) = c * v ⟨k, hk⟩ := by
  rw [Finset.sum_eq_single ⟨k, hk⟩]
  · simp
  · intro j _ hne
    have hne' : j.val ≠ k := fun h => hne (Fin.ext h)
    simp [beq_false_of_ne hne']
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma buildMatrix_row_fixed (instArr : Array Instruction) (idx : Std.HashMap String Nat) (n : Nat)
    (v : Fin n → Rat) (i : Fin instArr.size) (name : String) (x y : Int)
    (hinst : instArr[i.val]'i.isLt = .fixed name x y)
    (hn : idx.getD name n < n) :
    let M := buildMatrix instArr idx n
    (∑ j : Fin n, M i ⟨j.val, by omega⟩ * v j) = v ⟨idx.getD name n, hn⟩ ∧
    M i ⟨n, by omega⟩ = (x : Rat) ∧ M i ⟨n + 1, by omega⟩ = (y : Rat) := by
  dsimp only [buildMatrix, Matrix.of_apply]
  rw [hinst]
  refine ⟨?_, by simp, by simp⟩
  have : ∀ j : Fin n, (if j.val < n then if j.val == idx.getD name n then (1 : Rat) else 0
      else if j.val == n then (x : Rat) else (y : Rat)) * v j =
      (if j.val == idx.getD name n then (1 : Rat) else 0) * v j := fun j => by simp [j.isLt]
  simp_rw [this]
  rw [sum_fin_ite_eq _ hn 1 v, one_mul]

private lemma buildMatrix_row_relative (instArr : Array Instruction) (idx : Std.HashMap String Nat) (n : Nat)
    (v : Fin n → Rat) (i : Fin instArr.size) (name fromName : String) (dx dy : Int)
    (hinst : instArr[i.val]'i.isLt = .relative name fromName dx dy)
    (hn : idx.getD name n < n) (hfn : idx.getD fromName n < n) :
    let M := buildMatrix instArr idx n
    (∑ j : Fin n, M i ⟨j.val, by omega⟩ * v j) = v ⟨idx.getD name n, hn⟩ - v ⟨idx.getD fromName n, hfn⟩ ∧
    M i ⟨n, by omega⟩ = (dx : Rat) ∧ M i ⟨n + 1, by omega⟩ = (dy : Rat) := by
  dsimp only [buildMatrix, Matrix.of_apply]
  rw [hinst]
  refine ⟨?_, by simp, by simp⟩
  have : ∀ j : Fin n, (if j.val < n then
        (if j.val == idx.getD name n then (1 : Rat) else 0) +
        (if j.val == idx.getD fromName n then (-1 : Rat) else 0)
      else if j.val == n then (dx : Rat) else (dy : Rat)) * v j =
      (if j.val == idx.getD name n then (1 : Rat) else 0) * v j +
      (if j.val == idx.getD fromName n then (-1 : Rat) else 0) * v j := fun j => by
    simp [j.isLt, add_mul]
  simp_rw [this]
  rw [Finset.sum_add_distrib, sum_fin_ite_eq _ hn 1 v, sum_fin_ite_eq _ hfn (-1) v]
  ring

private lemma buildMatrix_row_between (instArr : Array Instruction) (idx : Std.HashMap String Nat) (n : Nat)
    (v : Fin n → Rat) (i : Fin instArr.size) (name a b : String)
    (hinst : instArr[i.val]'i.isLt = .between name a b)
    (hn : idx.getD name n < n) (ha : idx.getD a n < n) (hb : idx.getD b n < n) :
    let M := buildMatrix instArr idx n
    (∑ j : Fin n, M i ⟨j.val, by omega⟩ * v j) =
      2 * v ⟨idx.getD name n, hn⟩ - v ⟨idx.getD a n, ha⟩ - v ⟨idx.getD b n, hb⟩ ∧
    M i ⟨n, by omega⟩ = 0 ∧ M i ⟨n + 1, by omega⟩ = 0 := by
  dsimp only [buildMatrix, Matrix.of_apply]
  rw [hinst]
  refine ⟨?_, by simp, by simp⟩
  have : ∀ j : Fin n, (if j.val < n then
        (if j.val == idx.getD name n then (2 : Rat) else 0) +
        (if j.val == idx.getD a n then (-1 : Rat) else 0) +
        (if j.val == idx.getD b n then (-1 : Rat) else 0)
      else (0 : Rat)) * v j =
      ((if j.val == idx.getD name n then (2 : Rat) else 0) * v j +
       (if j.val == idx.getD a n then (-1 : Rat) else 0) * v j) +
      (if j.val == idx.getD b n then (-1 : Rat) else 0) * v j := fun j => by
    simp [j.isLt, add_mul]
  simp_rw [this]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
      sum_fin_ite_eq _ hn 2 v, sum_fin_ite_eq _ ha (-1) v, sum_fin_ite_eq _ hb (-1) v]
  ring

private lemma buildMatrix_sat (instructions : List Instruction) (target : String) (r : Int × Int)
    (hspec : specFor instructions target r) :
    let (names, idx) := collectNames instructions
    let n := names.size
    let instArr := instructions.toArray
    let M := buildMatrix instArr idx n
    ∃ (sIdx : Nat) (hs : sIdx < n) (vx vy : Fin n → Rat),
      idx[target]? = some sIdx ∧
      vx ⟨sIdx, hs⟩ = (r.1 : Rat) ∧
      vy ⟨sIdx, hs⟩ = (r.2 : Rat) ∧
      (∀ i : Fin instArr.size, (∑ j : Fin n, M i ⟨j.val, by omega⟩ * vx j) = M i ⟨n, by omega⟩) ∧
      (∀ i : Fin instArr.size, (∑ j : Fin n, M i ⟨j.val, by omega⟩ * vy j) = M i ⟨n + 1, by omega⟩) := by
  have hcn := collectNames_spec instructions
  rcases hcol : collectNames instructions with ⟨names, idx⟩
  rw [hcol] at hcn
  rcases hcn with ⟨hbij, hmem_iff⟩
  rcases hspec with ⟨solution, hsol_mem, hsol_eq, hsol_target⟩
  have ht_mem : target ∈ solution := Std.HashMap.mem_iff_isSome_getElem?.mpr (by simp [hsol_target])
  have ht_idx_mem : target ∈ idx := (hmem_iff target).mpr ((hsol_mem target).mp ht_mem)
  obtain ⟨sIdx, hsIdx⟩ := Option.isSome_iff_exists.mp (Std.HashMap.mem_iff_isSome_getElem?.mp ht_idx_mem)
  obtain ⟨hs_lt, hnames_s⟩ := hbij.mem_iff_lt target sIdx hsIdx
  let vx : Fin names.size → Rat := fun j => ((solution[names[j.val]'j.isLt]!).1 : Rat)
  let vy : Fin names.size → Rat := fun j => ((solution[names[j.val]'j.isLt]!).2 : Rat)
  have hidx_getD : ∀ s, appearsIn s instructions.toArray.toList → ∃ j < names.size, idx.getD s names.size = j := by
    intro s hs
    rw [List.toList_toArray] at hs
    have hsm : s ∈ idx := (hmem_iff s).mpr hs
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp (Std.HashMap.mem_iff_isSome_getElem?.mp hsm)
    obtain ⟨hj_lt, _⟩ := hbij.mem_iff_lt s j hj
    exact ⟨j, hj_lt, by rw [Std.HashMap.getD_eq_getD_getElem?, hj]; rfl⟩
  have hval_at : ∀ s (hs : idx.getD s names.size < names.size),
      appearsIn s instructions →
      names[idx.getD s names.size]'hs = s := by
    intro s hs happ
    have hsm : s ∈ idx := (hmem_iff s).mpr happ
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp (Std.HashMap.mem_iff_isSome_getElem?.mp hsm)
    have hgd : idx.getD s names.size = j := by rw [Std.HashMap.getD_eq_getD_getElem?, hj]; rfl
    obtain ⟨hj_lt, hnames_j⟩ := hbij.mem_iff_lt s j hj
    have hget : names[j]? = some (names[j]'hj_lt) := Array.getElem?_eq_getElem hj_lt
    rw [hget] at hnames_j
    have heq := Option.some.inj hnames_j
    simp only [hgd, heq]
  have hnames_s_eq : names[sIdx]'hs_lt = target := by
    have hget : names[sIdx]? = some (names[sIdx]'hs_lt) := Array.getElem?_eq_getElem hs_lt
    rw [hget] at hnames_s
    exact Option.some.inj hnames_s
  have hsol_t_bang : solution[target]! = r :=
    hm_getElem!_of_getElem?_eq_some solution target r hsol_target
  refine ⟨sIdx, hs_lt, vx, vy, hsIdx, ?_, ?_, ?_, ?_⟩
  · dsimp only [vx]; rw [hnames_s_eq, hsol_t_bang]
  · dsimp only [vy]; rw [hnames_s_eq, hsol_t_bang]
  · intro i
    have hmem_i : instructions.toArray[i.val]'i.isLt ∈ instructions := by
      simp
    have hsi := hsol_eq _ hmem_i
    cases hinst : instructions.toArray[i.val]'i.isLt with
    | fixed name x y =>
      rw [hinst] at hsi
      have hn : idx.getD name names.size < names.size := by
        obtain ⟨j, hj, heq⟩ := hidx_getD name (by rw [List.toList_toArray]; exact ⟨_, hmem_i, by rw [hinst]⟩); omega
      have heval := buildMatrix_row_fixed instructions.toArray idx names.size vx i name x y hinst hn
      rw [heval.1, heval.2.1]
      dsimp only [vx]
      rw [hval_at name hn ⟨_, hmem_i, by rw [hinst]⟩, hsi]
    | relative name fromName dx dy =>
      rw [hinst] at hsi
      have hn : idx.getD name names.size < names.size := by
        obtain ⟨j, hj, heq⟩ := hidx_getD name (by rw [List.toList_toArray]; exact ⟨_, hmem_i, by rw [hinst]; exact Or.inl rfl⟩); omega
      have hfn : idx.getD fromName names.size < names.size := by
        obtain ⟨j, hj, heq⟩ := hidx_getD fromName (by rw [List.toList_toArray]; exact ⟨_, hmem_i, by rw [hinst]; exact Or.inr rfl⟩); omega
      have heval := buildMatrix_row_relative instructions.toArray idx names.size vx i name fromName dx dy hinst hn hfn
      rw [heval.1, heval.2.1]
      dsimp only [vx]
      rw [hval_at name hn ⟨_, hmem_i, by rw [hinst]; exact Or.inl rfl⟩,
          hval_at fromName hfn ⟨_, hmem_i, by rw [hinst]; exact Or.inr rfl⟩, hsi]
      push_cast; ring
    | between name a b =>
      rw [hinst] at hsi
      have hn : idx.getD name names.size < names.size := by
        obtain ⟨j, hj, heq⟩ := hidx_getD name (by rw [List.toList_toArray]; exact ⟨_, hmem_i, by rw [hinst]; exact Or.inl rfl⟩); omega
      have ha : idx.getD a names.size < names.size := by
        obtain ⟨j, hj, heq⟩ := hidx_getD a (by rw [List.toList_toArray]; exact ⟨_, hmem_i, by rw [hinst]; exact Or.inr (Or.inl rfl)⟩); omega
      have hb : idx.getD b names.size < names.size := by
        obtain ⟨j, hj, heq⟩ := hidx_getD b (by rw [List.toList_toArray]; exact ⟨_, hmem_i, by rw [hinst]; exact Or.inr (Or.inr rfl)⟩); omega
      have heval := buildMatrix_row_between instructions.toArray idx names.size vx i name a b hinst hn ha hb
      rw [heval.1, heval.2.1]
      dsimp only [vx]
      rw [hval_at name hn ⟨_, hmem_i, by rw [hinst]; exact Or.inl rfl⟩,
          hval_at a ha ⟨_, hmem_i, by rw [hinst]; exact Or.inr (Or.inl rfl)⟩,
          hval_at b hb ⟨_, hmem_i, by rw [hinst]; exact Or.inr (Or.inr rfl)⟩]
      have hx : (2 * solution[name]!.1 : Int) = solution[a]!.1 + solution[b]!.1 := hsi.1
      have hx' : ((2 * solution[name]!.1 : Int) : Rat) = ((solution[a]!.1 + solution[b]!.1 : Int) : Rat) := by
        exact_mod_cast hx
      push_cast at hx'
      linarith
  · intro i
    have hmem_i : instructions.toArray[i.val]'i.isLt ∈ instructions := by
      simp
    have hsi := hsol_eq _ hmem_i
    cases hinst : instructions.toArray[i.val]'i.isLt with
    | fixed name x y =>
      rw [hinst] at hsi
      have hn : idx.getD name names.size < names.size := by
        obtain ⟨j, hj, heq⟩ := hidx_getD name (by rw [List.toList_toArray]; exact ⟨_, hmem_i, by rw [hinst]⟩); omega
      have heval := buildMatrix_row_fixed instructions.toArray idx names.size vy i name x y hinst hn
      rw [heval.1, heval.2.2]
      dsimp only [vy]
      rw [hval_at name hn ⟨_, hmem_i, by rw [hinst]⟩, hsi]
    | relative name fromName dx dy =>
      rw [hinst] at hsi
      have hn : idx.getD name names.size < names.size := by
        obtain ⟨j, hj, heq⟩ := hidx_getD name (by rw [List.toList_toArray]; exact ⟨_, hmem_i, by rw [hinst]; exact Or.inl rfl⟩); omega
      have hfn : idx.getD fromName names.size < names.size := by
        obtain ⟨j, hj, heq⟩ := hidx_getD fromName (by rw [List.toList_toArray]; exact ⟨_, hmem_i, by rw [hinst]; exact Or.inr rfl⟩); omega
      have heval := buildMatrix_row_relative instructions.toArray idx names.size vy i name fromName dx dy hinst hn hfn
      rw [heval.1, heval.2.2]
      dsimp only [vy]
      rw [hval_at name hn ⟨_, hmem_i, by rw [hinst]; exact Or.inl rfl⟩,
          hval_at fromName hfn ⟨_, hmem_i, by rw [hinst]; exact Or.inr rfl⟩, hsi]
      push_cast; ring
    | between name a b =>
      rw [hinst] at hsi
      have hn : idx.getD name names.size < names.size := by
        obtain ⟨j, hj, heq⟩ := hidx_getD name (by rw [List.toList_toArray]; exact ⟨_, hmem_i, by rw [hinst]; exact Or.inl rfl⟩); omega
      have ha : idx.getD a names.size < names.size := by
        obtain ⟨j, hj, heq⟩ := hidx_getD a (by rw [List.toList_toArray]; exact ⟨_, hmem_i, by rw [hinst]; exact Or.inr (Or.inl rfl)⟩); omega
      have hb : idx.getD b names.size < names.size := by
        obtain ⟨j, hj, heq⟩ := hidx_getD b (by rw [List.toList_toArray]; exact ⟨_, hmem_i, by rw [hinst]; exact Or.inr (Or.inr rfl)⟩); omega
      have heval := buildMatrix_row_between instructions.toArray idx names.size vy i name a b hinst hn ha hb
      rw [heval.1, heval.2.2]
      dsimp only [vy]
      rw [hval_at name hn ⟨_, hmem_i, by rw [hinst]; exact Or.inl rfl⟩,
          hval_at a ha ⟨_, hmem_i, by rw [hinst]; exact Or.inr (Or.inl rfl)⟩,
          hval_at b hb ⟨_, hmem_i, by rw [hinst]; exact Or.inr (Or.inr rfl)⟩]
      have hy : (2 * solution[name]!.2 : Int) = solution[a]!.2 + solution[b]!.2 := hsi.2
      have hy' : ((2 * solution[name]!.2 : Int) : Rat) = ((solution[a]!.2 + solution[b]!.2 : Int) : Rat) := by
        exact_mod_cast hy
      push_cast at hy'
      linarith

private lemma unique_hom_zero (instructions : List Instruction) (target : String)
    (huniq : ∃! r, specFor instructions target r) :
    let (names, idx) := collectNames instructions
    let n := names.size
    let instArr := instructions.toArray
    let M := buildMatrix instArr idx n
    ∀ (sIdx : Nat) (hs : sIdx < n), idx[target]? = some sIdx →
    ∀ (d : Fin n → Rat),
      (∀ i : Fin instArr.size, (∑ j : Fin n, M i ⟨j.val, by omega⟩ * d j) = 0) →
      d ⟨sIdx, hs⟩ = 0 := by
  have hcn := collectNames_spec instructions
  rcases hcol : collectNames instructions with ⟨names, idx⟩
  rw [hcol] at hcn
  rcases hcn with ⟨hbij, hmem_iff⟩
  rcases huniq with ⟨r, hspec, huniq_r⟩
  rcases hspec with ⟨solution, hsol_mem, hsol_eq, hsol_target⟩
  intro sIdx hs hsIdx d hhom
  -- Clear denominators of d to get an integer vector z : Fin names.size → Int
  let D : Nat := ∏ j : Fin names.size, (d j).den
  have hD_pos : 0 < D := Finset.prod_pos fun j _ => (d j).den_pos
  have hD_ne : (D : Rat) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hD_pos)
  have hdiv : ∀ j : Fin names.size, (d j).den ∣ D := fun j =>
    Finset.dvd_prod_of_mem (fun k : Fin names.size => (d k).den) (Finset.mem_univ j)
  let z : Fin names.size → Int := fun j => (d j).num * ((D / (d j).den : Nat) : Int)
  have hz_cast : ∀ j : Fin names.size, (z j : Rat) = (D : Rat) * d j := by
    intro j
    have hmul : (d j).den * (D / (d j).den) = D := Nat.mul_div_cancel' (hdiv j)
    have hmul_q : ((d j).den : Rat) * ((D / (d j).den : Nat) : Rat) = (D : Rat) := by
      exact_mod_cast hmul
    have hden_ne : ((d j).den : Rat) ≠ 0 := Nat.cast_ne_zero.mpr (d j).den_nz
    have hnum : d j * ((d j).den : Rat) = ((d j).num : Rat) := Rat.mul_den_eq_num (d j)
    dsimp only [z]
    push_cast
    calc ((d j).num : Rat) * ((D / (d j).den : Nat) : Rat)
        = (d j * ((d j).den : Rat)) * ((D / (d j).den : Nat) : Rat) := by rw [hnum]
      _ = d j * (((d j).den : Rat) * ((D / (d j).den : Nat) : Rat)) := by ring
      _ = d j * (D : Rat) := by rw [hmul_q]
      _ = (D : Rat) * d j := by ring
  have hhom_z : ∀ i : Fin instructions.toArray.size,
      (∑ j : Fin names.size, buildMatrix instructions.toArray idx names.size i ⟨j.val, by omega⟩ * (z j : Rat)) = 0 := by
    intro i
    simp_rw [hz_cast]
    have : ∀ j : Fin names.size,
        buildMatrix instructions.toArray idx names.size i ⟨j.val, by omega⟩ * ((D : Rat) * d j) =
        (D : Rat) * (buildMatrix instructions.toArray idx names.size i ⟨j.val, by omega⟩ * d j) := by
      intro j; ring
    simp_rw [this, ← Finset.mul_sum, hhom i, mul_zero]
  -- Build shifted solution' adding z to the x-coordinate
  let shiftAt (s : String) (p : Int × Int) : Int × Int :=
    match idx[s]? with
    | some j => if hj : j < names.size then (p.1 + z ⟨j, hj⟩, p.2) else p
    | none => p
  let solution' : Std.HashMap String (Int × Int) :=
    (List.finRange names.size).foldl (fun m j =>
      let nm := names[j.val]'j.isLt
      let old := solution[nm]!
      m.insert nm (old.1 + z j, old.2)) ∅
  have hsol'_spec : ∀ (js : List (Fin names.size)) (m0 : Std.HashMap String (Int × Int)),
      (∀ k, k ∈ m0 → ∃ j : Fin names.size, names[j.val]'j.isLt = k ∧
        m0[k]? = some ((solution[k]!).1 + z j, (solution[k]!).2)) →
      let m := js.foldl (fun m j =>
        let nm := names[j.val]'j.isLt
        let old := solution[nm]!
        m.insert nm (old.1 + z j, old.2)) m0
      (∀ k, k ∈ m ↔ k ∈ m0 ∨ ∃ j ∈ js, names[j.val]'j.isLt = k) ∧
      (∀ j ∈ js, m[names[j.val]'j.isLt]? = some ((solution[names[j.val]'j.isLt]!).1 + z j, (solution[names[j.val]'j.isLt]!).2)) := by
    intro js
    induction js with
    | nil => intro m0 _; exact ⟨fun k => by simp, fun _ h => by simp at h⟩
    | cons j0 js ih =>
      intro m0 hm0
      simp only [List.foldl_cons]
      let nm0 := names[j0.val]'j0.isLt
      have hm1 : ∀ k, k ∈ m0.insert nm0 ((solution[nm0]!).1 + z j0, (solution[nm0]!).2) →
          ∃ j : Fin names.size, names[j.val]'j.isLt = k ∧
            (m0.insert nm0 ((solution[nm0]!).1 + z j0, (solution[nm0]!).2))[k]? =
              some ((solution[k]!).1 + z j, (solution[k]!).2) := by
        intro k hk
        rw [Std.HashMap.mem_insert] at hk
        by_cases hkn : nm0 = k
        · subst hkn
          exact ⟨j0, rfl, by rw [Std.HashMap.getElem?_insert]; simp⟩
        · have hbeq : (nm0 == k) = false := beq_false_of_ne hkn
          simp only [hbeq, Bool.false_eq_true, false_or] at hk
          obtain ⟨j, hj_nm, hj_get⟩ := hm0 k hk
          refine ⟨j, hj_nm, ?_⟩
          rw [Std.HashMap.getElem?_insert, hbeq]
          exact hj_get
      have hrec := ih _ hm1
      refine ⟨fun k => ?_, fun j hj => ?_⟩
      · rw [hrec.1 k, Std.HashMap.mem_insert]
        constructor
        · rintro ((hbeq | hm) | ⟨j, hjm, hjeq⟩)
          · simp only [beq_iff_eq] at hbeq
            exact Or.inr ⟨j0, List.mem_cons_self, hbeq⟩
          · exact Or.inl hm
          · exact Or.inr ⟨j, List.mem_cons_of_mem j0 hjm, hjeq⟩
        · rintro (hm | ⟨j, hjm, hjeq⟩)
          · exact Or.inl (Or.inr hm)
          · rcases List.mem_cons.mp hjm with rfl | hjm'
            · exact Or.inl (Or.inl (by simp [nm0, hjeq]))
            · exact Or.inr ⟨j, hjm', hjeq⟩
      · rcases List.mem_cons.mp hj with rfl | hj'
        · -- Show nm0 stays mapped to the same value in the remaining fold
          by_cases hagain : ∃ j1 ∈ js, names[j1.val]'j1.isLt = nm0
          · obtain ⟨j1, hj1_mem, hj1_eq⟩ := hagain
            have heq_j : j1 = j := by
              have h1 := hbij.get_inv j1.val j1.isLt
              have h0 := hbij.get_inv j.val j.isLt
              rw [hj1_eq] at h1
              rw [h1] at h0
              exact Fin.ext (Option.some.inj h0)
            subst heq_j
            exact hrec.2 j1 hj1_mem
          · have hstay : ∀ (l : List (Fin names.size)) (m : Std.HashMap String (Int × Int)),
                (∀ j1 ∈ l, names[j1.val]'j1.isLt ≠ nm0) →
                (l.foldl (fun m j' => let nm := names[j'.val]'j'.isLt; let old := solution[nm]!; m.insert nm (old.1 + z j', old.2)) m)[nm0]? = m[nm0]? := by
              intro l
              induction l with
              | nil => intro _ _; rfl
              | cons j1 l ih_l =>
                intro m hl
                simp only [List.foldl_cons]
                rw [ih_l _ (fun j2 hj2 => hl j2 (List.mem_cons_of_mem j1 hj2))]
                rw [Std.HashMap.getElem?_insert]
                have hne := hl j1 List.mem_cons_self
                simp [beq_false_of_ne hne]
            have hst := hstay js (m0.insert nm0 ((solution[nm0]!).1 + z j, (solution[nm0]!).2)) (fun j1 hj1 heq => hagain ⟨j1, hj1, heq⟩)
            change (js.foldl _ _)[nm0]? = _
            rw [hst, Std.HashMap.getElem?_insert]; simp [nm0]
        · exact hrec.2 j hj'
  have hs' := hsol'_spec (List.finRange names.size) ∅ (fun _ h => by simp at h)
  have hsol'_get : ∀ j : Fin names.size,
      solution'[names[j.val]'j.isLt]? = some ((solution[names[j.val]'j.isLt]!).1 + z j, (solution[names[j.val]'j.isLt]!).2) :=
    fun j => hs'.2 j (List.mem_finRange j)
  have hsol'_bang : ∀ j : Fin names.size,
      solution'[names[j.val]'j.isLt]! = ((solution[names[j.val]'j.isLt]!).1 + z j, (solution[names[j.val]'j.isLt]!).2) :=
    fun j => hm_getElem!_of_getElem?_eq_some solution' _ _ (hsol'_get j)
  have hidx_getD : ∀ s, appearsIn s instructions.toArray.toList → ∃ j < names.size, idx.getD s names.size = j := by
    intro s happ
    rw [List.toList_toArray] at happ
    have hsm : s ∈ idx := (hmem_iff s).mpr happ
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp (Std.HashMap.mem_iff_isSome_getElem?.mp hsm)
    obtain ⟨hj_lt, _⟩ := hbij.mem_iff_lt s j hj
    exact ⟨j, hj_lt, by rw [Std.HashMap.getD_eq_getD_getElem?, hj]; rfl⟩
  have hval_at : ∀ s (hs' : idx.getD s names.size < names.size),
      appearsIn s instructions →
      names[idx.getD s names.size]'hs' = s := by
    intro s hs' happ
    have hsm : s ∈ idx := (hmem_iff s).mpr happ
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp (Std.HashMap.mem_iff_isSome_getElem?.mp hsm)
    have hgd : idx.getD s names.size = j := by rw [Std.HashMap.getD_eq_getD_getElem?, hj]; rfl
    obtain ⟨hj_lt, hnames_j⟩ := hbij.mem_iff_lt s j hj
    have hget : names[j]? = some (names[j]'hj_lt) := Array.getElem?_eq_getElem hj_lt
    rw [hget] at hnames_j
    have heq := Option.some.inj hnames_j
    simp only [hgd, heq]
  have hspec' : specFor instructions target (r.1 + z ⟨sIdx, hs⟩, r.2) := by
    refine ⟨solution', ?_, ?_, ?_⟩
    · intro k
      rw [hs'.1 k]
      simp only [Std.HashMap.not_mem_empty, false_or]
      constructor
      · rintro ⟨j, _, rfl⟩
        have hm : names[j.val]'j.isLt ∈ idx :=
          Std.HashMap.mem_iff_isSome_getElem?.mpr (by simp [hbij.get_inv j.val j.isLt])
        exact (hmem_iff _).mp hm
      · intro happ
        have hm : k ∈ idx := (hmem_iff k).mpr happ
        obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp (Std.HashMap.mem_iff_isSome_getElem?.mp hm)
        obtain ⟨hj_lt, hnames_j⟩ := hbij.mem_iff_lt k j hj
        have hget : names[j]? = some (names[j]'hj_lt) := Array.getElem?_eq_getElem hj_lt
        rw [hget] at hnames_j
        exact ⟨⟨j, hj_lt⟩, List.mem_finRange _, Option.some.inj hnames_j⟩
    · intro inst hinst_mem
      have hinst_arr : inst ∈ instructions.toArray.toList := by simpa using hinst_mem
      obtain ⟨i, hi_lt, hi_eq⟩ := List.getElem_of_mem hinst_arr
      have hhi : i < instructions.toArray.size := by simpa using hi_lt
      have harr_eq : instructions.toArray[i]'hhi = inst := by simpa using hi_eq
      have hhz := hhom_z ⟨i, hhi⟩
      have hsi := hsol_eq inst hinst_mem
      cases hinst_c : inst with
      | fixed name x y =>
        rw [hinst_c] at harr_eq hsi
        have hn_lt : idx.getD name names.size < names.size := by
          obtain ⟨j, hj, heq⟩ := hidx_getD name (by rw [List.toList_toArray]; exact ⟨_, hinst_mem, by rw [hinst_c]⟩); omega
        have heval := buildMatrix_row_fixed instructions.toArray idx names.size (fun j => (z j : Rat)) ⟨i, hhi⟩ name x y harr_eq hn_lt
        have hz0 : (z ⟨idx.getD name names.size, hn_lt⟩ : Rat) = 0 := by rw [← heval.1]; exact hhz
        have hz0_int : z ⟨idx.getD name names.size, hn_lt⟩ = 0 := by exact_mod_cast hz0
        have hnm := hval_at name hn_lt ⟨_, hinst_mem, by rw [hinst_c]⟩
        have hb := hsol'_bang ⟨idx.getD name names.size, hn_lt⟩
        rw [hnm, hz0_int, hsi] at hb
        simpa using hb
      | relative name fromName dx dy =>
        rw [hinst_c] at harr_eq hsi
        have hn_lt : idx.getD name names.size < names.size := by
          obtain ⟨j, hj, heq⟩ := hidx_getD name (by rw [List.toList_toArray]; exact ⟨_, hinst_mem, by rw [hinst_c]; exact Or.inl rfl⟩); omega
        have hfn_lt : idx.getD fromName names.size < names.size := by
          obtain ⟨j, hj, heq⟩ := hidx_getD fromName (by rw [List.toList_toArray]; exact ⟨_, hinst_mem, by rw [hinst_c]; exact Or.inr rfl⟩); omega
        have heval := buildMatrix_row_relative instructions.toArray idx names.size (fun j => (z j : Rat)) ⟨i, hhi⟩ name fromName dx dy harr_eq hn_lt hfn_lt
        have hzd : (z ⟨idx.getD name names.size, hn_lt⟩ : Rat) - (z ⟨idx.getD fromName names.size, hfn_lt⟩ : Rat) = 0 := by
          rw [← heval.1]; exact hhz
        have hzd_int : z ⟨idx.getD name names.size, hn_lt⟩ = z ⟨idx.getD fromName names.size, hfn_lt⟩ := by
          have : ((z ⟨idx.getD name names.size, hn_lt⟩ - z ⟨idx.getD fromName names.size, hfn_lt⟩ : Int) : Rat) = 0 := by
            push_cast; exact hzd
          have : z ⟨idx.getD name names.size, hn_lt⟩ - z ⟨idx.getD fromName names.size, hfn_lt⟩ = 0 := by exact_mod_cast this
          omega
        have hnm := hval_at name hn_lt ⟨_, hinst_mem, by rw [hinst_c]; exact Or.inl rfl⟩
        have hfnm := hval_at fromName hfn_lt ⟨_, hinst_mem, by rw [hinst_c]; exact Or.inr rfl⟩
        have hbn := hsol'_bang ⟨idx.getD name names.size, hn_lt⟩
        have hbfn := hsol'_bang ⟨idx.getD fromName names.size, hfn_lt⟩
        rw [hnm] at hbn; rw [hfnm] at hbfn
        dsimp only at hsi ⊢
        rw [hbn, hbfn, hsi, hzd_int]
        exact Prod.ext (by ring) rfl
      | between name a b =>
        rw [hinst_c] at harr_eq hsi
        have hn_lt : idx.getD name names.size < names.size := by
          obtain ⟨j, hj, heq⟩ := hidx_getD name (by rw [List.toList_toArray]; exact ⟨_, hinst_mem, by rw [hinst_c]; exact Or.inl rfl⟩); omega
        have ha_lt : idx.getD a names.size < names.size := by
          obtain ⟨j, hj, heq⟩ := hidx_getD a (by rw [List.toList_toArray]; exact ⟨_, hinst_mem, by rw [hinst_c]; exact Or.inr (Or.inl rfl)⟩); omega
        have hb_lt : idx.getD b names.size < names.size := by
          obtain ⟨j, hj, heq⟩ := hidx_getD b (by rw [List.toList_toArray]; exact ⟨_, hinst_mem, by rw [hinst_c]; exact Or.inr (Or.inr rfl)⟩); omega
        have heval := buildMatrix_row_between instructions.toArray idx names.size (fun j => (z j : Rat)) ⟨i, hhi⟩ name a b harr_eq hn_lt ha_lt hb_lt
        have hzd : 2 * (z ⟨idx.getD name names.size, hn_lt⟩ : Rat) - (z ⟨idx.getD a names.size, ha_lt⟩ : Rat) - (z ⟨idx.getD b names.size, hb_lt⟩ : Rat) = 0 := by
          rw [← heval.1]; exact hhz
        have hzd_int : 2 * z ⟨idx.getD name names.size, hn_lt⟩ = z ⟨idx.getD a names.size, ha_lt⟩ + z ⟨idx.getD b names.size, hb_lt⟩ := by
          have : ((2 * z ⟨idx.getD name names.size, hn_lt⟩ - z ⟨idx.getD a names.size, ha_lt⟩ - z ⟨idx.getD b names.size, hb_lt⟩ : Int) : Rat) = 0 := by
            push_cast; exact hzd
          have : 2 * z ⟨idx.getD name names.size, hn_lt⟩ - z ⟨idx.getD a names.size, ha_lt⟩ - z ⟨idx.getD b names.size, hb_lt⟩ = 0 := by exact_mod_cast this
          omega
        have hnm := hval_at name hn_lt ⟨_, hinst_mem, by rw [hinst_c]; exact Or.inl rfl⟩
        have ham := hval_at a ha_lt ⟨_, hinst_mem, by rw [hinst_c]; exact Or.inr (Or.inl rfl)⟩
        have hbm := hval_at b hb_lt ⟨_, hinst_mem, by rw [hinst_c]; exact Or.inr (Or.inr rfl)⟩
        have hbn := hsol'_bang ⟨idx.getD name names.size, hn_lt⟩
        have hba := hsol'_bang ⟨idx.getD a names.size, ha_lt⟩
        have hbb := hsol'_bang ⟨idx.getD b names.size, hb_lt⟩
        rw [hnm] at hbn; rw [ham] at hba; rw [hbm] at hbb
        dsimp only at hsi ⊢
        rw [hbn, hba, hbb]
        exact ⟨by linarith [hsi.1], hsi.2⟩
    · have hnames_s : names[sIdx]'hs = target := by
        obtain ⟨_, hns⟩ := hbij.mem_iff_lt target sIdx hsIdx
        have hget : names[sIdx]? = some (names[sIdx]'hs) := Array.getElem?_eq_getElem hs
        rw [hget] at hns
        exact Option.some.inj hns
      have hsol_t_bang : solution[target]! = r :=
        hm_getElem!_of_getElem?_eq_some solution target r hsol_target
      have hgs := hsol'_get ⟨sIdx, hs⟩
      rw [hnames_s, hsol_t_bang] at hgs
      exact hgs
  have heq_r := huniq_r _ hspec'
  have hz_s : z ⟨sIdx, hs⟩ = 0 := by
    have h1 := congrArg Prod.fst heq_r
    dsimp only at h1; omega
  have hDd : (D : Rat) * d ⟨sIdx, hs⟩ = 0 := by
    rw [← hz_cast ⟨sIdx, hs⟩, hz_s]; rfl
  exact (mul_eq_zero.mp hDd).resolve_left hD_ne

/-! ## Section 4: `gaussJordanArray` Invariants & Pivoted RREF -/

private lemma array_getElem!_of_lt {α : Type} [Inhabited α] (a : Array α) (i : Nat) (hi : i < a.size) :
    a[i]! = a[i]'hi := by
  exact getElem!_pos a i hi

private lemma array_getElem!_set! {α : Type} [Inhabited α] (a : Array α) (i j : Nat) (v : α)
    (hi : i < a.size) (hj : j < a.size) :
    (a.set! i v)[j]! = if i = j then v else a[j]! := by
  have hsz : (a.set! i v).size = a.size := by simp [Array.size_setIfInBounds]
  rw [getElem!_pos _ j (hsz ▸ hj), getElem!_pos a j hj]
  by_cases hij : i = j
  · subst hij; simp
  · simp only [hij, ↓reduceIte, Array.set!, Array.setIfInBounds, hi, ↓reduceDIte]
    exact Array.getElem_set_ne hi hj hij

private lemma array_size_set! {α : Type} (a : Array α) (i : Nat) (v : α) :
    (a.set! i v).size = a.size := by
  simp [Array.set!, Array.size_setIfInBounds]

private def countNnzRow (nv : Nat) (row : Array Rat) : Nat :=
  (List.range nv).foldl (fun cnt j => if row[j]! != 0 then cnt + 1 else cnt) 0

private lemma countNnzRow_eq_countP (nv : Nat) (row : Array Rat) :
    countNnzRow nv row = (List.range nv).countP (fun j => row[j]! != 0) := by
  have hgen : ∀ (l : List Nat) (acc : Nat),
      l.foldl (fun cnt j => if row[j]! != 0 then cnt + 1 else cnt) acc =
      acc + l.countP (fun j => row[j]! != 0) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons a as ih =>
      intro acc
      simp only [List.foldl_cons, List.countP_cons]
      by_cases h : (row[a]! != 0) = true
      · simp only [h, ↓reduceIte]; rw [ih]; omega
      · have hf : (row[a]! != 0) = false := by cases hc : (row[a]! != 0) <;> simp_all
        simp only [hf, Bool.false_eq_true, ↓reduceIte, ih]; omega
  simpa [countNnzRow] using hgen (List.range nv) 0

private lemma countNnzRow_eq_zero_iff (nv : Nat) (row : Array Rat) :
    countNnzRow nv row = 0 ↔ ∀ j < nv, row[j]! = 0 := by
  rw [countNnzRow_eq_countP, List.countP_eq_zero]
  simp only [List.mem_range, bne_iff_ne, ne_eq, not_not]

private lemma countNnzRow_set!_of_le (nv k : Nat) (hnv : nv ≤ k) (row : Array Rat) (hsz : row.size = k)
    (j : Nat) (hj : j < k) (newVal : Rat) :
    countNnzRow nv (row.set! j newVal) =
      if j < nv then
        if row[j]! == 0 && newVal != 0 then countNnzRow nv row + 1
        else if row[j]! != 0 && newVal == 0 then countNnzRow nv row - 1
        else countNnzRow nv row
      else countNnzRow nv row := by
  have hcount : ∀ (l : List Nat), l.Nodup → (∀ x ∈ l, x < k) →
      l.countP (fun i => (row.set! j newVal)[i]! != 0) =
        if j ∈ l then
          if row[j]! == 0 && newVal != 0 then l.countP (fun i => row[i]! != 0) + 1
          else if row[j]! != 0 && newVal == 0 then l.countP (fun i => row[i]! != 0) - 1
          else l.countP (fun i => row[i]! != 0)
        else l.countP (fun i => row[i]! != 0) := by
    intro l
    induction l with
    | nil => intro _ _; simp
    | cons a as ih =>
      intro hnd hlt
      have hnd' := List.nodup_cons.mp hnd
      have ha_lt : a < k := hlt a List.mem_cons_self
      have has_lt : ∀ x ∈ as, x < k := fun x hx => hlt x (List.mem_cons_of_mem a hx)
      have hih := ih hnd'.2 has_lt
      simp only [List.countP_cons, List.mem_cons]
      by_cases hja : j = a
      · subst hja
        have hnot : j ∉ as := hnd'.1
        simp only [hnot, ↓reduceIte] at hih
        rw [hih, array_getElem!_set! row j j newVal (hsz ▸ hj) (hsz ▸ hj)]
        simp only [↓reduceIte, true_or]
        by_cases h0 : row[j]! = 0 <;> by_cases h1 : newVal = 0 <;> simp [h0, h1]
      · have hne : ¬ (j = a) := hja
        rw [array_getElem!_set! row j a newVal (hsz ▸ hj) (hsz ▸ ha_lt)]
        simp only [hne, ↓reduceIte, false_or, hih]
        by_cases hmem : j ∈ as
        · simp only [hmem, ↓reduceIte]
          by_cases h0 : row[j]! = 0 <;> by_cases h1 : newVal = 0
          · simp [h0, h1]
          · simp [h0, h1]; omega
          · have hpos : 0 < as.countP (fun i => row[i]! != 0) :=
              List.countP_pos_iff.mpr ⟨j, hmem, by simp [h0]⟩
            simp [h0, h1]; omega
          · simp [h0, h1]
        · simp [hmem]
  rw [countNnzRow_eq_countP, countNnzRow_eq_countP]
  have h := hcount (List.range nv) List.nodup_range (fun x hx => by rw [List.mem_range] at hx; omega)
  simpa [List.mem_range] using h

private def findBestRow (m nv : Nat) (used : Array Bool) (rowNnz : Array Nat) : Option Nat × Nat :=
  (List.range m).foldl (fun (st : Option Nat × Nat) r =>
    if (!used[r]!) = true then
      let cnt := rowNnz[r]!
      if (cnt > 0 && cnt < st.2) = true then (some r, cnt) else st
    else st) (none, nv + 1)

private def findPivCol (nv : Nat) (row : Array Rat) : Option Nat :=
  (List.range nv).foldl (fun (pivCol : Option Nat) j =>
    if pivCol.isNone = true then
      if (row[j]! != 0) = true then some j else pivCol
    else pivCol) none

private def collectNzCols (k : Nat) (scaledRow : Array Rat) : Array (Nat × Rat) :=
  (List.range k).foldl (fun (nzCols : Array (Nat × Rat)) j =>
    let v := scaledRow[j]!
    if (v != 0) = true then nzCols.push (j, v) else nzCols) #[]

private def elimRow (nv : Nat) (factor : Rat) (nzCols : Array (Nat × Rat))
    (row : Array Rat) (cnt : Nat) : Array Rat × Nat :=
  nzCols.toList.foldl (fun (st : Array Rat × Nat) (p : Nat × Rat) =>
    let oldVal := st.1[p.1]!
    let newVal := oldVal - factor * p.2
    let cnt' :=
      if p.1 < nv then
        if (oldVal == 0 && newVal != 0) = true then st.2 + 1
        else if (oldVal != 0 && newVal == 0) = true then st.2 - 1
        else st.2
      else st.2
    (st.1.set! p.1 newVal, cnt')) (row, cnt)

private def gjStep (m k nv : Nat) (st : Array (Array Rat) × Array Nat × Array Bool) :
    Array (Array Rat) × Array Nat × Array Bool :=
  let mat := st.1
  let rowNnz := st.2.1
  let used := st.2.2
  match (findBestRow m nv used rowNnz).1 with
  | none => (mat, rowNnz, used)
  | some p =>
    match findPivCol nv mat[p]! with
    | none => (mat, rowNnz, used)
    | some col =>
      let used' := used.set! p true
      let inv : Rat := ((mat[p]!)[col]!)⁻¹
      let scaledRow := mat[p]!.map (fun v => if v == 0 then 0 else v * inv)
      let mat1 := mat.set! p scaledRow
      let nzCols := collectNzCols k scaledRow
      let res := (List.range m).foldl (fun (s : Array (Array Rat) × Array Nat) r =>
        if (r != p) = true then
          let factor := (s.1[r]!)[col]!
          if (factor != 0) = true then
            let row := s.1[r]!
            let cnt := s.2[r]!
            let matTmp := s.1.set! r #[]
            let er := elimRow nv factor nzCols row cnt
            (matTmp.set! r er.1, s.2.set! r er.2)
          else s
        else s) (mat1, rowNnz)
      (res.1, res.2, used')

private lemma gaussJordanArray_eq_foldl {m k : Nat} (M : Matrix (Fin m) (Fin k) Rat) (numVars : Nat) :
    let nv := min numVars k
    let mat0 : Array (Array Rat) := Array.ofFn (n := m) fun i => Array.ofFn (n := k) fun j => M i j
    let rowNnz0 : Array Nat := Array.ofFn (n := m) fun i => countNnzRow nv mat0[i.val]!
    let used0 : Array Bool := Array.replicate m false
    gaussJordanArray M numVars = ((List.range m).foldl (fun st _ => gjStep m k nv st) (mat0, rowNnz0, used0)).1 := by
  have hcnt : ∀ (nv : Nat) (row : Array Rat),
      (forIn (m := Id) (List.range nv) (0 : Nat) (fun j cnt =>
        if (row[j]! != 0) = true then pure (ForInStep.yield (cnt + 1))
        else pure (ForInStep.yield cnt))).run = countNnzRow nv row := by
    intro nv row
    have hf : (fun (j : Nat) (cnt : Nat) => (if (row[j]! != 0) = true then pure (ForInStep.yield (cnt + 1)) else pure (ForInStep.yield cnt) : Id _)) =
        (fun j cnt => pure (ForInStep.yield (if (row[j]! != 0) = true then cnt + 1 else cnt))) := by
      funext j cnt; split <;> rfl
    rw [hf]
    exact forIn_list_id_eq_foldl (List.range nv) 0 (fun j cnt => if (row[j]! != 0) = true then cnt + 1 else cnt)
  have hbest : ∀ (m nv : Nat) (used : Array Bool) (rowNnz : Array Nat),
      (forIn (m := Id) (List.range m) ((none : Option Nat), nv + 1) (fun r st =>
        if (!used[r]!) = true then
          let cnt := rowNnz[r]!
          if (cnt > 0 && cnt < st.2) = true then pure (ForInStep.yield (some r, cnt))
          else pure (ForInStep.yield st)
        else pure (ForInStep.yield st))).run = findBestRow m nv used rowNnz := by
    intro m nv used rowNnz
    have hf : (fun (r : Nat) (st : Option Nat × Nat) => (if (!used[r]!) = true then
        let cnt := rowNnz[r]!
        if (cnt > 0 && cnt < st.2) = true then pure (ForInStep.yield (some r, cnt))
        else pure (ForInStep.yield st)
      else pure (ForInStep.yield st) : Id _)) =
      (fun r st => pure (ForInStep.yield (if (!used[r]!) = true then
        let cnt := rowNnz[r]!
        if (cnt > 0 && cnt < st.2) = true then (some r, cnt) else st
      else st))) := by
      funext r st; by_cases h1 : (!used[r]!) = true <;> simp only [h1, ↓reduceIte]
      · split <;> rfl
      · rfl
    rw [hf]
    exact forIn_list_id_eq_foldl (List.range m) (none, nv + 1) _
  have hpiv : ∀ (nv : Nat) (row : Array Rat),
      (forIn (m := Id) (List.range nv) (none : Option Nat) (fun j pivCol =>
        if pivCol.isNone = true then
          if (row[j]! != 0) = true then pure (ForInStep.yield (some j))
          else pure (ForInStep.yield pivCol)
        else pure (ForInStep.yield pivCol))).run = findPivCol nv row := by
    intro nv row
    have hf : (fun (j : Nat) (pivCol : Option Nat) => (if pivCol.isNone = true then
        if (row[j]! != 0) = true then pure (ForInStep.yield (some j))
        else pure (ForInStep.yield pivCol)
      else pure (ForInStep.yield pivCol) : Id _)) =
      (fun j pivCol => pure (ForInStep.yield (if pivCol.isNone = true then
        if (row[j]! != 0) = true then some j else pivCol
      else pivCol))) := by
      funext j pivCol; by_cases h1 : pivCol.isNone = true <;> simp only [h1, ↓reduceIte]
      · split <;> rfl
      · rfl
    rw [hf]
    exact forIn_list_id_eq_foldl (List.range nv) none _
  have hnz : ∀ (k : Nat) (scaledRow : Array Rat),
      (forIn (m := Id) (List.range k) (#[] : Array (Nat × Rat)) (fun j nzCols =>
        let v := scaledRow[j]!
        if (v != 0) = true then pure (ForInStep.yield (nzCols.push (j, v)))
        else pure (ForInStep.yield nzCols))).run = collectNzCols k scaledRow := by
    intro k scaledRow
    have hf : (fun (j : Nat) (nzCols : Array (Nat × Rat)) => (let v := scaledRow[j]!
        if (v != 0) = true then pure (ForInStep.yield (nzCols.push (j, v)))
        else pure (ForInStep.yield nzCols) : Id _)) =
      (fun j nzCols => pure (ForInStep.yield (let v := scaledRow[j]!
        if (v != 0) = true then nzCols.push (j, v) else nzCols))) := by
      funext j nzCols; dsimp only; split <;> rfl
    rw [hf]
    exact forIn_list_id_eq_foldl (List.range k) #[] _
  have helimRow : ∀ (nv : Nat) (factor : Rat) (nzCols : Array (Nat × Rat)) (row : Array Rat) (cnt : Nat),
      (forIn (m := Id) nzCols (row, cnt) (fun p st =>
        let oldVal := st.1[p.1]!
        let newVal := oldVal - factor * p.2
        if p.1 < nv then
          if (oldVal == 0 && newVal != 0) = true then pure (ForInStep.yield (st.1.set! p.1 newVal, st.2 + 1))
          else if (oldVal != 0 && newVal == 0) = true then pure (ForInStep.yield (st.1.set! p.1 newVal, st.2 - 1))
          else pure (ForInStep.yield (st.1.set! p.1 newVal, st.2))
        else pure (ForInStep.yield (st.1.set! p.1 newVal, st.2)))).run = elimRow nv factor nzCols row cnt := by
    intro nv factor nzCols row cnt
    have hf : (fun (p : Nat × Rat) (st : Array Rat × Nat) => (
        let oldVal := st.1[p.1]!
        let newVal := oldVal - factor * p.2
        if p.1 < nv then
          if (oldVal == 0 && newVal != 0) = true then pure (ForInStep.yield (st.1.set! p.1 newVal, st.2 + 1))
          else if (oldVal != 0 && newVal == 0) = true then pure (ForInStep.yield (st.1.set! p.1 newVal, st.2 - 1))
          else pure (ForInStep.yield (st.1.set! p.1 newVal, st.2))
        else pure (ForInStep.yield (st.1.set! p.1 newVal, st.2)) : Id _)) =
      (fun p st => pure (ForInStep.yield (
        let oldVal := st.1[p.1]!
        let newVal := oldVal - factor * p.2
        let cnt' :=
          if p.1 < nv then
            if (oldVal == 0 && newVal != 0) = true then st.2 + 1
            else if (oldVal != 0 && newVal == 0) = true then st.2 - 1
            else st.2
          else st.2
        (st.1.set! p.1 newVal, cnt')))) := by
      funext p st; dsimp only
      by_cases h1 : p.1 < nv
      · simp only [h1, ↓reduceIte]
        by_cases h2 : (st.1[p.1]! == 0 && st.1[p.1]! - factor * p.2 != 0) = true
        · simp only [h2, ↓reduceIte]
        · have h2f : (st.1[p.1]! == 0 && st.1[p.1]! - factor * p.2 != 0) = false := by
            cases hc : (st.1[p.1]! == 0 && st.1[p.1]! - factor * p.2 != 0) <;> simp_all
          simp only [h2f, Bool.false_eq_true, ↓reduceIte]
          split <;> rfl
      · simp only [h1, ↓reduceIte]
    rw [hf]
    exact forIn_array_id_eq_foldl nzCols (row, cnt) _
  have helimAll : ∀ (m nv p col : Nat) (nzCols : Array (Nat × Rat)) (mat : Array (Array Rat)) (rowNnz : Array Nat),
      (forIn (m := Id) (List.range m) (mat, rowNnz) (fun r s => do
        let mut mat := s.1
        let mut rowNnz := s.2
        if r != p then
          let factor := (mat[r]!)[col]!
          if factor != 0 then
            let mut row := mat[r]!
            let mut cnt := rowNnz[r]!
            mat := mat.set! r #[]
            for (j, sv) in nzCols do
              let oldVal := row[j]!
              let newVal := oldVal - factor * sv
              if j < nv then
                if oldVal == 0 && newVal != 0 then cnt := cnt + 1
                else if oldVal != 0 && newVal == 0 then cnt := cnt - 1
              row := row.set! j newVal
            mat := mat.set! r row
            rowNnz := rowNnz.set! r cnt
        pure (ForInStep.yield (mat, rowNnz)))).run =
      (List.range m).foldl (fun (s : Array (Array Rat) × Array Nat) r =>
        if (r != p) = true then
          let factor := (s.1[r]!)[col]!
          if (factor != 0) = true then
            let row := s.1[r]!
            let cnt := s.2[r]!
            let matTmp := s.1.set! r #[]
            let er := elimRow nv factor nzCols row cnt
            (matTmp.set! r er.1, s.2.set! r er.2)
          else s
        else s) (mat, rowNnz) := by
    intro m nv p col nzCols mat rowNnz
    have hf : (fun (r : Nat) (s : Array (Array Rat) × Array Nat) => (do
        let mut mat := s.1
        let mut rowNnz := s.2
        if r != p then
          let factor := (mat[r]!)[col]!
          if factor != 0 then
            let mut row := mat[r]!
            let mut cnt := rowNnz[r]!
            mat := mat.set! r #[]
            for (j, sv) in nzCols do
              let oldVal := row[j]!
              let newVal := oldVal - factor * sv
              if j < nv then
                if oldVal == 0 && newVal != 0 then cnt := cnt + 1
                else if oldVal != 0 && newVal == 0 then cnt := cnt - 1
              row := row.set! j newVal
            mat := mat.set! r row
            rowNnz := rowNnz.set! r cnt
        pure (ForInStep.yield (mat, rowNnz)) : Id _)) =
      (fun (r : Nat) (s : Array (Array Rat) × Array Nat) => pure (ForInStep.yield (
        if (r != p) = true then
          let factor := (s.1[r]!)[col]!
          if (factor != 0) = true then
            let row := s.1[r]!
            let cnt := s.2[r]!
            let matTmp := s.1.set! r #[]
            let er := elimRow nv factor nzCols row cnt
            (matTmp.set! r er.1, s.2.set! r er.2)
          else s
        else s))) := by
      funext r s
      dsimp only [Id.run, bind, pure] at helimRow ⊢
      by_cases h1 : (r != p) = true <;> simp only [h1, ↓reduceIte]
      · by_cases h2 : ((s.1[r]!)[col]! != 0) = true <;> simp only [h2, ↓reduceIte]
        · rw [helimRow nv ((s.1[r]!)[col]!) nzCols s.1[r]! s.2[r]!]
        · rfl
      · rfl
    rw [hf]
    exact forIn_list_id_eq_foldl (List.range m) (mat, rowNnz) _
  have houter : ∀ (nv : Nat) (st : Array (Array Rat) × Array Nat × Array Bool),
      (do
        let mut mat := st.1
        let mut rowNnz := st.2.1
        let mut used := st.2.2
        let mut bestRow : Option Nat := none
        let mut bestNnz : Nat := nv + 1
        for r in List.range m do
          if !used[r]! then
            let cnt := rowNnz[r]!
            if cnt > 0 && cnt < bestNnz then
              bestNnz := cnt
              bestRow := some r
        if let some p := bestRow then
          let mut pivCol : Option Nat := none
          for j in List.range nv do
            if pivCol.isNone then
              if (mat[p]!)[j]! != 0 then
                pivCol := some j
          if let some col := pivCol then
            used := used.set! p true
            let inv : Rat := ((mat[p]!)[col]!)⁻¹
            let scaledRow := mat[p]!.map (fun v => if v == 0 then 0 else v * inv)
            mat := mat.set! p scaledRow
            let mut nzCols : Array (Nat × Rat) := #[]
            for j in List.range k do
              let v := scaledRow[j]!
              if v != 0 then
                nzCols := nzCols.push (j, v)
            for r in List.range m do
              if r != p then
                let factor := (mat[r]!)[col]!
                if factor != 0 then
                  let mut row := mat[r]!
                  let mut cnt := rowNnz[r]!
                  mat := mat.set! r #[]
                  for (j, sv) in nzCols do
                    let oldVal := row[j]!
                    let newVal := oldVal - factor * sv
                    if j < nv then
                      if oldVal == 0 && newVal != 0 then cnt := cnt + 1
                      else if oldVal != 0 && newVal == 0 then cnt := cnt - 1
                    row := row.set! j newVal
                  mat := mat.set! r row
                  rowNnz := rowNnz.set! r cnt
        pure (ForInStep.yield (mat, rowNnz, used)) : Id _).run =
      ForInStep.yield (gjStep m k nv st) := by
    intro nv st
    unfold gjStep
    dsimp only [Id.run, bind, pure] at hbest hpiv hnz helimAll ⊢
    rw [hbest m nv st.2.2 st.2.1]
    cases (findBestRow m nv st.2.2 st.2.1).1 with
    | none => rfl
    | some p =>
      dsimp only
      rw [hpiv nv st.1[p]!]
      cases findPivCol nv st.1[p]! with
      | none => rfl
      | some col =>
        dsimp only
        rw [hnz k, helimAll m nv p col]
  unfold gaussJordanArray
  dsimp only [Id.run, bind, pure] at hcnt houter ⊢
  have hrow0 : (Array.ofFn (n := m) fun i : Fin m =>
      forIn (m := Id) (List.range (min numVars k)) 0 fun j cnt =>
        if ((Array.ofFn (n := m) fun i => Array.ofFn (n := k) fun j => M i j)[i.val]!)[j]! != 0 then
          ForInStep.yield (cnt + 1)
        else ForInStep.yield cnt) =
      (Array.ofFn (n := m) fun i : Fin m =>
        countNnzRow (min numVars k) (Array.ofFn (n := m) fun i => Array.ofFn (n := k) fun j => M i j)[i.val]!) := by
    congr 1; funext i; exact hcnt (min numVars k) _
  rw [hrow0]
  have hloop : (fun (_ : Nat) (st : Array (Array Rat) × Array Nat × Array Bool) => (do
      let mut mat := st.1
      let mut rowNnz := st.2.1
      let mut used := st.2.2
      let mut bestRow : Option Nat := none
      let mut bestNnz : Nat := min numVars k + 1
      for r in List.range m do
        if !used[r]! then
          let cnt := rowNnz[r]!
          if cnt > 0 && cnt < bestNnz then
            bestNnz := cnt
            bestRow := some r
      if let some p := bestRow then
        let mut pivCol : Option Nat := none
        for j in List.range (min numVars k) do
          if pivCol.isNone then
            if (mat[p]!)[j]! != 0 then
              pivCol := some j
        if let some col := pivCol then
          used := used.set! p true
          let inv : Rat := ((mat[p]!)[col]!)⁻¹
          let scaledRow := mat[p]!.map (fun v => if v == 0 then 0 else v * inv)
          mat := mat.set! p scaledRow
          let mut nzCols : Array (Nat × Rat) := #[]
          for j in List.range k do
            let v := scaledRow[j]!
            if v != 0 then
              nzCols := nzCols.push (j, v)
          for r in List.range m do
            if r != p then
              let factor := (mat[r]!)[col]!
              if factor != 0 then
                let mut row := mat[r]!
                let mut cnt := rowNnz[r]!
                mat := mat.set! r #[]
                for (j, sv) in nzCols do
                  let oldVal := row[j]!
                  let newVal := oldVal - factor * sv
                  if j < min numVars k then
                    if oldVal == 0 && newVal != 0 then cnt := cnt + 1
                    else if oldVal != 0 && newVal == 0 then cnt := cnt - 1
                  row := row.set! j newVal
                mat := mat.set! r row
                rowNnz := rowNnz.set! r cnt
      pure (ForInStep.yield (mat, rowNnz, used)) : Id _)) =
    (fun _ st => pure (ForInStep.yield (gjStep m k (min numVars k) st))) := by
    funext _ st; exact houter (min numVars k) st
  have hfor := forIn_list_id_eq_foldl (List.range m)
    ((Array.ofFn (n := m) fun i => Array.ofFn (n := k) fun j => M i j),
     (Array.ofFn (n := m) fun i : Fin m => countNnzRow (min numVars k) (Array.ofFn (n := m) fun i => Array.ofFn (n := k) fun j => M i j)[i.val]!),
     Array.replicate m false)
    (fun _ st => gjStep m k (min numVars k) st)
  dsimp only [Id.run, pure] at hloop hfor
  rw [← hloop] at hfor
  exact congrArg Prod.fst hfor

/-! ### Helper specifications for `findBestRow`, `findPivCol`, `collectNzCols`, `elimRow` -/

private lemma findBestRow_spec (m nv : Nat) (used : Array Bool) (rowNnz : Array Nat)
    (hcnt_le : ∀ r < m, rowNnz[r]! ≤ nv) :
    let res := findBestRow m nv used rowNnz
    (∀ p, res.1 = some p → p < m ∧ used[p]! = false ∧ 0 < rowNnz[p]!) ∧
    (res.1 = none → ∀ r < m, used[r]! = false → rowNnz[r]! = 0) := by
  have hgen : ∀ (l : List Nat) (st : Option Nat × Nat),
      (∀ x ∈ l, x < m) →
      (∀ p, st.1 = some p → p < m ∧ used[p]! = false ∧ 0 < rowNnz[p]! ∧ st.2 = rowNnz[p]!) →
      (st.1 = none → st.2 = nv + 1) →
      let res := l.foldl (fun (st : Option Nat × Nat) r =>
        if (!used[r]!) = true then
          let cnt := rowNnz[r]!
          if (cnt > 0 && cnt < st.2) = true then (some r, cnt) else st
        else st) st
      (∀ p, res.1 = some p → p < m ∧ used[p]! = false ∧ 0 < rowNnz[p]! ∧ res.2 = rowNnz[p]!) ∧
      (res.1 = none → st.1 = none ∧ ∀ r ∈ l, used[r]! = false → rowNnz[r]! = 0) := by
    intro l
    induction l with
    | nil =>
      intro st _ hsome _
      exact ⟨hsome, fun hnone => ⟨hnone, fun _ h => absurd h (by simp)⟩⟩
    | cons a as ih =>
      intro st hlt hsome hnone
      simp only [List.foldl_cons]
      have ha_lt : a < m := hlt a List.mem_cons_self
      have has_lt : ∀ x ∈ as, x < m := fun x hx => hlt x (List.mem_cons_of_mem a hx)
      by_cases hu : (!used[a]!) = true
      · have huf : used[a]! = false := by cases hc : used[a]! <;> simp_all
        simp only [hu, ↓reduceIte]
        by_cases hgt : (rowNnz[a]! > 0 && rowNnz[a]! < st.2) = true
        · simp only [hgt, ↓reduceIte]
          have hpos : 0 < rowNnz[a]! := by simp at hgt; omega
          have hrec := ih (some a, rowNnz[a]!) has_lt
            (fun p hp => by cases hp; exact ⟨ha_lt, huf, hpos, rfl⟩) (fun h => by simp at h)
          refine ⟨hrec.1, fun h => by have := (hrec.2 h).1; simp at this⟩
        · simp only [hgt, Bool.false_eq_true, ↓reduceIte]
          have hrec := ih st has_lt hsome hnone
          refine ⟨hrec.1, fun h => ?_⟩
          have ⟨hst_none, has_zero⟩ := hrec.2 h
          refine ⟨hst_none, fun r hr hru => ?_⟩
          rcases List.mem_cons.mp hr with rfl | hr'
          · have hst2 := hnone hst_none
            have hle := hcnt_le r ha_lt
            simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at hgt
            by_contra hnz
            have := hgt (by omega)
            omega
          · exact has_zero r hr' hru
      · simp only [hu, Bool.false_eq_true, ↓reduceIte]
        have hrec := ih st has_lt hsome hnone
        refine ⟨hrec.1, fun h => ?_⟩
        have ⟨hst_none, has_zero⟩ := hrec.2 h
        refine ⟨hst_none, fun r hr hru => ?_⟩
        rcases List.mem_cons.mp hr with rfl | hr'
        · simp [hru] at hu
        · exact has_zero r hr' hru
  have h := hgen (List.range m) (none, nv + 1) (fun x hx => List.mem_range.mp hx)
    (fun _ h => by simp at h) (fun _ => rfl)
  exact ⟨fun p hp => let t := h.1 p hp; ⟨t.1, t.2.1, t.2.2.1⟩,
    fun hnone r hr hru => (h.2 hnone).2 r (List.mem_range.mpr hr) hru⟩

private lemma findPivCol_spec (nv : Nat) (row : Array Rat) :
    (∀ col, findPivCol nv row = some col → col < nv ∧ row[col]! ≠ 0) ∧
    (findPivCol nv row = none → ∀ j < nv, row[j]! = 0) := by
  have hgen : ∀ (l : List Nat) (acc : Option Nat),
      (∀ x ∈ l, x < nv) →
      (∀ col, acc = some col → col < nv ∧ row[col]! ≠ 0) →
      let res := l.foldl (fun (pivCol : Option Nat) j =>
        if pivCol.isNone = true then
          if (row[j]! != 0) = true then some j else pivCol
        else pivCol) acc
      (∀ col, res = some col → col < nv ∧ row[col]! ≠ 0) ∧
      (res = none → acc = none ∧ ∀ j ∈ l, row[j]! = 0) := by
    intro l
    induction l with
    | nil =>
      intro acc _ hacc
      exact ⟨hacc, fun h => ⟨h, fun _ hm => absurd hm (by simp)⟩⟩
    | cons a as ih =>
      intro acc hlt hacc
      simp only [List.foldl_cons]
      have ha_lt : a < nv := hlt a List.mem_cons_self
      have has_lt : ∀ x ∈ as, x < nv := fun x hx => hlt x (List.mem_cons_of_mem a hx)
      cases acc with
      | some c =>
        simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
        have hrec := ih (some c) has_lt hacc
        exact ⟨hrec.1, fun h => by have := (hrec.2 h).1; simp at this⟩
      | none =>
        simp only [Option.isNone_none, ↓reduceIte]
        by_cases hnz : (row[a]! != 0) = true
        · simp only [hnz, ↓reduceIte]
          have hne : row[a]! ≠ 0 := by simpa using hnz
          have hrec := ih (some a) has_lt (fun col hc => by cases hc; exact ⟨ha_lt, hne⟩)
          exact ⟨hrec.1, fun h => by have := (hrec.2 h).1; simp at this⟩
        · have hnzf : (row[a]! != 0) = false := by cases hc : (row[a]! != 0) <;> simp_all
          simp only [hnzf, Bool.false_eq_true, ↓reduceIte]
          have hz : row[a]! = 0 := by simpa using hnzf
          have hrec := ih none has_lt (fun _ h => by simp at h)
          refine ⟨hrec.1, fun h => ⟨trivial, fun j hj => ?_⟩⟩
          rcases List.mem_cons.mp hj with rfl | hj'
          · exact hz
          · exact (hrec.2 h).2 j hj'
  have h := hgen (List.range nv) none (fun x hx => List.mem_range.mp hx) (fun _ h => by simp at h)
  exact ⟨h.1, fun hnone j hj => (h.2 hnone).2 j (List.mem_range.mpr hj)⟩

private lemma collectNzCols_spec (k : Nat) (scaledRow : Array Rat) :
    let nz := (collectNzCols k scaledRow).toList
    (nz.map Prod.fst).Nodup ∧
    (∀ p ∈ nz, p.1 < k ∧ p.2 = scaledRow[p.1]! ∧ p.2 ≠ 0) ∧
    (∀ j < k, scaledRow[j]! ≠ 0 → j ∈ nz.map Prod.fst) := by
  have hgen : ∀ (l : List Nat) (acc : Array (Nat × Rat)),
      l.Nodup → (∀ x ∈ l, x < k) →
      (acc.toList.map Prod.fst).Nodup →
      (∀ p ∈ acc.toList, p.1 ∉ l) →
      (∀ p ∈ acc.toList, p.1 < k ∧ p.2 = scaledRow[p.1]! ∧ p.2 ≠ 0) →
      let res := (l.foldl (fun (nzCols : Array (Nat × Rat)) j =>
        let v := scaledRow[j]!
        if (v != 0) = true then nzCols.push (j, v) else nzCols) acc).toList
      (res.map Prod.fst).Nodup ∧
      (∀ p ∈ res, p.1 < k ∧ p.2 = scaledRow[p.1]! ∧ p.2 ≠ 0) ∧
      (∀ j, j ∈ res.map Prod.fst ↔ j ∈ acc.toList.map Prod.fst ∨ (j ∈ l ∧ scaledRow[j]! ≠ 0)) := by
    intro l
    induction l with
    | nil =>
      intro acc _ _ hnd _ hinv
      exact ⟨hnd, hinv, fun j => by simp⟩
    | cons a as ih =>
      intro acc hnd_l hlt hnd_acc hdisj hinv
      simp only [List.foldl_cons]
      have hnd_l' := List.nodup_cons.mp hnd_l
      have ha_lt : a < k := hlt a List.mem_cons_self
      have has_lt : ∀ x ∈ as, x < k := fun x hx => hlt x (List.mem_cons_of_mem a hx)
      by_cases hnz : (scaledRow[a]! != 0) = true
      · simp only [hnz, ↓reduceIte]
        have hne : scaledRow[a]! ≠ 0 := by simpa using hnz
        have ha_not_acc : a ∉ acc.toList.map Prod.fst := by
          intro hmem
          rcases List.mem_map.mp hmem with ⟨p, hp, rfl⟩
          exact hdisj p hp List.mem_cons_self
        have hnd_next : ((acc.push (a, scaledRow[a]!)).toList.map Prod.fst).Nodup := by
          rw [Array.toList_push, List.map_append, List.map_singleton, List.nodup_append]
          refine ⟨hnd_acc, List.nodup_singleton a, fun x hx y hy heq => ?_⟩
          simp only [List.mem_singleton] at hy; subst hy; subst heq
          exact ha_not_acc hx
        have hdisj_next : ∀ p ∈ (acc.push (a, scaledRow[a]!)).toList, p.1 ∉ as := by
          intro p hp
          rw [Array.toList_push, List.mem_append, List.mem_singleton] at hp
          rcases hp with hp | rfl
          · exact fun h => hdisj p hp (List.mem_cons_of_mem a h)
          · exact hnd_l'.1
        have hinv_next : ∀ p ∈ (acc.push (a, scaledRow[a]!)).toList, p.1 < k ∧ p.2 = scaledRow[p.1]! ∧ p.2 ≠ 0 := by
          intro p hp
          rw [Array.toList_push, List.mem_append, List.mem_singleton] at hp
          rcases hp with hp | rfl
          · exact hinv p hp
          · exact ⟨ha_lt, rfl, hne⟩
        have hrec := ih (acc.push (a, scaledRow[a]!)) hnd_l'.2 has_lt hnd_next hdisj_next hinv_next
        refine ⟨hrec.1, hrec.2.1, fun j => ?_⟩
        rw [hrec.2.2 j, Array.toList_push, List.map_append, List.map_singleton, List.mem_append, List.mem_singleton, List.mem_cons]
        constructor
        · rintro ((h | rfl) | ⟨hj, hne'⟩)
          · exact Or.inl h
          · exact Or.inr ⟨Or.inl rfl, hne⟩
          · exact Or.inr ⟨Or.inr hj, hne'⟩
        · rintro (h | ⟨rfl | hj, hne'⟩)
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr ⟨hj, hne'⟩
      · simp only [hnz, Bool.false_eq_true, ↓reduceIte]
        have hz : scaledRow[a]! = 0 := by simpa using hnz
        have hrec := ih acc hnd_l'.2 has_lt hnd_acc
          (fun p hp h => hdisj p hp (List.mem_cons_of_mem a h)) hinv
        refine ⟨hrec.1, hrec.2.1, fun j => ?_⟩
        rw [hrec.2.2 j, List.mem_cons]
        constructor
        · rintro (h | ⟨hj, hne'⟩)
          · exact Or.inl h
          · exact Or.inr ⟨Or.inr hj, hne'⟩
        · rintro (h | ⟨rfl | hj, hne'⟩)
          · exact Or.inl h
          · exact absurd hz hne'
          · exact Or.inr ⟨hj, hne'⟩
  have h := hgen (List.range k) #[] List.nodup_range (fun x hx => List.mem_range.mp hx)
    (by simp) (fun _ h => by simp at h) (fun _ h => by simp at h)
  exact ⟨h.1, h.2.1, fun j hj hne => (h.2.2 j).mpr (Or.inr ⟨List.mem_range.mpr hj, hne⟩)⟩

private lemma elimRow_spec (nv k : Nat) (hnv : nv ≤ k) (factor : Rat)
    (scaledRow : Array Rat) (row : Array Rat) (hsz : row.size = k) :
    let nzCols := collectNzCols k scaledRow
    let res := elimRow nv factor nzCols row (countNnzRow nv row)
    res.1.size = k ∧
    (∀ j < k, res.1[j]! = row[j]! - factor * scaledRow[j]!) ∧
    res.2 = countNnzRow nv res.1 := by
  have hgen : ∀ (l : List (Nat × Rat)) (r0 : Array Rat),
      r0.size = k →
      (l.map Prod.fst).Nodup →
      (∀ p ∈ l, p.1 < k ∧ p.2 = scaledRow[p.1]!) →
      let res := l.foldl (fun (st : Array Rat × Nat) (p : Nat × Rat) =>
        let oldVal := st.1[p.1]!
        let newVal := oldVal - factor * p.2
        let cnt' :=
          if p.1 < nv then
            if (oldVal == 0 && newVal != 0) = true then st.2 + 1
            else if (oldVal != 0 && newVal == 0) = true then st.2 - 1
            else st.2
          else st.2
        (st.1.set! p.1 newVal, cnt')) (r0, countNnzRow nv r0)
      res.1.size = k ∧
      (∀ j < k, res.1[j]! = if j ∈ l.map Prod.fst then r0[j]! - factor * scaledRow[j]! else r0[j]!) ∧
      res.2 = countNnzRow nv res.1 := by
    intro l
    induction l with
    | nil =>
      intro r0 hr0 _ _
      exact ⟨hr0, fun _ _ => by simp, rfl⟩
    | cons p ps ih =>
      intro r0 hr0 hnd hinv
      simp only [List.foldl_cons, List.map_cons, List.nodup_cons] at hnd ⊢
      have hp := hinv p List.mem_cons_self
      have hps : ∀ q ∈ ps, q.1 < k ∧ q.2 = scaledRow[q.1]! := fun q hq => hinv q (List.mem_cons_of_mem p hq)
      have hcnt1 : (if p.1 < nv then
          if (r0[p.1]! == 0 && r0[p.1]! - factor * p.2 != 0) = true then countNnzRow nv r0 + 1
          else if (r0[p.1]! != 0 && r0[p.1]! - factor * p.2 == 0) = true then countNnzRow nv r0 - 1
          else countNnzRow nv r0
        else countNnzRow nv r0) = countNnzRow nv (r0.set! p.1 (r0[p.1]! - factor * p.2)) := by
        rw [countNnzRow_set!_of_le nv k hnv r0 hr0 p.1 hp.1]
      rw [hcnt1]
      have hr1_sz : (r0.set! p.1 (r0[p.1]! - factor * p.2)).size = k := by rw [array_size_set!, hr0]
      have hrec := ih _ hr1_sz hnd.2 hps
      refine ⟨hrec.1, fun j hj => ?_, hrec.2.2⟩
      rw [hrec.2.1 j hj]; simp only [List.mem_cons]
      by_cases hjm : j ∈ ps.map Prod.fst
      · have hne : p.1 ≠ j := fun heq => hnd.1 (heq ▸ hjm)
        simp only [hjm, ↓reduceIte, or_true]
        rw [array_getElem!_set! r0 p.1 j _ (hr0 ▸ hp.1) (hr0 ▸ hj)]
        simp [hne]
      · simp only [hjm, ↓reduceIte, or_false]
        rw [array_getElem!_set! r0 p.1 j _ (hr0 ▸ hp.1) (hr0 ▸ hj)]
        by_cases hpj : p.1 = j
        · subst hpj; simp [hp.2]
        · have hjp : j ≠ p.1 := Ne.symm hpj
          simp [hpj, hjp]
  have hnz := collectNzCols_spec k scaledRow
  have h := hgen (collectNzCols k scaledRow).toList row hsz hnz.1 (fun p hp => ⟨(hnz.2.1 p hp).1, (hnz.2.1 p hp).2.1⟩)
  refine ⟨h.1, fun j hj => ?_, h.2.2⟩
  dsimp only [elimRow]
  rw [h.2.1 j hj]
  by_cases hmem : j ∈ (collectNzCols k scaledRow).toList.map Prod.fst
  · simp [hmem]
  · simp only [hmem, ↓reduceIte]
    have h0 : scaledRow[j]! = 0 := by
      by_contra hne
      exact hmem (hnz.2.2 j hj hne)
    rw [h0, mul_zero, sub_zero]

/-! ### Main `gaussJordanArray` Invariant -/

private structure GJInv {m k : Nat} (M : Matrix (Fin m) (Fin k) Rat) (nv : Nat) (hnv : nv ≤ k)
    (st : Array (Array Rat) × Array Nat × Array Bool) : Prop where
  mat_size : st.1.size = m
  row_size : ∀ r < m, st.1[r]!.size = k
  nnz_size : st.2.1.size = m
  used_size : st.2.2.size = m
  nnz_eq : ∀ r < m, st.2.1[r]! = countNnzRow nv st.1[r]!
  sol_iff : ∀ (v : Fin nv → Rat) (c : Rat) (rhsCol : Nat) (hrhs : rhsCol < k),
    (∀ r < m, (∑ j : Fin nv, (st.1[r]!)[j.val]! * v j) = c * (st.1[r]!)[rhsCol]!) ↔
    (∀ i : Fin m, (∑ j : Fin nv, M i ⟨j.val, by omega⟩ * v j) = c * M i ⟨rhsCol, hrhs⟩)
  pivots : ∀ r < m, st.2.2[r]! = true →
    ∃ col < nv, (st.1[r]!)[col]! = 1 ∧ ∀ r' < m, r' ≠ r → (st.1[r']!)[col]! = 0

private lemma countNnzRow_le (nv : Nat) (row : Array Rat) : countNnzRow nv row ≤ nv := by
  rw [countNnzRow_eq_countP]
  exact le_trans List.countP_le_length (by simp)

private lemma gjStep_preserves {m k : Nat} (M : Matrix (Fin m) (Fin k) Rat) (nv : Nat) (hnv : nv ≤ k)
    (st : Array (Array Rat) × Array Nat × Array Bool) (hinv : GJInv M nv hnv st) :
    let st' := gjStep m k nv st
    GJInv M nv hnv st' ∧
    ((∀ r < m, st.2.2[r]! = false → ∀ j < nv, (st.1[r]!)[j]! = 0) ∨
     (List.range m).countP (fun r => st'.2.2[r]!) = (List.range m).countP (fun r => st.2.2[r]!) + 1) := by
  rcases st with ⟨mat0, rowNnz0, used0⟩
  dsimp only [gjStep]
  have hbest := findBestRow_spec m nv used0 rowNnz0 (fun r hr => by rw [hinv.nnz_eq r hr]; exact countNnzRow_le nv _)
  cases hbr : (findBestRow m nv used0 rowNnz0).1 with
  | none =>
    dsimp only
    refine ⟨hinv, Or.inl ?_⟩
    intro r hr huf
    have h0 := hbest.2 hbr r hr huf
    rw [hinv.nnz_eq r hr, countNnzRow_eq_zero_iff] at h0
    exact h0
  | some p =>
    dsimp only
    obtain ⟨hp_lt, hp_unused, hp_pos⟩ := hbest.1 p hbr
    have hpiv := findPivCol_spec nv mat0[p]!
    cases hpc : findPivCol nv mat0[p]! with
    | none =>
      exfalso
      have hall0 := hpiv.2 hpc
      have h0 : countNnzRow nv mat0[p]! = 0 := (countNnzRow_eq_zero_iff nv _).mpr hall0
      have hnnz_p := hinv.nnz_eq p hp_lt
      dsimp only at hnnz_p
      omega
    | some col =>
      obtain ⟨hcol_lt, hcol_ne⟩ := hpiv.1 col hpc
      dsimp only
      let used' := used0.set! p true
      let inv : Rat := ((mat0[p]!)[col]!)⁻¹
      have hinv_ne : inv ≠ 0 := inv_ne_zero hcol_ne
      let scaledRow := mat0[p]!.map (fun v => if v == 0 then 0 else v * inv)
      have hsc_sz : scaledRow.size = k := by simp [scaledRow, hinv.row_size p hp_lt]
      have hsc_get : ∀ j < k, scaledRow[j]! = (mat0[p]!)[j]! * inv := by
        intro j hj
        have hjp : j < mat0[p]!.size := by rw [hinv.row_size p hp_lt]; exact hj
        rw [getElem!_pos scaledRow j (by rw [hsc_sz]; exact hj)]
        rw [getElem!_pos mat0[p]! j hjp]
        simp only [scaledRow, Array.getElem_map]
        by_cases h0 : (mat0[p]!)[j]'hjp = 0
        · simp [h0]
        · simp [h0]
      have hsc_col : scaledRow[col]! = 1 := by
        rw [hsc_get col (by omega)]
        exact mul_inv_cancel₀ hcol_ne
      let mat1 := mat0.set! p scaledRow
      have hmat1_sz : mat1.size = m := by rw [array_size_set!, hinv.mat_size]
      have hmat1_get : ∀ r < m, mat1[r]! = if r = p then scaledRow else mat0[r]! := by
        intro r hr
        rw [array_getElem!_set! mat0 p r scaledRow (hinv.mat_size ▸ hp_lt) (hinv.mat_size ▸ hr)]
        by_cases h : p = r
        · subst h; simp
        · simp [h, Ne.symm h]
      let nzCols := collectNzCols k scaledRow
      -- Analyze the elimination fold over List.range m
      have helim_fold : ∀ (l : List Nat) (s0 : Array (Array Rat) × Array Nat),
          l.Nodup → (∀ r ∈ l, r < m) →
          s0.1.size = m → s0.2.size = m →
          (∀ r < m, s0.1[r]!.size = k) →
          (∀ r < m, r ≠ p → s0.2[r]! = countNnzRow nv s0.1[r]!) →
          s0.1[p]! = scaledRow →
          let res := l.foldl (fun (s : Array (Array Rat) × Array Nat) r =>
            if (r != p) = true then
              let factor := (s.1[r]!)[col]!
              if (factor != 0) = true then
                let row := s.1[r]!
                let cnt := s.2[r]!
                let matTmp := s.1.set! r #[]
                let er := elimRow nv factor nzCols row cnt
                (matTmp.set! r er.1, s.2.set! r er.2)
              else s
            else s) s0
          res.1.size = m ∧ res.2.size = m ∧
          (∀ r < m, res.1[r]!.size = k) ∧
          (∀ r < m, r ≠ p → res.2[r]! = countNnzRow nv res.1[r]!) ∧
          res.1[p]! = scaledRow ∧
          (∀ r < m, ∀ j < k,
            (res.1[r]!)[j]! =
              if r ∈ l ∧ r ≠ p then (s0.1[r]!)[j]! - (s0.1[r]!)[col]! * scaledRow[j]!
              else (s0.1[r]!)[j]!) := by
        intro l
        induction l with
        | nil =>
          intro s0 _ _ hs1 hs2 hrow hnnz hp0
          exact ⟨hs1, hs2, hrow, hnnz, hp0, fun _ _ _ _ => by simp⟩
        | cons a as ih =>
          intro s0 hnd hlt hs1 hs2 hrow hnnz hp0
          simp only [List.foldl_cons]
          have hnd' := List.nodup_cons.mp hnd
          have ha_lt : a < m := hlt a List.mem_cons_self
          have has_lt : ∀ r ∈ as, r < m := fun r hr => hlt r (List.mem_cons_of_mem a hr)
          by_cases hap : a = p
          · subst hap
            simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
            have hrec := ih s0 hnd'.2 has_lt hs1 hs2 hrow hnnz hp0
            refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1, fun r hr j hj => ?_⟩
            rw [hrec.2.2.2.2.2 r hr j hj]
            simp only [List.mem_cons]
            by_cases hrp : r = a
            · subst hrp; simp
            · simp [hrp]
          · have hne_b : (a != p) = true := bne_iff_ne.mpr hap
            simp only [hne_b, ↓reduceIte]
            by_cases hfac : ((s0.1[a]!)[col]! != 0) = true
            · simp only [hfac, ↓reduceIte]
              have ha_cnt : s0.2[a]! = countNnzRow nv s0.1[a]! := hnnz a ha_lt hap
              have her := elimRow_spec nv k hnv ((s0.1[a]!)[col]!) scaledRow s0.1[a]! (hrow a ha_lt)
              rw [← ha_cnt] at her
              let s1 : Array (Array Rat) × Array Nat :=
                ((s0.1.set! a #[]).set! a (elimRow nv ((s0.1[a]!)[col]!) nzCols s0.1[a]! s0.2[a]!).1,
                 s0.2.set! a (elimRow nv ((s0.1[a]!)[col]!) nzCols s0.1[a]! s0.2[a]!).2)
              have hs1_1 : s1.1.size = m := by simp [s1, hs1]
              have hs1_2 : s1.2.size = m := by simp [s1, hs2]
              have hs1_get : ∀ r < m, s1.1[r]! = if r = a then (elimRow nv ((s0.1[a]!)[col]!) nzCols s0.1[a]! s0.2[a]!).1 else s0.1[r]! := by
                intro r hr
                dsimp only [s1]
                have htmp_sz : (s0.1.set! a #[]).size = m := by rw [array_size_set!, hs1]
                rw [array_getElem!_set! (s0.1.set! a #[]) a r _ (htmp_sz ▸ ha_lt) (htmp_sz ▸ hr)]
                by_cases har : a = r
                · subst har; simp
                · simp only [har, ↓reduceIte, Ne.symm har]
                  rw [array_getElem!_set! s0.1 a r #[] (hs1 ▸ ha_lt) (hs1 ▸ hr)]
                  simp [har]
              have hs1_row : ∀ r < m, s1.1[r]!.size = k := by
                intro r hr; rw [hs1_get r hr]; split_ifs
                · exact her.1
                · exact hrow r hr
              have hs1_nnz : ∀ r < m, r ≠ p → s1.2[r]! = countNnzRow nv s1.1[r]! := by
                intro r hr hrp
                dsimp only [s1]
                rw [hs1_get r hr, array_getElem!_set! s0.2 a r _ (hs2 ▸ ha_lt) (hs2 ▸ hr)]
                by_cases har : a = r
                · subst har; simp only [↓reduceIte]; exact her.2.2
                · simp [har, Ne.symm har, hnnz r hr hrp]
              have hs1_p : s1.1[p]! = scaledRow := by
                rw [hs1_get p hp_lt]; simp [Ne.symm hap, hp0]
              have hrec := ih s1 hnd'.2 has_lt hs1_1 hs1_2 hs1_row hs1_nnz hs1_p
              refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1, fun r hr j hj => ?_⟩
              rw [hrec.2.2.2.2.2 r hr j hj]; simp only [List.mem_cons]
              by_cases hra : r = a
              · subst hra
                simp only [hnd'.1, false_and, ↓reduceIte, true_or, hap, ne_eq, not_false_eq_true, and_self]
                rw [hs1_get r hr]; simp only [↓reduceIte]; exact her.2.1 j hj
              · rw [hs1_get r hr]; simp [hra]
            · simp only [hfac, Bool.false_eq_true, ↓reduceIte]
              have hfac0 : (s0.1[a]!)[col]! = 0 := by simpa using hfac
              have hrec := ih s0 hnd'.2 has_lt hs1 hs2 hrow hnnz hp0
              refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1, fun r hr j hj => ?_⟩
              rw [hrec.2.2.2.2.2 r hr j hj]; simp only [List.mem_cons]
              by_cases hra : r = a
              · subst hra
                simp only [hnd'.1, false_and, ↓reduceIte, true_or, hap, ne_eq, not_false_eq_true, and_self, hfac0, zero_mul, sub_zero]
              · simp [hra]
      have hf := helim_fold (List.range m) (mat1, rowNnz0) List.nodup_range
        (fun r hr => List.mem_range.mp hr) hmat1_sz hinv.nnz_size
        (fun r hr => by rw [hmat1_get r hr]; split_ifs; exact hsc_sz; exact hinv.row_size r hr)
        (fun r hr hrp => by rw [hmat1_get r hr]; simp [hrp, hinv.nnz_eq r hr])
        (by rw [hmat1_get p hp_lt]; simp)
      set res := (List.range m).foldl (fun (s : Array (Array Rat) × Array Nat) r =>
        if (r != p) = true then
          let factor := (s.1[r]!)[col]!
          if (factor != 0) = true then
            let row := s.1[r]!
            let cnt := s.2[r]!
            let matTmp := s.1.set! r #[]
            let er := elimRow nv factor nzCols row cnt
            (matTmp.set! r er.1, s.2.set! r er.2)
          else s
        else s) (mat1, rowNnz0)
      have hres_entry : ∀ r < m, ∀ j < k,
          (res.1[r]!)[j]! =
            if r = p then (mat0[p]!)[j]! * inv
            else (mat0[r]!)[j]! - (mat0[r]!)[col]! * ((mat0[p]!)[j]! * inv) := by
        intro r hr j hj
        rw [hf.2.2.2.2.2 r hr j hj]
        by_cases hrp : r = p
        · subst hrp
          simp only [↓reduceIte]
          rw [hmat1_get r hr]; simp [hsc_get j hj]
        · simp only [List.mem_range.mpr hr, hrp, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
          rw [hmat1_get r hr]; simp [hrp, hsc_get j hj]
      have hp_nnz_eq : res.2[p]! = countNnzRow nv res.1[p]! := by
        have hstay_p : ∀ (l : List Nat) (s0 : Array (Array Rat) × Array Nat),
            s0.2.size = m →
            (l.foldl (fun (s : Array (Array Rat) × Array Nat) r =>
              if (r != p) = true then
                let factor := (s.1[r]!)[col]!
                if (factor != 0) = true then
                  let row := s.1[r]!
                  let cnt := s.2[r]!
                  let matTmp := s.1.set! r #[]
                  let er := elimRow nv factor nzCols row cnt
                  (matTmp.set! r er.1, s.2.set! r er.2)
                else s
              else s) s0).2[p]! = s0.2[p]! := by
          intro l
          induction l with
          | nil => intro _ _; rfl
          | cons a as ih =>
            intro s0 hs0
            simp only [List.foldl_cons]
            by_cases hap : (a != p) = true
            · simp only [hap, ↓reduceIte]
              by_cases hfac : ((s0.1[a]!)[col]! != 0) = true
              · simp only [hfac, ↓reduceIte]
                rw [ih _ (by rw [array_size_set!, hs0])]
                by_cases ha_lt : a < m
                · rw [array_getElem!_set! s0.2 a p _ (hs0 ▸ ha_lt) (hs0 ▸ hp_lt)]
                  have hne : a ≠ p := bne_iff_ne.mp hap
                  simp [hne]
                · have hnot : ¬ a < s0.2.size := by omega
                  simp [Array.set!, Array.setIfInBounds, hnot]
              · simp only [hfac, Bool.false_eq_true, ↓reduceIte]; exact ih s0 hs0
            · simp only [hap, Bool.false_eq_true, ↓reduceIte]; exact ih s0 hs0
        rw [hstay_p (List.range m) (mat1, rowNnz0) hinv.nnz_size, hf.2.2.2.2.1, hinv.nnz_eq p hp_lt]
        rw [countNnzRow_eq_countP, countNnzRow_eq_countP]
        apply List.countP_congr
        intro j hj
        have hj_lt : j < k := by rw [List.mem_range] at hj; omega
        rw [hsc_get j hj_lt]
        simp [mul_eq_zero, hinv_ne]
      change GJInv M nv hnv (res.1, res.2, used') ∧ _
      constructor
      · refine ⟨hf.1, hf.2.2.1, hf.2.1, by rw [array_size_set!, hinv.used_size], ?_, ?_, ?_⟩
        · intro r hr
          by_cases hrp : r = p
          · subst hrp; exact hp_nnz_eq
          · exact hf.2.2.2.1 r hr hrp
        · intro v c rhsCol hrhs
          rw [← hinv.sol_iff v c rhsCol hrhs]
          constructor
          · intro hnew r hr
            have hrow_p : (∑ j : Fin nv, (mat0[p]!)[j.val]! * v j) = c * (mat0[p]!)[rhsCol]! := by
              have hp_eq := hnew p hp_lt
              have h1 : (∑ j : Fin nv, (res.1[p]!)[j.val]! * v j) =
                  (∑ j : Fin nv, (mat0[p]!)[j.val]! * v j) * inv := by
                rw [Finset.sum_mul]
                apply Finset.sum_congr rfl
                intro j _
                rw [hres_entry p hp_lt j.val (by omega)]; simp; ring
              rw [h1, hres_entry p hp_lt rhsCol hrhs] at hp_eq
              simp only [↓reduceIte] at hp_eq
              have : (∑ j : Fin nv, (mat0[p]!)[j.val]! * v j) * inv = (c * (mat0[p]!)[rhsCol]!) * inv := by
                linarith
              exact mul_right_cancel₀ hinv_ne this
            by_cases hrp : r = p
            · subst hrp; exact hrow_p
            · have hr_eq := hnew r hr
              have h1 : (∑ j : Fin nv, (res.1[r]!)[j.val]! * v j) =
                  (∑ j : Fin nv, (mat0[r]!)[j.val]! * v j) -
                  (mat0[r]!)[col]! * inv * (∑ j : Fin nv, (mat0[p]!)[j.val]! * v j) := by
                rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
                apply Finset.sum_congr rfl
                intro j _
                rw [hres_entry r hr j.val (by omega)]
                simp [hrp]; ring
              rw [h1, hres_entry r hr rhsCol hrhs, hrow_p] at hr_eq
              simp only [hrp, ↓reduceIte] at hr_eq
              linarith
          · intro hold r hr
            by_cases hrp : r = p
            · subst hrp
              rw [hres_entry r hr rhsCol hrhs]
              simp only [↓reduceIte]
              have h1 : (∑ j : Fin nv, (res.1[r]!)[j.val]! * v j) =
                  (∑ j : Fin nv, (mat0[r]!)[j.val]! * v j) * inv := by
                rw [Finset.sum_mul]
                apply Finset.sum_congr rfl
                intro j _
                rw [hres_entry r hr j.val (by omega)]; simp; ring
              rw [h1, hold r hr]; ring
            · rw [hres_entry r hr rhsCol hrhs]
              simp only [hrp, ↓reduceIte]
              have h1 : (∑ j : Fin nv, (res.1[r]!)[j.val]! * v j) =
                  (∑ j : Fin nv, (mat0[r]!)[j.val]! * v j) -
                  (mat0[r]!)[col]! * inv * (∑ j : Fin nv, (mat0[p]!)[j.val]! * v j) := by
                rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
                apply Finset.sum_congr rfl
                intro j _
                rw [hres_entry r hr j.val (by omega)]
                simp [hrp]; ring
              rw [h1, hold r hr, hold p hp_lt]; ring
        · intro r hr hused_r
          rw [array_getElem!_set! used0 p r true (hinv.used_size ▸ hp_lt) (hinv.used_size ▸ hr)] at hused_r
          by_cases hpr : p = r
          · subst hpr
            refine ⟨col, hcol_lt, ?_, ?_⟩
            · rw [hres_entry p hp_lt col (by omega)]
              simp [inv, mul_inv_cancel₀ hcol_ne]
            · intro r' hr' hne
              rw [hres_entry r' hr' col (by omega)]
              simp [hne, inv, mul_inv_cancel₀ hcol_ne]
          · simp only [hpr, ↓reduceIte] at hused_r
            obtain ⟨c_old, hc_lt, hc_one, hc_zero⟩ := hinv.pivots r hr hused_r
            have hp_c0 : (mat0[p]!)[c_old]! = 0 := hc_zero p hp_lt hpr
            refine ⟨c_old, hc_lt, ?_, ?_⟩
            · rw [hres_entry r hr c_old (by omega)]
              simp [Ne.symm hpr, hp_c0, hc_one]
            · intro r' hr' hne
              rw [hres_entry r' hr' c_old (by omega)]
              by_cases hr'p : r' = p
              · subst hr'p; simp [hp_c0]
              · simp [hr'p, hp_c0, hc_zero r' hr' hne]
      · right
        have hcount_inc : ∀ (l : List Nat), l.Nodup → (∀ x ∈ l, x < m) → p ∈ l →
            l.countP (fun r => used'[r]!) = l.countP (fun r => used0[r]!) + 1 := by
          intro l
          induction l with
          | nil => intro _ _ h; simp at h
          | cons a as ih =>
            intro hnd hlt hmem
            have hnd' := List.nodup_cons.mp hnd
            have ha_lt : a < m := hlt a List.mem_cons_self
            have has_lt : ∀ x ∈ as, x < m := fun x hx => hlt x (List.mem_cons_of_mem a hx)
            simp only [List.countP_cons, used']
            rw [array_getElem!_set! used0 p a true (hinv.used_size ▸ hp_lt) (hinv.used_size ▸ ha_lt)]
            rcases List.mem_cons.mp hmem with rfl | hmem'
            · simp only [↓reduceIte, hp_unused]
              have hsame : as.countP (fun r => (used0.set! p true)[r]!) = as.countP (fun r => used0[r]!) := by
                apply List.countP_congr
                intro r hr
                have hne : p ≠ r := fun heq => hnd'.1 (heq ▸ hr)
                rw [array_getElem!_set! used0 p r true (hinv.used_size ▸ hp_lt) (hinv.used_size ▸ has_lt r hr)]
                simp [hne]
              rw [hsame]; simp
            · have hne : p ≠ a := fun heq => hnd'.1 (heq ▸ hmem')
              simp only [hne, ↓reduceIte]
              have hrec := ih hnd'.2 has_lt hmem'
              simp only [used'] at hrec
              rw [hrec]
              cases used0[a]! <;> simp
        exact hcount_inc (List.range m) List.nodup_range (fun x hx => List.mem_range.mp hx) (List.mem_range.mpr hp_lt)

private lemma gaussJordanArray_spec {m k : Nat} (M : Matrix (Fin m) (Fin k) Rat) (numVars : Nat) :
    let nv := min numVars k
    let mat := gaussJordanArray M numVars
    ∃ (used : Array Bool),
      mat.size = m ∧
      (∀ r < m, mat[r]!.size = k) ∧
      used.size = m ∧
      (∀ (v : Fin nv → Rat) (c : Rat) (rhsCol : Nat) (hrhs : rhsCol < k),
        (∀ r < m, (∑ j : Fin nv, (mat[r]!)[j.val]! * v j) = c * (mat[r]!)[rhsCol]!) ↔
        (∀ i : Fin m, (∑ j : Fin nv, M i ⟨j.val, by omega⟩ * v j) = c * M i ⟨rhsCol, hrhs⟩)) ∧
      (∀ r < m, used[r]! = true →
        ∃ col < nv, (mat[r]!)[col]! = 1 ∧ ∀ r' < m, r' ≠ r → (mat[r']!)[col]! = 0) ∧
      (∀ r < m, used[r]! = false → ∀ j < nv, (mat[r]!)[j]! = 0) := by
  let nv := min numVars k
  have hnv : nv ≤ k := Nat.min_le_right numVars k
  let mat0 : Array (Array Rat) := Array.ofFn (n := m) fun i => Array.ofFn (n := k) fun j => M i j
  let rowNnz0 : Array Nat := Array.ofFn (n := m) fun i => countNnzRow nv mat0[i.val]!
  let used0 : Array Bool := Array.replicate m false
  have hinit : GJInv M nv hnv (mat0, rowNnz0, used0) := by
    refine ⟨by simp [mat0], fun r hr => by simp [mat0, getElem!_pos, hr], by simp [rowNnz0], by simp [used0],
      fun r hr => by simp [rowNnz0, getElem!_pos, hr], ?_, fun r hr h => by simp [used0, getElem!_pos, hr] at h⟩
    intro v c rhsCol hrhs
    constructor
    · intro h i
      have hi := h i.val i.isLt
      have hmat0 : ∀ (j : Nat) (hj : j < k), (mat0[i.val]!)[j]! = M i ⟨j, hj⟩ := fun j hj => by
        simp [mat0, getElem!_pos, i.isLt, hj]
      rw [hmat0 rhsCol hrhs] at hi
      rw [← hi]
      apply Finset.sum_congr rfl
      intro j _
      rw [hmat0 j.val (by omega)]
    · intro h r hr
      have hi := h ⟨r, hr⟩
      have hmat0 : ∀ (j : Nat) (hj : j < k), (mat0[r]!)[j]! = M ⟨r, hr⟩ ⟨j, hj⟩ := fun j hj => by
        simp [mat0, getElem!_pos, hr, hj]
      rw [hmat0 rhsCol hrhs, ← hi]
      apply Finset.sum_congr rfl
      intro j _
      rw [hmat0 j.val (by omega)]
  have hsteps : ∀ (t : Nat) (st : Array (Array Rat) × Array Nat × Array Bool),
      GJInv M nv hnv st →
      let st' := (List.range t).foldl (fun s _ => gjStep m k nv s) st
      GJInv M nv hnv st' ∧
      ((∀ r < m, st'.2.2[r]! = false → ∀ j < nv, (st'.1[r]!)[j]! = 0) ∨
       (List.range m).countP (fun r => st'.2.2[r]!) ≥ (List.range m).countP (fun r => st.2.2[r]!) + t) := by
    intro t
    induction t with
    | zero => intro st hst; exact ⟨hst, Or.inr (by simp)⟩
    | succ t ih =>
      intro st hst
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have h1 := ih st hst
      set s1 := (List.range t).foldl (fun s _ => gjStep m k nv s) st
      have h2 := gjStep_preserves M nv hnv s1 h1.1
      refine ⟨h2.1, ?_⟩
      rcases h2.2 with hdone | hinc
      · left
        have hnoop : gjStep m k nv s1 = s1 := by
          rcases hs1 : s1 with ⟨s1m, s1n, s1u⟩
          have h1nnz := h1.1.nnz_eq
          rw [hs1] at h1nnz hdone
          dsimp only at h1nnz hdone
          dsimp only [gjStep]
          have hbest := findBestRow_spec m nv s1u s1n (fun r hr => by rw [h1nnz r hr]; exact countNnzRow_le nv _)
          cases hbr : (findBestRow m nv s1u s1n).1 with
          | none => rfl
          | some p =>
            obtain ⟨hp_lt, hp_u, hp_pos⟩ := hbest.1 p hbr
            have h0 : countNnzRow nv s1m[p]! = 0 := (countNnzRow_eq_zero_iff nv _).mpr (hdone p hp_lt hp_u)
            have hnnz_p := h1nnz p hp_lt; omega
        rw [hnoop]; exact hdone
      · rcases h1.2 with hdone1 | hge1
        · left
          have hnoop : gjStep m k nv s1 = s1 := by
            rcases hs1 : s1 with ⟨s1m, s1n, s1u⟩
            have h1nnz := h1.1.nnz_eq
            rw [hs1] at h1nnz hdone1
            dsimp only at h1nnz hdone1
            dsimp only [gjStep]
            have hbest := findBestRow_spec m nv s1u s1n (fun r hr => by rw [h1nnz r hr]; exact countNnzRow_le nv _)
            cases hbr : (findBestRow m nv s1u s1n).1 with
            | none => rfl
            | some p =>
              obtain ⟨hp_lt, hp_u, hp_pos⟩ := hbest.1 p hbr
              have h0 : countNnzRow nv s1m[p]! = 0 := (countNnzRow_eq_zero_iff nv _).mpr (hdone1 p hp_lt hp_u)
              have hnnz_p := h1nnz p hp_lt; omega
          rw [hnoop]; exact hdone1
        · right; omega
  have hfin := hsteps m (mat0, rowNnz0, used0) hinit
  set stFin := (List.range m).foldl (fun s _ => gjStep m k nv s) (mat0, rowNnz0, used0)
  have hterm : ∀ r < m, stFin.2.2[r]! = false → ∀ j < nv, (stFin.1[r]!)[j]! = 0 := by
    rcases hfin.2 with hdone | hge
    · exact hdone
    · intro r hr huf
      exfalso
      have heq : (List.range m).countP (fun r => stFin.2.2[r]!) = (List.range m).length :=
        le_antisymm List.countP_le_length (by simp; omega)
      rw [List.countP_eq_length] at heq
      have hr_t := heq r (List.mem_range.mpr hr)
      simp [huf] at hr_t
  rw [gaussJordanArray_eq_foldl]
  exact ⟨stFin.2.2, hfin.1.mat_size, hfin.1.row_size, hfin.1.used_size, hfin.1.sol_iff, hfin.1.pivots, hterm⟩

/-! ## Section 5: `solve_correct`, `part1_sample`, and `correctness` -/

private lemma solve_correct (instructions : List Instruction) (target : String)
    (huniq : ∃! r, specFor instructions target r) :
    specFor instructions target (solve instructions target) := by
  rcases huniq with ⟨r, hspec, huniq_r⟩
  have hsat := buildMatrix_sat instructions target r hspec
  have hhom_zero := unique_hom_zero instructions target ⟨r, hspec, huniq_r⟩
  unfold solve
  rcases hcol : collectNames instructions with ⟨names, idx⟩
  rw [hcol] at hsat hhom_zero
  rcases hsat with ⟨sIdx, hs_lt, vx, vy, hsIdx, hvx_s, hvy_s, hvx_sat, hvy_sat⟩
  dsimp only
  rw [hsIdx]
  simp only [hs_lt, ↓reduceDIte]
  let instArr := instructions.toArray
  let m := instArr.size
  let n := names.size
  let M := buildMatrix instArr idx n
  have hgj := gaussJordanArray_spec M n
  have hmin : min n (n + 2) = n := by omega
  set mat := gaussJordanArray M n
  rcases hgj with ⟨used, hmat_sz, hrow_sz, hused_sz, hsol_iff, hpivots, hunused⟩
  -- Pick one canonical pivot column for each used row
  let pivCol (r : Nat) : Nat :=
    if h : r < m ∧ used[r]! = true then Classical.choose (hpivots r h.1 h.2) else 0
  have hpivCol_spec : ∀ r < m, used[r]! = true →
      pivCol r < n ∧ (mat[r]!)[pivCol r]! = 1 ∧ ∀ r' < m, r' ≠ r → (mat[r']!)[pivCol r]! = 0 := by
    intro r hr hu
    have h : r < m ∧ used[r]! = true := ⟨hr, hu⟩
    simp only [pivCol, h]
    have hs := Classical.choose_spec (hpivots r hr hu)
    exact ⟨lt_of_lt_of_le hs.1 (Nat.min_le_left n (n + 2)), hs.2.1, hs.2.2⟩
  have hpivCol_inj : ∀ r1 r2, r1 < m → used[r1]! = true → r2 < m → used[r2]! = true →
      pivCol r1 = pivCol r2 → r1 = r2 := by
    intro r1 r2 hr1 hu1 hr2 hu2 heq
    by_contra hne
    have h1 := (hpivCol_spec r1 hr1 hu1).2.1
    have h2 := (hpivCol_spec r2 hr2 hu2).2.2 r1 hr1 hne
    rw [← heq, h1] at h2; norm_num at h2
  let isCanonPiv (c : Nat) : Prop := ∃ r < m, used[r]! = true ∧ pivCol r = c
  -- For any non-canonical-pivot column f < n, build homogeneous vector d_f with d_f f = 1
  have hnonpiv_zero : ∀ f < n, ¬ isCanonPiv f →
      (∀ r0 < m, used[r0]! = true → pivCol r0 = sIdx → (mat[r0]!)[f]! = 0) ∧ f ≠ sIdx := by
    intro f hf hnotpiv
    let d : Fin n → Rat := fun j =>
      if j.val = f then 1
      else if h : isCanonPiv j.val then
        - (mat[Classical.choose h]!)[f]!
      else 0
    have hd_f : d ⟨f, hf⟩ = 1 := by simp [d]
    have hd_piv : ∀ (r : Nat) (hr : r < m) (hu : used[r]! = true),
        d ⟨pivCol r, (hpivCol_spec r hr hu).1⟩ = - (mat[r]!)[f]! := by
      intro r hr hu
      have hne_cf : pivCol r ≠ f := fun heq => hnotpiv ⟨r, hr, hu, heq⟩
      have hpc : isCanonPiv (pivCol r) := ⟨r, hr, hu, rfl⟩
      simp only [d, hne_cf, ↓reduceIte, hpc, ↓reduceDIte]
      have hspec_r := Classical.choose_spec hpc
      have heq_r : Classical.choose hpc = r :=
        hpivCol_inj _ r hspec_r.1 hspec_r.2.1 hr hu hspec_r.2.2
      rw [heq_r]
    have hd_hom_mat : ∀ r < m, (∑ j : Fin n, (mat[r]!)[j.val]! * d j) = 0 := by
      intro r hr
      cases hu : used[r]! with
      | false =>
        apply Finset.sum_eq_zero
        intro j _
        have h0 := hunused r hr hu j.val (by omega)
        rw [h0, zero_mul]
      | true =>
        have hps := hpivCol_spec r hr hu
        have hcf : pivCol r ≠ f := fun heq => hnotpiv ⟨r, hr, hu, heq⟩
        have hne_fin : (⟨pivCol r, hps.1⟩ : Fin n) ≠ ⟨f, hf⟩ := fun h => hcf (congrArg Fin.val h)
        have hother : ∀ j : Fin n, j ≠ ⟨pivCol r, hps.1⟩ → j ≠ ⟨f, hf⟩ → (mat[r]!)[j.val]! * d j = 0 := by
          intro j hjc hjf
          have hjf' : j.val ≠ f := fun h => hjf (Fin.ext h)
          have hjc' : j.val ≠ pivCol r := fun h => hjc (Fin.ext h)
          by_cases hpc : isCanonPiv j.val
          · obtain ⟨p', hp', hu', hp'_eq⟩ := hpc
            have hrp' : r ≠ p' := fun heq => hjc' (heq ▸ hp'_eq.symm)
            rw [← hp'_eq, (hpivCol_spec p' hp' hu').2.2 r hr hrp', zero_mul]
          · simp only [d, hjf', ↓reduceIte, hpc, ↓reduceDIte, mul_zero]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨pivCol r, hps.1⟩ : Fin n))]
        have hsum_er : (∑ x ∈ Finset.univ.erase (⟨pivCol r, hps.1⟩ : Fin n), (mat[r]!)[x.val]! * d x) =
            (mat[r]!)[f]! * d ⟨f, hf⟩ :=
          Finset.sum_eq_single (⟨f, hf⟩ : Fin n)
            (fun j hj hjne => hother j (Finset.mem_erase.mp hj).1 hjne)
            (fun hnot => absurd (Finset.mem_erase.mpr ⟨hne_fin.symm, Finset.mem_univ _⟩) hnot)
        have hterm : (mat[r]!)[pivCol r]! * d ⟨pivCol r, hps.1⟩ = -((mat[r]!)[f]!) := by
          have hpiv_one : (mat[r]!)[pivCol r]! = 1 := hps.2.1
          have hdp : d ⟨pivCol r, hps.1⟩ = -((mat[r]!)[f]!) := hd_piv r hr hu
          rw [hdp, hpiv_one, one_mul]
        rw [hsum_er, hterm, hd_f]; ring
    have hd_hom_M : ∀ i : Fin m, (∑ j : Fin n, M i ⟨j.val, by omega⟩ * d j) = 0 := by
      have hiff := hsol_iff (fun j => d ⟨j.val, by omega⟩) 0 0 (by omega)
      simp only [zero_mul] at hiff
      have hmat_hom : ∀ r < m, (∑ j : Fin (min n (n + 2)), (mat[r]!)[j.val]! * d ⟨j.val, by omega⟩) = 0 := by
        intro r hr
        rw [← hd_hom_mat r hr]
        refine Finset.sum_bij (fun j _ => ⟨j.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun b _ => ⟨⟨b.val, by omega⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
      have hM := hiff.mp hmat_hom
      intro i
      rw [← hM i]
      refine Finset.sum_bij (fun j _ => ⟨j.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun b _ => ⟨⟨b.val, by omega⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
    have hds0 : d ⟨sIdx, hs_lt⟩ = 0 := hhom_zero sIdx hs_lt hsIdx d hd_hom_M
    constructor
    · intro r0 hr0 hu0 hpr0
      have hdp := hd_piv r0 hr0 hu0
      have hfin_eq : (⟨pivCol r0, (hpivCol_spec r0 hr0 hu0).1⟩ : Fin n) = ⟨sIdx, hs_lt⟩ := Fin.ext hpr0
      rw [hfin_eq, hds0] at hdp
      linarith
    · intro heq
      subst heq
      rw [hd_f] at hds0
      norm_num at hds0
  -- Hence sIdx MUST be a canonical pivot column of some used row r0 < m
  have hs_piv : isCanonPiv sIdx := by
    by_contra hnot
    exact (hnonpiv_zero sIdx hs_lt hnot).2 rfl
  obtain ⟨r0, hr0_lt, hr0_used, hr0_piv⟩ := hs_piv
  have hr0_spec := hpivCol_spec r0 hr0_lt hr0_used
  rw [hr0_piv] at hr0_spec
  -- Every other column j ≠ sIdx in row r0 is 0
  have hr0_other : ∀ j : Fin n, j.val ≠ sIdx → (mat[r0]!)[j.val]! = 0 := by
    intro j hjne
    by_cases hpc : isCanonPiv j.val
    · obtain ⟨p', hp', hu', hp'_eq⟩ := hpc
      have hrp' : r0 ≠ p' := by intro heq; subst heq; exact hjne (hp'_eq.symm.trans hr0_piv)
      rw [← hp'_eq]
      exact (hpivCol_spec p' hp' hu').2.2 r0 hr0_lt hrp'
    · exact (hnonpiv_zero j.val j.isLt hpc).1 r0 hr0_lt hr0_used hr0_piv
  -- Evaluate row r0 on vx and vy to get mat[r0]![n]! = r.1 and mat[r0]![n+1]! = r.2
  have hr0_rhs : (mat[r0]!)[n]! = (r.1 : Rat) ∧ (mat[r0]!)[n + 1]! = (r.2 : Rat) := by
    have heval_rhs : ∀ (v : Fin n → Rat) (rhsCol : Nat) (hrhs : rhsCol < n + 2),
        (∀ i : Fin m, (∑ j : Fin n, M i ⟨j.val, by omega⟩ * v j) = M i ⟨rhsCol, hrhs⟩) →
        (mat[r0]!)[rhsCol]! = v ⟨sIdx, hs_lt⟩ := by
      intro v rhsCol hrhs hsat_v
      have hiff := hsol_iff (fun j => v ⟨j.val, by omega⟩) 1 rhsCol hrhs
      simp only [one_mul] at hiff
      have hM_v : ∀ i : Fin m, (∑ j : Fin (min n (n + 2)), M i ⟨j.val, by omega⟩ * v ⟨j.val, by omega⟩) = M i ⟨rhsCol, hrhs⟩ := by
        intro i
        rw [← hsat_v i]
        refine Finset.sum_bij (fun j _ => ⟨j.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun b _ => ⟨⟨b.val, by omega⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
      have hrow := (hiff.mpr hM_v) r0 hr0_lt
      have hsum_eq : (∑ j : Fin (min n (n + 2)), (mat[r0]!)[j.val]! * v ⟨j.val, by omega⟩) =
          (∑ j : Fin n, (mat[r0]!)[j.val]! * v j) := by
        refine Finset.sum_bij (fun j _ => ⟨j.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun b _ => ⟨⟨b.val, by omega⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
      rw [hsum_eq] at hrow
      rw [← hrow, Finset.sum_eq_single ⟨sIdx, hs_lt⟩]
      · rw [hr0_spec.2.1, one_mul]
      · intro j _ hjne
        rw [hr0_other j (fun h => hjne (Fin.ext h)), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hvx_sat' : ∀ i : Fin m, (∑ j : Fin n, M i ⟨j.val, by omega⟩ * vx j) = M i ⟨n, by omega⟩ :=
      fun i => hvx_sat i
    have hvy_sat' : ∀ i : Fin m, (∑ j : Fin n, M i ⟨j.val, by omega⟩ * vy j) = M i ⟨n + 1, by omega⟩ :=
      fun i => hvy_sat i
    exact ⟨by rw [heval_rhs vx n (by omega) hvx_sat', hvx_s],
           by rw [heval_rhs vy (n + 1) (by omega) hvy_sat', hvy_s]⟩
  -- Show (List.finRange m).find? (fun r => R r ⟨sIdx, _⟩ == 1) = some ⟨r0, hr0_lt⟩
  have hfind : (List.finRange instArr.size).find? (fun r' =>
      (Matrix.of fun (i : Fin instArr.size) (j : Fin (names.size + 2)) => (mat[i.val]!)[j.val]!) r' ⟨sIdx, by omega⟩ == 1) =
      some ⟨r0, hr0_lt⟩ := by
    have hpred : ∀ r' : Fin instArr.size,
        ((Matrix.of fun (i : Fin instArr.size) (j : Fin (names.size + 2)) => (mat[i.val]!)[j.val]!) r' ⟨sIdx, by omega⟩ == 1) = true ↔
        r' = ⟨r0, hr0_lt⟩ := by
      intro r'
      simp only [Matrix.of_apply, beq_iff_eq]
      constructor
      · intro h1
        by_contra hne
        have hne_v : r'.val ≠ r0 := fun h => hne (Fin.ext h)
        have h0 := hr0_spec.2.2 r'.val r'.isLt hne_v
        rw [h0] at h1; norm_num at h1
      · intro heq; subst heq; exact hr0_spec.2.1
    cases hf : (List.finRange instArr.size).find? (fun r' =>
        (Matrix.of fun (i : Fin instArr.size) (j : Fin (names.size + 2)) => (mat[i.val]!)[j.val]!) r' ⟨sIdx, by omega⟩ == 1) with
    | none =>
      exfalso
      have hnone := List.find?_eq_none.mp hf ⟨r0, hr0_lt⟩ (List.mem_finRange _)
      exact hnone ((hpred ⟨r0, hr0_lt⟩).mpr rfl)
    | some r' =>
      have hok := List.find?_some hf
      rw [(hpred r').mp hok]
  rw [hfind]
  dsimp only [Matrix.of_apply]
  rw [hr0_rhs.1, hr0_rhs.2]
  have hnum1 : ((r.1 : Rat)).num = r.1 := rfl
  have hnum2 : ((r.2 : Rat)).num = r.2 := rfl
  rw [hnum1, hnum2]
  exact hspec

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
    have htl : (s.toSlice.takeWhile Char.isWhitespace).copy.toList ++
        (s.toSlice.dropWhile Char.isWhitespace).copy.toList = w.toList ++ d.toList := by
      have := congrArg String.toList hsplit
      simpa only [String.toList_append] using this
    exact String.toList_injective (list_dropWhile_eq_of_append Char.isWhitespace htl ha hw hb hd_head)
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
        · simp only [h3, ↓reduceIte]; exact ih
        · simp only [h3]; exact ih
      · simp only [h2]; exact ih

private theorem splitOn_eq_of_step {fuel s sep out}
    (hsep : (sep == "") = false)
    (h : stepSplitOnAux fuel s sep 0 0 0 [] = Sum.inr out) :
    s.splitOn sep = out := by
  unfold String.splitOn
  simp only [hsep, Bool.false_eq_true, ↓reduceIte]
  have hm := splitOnAux_eq_of_step (fuel := fuel) (s := s) (sep := sep) (b := 0) (i := 0) (j := 0) (r := [])
  rw [h] at hm
  exact hm

private theorem toInt?_nat (s : String) (n : Nat)
    (h0 : s.toList.head? ≠ some '-')
    (hne : s ≠ "")
    (hdig : ∀ c ∈ s.toList, c.isDigit = true)
    (hval : Nat.ofDigitChars 10 (s.toList.filter (fun x => x != '_')) 0 = n) :
    s.toInt? = some (Int.ofNat n) := by
  unfold String.toInt? String.Slice.toInt?
  have hst : s.toSlice.startsWith '-' = false := by
    rw [String.Slice.startsWith_char_eq_head?, String.copy_toSlice]
    cases h : s.toList with
    | nil => simp
    | cons c cs =>
      simp only [h, List.head?_cons, ne_eq, Option.some.injEq] at h0
      simp [h0]
  rw [String.Slice.dropPrefix?_eq_none_iff.mpr hst]
  have hnat : s.toSlice.toNat? = some n := by
    change s.toNat? = some n
    rw [String.toNat?_eq_some_ofDigitChars (String.isNat_of_isDigit hne hdig), hval]
  simp [hnat]

private theorem toInt?_neg (s d : String) (n : Nat)
    (hs : s.toList = '-' :: d.toList)
    (hne : d.isEmpty = false)
    (hdig : ∀ c ∈ d.toList, c.isDigit = true)
    (hval : Nat.ofDigitChars 10 (d.toList.filter (fun x => x != '_')) 0 = n) :
    s.toInt? = some (Int.negOfNat n) := by
  unfold String.toInt? String.Slice.toInt?
  cases hdp : s.toSlice.dropPrefix? '-' with
  | none =>
    have hns := String.Slice.dropPrefix?_eq_none_iff.mp hdp
    rw [String.Slice.startsWith_char_eq_head?, String.copy_toSlice, hs] at hns
    simp at hns
  | some rest =>
    have hcopy : rest.copy = d := by
      rw [String.Slice.dropPrefix?_char_eq_dropPrefix?_beq] at hdp
      obtain ⟨c, happ, _hc⟩ := String.Slice.eq_append_of_dropPrefix?_bool_eq_some hdp
      rw [String.copy_toSlice] at happ
      have htl := congrArg String.toList happ
      simp only [String.toList_append, String.toList_singleton, List.singleton_append, hs] at htl
      exact String.toList_injective (List.cons.inj htl).2.symm
    have hnat : rest.toNat? = some n := by
      have his : rest.isNat = true := by
        rw [String.Slice.isNat_iff]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · by_contra hne'
          simp only [Bool.not_eq_false] at hne'
          have hempty : rest.copy = "" := String.Slice.copy_eq_empty_iff.mpr hne'
          rw [hcopy] at hempty
          simp [hempty] at hne
        · rw [hcopy]; intro c hc; exact Or.inl (hdig c hc)
        · rw [hcopy]; intro hsub
          have hmem : '_' ∈ d.toList := List.Sublist.subset (by simpa using hsub.sublist) (by simp)
          have := hdig '_' hmem; simp [Char.isDigit] at this
        · rw [hcopy]; intro hhead
          have hmem : '_' ∈ d.toList := List.mem_of_head? hhead
          have := hdig '_' hmem; simp [Char.isDigit] at this
        · rw [hcopy]; intro hlast
          have hmem : '_' ∈ d.toList := List.mem_of_getLast? hlast
          have := hdig '_' hmem; simp [Char.isDigit] at this
      rw [String.Slice.toNat?_eq_some_ofDigitChars his, hcopy, hval]
    simp [hnat]

private theorem parseInt_nat (s : String) (n : Nat)
    (hplus : s.startsWith "+" = false)
    (hminus : s.toList.head? ≠ some '-')
    (hne : s ≠ "")
    (hdig : ∀ c ∈ s.toList, c.isDigit = true)
    (hval : Nat.ofDigitChars 10 (s.toList.filter (fun x => x != '_')) 0 = n) :
    parseInt s = some (Int.ofNat n) := by
  unfold parseInt
  simp only [hplus, Bool.false_eq_true, ↓reduceIte]
  exact toInt?_nat s n hminus hne hdig hval

private theorem parseInt_plus (s d : String) (n : Nat)
    (hplus : s.startsWith "+" = true)
    (hdrop : (s.drop 1).toString = d)
    (hminus : d.toList.head? ≠ some '-')
    (hne : d ≠ "")
    (hdig : ∀ c ∈ d.toList, c.isDigit = true)
    (hval : Nat.ofDigitChars 10 (d.toList.filter (fun x => x != '_')) 0 = n) :
    parseInt s = some (Int.ofNat n) := by
  unfold parseInt
  simp only [hplus, ↓reduceIte, hdrop]
  exact toInt?_nat d n hminus hne hdig hval

private theorem parseInt_neg (s d : String) (n : Nat)
    (hplus : s.startsWith "+" = false)
    (hs : s.toList = '-' :: d.toList)
    (hne : d.isEmpty = false)
    (hdig : ∀ c ∈ d.toList, c.isDigit = true)
    (hval : Nat.ofDigitChars 10 (d.toList.filter (fun x => x != '_')) 0 = n) :
    parseInt s = some (Int.negOfNat n) := by
  unfold parseInt
  simp only [hplus, Bool.false_eq_true, ↓reduceIte]
  exact toInt?_neg s d n hs hne hdig hval

set_option maxRecDepth 8000 in
private lemma parse_sampleInputPart1 :
    parse sampleInputPart1 = [
      .fixed "A" 10606 13707,
      .relative "B" "A" 17 (-161),
      .relative "C" "D" (-91) 60,
      .fixed "E" 10379 13888,
      .relative "G" "H" 0 0,
      .between "SHOVEL" "F" "C",
      .fixed "F" 9960 13817,
      .between "D" "E" "B"
    ] := by
  unfold parse
  have hlines : sampleInputPart1.splitOn "\n" = [
      "A is at 10606,13707",
      "   B is +17,-161 from A",
      "   C is -91,+60 from D",
      "   E is at 10379,13888",
      "   G is +0,-0 from H",
      "   SHOVEL is between F and C",
      "   F is at 9960,13817",
      "   D is between E and B"
    ] := by
    unfold sampleInputPart1
    exact splitOn_eq_of_step (fuel := 250) (by decide) (by decide)
  rw [hlines]
  have ht1 : ("A is at 10606,13707").trimAscii.toString = "A is at 10606,13707" :=
    trimAscii_toString_eq _ "" _ (by decide) (by decide) (by decide) (by decide)
  have ht2 : ("   B is +17,-161 from A").trimAscii.toString = "B is +17,-161 from A" :=
    trimAscii_toString_eq _ "   " _ (by decide) (by decide) (by decide) (by decide)
  have ht3 : ("   C is -91,+60 from D").trimAscii.toString = "C is -91,+60 from D" :=
    trimAscii_toString_eq _ "   " _ (by decide) (by decide) (by decide) (by decide)
  have ht4 : ("   E is at 10379,13888").trimAscii.toString = "E is at 10379,13888" :=
    trimAscii_toString_eq _ "   " _ (by decide) (by decide) (by decide) (by decide)
  have ht5 : ("   G is +0,-0 from H").trimAscii.toString = "G is +0,-0 from H" :=
    trimAscii_toString_eq _ "   " _ (by decide) (by decide) (by decide) (by decide)
  have ht6 : ("   SHOVEL is between F and C").trimAscii.toString = "SHOVEL is between F and C" :=
    trimAscii_toString_eq _ "   " _ (by decide) (by decide) (by decide) (by decide)
  have ht7 : ("   F is at 9960,13817").trimAscii.toString = "F is at 9960,13817" :=
    trimAscii_toString_eq _ "   " _ (by decide) (by decide) (by decide) (by decide)
  have ht8 : ("   D is between E and B").trimAscii.toString = "D is between E and B" :=
    trimAscii_toString_eq _ "   " _ (by decide) (by decide) (by decide) (by decide)
  have hl1 : parseLine "A is at 10606,13707" = some (.fixed "A" 10606 13707) := by
    unfold parseLine parseCoords
    rw [splitOn_eq_of_step (fuel := 30) (by decide) (show stepSplitOnAux 30 "A is at 10606,13707" " " 0 0 0 [] = Sum.inr ["A", "is", "at", "10606,13707"] by decide)]
    simp only
    rw [splitOn_eq_of_step (fuel := 20) (by decide) (show stepSplitOnAux 20 "10606,13707" "," 0 0 0 [] = Sum.inr ["10606", "13707"] by decide)]
    simp only
    rw [parseInt_nat "10606" 10606 (by simp) (by decide) (by decide) (by decide) (by decide),
        parseInt_nat "13707" 13707 (by simp) (by decide) (by decide) (by decide) (by decide)]; rfl
  have hl2 : parseLine "B is +17,-161 from A" = some (.relative "B" "A" 17 (-161)) := by
    unfold parseLine parseCoords
    rw [splitOn_eq_of_step (fuel := 30) (by decide) (show stepSplitOnAux 30 "B is +17,-161 from A" " " 0 0 0 [] = Sum.inr ["B", "is", "+17,-161", "from", "A"] by decide)]
    simp only
    rw [splitOn_eq_of_step (fuel := 20) (by decide) (show stepSplitOnAux 20 "+17,-161" "," 0 0 0 [] = Sum.inr ["+17", "-161"] by decide)]
    simp only
    rw [parseInt_plus "+17" "17" 17 (by simp) (String.toList_injective (by simp)) (by decide) (by decide) (by decide) (by decide),
        parseInt_neg "-161" "161" 161 (by simp) (by decide) (by decide) (by decide) (by decide)]; rfl
  have hl3 : parseLine "C is -91,+60 from D" = some (.relative "C" "D" (-91) 60) := by
    unfold parseLine parseCoords
    rw [splitOn_eq_of_step (fuel := 30) (by decide) (show stepSplitOnAux 30 "C is -91,+60 from D" " " 0 0 0 [] = Sum.inr ["C", "is", "-91,+60", "from", "D"] by decide)]
    simp only
    rw [splitOn_eq_of_step (fuel := 20) (by decide) (show stepSplitOnAux 20 "-91,+60" "," 0 0 0 [] = Sum.inr ["-91", "+60"] by decide)]
    simp only
    rw [parseInt_neg "-91" "91" 91 (by simp) (by decide) (by decide) (by decide) (by decide),
        parseInt_plus "+60" "60" 60 (by simp) (String.toList_injective (by simp)) (by decide) (by decide) (by decide) (by decide)]; rfl
  have hl4 : parseLine "E is at 10379,13888" = some (.fixed "E" 10379 13888) := by
    unfold parseLine parseCoords
    rw [splitOn_eq_of_step (fuel := 30) (by decide) (show stepSplitOnAux 30 "E is at 10379,13888" " " 0 0 0 [] = Sum.inr ["E", "is", "at", "10379,13888"] by decide)]
    simp only
    rw [splitOn_eq_of_step (fuel := 20) (by decide) (show stepSplitOnAux 20 "10379,13888" "," 0 0 0 [] = Sum.inr ["10379", "13888"] by decide)]
    simp only
    rw [parseInt_nat "10379" 10379 (by simp) (by decide) (by decide) (by decide) (by decide),
        parseInt_nat "13888" 13888 (by simp) (by decide) (by decide) (by decide) (by decide)]; rfl
  have hl5 : parseLine "G is +0,-0 from H" = some (.relative "G" "H" 0 0) := by
    unfold parseLine parseCoords
    rw [splitOn_eq_of_step (fuel := 30) (by decide) (show stepSplitOnAux 30 "G is +0,-0 from H" " " 0 0 0 [] = Sum.inr ["G", "is", "+0,-0", "from", "H"] by decide)]
    simp only
    rw [splitOn_eq_of_step (fuel := 20) (by decide) (show stepSplitOnAux 20 "+0,-0" "," 0 0 0 [] = Sum.inr ["+0", "-0"] by decide)]
    simp only
    rw [parseInt_plus "+0" "0" 0 (by simp) (String.toList_injective (by simp)) (by decide) (by decide) (by decide) (by decide),
        parseInt_neg "-0" "0" 0 (by simp) (by decide) (by decide) (by decide) (by decide)]; rfl
  have hl6 : parseLine "SHOVEL is between F and C" = some (.between "SHOVEL" "F" "C") := by
    unfold parseLine
    rw [splitOn_eq_of_step (fuel := 40) (by decide) (show stepSplitOnAux 40 "SHOVEL is between F and C" " " 0 0 0 [] = Sum.inr ["SHOVEL", "is", "between", "F", "and", "C"] by decide)]
    rfl
  have hl7 : parseLine "F is at 9960,13817" = some (.fixed "F" 9960 13817) := by
    unfold parseLine parseCoords
    rw [splitOn_eq_of_step (fuel := 30) (by decide) (show stepSplitOnAux 30 "F is at 9960,13817" " " 0 0 0 [] = Sum.inr ["F", "is", "at", "9960,13817"] by decide)]
    simp only
    rw [splitOn_eq_of_step (fuel := 20) (by decide) (show stepSplitOnAux 20 "9960,13817" "," 0 0 0 [] = Sum.inr ["9960", "13817"] by decide)]
    simp only
    rw [parseInt_nat "9960" 9960 (by simp) (by decide) (by decide) (by decide) (by decide),
        parseInt_nat "13817" 13817 (by simp) (by decide) (by decide) (by decide) (by decide)]; rfl
  have hl8 : parseLine "D is between E and B" = some (.between "D" "E" "B") := by
    unfold parseLine
    rw [splitOn_eq_of_step (fuel := 30) (by decide) (show stepSplitOnAux 30 "D is between E and B" " " 0 0 0 [] = Sum.inr ["D", "is", "between", "E", "and", "B"] by decide)]
    rfl
  simp only [List.filterMap_cons, List.filterMap_nil, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8,
    hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8]
  simp

private lemma part1_sample_proof : solvePart1 (parse sampleInputPart1) = ⟨10185, 13797⟩ := by
  rw [parse_sampleInputPart1]
  let xs : List Instruction := [
    .fixed "A" 10606 13707,
    .relative "B" "A" 17 (-161),
    .relative "C" "D" (-91) 60,
    .fixed "E" 10379 13888,
    .relative "G" "H" 0 0,
    .between "SHOVEL" "F" "C",
    .fixed "F" 9960 13817,
    .between "D" "E" "B"
  ]
  have huniq : ∀ r', specFor xs "SHOVEL" r' → r' = (10185, 13797) := by
    rintro r' ⟨sol, _, heq, hsh⟩
    have hA : sol["A"]! = (10606, 13707) := heq (.fixed "A" 10606 13707) (by simp [xs])
    have hB : sol["B"]! = (sol["A"]!.1 + 17, sol["A"]!.2 + (-161)) := heq (.relative "B" "A" 17 (-161)) (by simp [xs])
    have hC : sol["C"]! = (sol["D"]!.1 + (-91), sol["D"]!.2 + 60) := heq (.relative "C" "D" (-91) 60) (by simp [xs])
    have hE : sol["E"]! = (10379, 13888) := heq (.fixed "E" 10379 13888) (by simp [xs])
    have hS : 2 * sol["SHOVEL"]!.1 = sol["F"]!.1 + sol["C"]!.1 ∧
              2 * sol["SHOVEL"]!.2 = sol["F"]!.2 + sol["C"]!.2 := heq (.between "SHOVEL" "F" "C") (by simp [xs])
    have hF : sol["F"]! = (9960, 13817) := heq (.fixed "F" 9960 13817) (by simp [xs])
    have hD : 2 * sol["D"]!.1 = sol["E"]!.1 + sol["B"]!.1 ∧
              2 * sol["D"]!.2 = sol["E"]!.2 + sol["B"]!.2 := heq (.between "D" "E" "B") (by simp [xs])
    have hS_eq : sol["SHOVEL"]! = r' := hm_getElem!_of_getElem?_eq_some sol "SHOVEL" r' hsh
    rw [hA] at hB
    rw [hE, hB] at hD
    have hD1 : sol["D"]!.1 = 10501 := by omega
    have hD2 : sol["D"]!.2 = 13717 := by omega
    rw [hD1, hD2] at hC
    rw [hF, hC, hS_eq] at hS
    exact Prod.ext (by omega) (by omega)
  have hex : specFor xs "SHOVEL" (10185, 13797) := by
    let sol : Std.HashMap String (Int × Int) :=
      ((((((((∅ : Std.HashMap String (Int × Int)).insert "A" (10606, 13707)).insert
        "B" (10623, 13546)).insert "C" (10410, 13777)).insert "D" (10501, 13717)).insert
        "E" (10379, 13888)).insert "F" (9960, 13817)).insert "G" (0, 0)).insert
        "H" (0, 0) |>.insert "SHOVEL" (10185, 13797)
    have hlookup : ∀ (k : String) (v : Int × Int), sol[k]? = some v → sol[k]! = v :=
      fun k v h => hm_getElem!_of_getElem?_eq_some sol k v h
    have hA : sol["A"]! = (10606, 13707) := hlookup _ _ (by simp only [sol, Std.HashMap.getElem?_insert, beq_iff_eq, String.reduceEq, ↓reduceIte])
    have hB : sol["B"]! = (10623, 13546) := hlookup _ _ (by simp only [sol, Std.HashMap.getElem?_insert, beq_iff_eq, String.reduceEq, ↓reduceIte])
    have hC : sol["C"]! = (10410, 13777) := hlookup _ _ (by simp only [sol, Std.HashMap.getElem?_insert, beq_iff_eq, String.reduceEq, ↓reduceIte])
    have hD : sol["D"]! = (10501, 13717) := hlookup _ _ (by simp only [sol, Std.HashMap.getElem?_insert, beq_iff_eq, String.reduceEq, ↓reduceIte])
    have hE : sol["E"]! = (10379, 13888) := hlookup _ _ (by simp only [sol, Std.HashMap.getElem?_insert, beq_iff_eq, String.reduceEq, ↓reduceIte])
    have hF : sol["F"]! = (9960, 13817) := hlookup _ _ (by simp only [sol, Std.HashMap.getElem?_insert, beq_iff_eq, String.reduceEq, ↓reduceIte])
    have hG : sol["G"]! = (0, 0) := hlookup _ _ (by simp only [sol, Std.HashMap.getElem?_insert, beq_iff_eq, String.reduceEq, ↓reduceIte])
    have hH : sol["H"]! = (0, 0) := hlookup _ _ (by simp only [sol, Std.HashMap.getElem?_insert, beq_iff_eq, String.reduceEq, ↓reduceIte])
    have hS : sol["SHOVEL"]! = (10185, 13797) := hlookup _ _ (by simp only [sol, Std.HashMap.getElem?_insert, beq_iff_eq, ↓reduceIte])
    refine ⟨sol, ?_, ?_, by simp only [sol, Std.HashMap.getElem?_insert, beq_iff_eq, ↓reduceIte]⟩
    · intro name
      simp only [sol, Std.HashMap.mem_insert, Std.HashMap.not_mem_empty, or_false, beq_iff_eq,
        appearsIn, xs, List.mem_cons, List.not_mem_nil, exists_eq_or_imp, exists_eq_left]
      constructor
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp
      · rintro (rfl | (rfl | rfl) | (rfl | rfl) | rfl | (rfl | rfl) | (rfl | rfl | rfl) | rfl | (rfl | rfl | rfl)) <;> simp
    · intro inst hinst
      simp only [xs, List.mem_cons, List.not_mem_nil, or_false] at hinst
      rcases hinst with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [hA, hB, hC, hD, hE, hF, hG, hH, hS]
  have hres := solve_correct xs "SHOVEL" ⟨(10185, 13797), hex, huniq⟩
  exact huniq _ hres

theorem correctness : Correctness where
  part1_correct := fun xs h => solve_correct xs "SHOVEL" h
  part2_correct := fun xs h => solve_correct xs "X" h
  part1_sample := part1_sample_proof

end AdventOfCode2026.Day07

