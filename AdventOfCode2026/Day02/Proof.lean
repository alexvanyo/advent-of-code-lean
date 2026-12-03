import Mathlib.Tactic
import AdventOfCode2026.Day02.Solution

/-!
# Day 02 — Machine-Checked Proofs

Generated / filled in to prove `Correctness` from `Solution.lean` without `sorry`,
`native_decide`, or custom axioms.
-/

namespace AdventOfCode2026.Day02

/-! ### Part 1 Proofs -/

private theorem part1WithPos_correct (xs : List (Fin 6)) (pos : Fin 6) :
    specPart1WithPos xs pos (solvePart1WithPos xs pos) := by
  induction xs generalizing pos with
  | nil =>
    simp [specPart1WithPos, solvePart1WithPos]
  | cons x xs ih =>
    exact ⟨solvePart1WithPos xs (Fin.ofNat 6 (pos + correctStepLength pos x)),
      ih (Fin.ofNat 6 (pos + correctStepLength pos x)), rfl⟩

theorem part1_correct : ∀ xs : List (Fin 6), specPart1 xs (solvePart1 xs) :=
  fun xs => part1WithPos_correct xs 0

theorem part1_sample : solvePart1 (parse sampleInputPart1) = 16 := by
  decide

/-! ### Part 2 Proofs -/

private theorem fin_ofNat_pos_add_step (pos x : Fin 6) :
    Fin.ofNat 6 (pos.val + correctStepLength pos x) = x := by
  fin_cases pos <;> fin_cases x <;> decide

private theorem step_add_pos (pos x : Fin 6) :
    correctStepLength pos x + pos.val = x.val + if pos < x then 0 else 6 := by
  fin_cases pos <;> fin_cases x <;> decide

private theorem specPart1WithPos_iff (xs : List (Fin 6)) (pos : Fin 6) (r : Nat) :
    specPart1WithPos xs pos r ↔ r = solvePart1WithPos xs pos := by
  induction xs generalizing pos r with
  | nil =>
    simp [specPart1WithPos, solvePart1WithPos]
  | cons x xs ih =>
    simp only [specPart1WithPos, solvePart1WithPos, ih]
    constructor
    · rintro ⟨r2, rfl, rfl⟩
      rfl
    · rintro rfl
      exact ⟨_, rfl, rfl⟩

private theorem specPart1_iff (xs : List (Fin 6)) (r : Nat) :
    specPart1 xs r ↔ r = solvePart1 xs :=
  specPart1WithPos_iff xs 0 r

/-- Number of non-increasing steps (wraps of +6) starting from `pos`. -/
private def descents (pos : Fin 6) : List (Fin 6) → Nat
  | [] => 0
  | x :: xs => (if pos < x then 0 else 1) + descents x xs

/-- Final position after traversing `xs` starting from `pos`. -/
private def lastPos (pos : Fin 6) : List (Fin 6) → Fin 6
  | [] => pos
  | x :: xs => lastPos x xs

private theorem telescoping (xs : List (Fin 6)) (pos : Fin 6) :
    solvePart1WithPos xs pos + pos.val = (lastPos pos xs).val + 6 * descents pos xs := by
  induction xs generalizing pos with
  | nil =>
    simp [solvePart1WithPos, lastPos, descents]
  | cons x xs ih =>
    simp only [solvePart1WithPos, lastPos, descents, fin_ofNat_pos_add_step]
    have hstep := step_add_pos pos x
    have hih := ih x
    split_ifs at hstep ⊢ <;> omega

private theorem solvePart1_eq_telescoping (xs : List (Fin 6)) :
    solvePart1 xs = (lastPos 0 xs).val + 6 * descents 0 xs := by
  simpa [solvePart1] using telescoping xs 0

private theorem descents_le_length (pos : Fin 6) (xs : List (Fin 6)) :
    descents pos xs ≤ xs.length := by
  induction xs generalizing pos with
  | nil => simp [descents]
  | cons x xs ih =>
    simp only [descents, List.length_cons]
    have := ih x
    split_ifs <;> omega

private theorem of_descents_eq_length (pos : Fin 6) (xs : List (Fin 6))
    (h : descents pos xs = xs.length) :
    (lastPos pos xs).val ≤ pos.val ∧
    (∀ x ∈ xs, (lastPos pos xs).val ≤ x.val ∧ x.val ≤ pos.val) := by
  induction xs generalizing pos with
  | nil =>
    simp [lastPos]
  | cons x xs ih =>
    simp only [descents, List.length_cons] at h
    have hle := descents_le_length x xs
    have hnotlt : ¬ pos < x := by
      intro hlt
      simp only [hlt, ↓reduceIte] at h
      omega
    have hxle : x.val ≤ pos.val := Nat.le_of_not_lt hnotlt
    simp only [hnotlt, ↓reduceIte] at h
    have hrest : descents x xs = xs.length := by omega
    obtain ⟨hlast, hmem⟩ := ih x hrest
    refine ⟨le_trans hlast hxle, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hyt
    · exact ⟨hlast, hxle⟩
    · obtain ⟨h1, h2⟩ := hmem y hyt
      exact ⟨h1, le_trans h2 hxle⟩

private theorem lastPos_le_of_descents_eq_length_sub_one (pos : Fin 6) (xs : List (Fin 6))
    (h : descents pos xs + 1 = xs.length) :
    ∀ x ∈ xs, pos.val < x.val → (lastPos pos xs).val ≤ x.val := by
  induction xs generalizing pos with
  | nil =>
    simp [descents] at h
  | cons y ys ih =>
    simp only [descents, List.length_cons] at h
    by_cases hlt : pos < y
    · simp only [hlt, ↓reduceIte, zero_add] at h
      have hrest : descents y ys = ys.length := by omega
      obtain ⟨hlast_y, hmem_ys⟩ := of_descents_eq_length y ys hrest
      intro x hx _
      simp only [lastPos]
      rcases List.mem_cons.mp hx with rfl | hxt
      · exact hlast_y
      · exact (hmem_ys x hxt).1
    · simp only [hlt, ↓reduceIte] at h
      have hyle : y.val ≤ pos.val := Nat.le_of_not_lt hlt
      have hrest : descents y ys + 1 = ys.length := by omega
      intro x hx hpx
      simp only [lastPos]
      rcases List.mem_cons.mp hx with rfl | hxt
      · omega
      · exact ih y hrest x hxt (by omega)

/-- The canonical ordering: all `0`s first, then `5, 4, 3, 2, 1` in descending order. -/
private def canonical (xs : List (Fin 6)) : List (Fin 6) :=
  List.replicate (xs.count 0) 0 ++
  List.replicate (xs.count 5) 5 ++
  List.replicate (xs.count 4) 4 ++
  List.replicate (xs.count 3) 3 ++
  List.replicate (xs.count 2) 2 ++
  List.replicate (xs.count 1) 1

private theorem canonical_perm (xs : List (Fin 6)) : (canonical xs).Perm xs := by
  rw [List.perm_iff_count]
  intro k
  fin_cases k <;> simp [canonical, List.count_append, List.count_replicate]

private theorem lastPos_append (xs ys : List (Fin 6)) (pos : Fin 6) :
    lastPos pos (xs ++ ys) = lastPos (lastPos pos xs) ys := by
  induction xs generalizing pos with
  | nil => rfl
  | cons x xs ih => exact ih x

private theorem lastPos_replicate (n : Nat) (pos x : Fin 6) (hn : 0 < n) :
    lastPos pos (List.replicate n x) = x := by
  cases n with
  | zero => omega
  | succ n =>
    clear hn
    induction n generalizing pos with
    | zero => rfl
    | succ n ih => exact ih x

private theorem descents_replicate_self (n : Nat) (x : Fin 6) :
    descents x (List.replicate n x) = n := by
  induction n with
  | zero => simp [descents]
  | succ n ih =>
    simp [List.replicate_succ, descents, ih]
    omega

/-- Upper bound: any permutation `other` of `xs` has `solvePart1 other ≤ solvePart1 (canonical xs)`. -/
private theorem solvePart1_le_canonical (xs other : List (Fin 6)) (hperm : other.Perm xs) :
    solvePart1 other ≤ solvePart1 (canonical xs) := by
  have hcanon_perm : (canonical xs).Perm other := (canonical_perm xs).trans hperm.symm
  have hlen : (canonical xs).length = other.length := hcanon_perm.length_eq
  by_cases hall0 : ∀ x ∈ other, x = 0
  · have hother_eq : other = List.replicate other.length 0 :=
      List.eq_replicate_iff.mpr ⟨rfl, hall0⟩
    have hcanon_eq : canonical xs = List.replicate other.length 0 :=
      List.eq_replicate_iff.mpr ⟨hlen, fun x hx => hall0 x (hcanon_perm.mem_iff.mp hx)⟩
    rw [hother_eq, hcanon_eq]
  · push Not at hall0
    obtain ⟨w, hw_mem, hw_ne0⟩ := hall0
    have hex_min : ∃ m : Fin 6, m ∈ other ∧ m ≠ 0 ∧ ∀ x ∈ other, x ≠ 0 → m.val ≤ x.val := by
      have hfin : (Finset.univ.filter (fun x : Fin 6 => x ∈ other ∧ x ≠ 0)).Nonempty :=
        ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_mem, hw_ne0⟩⟩
      obtain ⟨m, hm_mem, hm_min⟩ :=
        Finset.exists_min_image _ (fun x : Fin 6 => x.val) hfin
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm_mem
      refine ⟨m, hm_mem.1, hm_mem.2, ?_⟩
      intro x hx hx0
      exact hm_min x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, hx0⟩)
    obtain ⟨m, hm_mem, hm_ne0, hm_le⟩ := hex_min
    have hm_pos : 1 ≤ m.val := by
      have : m.val ≠ 0 := fun h0 => hm_ne0 (Fin.ext h0)
      omega
    have hupper : solvePart1 other ≤ m.val + 6 * (other.length - 1) := by
      rw [solvePart1_eq_telescoping]
      have hdle := descents_le_length 0 other
      have hd_ne : descents 0 other ≠ other.length := by
        intro heq
        have hle0 := (of_descents_eq_length 0 other heq).2 w hw_mem
        have : w.val = 0 := by omega
        exact hw_ne0 (Fin.ext this)
      have hlen_pos : 1 ≤ other.length := List.length_pos_of_mem hw_mem
      by_cases hmax : descents 0 other + 1 = other.length
      · have hlast_le : (lastPos 0 other).val ≤ m.val :=
          lastPos_le_of_descents_eq_length_sub_one 0 other hmax m hm_mem (by omega)
        omega
      · have hlast_lt6 : (lastPos 0 other).val ≤ 5 := Nat.lt_succ_iff.mp (lastPos 0 other).isLt
        omega
    have hcount_m : 0 < xs.count m := List.count_pos_iff.mpr (hperm.mem_iff.mp hm_mem)
    have hcount_lt : ∀ k : Fin 6, k ≠ 0 → k.val < m.val → xs.count k = 0 := by
      intro k hk0 hklt
      rw [List.count_eq_zero]
      intro hkx
      have hko : k ∈ other := hperm.symm.mem_iff.mp hkx
      have := hm_le k hko hk0
      omega
    have hcanon_val : solvePart1 (canonical xs) = m.val + 6 * (other.length - 1) := by
      rw [solvePart1_eq_telescoping, ← hlen]
      have hdesc_and_last :
          descents 0 (canonical xs) + 1 = (canonical xs).length ∧
          lastPos 0 (canonical xs) = m := by
        set c0 := xs.count 0
        set c5 := xs.count 5
        set c4 := xs.count 4
        set c3 := xs.count 3
        set c2 := xs.count 2
        set c1 := xs.count 1
        have hdesc_app : ∀ (a b : List (Fin 6)) (p : Fin 6),
            descents p (a ++ b) = descents p a + descents (lastPos p a) b := by
          intro a b p
          induction a generalizing p with
          | nil => simp [descents, lastPos]
          | cons u us ih =>
            simp only [List.cons_append, descents, lastPos, ih]
            omega
        have hlast_0 : lastPos 0 (List.replicate c0 (0 : Fin 6)) = 0 := by
          cases c0 with
          | zero => rfl
          | succ n => exact lastPos_replicate (n + 1) 0 0 (Nat.succ_pos _)
        set nz : List (Fin 6) :=
          List.replicate c5 5 ++ List.replicate c4 4 ++ List.replicate c3 3 ++
          List.replicate c2 2 ++ List.replicate c1 1
        have hnz_eq : canonical xs = List.replicate c0 0 ++ nz := by
          simp [canonical, nz, c0, c5, c4, c3, c2, c1, List.append_assoc]
        rw [hnz_eq, hdesc_app, lastPos_append, hlast_0, descents_replicate_self, List.length_append,
            List.length_replicate]
        have hchain : ∀ (l : List (Fin 6)),
            l ≠ [] →
            (∀ x ∈ l, x ≠ 0) →
            l.Pairwise (fun a b => b.val ≤ a.val) →
            descents 0 l + 1 = l.length := by
          intro l hne hnz hpw
          cases l with
          | nil => exact False.elim (hne rfl)
          | cons a as =>
            have ha0 : (0 : Fin 6) < a := by
              have ha := hnz a (by simp)
              have : a.val ≠ 0 := fun h0 => ha (Fin.ext h0)
              exact Nat.pos_of_ne_zero this
            simp only [descents, ha0, ↓reduceIte, zero_add, List.length_cons]
            have hpw_desc : ∀ (u : Fin 6) (us : List (Fin 6)),
                (u :: us).Pairwise (fun x y => y.val ≤ x.val) →
                descents u us = us.length := by
              intro u us hpu
              induction us generalizing u with
              | nil => simp [descents]
              | cons v vs ihv =>
                have hpu1 := List.pairwise_cons.mp hpu
                have hvle : v.val ≤ u.val := hpu1.1 v (by simp)
                have hnotlt : ¬ u < v := Nat.not_lt.mpr hvle
                simp only [descents, hnotlt, ↓reduceIte, List.length_cons]
                have := ihv v hpu1.2
                omega
            rw [hpw_desc a as hpw]
        have hnz_pw : nz.Pairwise (fun a b => b.val ≤ a.val) := by
          simp only [nz, List.pairwise_append, List.pairwise_replicate, le_refl, or_true, true_and]
          refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
          · intro a ha b hb
            simp only [List.mem_replicate] at ha hb
            rcases ha with ⟨_, rfl⟩; rcases hb with ⟨_, rfl⟩; decide
          · intro a ha b hb
            simp only [List.mem_append, List.mem_replicate] at ha hb
            rcases ha with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rcases hb with ⟨_, rfl⟩ <;> decide
          · intro a ha b hb
            simp only [List.mem_append, List.mem_replicate] at ha hb
            rcases ha with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> rcases hb with ⟨_, rfl⟩ <;> decide
          · intro a ha b hb
            simp only [List.mem_append, List.mem_replicate] at ha hb
            rcases ha with ((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> rcases hb with ⟨_, rfl⟩ <;> decide
        have hnz_ne0 : ∀ x ∈ nz, x ≠ 0 := by
          intro x hx
          simp only [nz, List.mem_append, List.mem_replicate] at hx
          rcases hx with (((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> decide
        have hnz_nonempty : nz ≠ [] := by
          intro hemp
          have hmem_m : m ∈ nz := by
            simp only [nz, List.mem_append, List.mem_replicate]
            match m, hm_ne0, hcount_m with
            | 0, hm0, _ => exact False.elim (hm0 rfl)
            | 1, _, hc => exact Or.inr ⟨by omega, rfl⟩
            | 2, _, hc => exact Or.inl (Or.inr ⟨by omega, rfl⟩)
            | 3, _, hc => exact Or.inl (Or.inl (Or.inr ⟨by omega, rfl⟩))
            | 4, _, hc => exact Or.inl (Or.inl (Or.inl (Or.inr ⟨by omega, rfl⟩)))
            | 5, _, hc => exact Or.inl (Or.inl (Or.inl (Or.inl ⟨by omega, rfl⟩)))
          rw [hemp] at hmem_m
          exact List.not_mem_nil hmem_m
        have hdesc_nz : descents 0 nz + 1 = nz.length := hchain nz hnz_nonempty hnz_ne0 hnz_pw
        have hlast_nz : lastPos 0 nz = m := by
          match m, hm_ne0, hcount_m, hcount_lt with
          | 0, hm0, _, _ => exact False.elim (hm0 rfl)
          | 1, _, hc1, _ =>
            simp only [nz, lastPos_append]
            exact lastPos_replicate c1 _ 1 hc1
          | 2, _, hc2, hlt =>
            have hc1 : c1 = 0 := hlt 1 (by decide) (by decide)
            simp only [nz, hc1, List.replicate_zero, List.append_nil, lastPos_append]
            exact lastPos_replicate c2 _ 2 hc2
          | 3, _, hc3, hlt =>
            have hc2 : c2 = 0 := hlt 2 (by decide) (by decide)
            have hc1 : c1 = 0 := hlt 1 (by decide) (by decide)
            simp only [nz, hc1, hc2, List.replicate_zero, List.append_nil, lastPos_append]
            exact lastPos_replicate c3 _ 3 hc3
          | 4, _, hc4, hlt =>
            have hc3 : c3 = 0 := hlt 3 (by decide) (by decide)
            have hc2 : c2 = 0 := hlt 2 (by decide) (by decide)
            have hc1 : c1 = 0 := hlt 1 (by decide) (by decide)
            simp only [nz, hc1, hc2, hc3, List.replicate_zero, List.append_nil, lastPos_append]
            exact lastPos_replicate c4 _ 4 hc4
          | 5, _, hc5, hlt =>
            have hc4 : c4 = 0 := hlt 4 (by decide) (by decide)
            have hc3 : c3 = 0 := hlt 3 (by decide) (by decide)
            have hc2 : c2 = 0 := hlt 2 (by decide) (by decide)
            have hc1 : c1 = 0 := hlt 1 (by decide) (by decide)
            simp only [nz, hc1, hc2, hc3, hc4, List.replicate_zero, List.append_nil]
            exact lastPos_replicate c5 0 5 hc5
        exact ⟨by omega, hlast_nz⟩
      rw [hdesc_and_last.2]
      omega
    omega

/-! ### Connecting `solvePart2` to `solvePart1 (canonical xs)` -/

private theorem groupByKey_map_length_getD (xs : List (Fin 6)) (k : Fin 6) :
    ((xs.groupByKey (·)).map (fun _ v => v.length)).getD k 0 = xs.count k := by
  rw [Std.HashMap.getD_map]
  induction xs with
  | nil =>
    simp [List.groupByKey]
  | cons x xs ih =>
    have hcons : (x :: xs).groupByKey (·) =
        (xs.groupByKey (·)).alter x (fun v => some (x :: v.getD [])) := rfl
    rw [hcons, Std.HashMap.getElem?_alter, List.count_cons]
    by_cases hkx : x = k
    · subst hkx
      simp only [beq_self_eq_true, ↓reduceIte, Option.map_some, Option.getD_some, List.length_cons]
      cases hget : (xs.groupByKey (·))[x]? with
      | none =>
        rw [hget] at ih
        simp only [Option.map_none, Option.getD_none] at ih
        simp [ih]
      | some l =>
        rw [hget] at ih
        simp only [Option.map_some, Option.getD_some] at ih
        simp [ih]
    · have hne : (x == k) = false := beq_false_of_ne hkx
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      exact ih

/-- Total count measure matching `solvePart2WithPos`'s `termination_by`. -/
private def mapMeasure (map : Std.HashMap (Fin 6) Nat) : Nat :=
  map.getD 0 0 + map.getD 1 0 + map.getD 2 0 +
  map.getD 3 0 + map.getD 4 0 + map.getD 5 0

/-- Next `(key, decrementedCount)` chosen by `solvePart2WithPos` in order `[0, 5, 4, 3, 2, 1]`. -/
private def pickNextGo (map : Std.HashMap (Fin 6) Nat) (pos : Fin 6) : List Nat → Option (Fin 6 × Nat)
  | [] => none
  | i :: rest =>
    match map[Fin.ofNat 6 (pos.val + i)]? with
    | some (c + 1) => some (Fin.ofNat 6 (pos.val + i), c)
    | _ => pickNextGo map pos rest

private def pickNext (map : Std.HashMap (Fin 6) Nat) (pos : Fin 6) : Option (Fin 6 × Nat) :=
  pickNextGo map pos [0, 5, 4, 3, 2, 1]

private theorem solvePart2WithPos_unfold (map : Std.HashMap (Fin 6) Nat) (pos : Fin 6) :
    solvePart2WithPos map pos =
      match pickNext map pos with
      | none => 0
      | some (t, c) =>
        correctStepLength pos t + solvePart2WithPos (map.insert t c) t := by
  rw [solvePart2WithPos.eq_def]
  unfold pickNext
  simp only [List.forIn_cons, List.forIn_nil, pickNextGo]
  dsimp only [bind, pure, Id.run]
  rcases map[Fin.ofNat 6 (pos.val + 0)]? with _ | (_ | c) <;> try (dsimp only; rw [fin_ofNat_pos_add_step])
  all_goals rcases map[Fin.ofNat 6 (pos.val + 5)]? with _ | (_ | c) <;> try (dsimp only; rw [fin_ofNat_pos_add_step])
  all_goals rcases map[Fin.ofNat 6 (pos.val + 4)]? with _ | (_ | c) <;> try (dsimp only; rw [fin_ofNat_pos_add_step])
  all_goals rcases map[Fin.ofNat 6 (pos.val + 3)]? with _ | (_ | c) <;> try (dsimp only; rw [fin_ofNat_pos_add_step])
  all_goals rcases map[Fin.ofNat 6 (pos.val + 2)]? with _ | (_ | c) <;> try (dsimp only; rw [fin_ofNat_pos_add_step])
  all_goals rcases map[Fin.ofNat 6 (pos.val + 1)]? with _ | (_ | c) <;> try (dsimp only; rw [fin_ofNat_pos_add_step])
  all_goals rfl

private theorem map_getElem?_eq_some_succ_iff (map : Std.HashMap (Fin 6) Nat) (k : Fin 6) (c : Nat) :
    map[k]? = some (c + 1) ↔ map.getD k 0 = c + 1 := by
  rw [Std.HashMap.getD_eq_getD_getElem?]
  cases map[k]? with
  | none => simp
  | some v => simp

private theorem map_getElem?_not_succ_iff (map : Std.HashMap (Fin 6) Nat) (k : Fin 6) :
    (∀ c, map[k]? ≠ some (c + 1)) ↔ map.getD k 0 = 0 := by
  rw [Std.HashMap.getD_eq_getD_getElem?]
  cases h : map[k]? with
  | none => simp
  | some v =>
    cases v with
    | zero => simp
    | succ c => simp

private theorem pickNextGo_cons_zero (map : Std.HashMap (Fin 6) Nat) (pos : Fin 6)
    (i : Nat) (rest : List Nat) (h0 : map.getD (Fin.ofNat 6 (pos.val + i)) 0 = 0) :
    pickNextGo map pos (i :: rest) = pickNextGo map pos rest := by
  simp only [pickNextGo]
  have hn := (map_getElem?_not_succ_iff map (Fin.ofNat 6 (pos.val + i))).mpr h0
  cases h : map[Fin.ofNat 6 (pos.val + i)]? with
  | none => rfl
  | some v =>
    cases v with
    | zero => rfl
    | succ c => exact False.elim (hn c h)

private theorem pickNextGo_cons_succ (map : Std.HashMap (Fin 6) Nat) (pos : Fin 6)
    (i : Nat) (rest : List Nat) (c : Nat)
    (hc : map.getD (Fin.ofNat 6 (pos.val + i)) 0 = c + 1) :
    pickNextGo map pos (i :: rest) = some (Fin.ofNat 6 (pos.val + i), c) := by
  simp only [pickNextGo]
  have hs := (map_getElem?_eq_some_succ_iff map (Fin.ofNat 6 (pos.val + i)) c).mpr hc
  rw [hs]

/-- Descending list of non-zero keys `≤ p` from `map`. -/
private def descFrom (map : Std.HashMap (Fin 6) Nat) : Nat → List (Fin 6)
  | 0 => []
  | 1 => List.replicate (map.getD 1 0) 1
  | 2 => List.replicate (map.getD 2 0) 2 ++ List.replicate (map.getD 1 0) 1
  | 3 => List.replicate (map.getD 3 0) 3 ++ List.replicate (map.getD 2 0) 2 ++ List.replicate (map.getD 1 0) 1
  | 4 => List.replicate (map.getD 4 0) 4 ++ List.replicate (map.getD 3 0) 3 ++ List.replicate (map.getD 2 0) 2 ++ List.replicate (map.getD 1 0) 1
  | _ => List.replicate (map.getD 5 0) 5 ++ List.replicate (map.getD 4 0) 4 ++ List.replicate (map.getD 3 0) 3 ++ List.replicate (map.getD 2 0) 2 ++ List.replicate (map.getD 1 0) 1

private theorem mapMeasure_insert_lt (map : Std.HashMap (Fin 6) Nat) (t : Fin 6) (c : Nat)
    (ht : map.getD t 0 = c + 1) :
    mapMeasure (map.insert t c) < mapMeasure map := by
  unfold mapMeasure
  simp only [Std.HashMap.getD_insert]
  match t, ht with
  | 0, ht | 1, ht | 2, ht | 3, ht | 4, ht | 5, ht => simp at *; omega

private theorem descFrom_eq_cons (map : Std.HashMap (Fin 6) Nat) (pos t : Fin 6) (c : Nat)
    (hpos0 : pos ≠ 0) (ht0 : t ≠ 0) (htle : t.val ≤ pos.val)
    (htD : map.getD t 0 = c + 1)
    (hgt_t : ∀ k : Fin 6, t.val < k.val → map.getD k 0 = 0) :
    descFrom map pos.val = t :: descFrom (map.insert t c) t.val := by
  have hget_ins : ∀ k : Fin 6, (map.insert t c).getD k 0 = if t = k then c else map.getD k 0 := by
    intro k; simp [Std.HashMap.getD_insert]
  match pos, hpos0, htle with
  | 0, hpos0, _ => exact False.elim (hpos0 rfl)
  | 1, _, htle =>
    match t, ht0, htle, htD, hget_ins with
    | 0, ht0, _, _, _ => exact False.elim (ht0 rfl)
    | 1, _, _, htD, hget_ins => simp [descFrom, htD, hget_ins, List.replicate_succ]
    | 2, _, htle, _, _ | 3, _, htle, _, _ | 4, _, htle, _, _ | 5, _, htle, _, _ => simp at htle
  | 2, _, htle =>
    match t, ht0, htle, htD, hgt_t, hget_ins with
    | 0, ht0, _, _, _, _ => exact False.elim (ht0 rfl)
    | 1, _, _, htD, hgt_t, hget_ins =>
      have h2 : map.getD 2 0 = 0 := hgt_t 2 (by decide)
      simp [descFrom, htD, h2, hget_ins, List.replicate_succ]
    | 2, _, _, htD, _, hget_ins => simp [descFrom, htD, hget_ins, List.replicate_succ]
    | 3, _, htle, _, _, _ | 4, _, htle, _, _, _ | 5, _, htle, _, _, _ => simp at htle
  | 3, _, htle =>
    match t, ht0, htle, htD, hgt_t, hget_ins with
    | 0, ht0, _, _, _, _ => exact False.elim (ht0 rfl)
    | 1, _, _, htD, hgt_t, hget_ins =>
      have h3 : map.getD 3 0 = 0 := hgt_t 3 (by decide)
      have h2 : map.getD 2 0 = 0 := hgt_t 2 (by decide)
      simp [descFrom, htD, h3, h2, hget_ins, List.replicate_succ]
    | 2, _, _, htD, hgt_t, hget_ins =>
      have h3 : map.getD 3 0 = 0 := hgt_t 3 (by decide)
      simp [descFrom, htD, h3, hget_ins, List.replicate_succ]
    | 3, _, _, htD, _, hget_ins => simp [descFrom, htD, hget_ins, List.replicate_succ]
    | 4, _, htle, _, _, _ | 5, _, htle, _, _, _ => simp at htle
  | 4, _, htle =>
    match t, ht0, htle, htD, hgt_t, hget_ins with
    | 0, ht0, _, _, _, _ => exact False.elim (ht0 rfl)
    | 1, _, _, htD, hgt_t, hget_ins =>
      have h4 : map.getD 4 0 = 0 := hgt_t 4 (by decide)
      have h3 : map.getD 3 0 = 0 := hgt_t 3 (by decide)
      have h2 : map.getD 2 0 = 0 := hgt_t 2 (by decide)
      simp [descFrom, htD, h4, h3, h2, hget_ins, List.replicate_succ]
    | 2, _, _, htD, hgt_t, hget_ins =>
      have h4 : map.getD 4 0 = 0 := hgt_t 4 (by decide)
      have h3 : map.getD 3 0 = 0 := hgt_t 3 (by decide)
      simp [descFrom, htD, h4, h3, hget_ins, List.replicate_succ]
    | 3, _, _, htD, hgt_t, hget_ins =>
      have h4 : map.getD 4 0 = 0 := hgt_t 4 (by decide)
      simp [descFrom, htD, h4, hget_ins, List.replicate_succ]
    | 4, _, _, htD, _, hget_ins => simp [descFrom, htD, hget_ins, List.replicate_succ]
    | 5, _, htle, _, _, _ => simp at htle
  | 5, _, htle =>
    match t, ht0, htle, htD, hgt_t, hget_ins with
    | 0, ht0, _, _, _, _ => exact False.elim (ht0 rfl)
    | 1, _, _, htD, hgt_t, hget_ins =>
      have h5 : map.getD 5 0 = 0 := hgt_t 5 (by decide)
      have h4 : map.getD 4 0 = 0 := hgt_t 4 (by decide)
      have h3 : map.getD 3 0 = 0 := hgt_t 3 (by decide)
      have h2 : map.getD 2 0 = 0 := hgt_t 2 (by decide)
      simp [descFrom, htD, h5, h4, h3, h2, hget_ins, List.replicate_succ]
    | 2, _, _, htD, hgt_t, hget_ins =>
      have h5 : map.getD 5 0 = 0 := hgt_t 5 (by decide)
      have h4 : map.getD 4 0 = 0 := hgt_t 4 (by decide)
      have h3 : map.getD 3 0 = 0 := hgt_t 3 (by decide)
      simp [descFrom, htD, h5, h4, h3, hget_ins, List.replicate_succ]
    | 3, _, _, htD, hgt_t, hget_ins =>
      have h5 : map.getD 5 0 = 0 := hgt_t 5 (by decide)
      have h4 : map.getD 4 0 = 0 := hgt_t 4 (by decide)
      simp [descFrom, htD, h5, h4, hget_ins, List.replicate_succ]
    | 4, _, _, htD, hgt_t, hget_ins =>
      have h5 : map.getD 5 0 = 0 := hgt_t 5 (by decide)
      simp [descFrom, htD, h5, hget_ins, List.replicate_succ]
    | 5, _, _, htD, _, hget_ins => simp [descFrom, htD, hget_ins, List.replicate_succ]

/-- Characterize `pickNext` when `map` has no `0`s and no keys `> pos` (`pos ≠ 0`). -/
private theorem pickNext_desc_spec (map : Std.HashMap (Fin 6) Nat) (pos : Fin 6)
    (hpos0 : pos ≠ 0) (h0 : map.getD 0 0 = 0)
    (hgt : ∀ k : Fin 6, pos.val < k.val → map.getD k 0 = 0) :
    (pickNext map pos = none ∧ descFrom map pos.val = []) ∨
    (∃ t : Fin 6, ∃ c : Nat,
      pickNext map pos = some (t, c) ∧
      t ≠ 0 ∧ t.val ≤ pos.val ∧
      map.getD t 0 = c + 1 ∧
      ∀ k : Fin 6, t.val < k.val → map.getD k 0 = 0) := by
  unfold pickNext
  match pos, hpos0, hgt with
  | 0, hpos0, _ => exact False.elim (hpos0 rfl)
  | 1, _, hgt =>
    cases h1 : map.getD 1 0 with
    | succ c =>
      right; refine ⟨1, c, ?_, by decide, by decide, h1, hgt⟩
      exact pickNextGo_cons_succ map 1 0 _ c h1
    | zero =>
      left; refine ⟨?_, by simp [descFrom, h1]⟩
      rw [pickNextGo_cons_zero map 1 0 _ h1,
          pickNextGo_cons_zero map 1 5 _ h0,
          pickNextGo_cons_zero map 1 4 _ (hgt 5 (by decide)),
          pickNextGo_cons_zero map 1 3 _ (hgt 4 (by decide)),
          pickNextGo_cons_zero map 1 2 _ (hgt 3 (by decide)),
          pickNextGo_cons_zero map 1 1 _ (hgt 2 (by decide))]
      rfl
  | 2, _, hgt =>
    cases h2 : map.getD 2 0 with
    | succ c =>
      right; refine ⟨2, c, ?_, by decide, by decide, h2, hgt⟩
      exact pickNextGo_cons_succ map 2 0 _ c h2
    | zero =>
      cases h1 : map.getD 1 0 with
      | succ c =>
        right; refine ⟨1, c, ?_, by decide, by decide, h1, fun k hk => ?_⟩
        · rw [pickNextGo_cons_zero map 2 0 _ h2]
          exact pickNextGo_cons_succ map 2 5 _ c h1
        · match k, hk with
          | 0, hk | 1, hk => simp at hk
          | 2, _ => exact h2
          | 3, _ | 4, _ | 5, _ => exact hgt _ (by decide)
      | zero =>
        left; refine ⟨?_, by simp [descFrom, h2, h1]⟩
        rw [pickNextGo_cons_zero map 2 0 _ h2,
            pickNextGo_cons_zero map 2 5 _ h1,
            pickNextGo_cons_zero map 2 4 _ h0,
            pickNextGo_cons_zero map 2 3 _ (hgt 5 (by decide)),
            pickNextGo_cons_zero map 2 2 _ (hgt 4 (by decide)),
            pickNextGo_cons_zero map 2 1 _ (hgt 3 (by decide))]
        rfl
  | 3, _, hgt =>
    cases h3 : map.getD 3 0 with
    | succ c =>
      right; refine ⟨3, c, ?_, by decide, by decide, h3, hgt⟩
      exact pickNextGo_cons_succ map 3 0 _ c h3
    | zero =>
      cases h2 : map.getD 2 0 with
      | succ c =>
        right; refine ⟨2, c, ?_, by decide, by decide, h2, fun k hk => ?_⟩
        · rw [pickNextGo_cons_zero map 3 0 _ h3]
          exact pickNextGo_cons_succ map 3 5 _ c h2
        · match k, hk with
          | 0, hk | 1, hk | 2, hk => simp at hk
          | 3, _ => exact h3
          | 4, _ | 5, _ => exact hgt _ (by decide)
      | zero =>
        cases h1 : map.getD 1 0 with
        | succ c =>
          right; refine ⟨1, c, ?_, by decide, by decide, h1, fun k hk => ?_⟩
          · rw [pickNextGo_cons_zero map 3 0 _ h3, pickNextGo_cons_zero map 3 5 _ h2]
            exact pickNextGo_cons_succ map 3 4 _ c h1
          · match k, hk with
            | 0, hk | 1, hk => simp at hk
            | 2, _ => exact h2
            | 3, _ => exact h3
            | 4, _ | 5, _ => exact hgt _ (by decide)
        | zero =>
          left; refine ⟨?_, by simp [descFrom, h3, h2, h1]⟩
          rw [pickNextGo_cons_zero map 3 0 _ h3,
              pickNextGo_cons_zero map 3 5 _ h2,
              pickNextGo_cons_zero map 3 4 _ h1,
              pickNextGo_cons_zero map 3 3 _ h0,
              pickNextGo_cons_zero map 3 2 _ (hgt 5 (by decide)),
              pickNextGo_cons_zero map 3 1 _ (hgt 4 (by decide))]
          rfl
  | 4, _, hgt =>
    cases h4 : map.getD 4 0 with
    | succ c =>
      right; refine ⟨4, c, ?_, by decide, by decide, h4, hgt⟩
      exact pickNextGo_cons_succ map 4 0 _ c h4
    | zero =>
      cases h3 : map.getD 3 0 with
      | succ c =>
        right; refine ⟨3, c, ?_, by decide, by decide, h3, fun k hk => ?_⟩
        · rw [pickNextGo_cons_zero map 4 0 _ h4]
          exact pickNextGo_cons_succ map 4 5 _ c h3
        · match k, hk with
          | 0, hk | 1, hk | 2, hk | 3, hk => simp at hk
          | 4, _ => exact h4
          | 5, _ => exact hgt _ (by decide)
      | zero =>
        cases h2 : map.getD 2 0 with
        | succ c =>
          right; refine ⟨2, c, ?_, by decide, by decide, h2, fun k hk => ?_⟩
          · rw [pickNextGo_cons_zero map 4 0 _ h4, pickNextGo_cons_zero map 4 5 _ h3]
            exact pickNextGo_cons_succ map 4 4 _ c h2
          · match k, hk with
            | 0, hk | 1, hk | 2, hk => simp at hk
            | 3, _ => exact h3
            | 4, _ => exact h4
            | 5, _ => exact hgt _ (by decide)
        | zero =>
          cases h1 : map.getD 1 0 with
          | succ c =>
            right; refine ⟨1, c, ?_, by decide, by decide, h1, fun k hk => ?_⟩
            · rw [pickNextGo_cons_zero map 4 0 _ h4, pickNextGo_cons_zero map 4 5 _ h3,
                  pickNextGo_cons_zero map 4 4 _ h2]
              exact pickNextGo_cons_succ map 4 3 _ c h1
            · match k, hk with
              | 0, hk | 1, hk => simp at hk
              | 2, _ => exact h2
              | 3, _ => exact h3
              | 4, _ => exact h4
              | 5, _ => exact hgt _ (by decide)
          | zero =>
            left; refine ⟨?_, by simp [descFrom, h4, h3, h2, h1]⟩
            rw [pickNextGo_cons_zero map 4 0 _ h4,
                pickNextGo_cons_zero map 4 5 _ h3,
                pickNextGo_cons_zero map 4 4 _ h2,
                pickNextGo_cons_zero map 4 3 _ h1,
                pickNextGo_cons_zero map 4 2 _ h0,
                pickNextGo_cons_zero map 4 1 _ (hgt 5 (by decide))]
            rfl
  | 5, _, hgt =>
    cases h5 : map.getD 5 0 with
    | succ c =>
      right; refine ⟨5, c, ?_, by decide, by decide, h5, hgt⟩
      exact pickNextGo_cons_succ map 5 0 _ c h5
    | zero =>
      cases h4 : map.getD 4 0 with
      | succ c =>
        right; refine ⟨4, c, ?_, by decide, by decide, h4, fun k hk => ?_⟩
        · rw [pickNextGo_cons_zero map 5 0 _ h5]
          exact pickNextGo_cons_succ map 5 5 _ c h4
        · match k, hk with
          | 0, hk | 1, hk | 2, hk | 3, hk | 4, hk => simp at hk
          | 5, _ => exact h5
      | zero =>
        cases h3 : map.getD 3 0 with
        | succ c =>
          right; refine ⟨3, c, ?_, by decide, by decide, h3, fun k hk => ?_⟩
          · rw [pickNextGo_cons_zero map 5 0 _ h5, pickNextGo_cons_zero map 5 5 _ h4]
            exact pickNextGo_cons_succ map 5 4 _ c h3
          · match k, hk with
            | 0, hk | 1, hk | 2, hk | 3, hk => simp at hk
            | 4, _ => exact h4
            | 5, _ => exact h5
        | zero =>
          cases h2 : map.getD 2 0 with
          | succ c =>
            right; refine ⟨2, c, ?_, by decide, by decide, h2, fun k hk => ?_⟩
            · rw [pickNextGo_cons_zero map 5 0 _ h5, pickNextGo_cons_zero map 5 5 _ h4,
                  pickNextGo_cons_zero map 5 4 _ h3]
              exact pickNextGo_cons_succ map 5 3 _ c h2
            · match k, hk with
              | 0, hk | 1, hk | 2, hk => simp at hk
              | 3, _ => exact h3
              | 4, _ => exact h4
              | 5, _ => exact h5
          | zero =>
            cases h1 : map.getD 1 0 with
            | succ c =>
              right; refine ⟨1, c, ?_, by decide, by decide, h1, fun k hk => ?_⟩
              · rw [pickNextGo_cons_zero map 5 0 _ h5, pickNextGo_cons_zero map 5 5 _ h4,
                    pickNextGo_cons_zero map 5 4 _ h3, pickNextGo_cons_zero map 5 3 _ h2]
                exact pickNextGo_cons_succ map 5 2 _ c h1
              · match k, hk with
                | 0, hk | 1, hk => simp at hk
                | 2, _ => exact h2
                | 3, _ => exact h3
                | 4, _ => exact h4
                | 5, _ => exact h5
            | zero =>
              left; refine ⟨?_, by simp [descFrom, h5, h4, h3, h2, h1]⟩
              rw [pickNextGo_cons_zero map 5 0 _ h5,
                  pickNextGo_cons_zero map 5 5 _ h4,
                  pickNextGo_cons_zero map 5 4 _ h3,
                  pickNextGo_cons_zero map 5 3 _ h2,
                  pickNextGo_cons_zero map 5 2 _ h1,
                  pickNextGo_cons_zero map 5 1 _ h0]
              rfl

/-- When `pos ≠ 0`, `map` has no `0`s and no keys `> pos`, `solvePart2WithPos` visits `descFrom map pos.val`. -/
private theorem solvePart2WithPos_desc :
    ∀ n (map : Std.HashMap (Fin 6) Nat) (pos : Fin 6),
      mapMeasure map = n →
      pos ≠ 0 →
      map.getD 0 0 = 0 →
      (∀ k : Fin 6, pos.val < k.val → map.getD k 0 = 0) →
      solvePart2WithPos map pos = solvePart1WithPos (descFrom map pos.val) pos := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro map pos hmeas hpos0 h0 hgt
    rw [solvePart2WithPos_unfold]
    rcases pickNext_desc_spec map pos hpos0 h0 hgt with ⟨hnone, hemp⟩ | ⟨t, c, hsome, ht0, htle, htD, hgt_t⟩
    · rw [hnone, hemp]
      rfl
    · rw [hsome]
      dsimp only
      have hlt_meas : mapMeasure (map.insert t c) < n := by
        rw [← hmeas]
        exact mapMeasure_insert_lt map t c htD
      have h0' : (map.insert t c).getD 0 0 = 0 := by
        rw [Std.HashMap.getD_insert]
        have hne : (t == 0) = false := beq_false_of_ne ht0
        simp [hne, h0]
      have hgt' : ∀ k : Fin 6, t.val < k.val → (map.insert t c).getD k 0 = 0 := by
        intro k hk
        rw [Std.HashMap.getD_insert]
        have hne : (t == k) = false := beq_false_of_ne (fun heq => by subst heq; omega)
        simp [hne, hgt_t k hk]
      rw [ih (mapMeasure (map.insert t c)) hlt_meas (map.insert t c) t rfl ht0 h0' hgt']
      rw [descFrom_eq_cons map pos t c hpos0 ht0 htle htD hgt_t]
      simp only [solvePart1WithPos, fin_ofNat_pos_add_step]

/-- Starting from `pos = 0`, `solvePart2WithPos` visits all `0`s first and then `descFrom map 5`. -/
private theorem solvePart2WithPos_zero :
    ∀ c0 (map : Std.HashMap (Fin 6) Nat),
      map.getD 0 0 = c0 →
      solvePart2WithPos map 0 = solvePart1WithPos (List.replicate c0 0 ++ descFrom map 5) 0 := by
  intro c0
  induction c0 with
  | zero =>
    intro map h0
    simp only [List.replicate_zero, List.nil_append]
    rw [solvePart2WithPos_unfold]
    have hpick :
        (pickNext map 0 = none ∧ descFrom map 5 = []) ∨
        (∃ t : Fin 6, ∃ c : Nat,
          pickNext map 0 = some (t, c) ∧
          t ≠ 0 ∧
          map.getD t 0 = c + 1 ∧
          ∀ k : Fin 6, t.val < k.val → map.getD k 0 = 0) := by
      unfold pickNext
      cases h5 : map.getD 5 0 with
      | succ c =>
        right; refine ⟨5, c, ?_, by decide, h5, fun k hk => ?_⟩
        · rw [pickNextGo_cons_zero map 0 0 _ h0]
          exact pickNextGo_cons_succ map 0 5 _ c h5
        · match k, hk with | 0, hk | 1, hk | 2, hk | 3, hk | 4, hk | 5, hk => simp at hk
      | zero =>
        cases h4 : map.getD 4 0 with
        | succ c =>
          right; refine ⟨4, c, ?_, by decide, h4, fun k hk => ?_⟩
          · rw [pickNextGo_cons_zero map 0 0 _ h0, pickNextGo_cons_zero map 0 5 _ h5]
            exact pickNextGo_cons_succ map 0 4 _ c h4
          · match k, hk with
            | 0, hk | 1, hk | 2, hk | 3, hk | 4, hk => simp at hk
            | 5, _ => exact h5
        | zero =>
          cases h3 : map.getD 3 0 with
          | succ c =>
            right; refine ⟨3, c, ?_, by decide, h3, fun k hk => ?_⟩
            · rw [pickNextGo_cons_zero map 0 0 _ h0, pickNextGo_cons_zero map 0 5 _ h5,
                  pickNextGo_cons_zero map 0 4 _ h4]
              exact pickNextGo_cons_succ map 0 3 _ c h3
            · match k, hk with
              | 0, hk | 1, hk | 2, hk | 3, hk => simp at hk
              | 4, _ => exact h4
              | 5, _ => exact h5
          | zero =>
            cases h2 : map.getD 2 0 with
            | succ c =>
              right; refine ⟨2, c, ?_, by decide, h2, fun k hk => ?_⟩
              · rw [pickNextGo_cons_zero map 0 0 _ h0, pickNextGo_cons_zero map 0 5 _ h5,
                    pickNextGo_cons_zero map 0 4 _ h4, pickNextGo_cons_zero map 0 3 _ h3]
                exact pickNextGo_cons_succ map 0 2 _ c h2
              · match k, hk with
                | 0, hk | 1, hk | 2, hk => simp at hk
                | 3, _ => exact h3
                | 4, _ => exact h4
                | 5, _ => exact h5
            | zero =>
              cases h1 : map.getD 1 0 with
              | succ c =>
                right; refine ⟨1, c, ?_, by decide, h1, fun k hk => ?_⟩
                · rw [pickNextGo_cons_zero map 0 0 _ h0, pickNextGo_cons_zero map 0 5 _ h5,
                      pickNextGo_cons_zero map 0 4 _ h4, pickNextGo_cons_zero map 0 3 _ h3,
                      pickNextGo_cons_zero map 0 2 _ h2]
                  exact pickNextGo_cons_succ map 0 1 _ c h1
                · match k, hk with
                  | 0, hk | 1, hk => simp at hk
                  | 2, _ => exact h2
                  | 3, _ => exact h3
                  | 4, _ => exact h4
                  | 5, _ => exact h5
              | zero =>
                left; refine ⟨?_, by simp [descFrom, h5, h4, h3, h2, h1]⟩
                rw [pickNextGo_cons_zero map 0 0 _ h0, pickNextGo_cons_zero map 0 5 _ h5,
                    pickNextGo_cons_zero map 0 4 _ h4, pickNextGo_cons_zero map 0 3 _ h3,
                    pickNextGo_cons_zero map 0 2 _ h2, pickNextGo_cons_zero map 0 1 _ h1]
                rfl
    rcases hpick with ⟨hnone, hemp⟩ | ⟨t, c, hsome, ht0, htD, hgt_t⟩
    · rw [hnone, hemp]
      rfl
    · rw [hsome]
      dsimp only
      have h0' : (map.insert t c).getD 0 0 = 0 := by
        rw [Std.HashMap.getD_insert]
        have hne : (t == 0) = false := beq_false_of_ne ht0
        simp [hne, h0]
      have hgt' : ∀ k : Fin 6, t.val < k.val → (map.insert t c).getD k 0 = 0 := by
        intro k hk
        rw [Std.HashMap.getD_insert]
        have hne : (t == k) = false := beq_false_of_ne (fun heq => by subst heq; omega)
        simp [hne, hgt_t k hk]
      rw [solvePart2WithPos_desc _ (map.insert t c) t rfl ht0 h0' hgt']
      have hdesc := descFrom_eq_cons map 5 t c (by decide) ht0 (Nat.lt_succ_iff.mp t.isLt) htD hgt_t
      change descFrom map 5 = _ at hdesc
      rw [hdesc]
      simp only [solvePart1WithPos, fin_ofNat_pos_add_step]
  | succ c0 ih =>
    intro map h0
    rw [solvePart2WithPos_unfold]
    have hpick : pickNext map 0 = some (0, c0) := by
      unfold pickNext
      exact pickNextGo_cons_succ map 0 0 _ c0 h0
    rw [hpick]
    dsimp only
    have h0' : (map.insert 0 c0).getD 0 0 = c0 := by simp
    rw [ih (map.insert 0 c0) h0']
    have hdesc_eq : descFrom (map.insert 0 c0) 5 = descFrom map 5 := by
      simp [descFrom, Std.HashMap.getD_insert]
    rw [hdesc_eq]
    simp only [List.replicate_succ, List.cons_append, solvePart1WithPos, fin_ofNat_pos_add_step]

private theorem solvePart2_eq_solvePart1_canonical (xs : List (Fin 6)) :
    solvePart2 xs = solvePart1 (canonical xs) := by
  unfold solvePart2 solvePart1
  set map := (xs.groupByKey (·)).map (fun _ v => v.length)
  have hcounts : ∀ k : Fin 6, map.getD k 0 = xs.count k :=
    groupByKey_map_length_getD xs
  rw [solvePart2WithPos_zero (xs.count 0) map (hcounts 0)]
  congr 1
  simp [canonical, descFrom, hcounts, List.append_assoc]

theorem part2_correct : ∀ xs : List (Fin 6), specPart2 xs (solvePart2 xs) := by
  intro xs
  rw [solvePart2_eq_solvePart1_canonical]
  refine ⟨⟨canonical xs, canonical_perm xs, (specPart1_iff _ _).mpr rfl⟩, ?_⟩
  intro other hperm r hr
  rw [(specPart1_iff other r).mp hr]
  exact solvePart1_le_canonical xs other hperm

theorem part2_sample : solvePart2 (parse sampleInputPart2) = 103 := by
  rw [solvePart2_eq_solvePart1_canonical]
  decide

theorem correctness : Correctness where
  part1_correct := Day02.part1_correct
  part2_correct := Day02.part2_correct
  part1_sample := Day02.part1_sample
  part2_sample := Day02.part2_sample

end AdventOfCode2026.Day02
