import Mathlib.Tactic
import Std.Data.String.ToNat
import Init.Data.String.Lemmas.Pattern.TakeDrop.Pred
import AdventOfCode2026.Day06.Solution

/-!
# Day 06 — Machine-Checked Proofs

Generated / filled in to prove `Correctness` from `Solution.lean` without `sorry`,
`native_decide`, or custom axioms.
-/

namespace AdventOfCode2026.Day06

/-! ### Part 1: Grid Abstraction -/

private structure GridData (xs : List (Nat × List Nat)) where
  grid : List (Nat × (Nat × Nat))
  left : Nat × (Nat × Nat)
  right : Nat × (Nat × Nat)
  top : Nat × (Nat × Nat)
  bottom : Nat × (Nat × Nat)
  hkeys : ∀ k, (k ∈ xs.map Prod.fst ∨ ∃ p ∈ xs, k ∈ p.snd) ↔ ∃ a ∈ grid, a.fst = k
  huniq_key : ∀ a ∈ grid, ∀ b ∈ grid, a.fst = b.fst ↔ a = b
  huniq_pos : ∀ a ∈ grid, ∀ b ∈ grid, a.snd = b.snd ↔ a = b
  hadj : ∀ a ∈ grid, ∀ b ∈ grid,
    Nat.dist a.snd.fst b.snd.fst + Nat.dist a.snd.snd b.snd.snd = 1 ↔
      (∃ p ∈ xs, p.fst = a.fst ∧ b.fst ∈ p.snd) ∨
      (∃ p ∈ xs, p.fst = b.fst ∧ a.fst ∈ p.snd)
  hleft_mem : left ∈ grid
  hright_mem : right ∈ grid
  htop_mem : top ∈ grid
  hbottom_mem : bottom ∈ grid
  hleft_x : left.snd.fst = 0
  htop_y : top.snd.snd = 0
  hbound : ∀ a ∈ grid, a.snd.fst ≤ right.snd.fst ∧ a.snd.snd ≤ bottom.snd.snd
  hfull : ∀ x ≤ right.snd.fst, ∀ y ≤ bottom.snd.snd, ∃ a ∈ grid, a.snd = (x, y)

namespace GridData

variable {xs : List (Nat × List Nat)} (G : GridData xs)

def W : Nat := G.right.snd.fst
def H : Nat := G.bottom.snd.snd

def InGrid (u : Nat) : Prop := ∃ a ∈ G.grid, a.fst = u

def Adj (_G : GridData xs) (u v : Nat) : Prop :=
  (∃ p ∈ xs, p.fst = u ∧ v ∈ p.snd) ∨ (∃ p ∈ xs, p.fst = v ∧ u ∈ p.snd)

noncomputable def keyAt (x y : Nat) : Nat :=
  if h : x ≤ G.W ∧ y ≤ G.H then
    (Classical.choose (G.hfull x h.1 y h.2)).fst
  else 0

lemma keyAt_spec {x y : Nat} (hx : x ≤ G.W) (hy : y ≤ G.H) :
    (G.keyAt x y, (x, y)) ∈ G.grid := by
  unfold keyAt
  simp only [hx, hy, and_self, ↓reduceDIte]
  have h := Classical.choose_spec (G.hfull x hx y hy)
  rcases h with ⟨hmem, hsnd⟩
  have heq : Classical.choose (G.hfull x hx y hy) = ((Classical.choose (G.hfull x hx y hy)).fst, (x, y)) := by
    cases hc : Classical.choose (G.hfull x hx y hy) with
    | mk fst snd =>
      simp only [hc] at hsnd
      subst hsnd
      rfl
  rw [heq] at hmem
  exact hmem

lemma keyAt_eq_of_mem {a : Nat × (Nat × Nat)} (ha : a ∈ G.grid) :
    G.keyAt a.snd.fst a.snd.snd = a.fst := by
  have hb := G.hbound a ha
  have hm := G.keyAt_spec hb.1 hb.2
  have heq := (G.huniq_pos _ hm a ha).mp (by cases a; rfl)
  exact congrArg Prod.fst heq

lemma keyAt_inj {x1 y1 x2 y2 : Nat}
    (hx1 : x1 ≤ G.W) (hy1 : y1 ≤ G.H) (hx2 : x2 ≤ G.W) (hy2 : y2 ≤ G.H)
    (heq : G.keyAt x1 y1 = G.keyAt x2 y2) : x1 = x2 ∧ y1 = y2 := by
  have h1 := G.keyAt_spec hx1 hy1
  have h2 := G.keyAt_spec hx2 hy2
  have hpair := (G.huniq_key _ h1 _ h2).mp heq
  have hsnd := congrArg Prod.snd hpair
  exact Prod.mk.inj hsnd

lemma inGrid_iff_exists_keyAt (u : Nat) :
    G.InGrid u ↔ ∃ x ≤ G.W, ∃ y ≤ G.H, G.keyAt x y = u := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    have hb := G.hbound a ha
    exact ⟨a.snd.fst, hb.1, a.snd.snd, hb.2, G.keyAt_eq_of_mem ha⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨(G.keyAt x y, (x, y)), G.keyAt_spec hx hy, rfl⟩

lemma adj_iff_dist {x1 y1 x2 y2 : Nat}
    (hx1 : x1 ≤ G.W) (hy1 : y1 ≤ G.H) (hx2 : x2 ≤ G.W) (hy2 : y2 ≤ G.H) :
    G.Adj (G.keyAt x1 y1) (G.keyAt x2 y2) ↔ Nat.dist x1 x2 + Nat.dist y1 y2 = 1 := by
  have h1 := G.keyAt_spec hx1 hy1
  have h2 := G.keyAt_spec hx2 hy2
  exact (G.hadj _ h1 _ h2).symm

lemma adj_inGrid_left {u v : Nat} (h : G.Adj u v) : G.InGrid u := by
  rw [InGrid, ← G.hkeys]
  rcases h with ⟨p, hp, rfl, _⟩ | ⟨p, hp, _, hu⟩
  · left; exact List.mem_map.mpr ⟨p, hp, rfl⟩
  · right; exact ⟨p, hp, hu⟩

lemma adj_inGrid_right {u v : Nat} (h : G.Adj u v) : G.InGrid v := by
  rw [InGrid, ← G.hkeys]
  rcases h with ⟨p, hp, _, hv⟩ | ⟨p, hp, rfl, _⟩
  · right; exact ⟨p, hp, hv⟩
  · left; exact List.mem_map.mpr ⟨p, hp, rfl⟩

lemma adj_symm {u v : Nat} (h : G.Adj u v) : G.Adj v u :=
  h.symm

lemma adj_irrefl (u : Nat) : ¬ G.Adj u u := by
  intro h
  obtain ⟨x, hx, y, hy, rfl⟩ := (G.inGrid_iff_exists_keyAt u).mp (G.adj_inGrid_left h)
  rw [G.adj_iff_dist hx hy hx hy] at h
  simp [Nat.dist] at h

noncomputable def trueDir (e : Nat × Nat) : Bool :=
  letI := Classical.propDecidable
  if ∃ x ≤ G.W, ∃ y ≤ G.H, ∃ y' ≤ G.H, Nat.dist y y' = 1 ∧
      ((G.keyAt x y = e.1 ∧ G.keyAt x y' = e.2) ∨ (G.keyAt x y = e.2 ∧ G.keyAt x y' = e.1))
  then true else false

lemma trueDir_symm (u v : Nat) : G.trueDir (u, v) = G.trueDir (v, u) := by
  unfold trueDir
  congr 1
  ext
  constructor <;> rintro ⟨x, hx, y, hy, y', hy', hd, h | h⟩
  · exact ⟨x, hx, y, hy, y', hy', hd, Or.inr h⟩
  · exact ⟨x, hx, y, hy, y', hy', hd, Or.inl h⟩
  · exact ⟨x, hx, y, hy, y', hy', hd, Or.inr h⟩
  · exact ⟨x, hx, y, hy, y', hy', hd, Or.inl h⟩

lemma trueDir_normEdge (u v : Nat) : G.trueDir (normEdge u v) = G.trueDir (u, v) := by
  unfold normEdge
  split
  · rfl
  · exact G.trueDir_symm v u

lemma trueDir_horiz {x1 x2 y : Nat} (hx1 : x1 ≤ G.W) (hx2 : x2 ≤ G.W) (hy : y ≤ G.H)
    (hd : Nat.dist x1 x2 = 1) :
    G.trueDir (G.keyAt x1 y, G.keyAt x2 y) = false := by
  unfold trueDir
  split_ifs with h
  · exfalso
    rcases h with ⟨x, hx, y1, hy1, y2, hy2, hdy, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · obtain ⟨rfl, _⟩ := G.keyAt_inj hx hy1 hx1 hy h1
      obtain ⟨hx_eq, _⟩ := G.keyAt_inj hx hy2 hx2 hy h2
      subst hx_eq; simp [Nat.dist] at hd
    · obtain ⟨rfl, _⟩ := G.keyAt_inj hx hy1 hx2 hy h1
      obtain ⟨hx_eq, _⟩ := G.keyAt_inj hx hy2 hx1 hy h2
      subst hx_eq; simp [Nat.dist] at hd
  · rfl

lemma trueDir_vert {x y1 y2 : Nat} (hx : x ≤ G.W) (hy1 : y1 ≤ G.H) (hy2 : y2 ≤ G.H)
    (hd : Nat.dist y1 y2 = 1) :
    G.trueDir (G.keyAt x y1, G.keyAt x y2) = true := by
  unfold trueDir
  split_ifs with h
  · rfl
  · exact absurd ⟨x, hx, y1, hy1, y2, hy2, hd, Or.inl ⟨rfl, rfl⟩⟩ h

lemma nat_dist_eq_one_iff (a b : Nat) : Nat.dist a b = 1 ↔ (a + 1 = b ∨ b + 1 = a) := by
  unfold Nat.dist
  omega

lemma isOrtho_iff_xor {u v w : Nat} (huv : G.Adj u v) (huw : G.Adj u w) (hvw : v ≠ w) :
    (∃ z, z ≠ u ∧ G.Adj v z ∧ G.Adj w z) ↔
      xor (G.trueDir (u, v)) (G.trueDir (u, w)) = true := by
  obtain ⟨xu, hxu, yu, hyu, rfl⟩ := (G.inGrid_iff_exists_keyAt u).mp (G.adj_inGrid_left huv)
  obtain ⟨xv, hxv, yv, hyv, rfl⟩ := (G.inGrid_iff_exists_keyAt v).mp (G.adj_inGrid_right huv)
  obtain ⟨xw, hxw, yw, hyw, rfl⟩ := (G.inGrid_iff_exists_keyAt w).mp (G.adj_inGrid_right huw)
  have hdv := (G.adj_iff_dist hxu hyu hxv hyv).mp huv
  have hdw := (G.adj_iff_dist hxu hyu hxw hyw).mp huw
  have h1 : (Nat.dist xu xv = 1 ∧ yu = yv) ∨ (xu = xv ∧ Nat.dist yu yv = 1) := by
    by_cases h1a : Nat.dist xu xv = 0
    · exact Or.inr ⟨Nat.eq_of_dist_eq_zero h1a, by omega⟩
    · have h1b : Nat.dist yu yv = 0 := by omega
      exact Or.inl ⟨by omega, Nat.eq_of_dist_eq_zero h1b⟩
  have h2 : (Nat.dist xu xw = 1 ∧ yu = yw) ∨ (xu = xw ∧ Nat.dist yu yw = 1) := by
    by_cases h2a : Nat.dist xu xw = 0
    · exact Or.inr ⟨Nat.eq_of_dist_eq_zero h2a, by omega⟩
    · have h2b : Nat.dist yu yw = 0 := by omega
      exact Or.inl ⟨by omega, Nat.eq_of_dist_eq_zero h2b⟩
  rcases h1 with ⟨hdxv, rfl⟩ | ⟨rfl, hdyv⟩ <;> rcases h2 with ⟨hdxw, rfl⟩ | ⟨rfl, hdyw⟩
  · -- both horizontal
    rw [G.trueDir_horiz hxu hxv hyu hdxv, G.trueDir_horiz hxu hxw hyu hdxw]
    simp only [Bool.xor_self, Bool.false_eq_true, iff_false, not_exists]
    rintro z ⟨hzu, hvz, hwz⟩
    obtain ⟨xz, hxz, yz, hyz, rfl⟩ := (G.inGrid_iff_exists_keyAt z).mp (G.adj_inGrid_right hvz)
    have h1 := (G.adj_iff_dist hxv hyu hxz hyz).mp hvz
    have h2 := (G.adj_iff_dist hxw hyu hxz hyz).mp hwz
    have hne_x : xv ≠ xw := fun heq => hvw (by subst heq; rfl)
    rw [nat_dist_eq_one_iff] at hdxv hdxw
    unfold Nat.dist at h1 h2
    have hzx : xz = xu ∧ yz = yu := by omega
    exact hzu (by rw [hzx.1, hzx.2])
  · -- v horizontal, w vertical
    rw [G.trueDir_horiz hxu hxv hyu hdxv, G.trueDir_vert hxu hyu hyw hdyw]
    simp only [Bool.xor_true, Bool.not_false, iff_true]
    refine ⟨G.keyAt xv yw, ?_, ?_, ?_⟩
    · intro heq
      obtain ⟨hx, _⟩ := G.keyAt_inj hxv hyw hxu hyu heq
      subst hx; simp [Nat.dist] at hdxv
    · rw [G.adj_iff_dist hxv hyu hxv hyw]; simp [Nat.dist_self, hdyw]
    · rw [G.adj_iff_dist hxu hyw hxv hyw]; simp [Nat.dist_self, hdxv]
  · -- v vertical, w horizontal
    rw [G.trueDir_vert hxu hyu hyv hdyv, G.trueDir_horiz hxu hxw hyu hdxw]
    simp only [Bool.xor_false, iff_true]
    refine ⟨G.keyAt xw yv, ?_, ?_, ?_⟩
    · intro heq
      obtain ⟨_, hy⟩ := G.keyAt_inj hxw hyv hxu hyu heq
      subst hy; simp [Nat.dist] at hdyv
    · rw [G.adj_iff_dist hxu hyv hxw hyv]; simp [Nat.dist_self, hdxw]
    · rw [G.adj_iff_dist hxw hyu hxw hyv]; simp [Nat.dist_self, hdyv]
  · -- both vertical
    rw [G.trueDir_vert hxu hyu hyv hdyv, G.trueDir_vert hxu hyu hyw hdyw]
    simp only [Bool.xor_self, Bool.false_eq_true, iff_false, not_exists]
    rintro z ⟨hzu, hvz, hwz⟩
    obtain ⟨xz, hxz, yz, hyz, rfl⟩ := (G.inGrid_iff_exists_keyAt z).mp (G.adj_inGrid_right hvz)
    have h1 := (G.adj_iff_dist hxu hyv hxz hyz).mp hvz
    have h2 := (G.adj_iff_dist hxu hyw hxz hyz).mp hwz
    have hne_y : yv ≠ yw := fun heq => hvw (by subst heq; rfl)
    rw [nat_dist_eq_one_iff] at hdyv hdyw
    unfold Nat.dist at h1 h2
    have hzy : xz = xu ∧ yz = yu := by omega
    exact hzu (by rw [hzy.1, hzy.2])

end GridData

/-! ### Helper Lemmas for `Id.run do` Loops and `Std.HashMap` -/

private lemma forIn_list_id_eq_foldl {α β : Type} (l : List α) (init : β) (f : α → β → β) :
    (forIn l init (fun a b => pure (ForInStep.yield (f a b)) : α → β → Id (ForInStep β))).run =
      l.foldl (fun b a => f a b) init := by
  induction l generalizing init with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.forIn_cons, List.foldl_cons]
    exact ih (f x init)

/-! ### Part 1: 1D Line Graph `bfsFrom` and `middleNodes` -/

private structure LineGraph (dirAdj : Std.HashMap Nat (List Nat)) where
  L : Nat
  M : Nat
  key : Nat → Nat → Nat
  hkey_inj : ∀ x1 y1 x2 y2, x1 ≤ L → y1 ≤ M → x2 ≤ L → y2 ≤ M →
    key x1 y1 = key x2 y2 → x1 = x2 ∧ y1 = y2
  hsize : L < dirAdj.size
  hadj : ∀ x ≤ L, ∀ y ≤ M, ∀ v,
    v ∈ dirAdj.getD (key x y) [] ↔ ∃ x' ≤ L, Nat.dist x x' = 1 ∧ v = key x' y
  hend0 : ∀ y ≤ M, (dirAdj.getD (key 0 y) []).length ≤ 1

private lemma bfsFrom_step_inv (dirAdj : Std.HashMap Nat (List Nat)) (LG : LineGraph dirAdj)
    (x0 y0 : Nat) (hx0 : x0 ≤ LG.L) (hy0 : y0 ≤ LG.M) (d : Nat)
    (dist parent : Std.HashMap Nat Nat) (frontier : List Nat)
    (hdist : ∀ v k, dist[v]? = some k ↔ ∃ x ≤ LG.L, v = LG.key x y0 ∧ Nat.dist x x0 = k ∧ k ≤ d)
    (hfront : ∀ v, v ∈ frontier ↔ ∃ x ≤ LG.L, v = LG.key x y0 ∧ Nat.dist x x0 = d)
    (hpar : ∀ x ≤ LG.L, 0 < Nat.dist x x0 → Nat.dist x x0 ≤ d →
      parent.getD (LG.key x y0) (LG.key x y0) =
        if x0 < x then LG.key (x - 1) y0 else LG.key (x + 1) y0) :
    let res := frontier.foldl (fun (st : List Nat × Std.HashMap Nat Nat × Std.HashMap Nat Nat) u =>
      (dirAdj.getD u []).foldl (fun (st : List Nat × Std.HashMap Nat Nat × Std.HashMap Nat Nat) v =>
        if !st.2.1.contains v then
          (v :: st.1, st.2.1.insert v (d + 1), st.2.2.insert v u)
        else st) st) ([], dist, parent)
    (∀ v k, res.2.1[v]? = some k ↔ ∃ x ≤ LG.L, v = LG.key x y0 ∧ Nat.dist x x0 = k ∧ k ≤ d + 1) ∧
    (∀ v, v ∈ res.1 ↔ ∃ x ≤ LG.L, v = LG.key x y0 ∧ Nat.dist x x0 = d + 1) ∧
    (∀ x ≤ LG.L, 0 < Nat.dist x x0 → Nat.dist x x0 ≤ d + 1 →
      res.2.2.getD (LG.key x y0) (LG.key x y0) =
        if x0 < x then LG.key (x - 1) y0 else LG.key (x + 1) y0) := by
  -- Inner loop preserves invariant on (nf, di, pa) for a list of edges (u, v)
  have hinner : ∀ (u : Nat) (xu : Nat) (hxu : xu ≤ LG.L) (hu_eq : u = LG.key xu y0)
      (hdu : Nat.dist xu x0 = d) (nbrs : List Nat)
      (hnbrs : ∀ v ∈ nbrs, ∃ xv ≤ LG.L, Nat.dist xu xv = 1 ∧ v = LG.key xv y0)
      (nf : List Nat) (di pa : Std.HashMap Nat Nat)
      (hdi_sub : ∀ v k, di[v]? = some k →
        (k ≤ d ∧ dist[v]? = some k) ∨ (k = d + 1 ∧ ∃ x ≤ LG.L, v = LG.key x y0 ∧ Nat.dist x x0 = d + 1))
      (hdi_old : ∀ (v k : Nat), dist[v]? = some k → di[v]? = some k)
      (hnf : ∀ v, v ∈ nf ↔ di[v]? = some (d + 1))
      (hpa : ∀ x ≤ LG.L, 0 < Nat.dist x x0 → di[LG.key x y0]? = some (Nat.dist x x0) →
        pa.getD (LG.key x y0) (LG.key x y0) =
          if x0 < x then LG.key (x - 1) y0 else LG.key (x + 1) y0),
      let r := nbrs.foldl (fun (st : List Nat × Std.HashMap Nat Nat × Std.HashMap Nat Nat) v =>
        if !st.2.1.contains v then
          (v :: st.1, st.2.1.insert v (d + 1), st.2.2.insert v u)
        else st) (nf, di, pa)
      (∀ v k, r.2.1[v]? = some k →
        (k ≤ d ∧ dist[v]? = some k) ∨ (k = d + 1 ∧ ∃ x ≤ LG.L, v = LG.key x y0 ∧ Nat.dist x x0 = d + 1)) ∧
      (∀ (v k : Nat), di[v]? = some k → r.2.1[v]? = some k) ∧
      (∀ v ∈ nbrs, v ∈ r.2.1) ∧
      (∀ v, v ∈ r.1 ↔ r.2.1[v]? = some (d + 1)) ∧
      (∀ x ≤ LG.L, 0 < Nat.dist x x0 → r.2.1[LG.key x y0]? = some (Nat.dist x x0) →
        r.2.2.getD (LG.key x y0) (LG.key x y0) =
          if x0 < x then LG.key (x - 1) y0 else LG.key (x + 1) y0) := by
    intro u xu hxu hu_eq hdu nbrs
    induction nbrs with
    | nil =>
      intro _ nf di pa hdi_sub _ hnf hpa
      exact ⟨hdi_sub, fun _ _ h => h, fun _ h => absurd h (by simp), hnf, hpa⟩
    | cons v vs ih =>
      intro hnbrs nf di pa hdi_sub hdi_old hnf hpa
      simp only [List.foldl_cons]
      have hv_spec := hnbrs v (by simp)
      have hvs_spec : ∀ w ∈ vs, ∃ xw ≤ LG.L, Nat.dist xu xw = 1 ∧ w = LG.key xw y0 :=
        fun w hw => hnbrs w (by simp [hw])
      by_cases hmem : v ∈ di
      · have hcont : (!di.contains v) = false := by
          simp [Std.HashMap.contains_iff_mem.mpr hmem]
        simp only [hcont, Bool.false_eq_true, ↓reduceIte]
        have hres := ih hvs_spec nf di pa hdi_sub hdi_old hnf hpa
        refine ⟨hres.1, hres.2.1, ?_, hres.2.2.2.1, hres.2.2.2.2⟩
        intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp ((Std.HashMap.mem_iff_isSome_getElem? (m := di)).mp hmem)
          exact (Std.HashMap.mem_iff_isSome_getElem? (m := _)).mpr (by rw [hres.2.1 w k hk]; rfl)
        · exact hres.2.2.1 w hw
      · have hcont : (!di.contains v) = true := by
          cases hc : di.contains v
          · rfl
          · exact absurd (Std.HashMap.contains_iff_mem.mp hc) hmem
        simp only [hcont, ↓reduceIte]
        rcases hv_spec with ⟨xv, hxv, hdxuv, rfl⟩
        have hdv_not_le : ¬ Nat.dist xv x0 ≤ d := by
          intro hle
          have hsome : dist[LG.key xv y0]? = some (Nat.dist xv x0) :=
            (hdist _ _).mpr ⟨xv, hxv, rfl, rfl, hle⟩
          have hdi_some := hdi_old _ _ hsome
          exact hmem (Std.HashMap.mem_iff_isSome_getElem?.mpr (by rw [hdi_some]; rfl))
        have hdv_eq : Nat.dist xv x0 = d + 1 := by
          unfold Nat.dist at hdxuv hdu hdv_not_le ⊢
          omega
        have hxu_eq : (if x0 < xv then LG.key (xv - 1) y0 else LG.key (xv + 1) y0) = u := by
          rw [hu_eq]
          unfold Nat.dist at hdxuv hdu hdv_eq
          split_ifs with hlt
          · congr 1; omega
          · congr 1; omega
        have hdi_sub' : ∀ w k, (di.insert (LG.key xv y0) (d + 1))[w]? = some k →
            (k ≤ d ∧ dist[w]? = some k) ∨ (k = d + 1 ∧ ∃ x ≤ LG.L, w = LG.key x y0 ∧ Nat.dist x x0 = d + 1) := by
          intro w k hk
          rw [Std.HashMap.getElem?_insert] at hk
          split at hk
          · rename_i heq
            simp only [beq_iff_eq] at heq; subst heq
            simp only [Option.some.injEq] at hk; subst hk
            exact Or.inr ⟨rfl, xv, hxv, rfl, hdv_eq⟩
          · exact hdi_sub w k hk
        have hdi_old' : ∀ (w k : Nat), dist[w]? = some k → (di.insert (LG.key xv y0) (d + 1))[w]? = some k := by
          intro w k hk
          rw [Std.HashMap.getElem?_insert]
          split
          · rename_i heq
            simp only [beq_iff_eq] at heq; subst heq
            exfalso
            have := hdi_old _ _ hk
            exact hmem (Std.HashMap.mem_iff_isSome_getElem?.mpr (by rw [this]; rfl))
          · exact hdi_old w k hk
        have hnf' : ∀ w, w ∈ LG.key xv y0 :: nf ↔ (di.insert (LG.key xv y0) (d + 1))[w]? = some (d + 1) := by
          intro w
          rw [List.mem_cons, Std.HashMap.getElem?_insert, hnf]
          by_cases heq : LG.key xv y0 = w
          · subst heq; simp
          · simp [heq, Ne.symm heq]
        have hpa' : ∀ x ≤ LG.L, 0 < Nat.dist x x0 →
            (di.insert (LG.key xv y0) (d + 1))[LG.key x y0]? = some (Nat.dist x x0) →
            (pa.insert (LG.key xv y0) u).getD (LG.key x y0) (LG.key x y0) =
              if x0 < x then LG.key (x - 1) y0 else LG.key (x + 1) y0 := by
          intro x hx hpos hget
          rw [Std.HashMap.getD_insert]
          rw [Std.HashMap.getElem?_insert] at hget
          by_cases heq : LG.key xv y0 = LG.key x y0
          · simp only [beq_iff_eq, heq, ↓reduceIte]
            obtain ⟨rfl, _⟩ := LG.hkey_inj xv y0 x y0 hxv hy0 hx hy0 heq
            exact hxu_eq.symm
          · simp only [beq_iff_eq, heq, ↓reduceIte] at hget ⊢
            exact hpa x hx hpos hget
        have hres := ih hvs_spec (LG.key xv y0 :: nf) (di.insert (LG.key xv y0) (d + 1)) (pa.insert (LG.key xv y0) u)
          hdi_sub' hdi_old' hnf' hpa'
        refine ⟨hres.1, ?_, ?_, hres.2.2.2.1, hres.2.2.2.2⟩
        · intro w k hk
          apply hres.2.1 w k
          rw [Std.HashMap.getElem?_insert]
          split
          · rename_i heq; simp only [beq_iff_eq] at heq; subst heq
            exact absurd (Std.HashMap.mem_iff_isSome_getElem?.mpr (by rw [hk]; rfl)) hmem
          · exact hk
        · intro w hw
          rcases List.mem_cons.mp hw with rfl | hw
          · have hsome : (di.insert (LG.key xv y0) (d + 1))[LG.key xv y0]? = some (d + 1) := by
              rw [Std.HashMap.getElem?_insert]; simp
            have := hres.2.1 _ _ hsome
            exact Std.HashMap.mem_iff_isSome_getElem?.mpr (by rw [this]; rfl)
          · exact hres.2.2.1 w hw
  -- Outer loop induction on sublists of frontier
  have houter : ∀ (fr : List Nat) (hfr : ∀ u ∈ fr, u ∈ frontier)
      (nf : List Nat) (di pa : Std.HashMap Nat Nat)
      (hdi_sub : ∀ v k, di[v]? = some k →
        (k ≤ d ∧ dist[v]? = some k) ∨ (k = d + 1 ∧ ∃ x ≤ LG.L, v = LG.key x y0 ∧ Nat.dist x x0 = d + 1))
      (hdi_old : ∀ (v k : Nat), dist[v]? = some k → di[v]? = some k)
      (hnf : ∀ v, v ∈ nf ↔ di[v]? = some (d + 1))
      (hpa : ∀ x ≤ LG.L, 0 < Nat.dist x x0 → di[LG.key x y0]? = some (Nat.dist x x0) →
        pa.getD (LG.key x y0) (LG.key x y0) =
          if x0 < x then LG.key (x - 1) y0 else LG.key (x + 1) y0),
      let r := fr.foldl (fun (st : List Nat × Std.HashMap Nat Nat × Std.HashMap Nat Nat) u =>
        (dirAdj.getD u []).foldl (fun (st : List Nat × Std.HashMap Nat Nat × Std.HashMap Nat Nat) v =>
          if !st.2.1.contains v then
            (v :: st.1, st.2.1.insert v (d + 1), st.2.2.insert v u)
          else st) st) (nf, di, pa)
      (∀ v k, r.2.1[v]? = some k →
        (k ≤ d ∧ dist[v]? = some k) ∨ (k = d + 1 ∧ ∃ x ≤ LG.L, v = LG.key x y0 ∧ Nat.dist x x0 = d + 1)) ∧
      (∀ (v k : Nat), di[v]? = some k → r.2.1[v]? = some k) ∧
      (∀ u ∈ fr, ∀ v ∈ dirAdj.getD u [], v ∈ r.2.1) ∧
      (∀ v, v ∈ r.1 ↔ r.2.1[v]? = some (d + 1)) ∧
      (∀ x ≤ LG.L, 0 < Nat.dist x x0 → r.2.1[LG.key x y0]? = some (Nat.dist x x0) →
        r.2.2.getD (LG.key x y0) (LG.key x y0) =
          if x0 < x then LG.key (x - 1) y0 else LG.key (x + 1) y0) := by
    intro fr
    induction fr with
    | nil =>
      intro _ nf di pa hdi_sub _ hnf hpa
      exact ⟨hdi_sub, fun _ _ h => h, fun _ h => absurd h (by simp), hnf, hpa⟩
    | cons u us ih =>
      intro hfr nf di pa hdi_sub hdi_old hnf hpa
      simp only [List.foldl_cons]
      obtain ⟨xu, hxu, hu_eq, hdu⟩ := (hfront u).mp (hfr u (by simp))
      have hnbrs : ∀ v ∈ dirAdj.getD u [], ∃ xv ≤ LG.L, Nat.dist xu xv = 1 ∧ v = LG.key xv y0 := by
        intro v hv
        rw [hu_eq] at hv
        exact (LG.hadj xu hxu y0 hy0 v).mp hv
      have hstep := hinner u xu hxu hu_eq hdu (dirAdj.getD u []) hnbrs nf di pa hdi_sub hdi_old hnf hpa
      set st1 := (dirAdj.getD u []).foldl _ (nf, di, pa)
      have hdi_old1 : ∀ v k, dist[v]? = some k → st1.2.1[v]? = some k :=
        fun v k hk => hstep.2.1 v k (hdi_old v k hk)
      have hres := ih (fun w hw => hfr w (by simp [hw])) st1.1 st1.2.1 st1.2.2
        hstep.1 hdi_old1 hstep.2.2.2.1 hstep.2.2.2.2
      refine ⟨hres.1, fun v k hk => hres.2.1 v k (hstep.2.1 v k hk), ?_, hres.2.2.2.1, hres.2.2.2.2⟩
      intro w hw v hv
      rcases List.mem_cons.mp hw with rfl | hw
      · have hm := hstep.2.2.1 v hv
        obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp (Std.HashMap.mem_iff_isSome_getElem?.mp hm)
        exact Std.HashMap.mem_iff_isSome_getElem?.mpr (by rw [hres.2.1 v k hk]; rfl)
      · exact hres.2.2.1 w hw v hv
  have hmain := houter frontier (fun _ h => h) [] dist parent
    (fun v k hk => Or.inl ⟨((hdist v k).mp hk).choose_spec.2.2.2, hk⟩)
    (fun _ _ h => h)
    (fun v => by
      simp only [List.not_mem_nil, false_iff]
      intro h
      have := ((hdist v (d + 1)).mp h).choose_spec.2.2.2
      omega)
    (fun x hx hpos hget => by
      have hle := ((hdist (LG.key x y0) (Nat.dist x x0)).mp hget).choose_spec.2.2.2
      exact hpar x hx hpos hle)
  set res := frontier.foldl _ ([], dist, parent)
  have hdist_res : ∀ v k, res.2.1[v]? = some k ↔ ∃ x ≤ LG.L, v = LG.key x y0 ∧ Nat.dist x x0 = k ∧ k ≤ d + 1 := by
    intro v k
    constructor
    · intro hk
      rcases hmain.1 v k hk with ⟨hle, hdk⟩ | ⟨rfl, x, hx, rfl, hdx⟩
      · obtain ⟨x, hx, rfl, hdx, _⟩ := (hdist v k).mp hdk
        exact ⟨x, hx, rfl, hdx, by omega⟩
      · exact ⟨x, hx, rfl, hdx, le_rfl⟩
    · rintro ⟨x, hx, rfl, rfl, hle⟩
      by_cases hle' : Nat.dist x x0 ≤ d
      · exact hmain.2.1 _ _ ((hdist _ _).mpr ⟨x, hx, rfl, rfl, hle'⟩)
      · have hdeq : Nat.dist x x0 = d + 1 := by omega
        -- Pick neighbor u of x closer to x0 (at distance d)
        have hex : ∃ xu ≤ LG.L, Nat.dist xu x0 = d ∧ Nat.dist xu x = 1 := by
          unfold Nat.dist at hdeq ⊢
          by_cases hlt : x0 < x
          · exact ⟨x - 1, by omega, by omega, by omega⟩
          · exact ⟨x + 1, by omega, by omega, by omega⟩
        rcases hex with ⟨xu, hxu, hdu, hdxu⟩
        have hu_fr : LG.key xu y0 ∈ frontier := (hfront _).mpr ⟨xu, hxu, rfl, hdu⟩
        have hv_adj : LG.key x y0 ∈ dirAdj.getD (LG.key xu y0) [] :=
          (LG.hadj xu hxu y0 hy0 _).mpr ⟨x, hx, hdxu, rfl⟩
        have hv_mem : LG.key x y0 ∈ res.2.1 := hmain.2.2.1 _ hu_fr _ hv_adj
        obtain ⟨k', hk'⟩ := Option.isSome_iff_exists.mp (Std.HashMap.mem_iff_isSome_getElem?.mp hv_mem)
        rcases hmain.1 _ k' hk' with ⟨hle_k, hdk'⟩ | ⟨rfl, x', hx', heq, hdx'⟩
        · obtain ⟨x', hx', heq, hdx', _⟩ := (hdist _ k').mp hdk'
          obtain ⟨rfl, _⟩ := LG.hkey_inj x y0 x' y0 hx hy0 hx' hy0 heq
          omega
        · rw [hdeq]; exact hk'
  refine ⟨hdist_res, ?_, ?_⟩
  · intro v
    rw [hmain.2.2.2.1 v, hdist_res v (d + 1)]
    constructor
    · rintro ⟨x, hx, rfl, hdx, _⟩; exact ⟨x, hx, rfl, hdx⟩
    · rintro ⟨x, hx, rfl, hdx⟩; exact ⟨x, hx, rfl, hdx, le_rfl⟩
  · intro x hx hpos hle
    exact hmain.2.2.2.2 x hx hpos ((hdist_res _ _).mpr ⟨x, hx, rfl, rfl, hle⟩)

private lemma bfsFrom_line_spec (dirAdj : Std.HashMap Nat (List Nat)) (LG : LineGraph dirAdj)
    (x0 y0 : Nat) (hx0 : x0 ≤ LG.L) (hy0 : y0 ≤ LG.M) :
    let res := bfsFrom dirAdj (LG.key x0 y0)
    (∀ v k, res.1[v]? = some k ↔ ∃ x ≤ LG.L, v = LG.key x y0 ∧ Nat.dist x x0 = k) ∧
    (∀ x ≤ LG.L, 0 < Nat.dist x x0 →
      res.2.getD (LG.key x y0) (LG.key x y0) =
        if x0 < x then LG.key (x - 1) y0 else LG.key (x + 1) y0) := by
  let stepBody : Nat → Option (Std.HashMap Nat Nat × Std.HashMap Nat Nat) ×
      Std.HashMap Nat Nat × Std.HashMap Nat Nat × List Nat →
      Id (ForInStep (Option (Std.HashMap Nat Nat × Std.HashMap Nat Nat) ×
        Std.HashMap Nat Nat × Std.HashMap Nat Nat × List Nat)) :=
    fun d r =>
      let dist := r.2.1
      let parent := r.2.2.1
      let frontier := r.2.2.2
      if frontier.isEmpty then
        pure (ForInStep.done (some (dist, parent), dist, parent, frontier))
      else do
        let mut dist := dist
        let mut parent := parent
        let mut nextFrontier : List Nat := []
        for u in frontier do
          for v in dirAdj.getD u [] do
            if !dist.contains v then
              dist := dist.insert v (d + 1)
              parent := parent.insert v u
              nextFrontier := v :: nextFrontier
        pure (ForInStep.yield (none, dist, parent, nextFrontier))
  have hstepBody_eq : ∀ d (dist parent : Std.HashMap Nat Nat) (frontier : List Nat),
      frontier.isEmpty = false →
      (stepBody d (none, dist, parent, frontier)).run =
        let st := frontier.foldl (fun (st : List Nat × Std.HashMap Nat Nat × Std.HashMap Nat Nat) u =>
          (dirAdj.getD u []).foldl (fun (st : List Nat × Std.HashMap Nat Nat × Std.HashMap Nat Nat) v =>
            if !st.2.1.contains v then
              (v :: st.1, st.2.1.insert v (d + 1), st.2.2.insert v u)
            else st) st) ([], dist, parent)
        ForInStep.yield (none, st.2.1, st.2.2, st.1) := by
    intro d dist parent frontier hemp
    dsimp only [stepBody]
    simp only [hemp, Bool.false_eq_true, ↓reduceIte]
    have hinner : ∀ (u : Nat) (st : Std.HashMap Nat Nat × Std.HashMap Nat Nat × List Nat) (l : List Nat),
        (forIn (m := Id) l st (fun v s =>
          if !s.1.contains v then
            pure (ForInStep.yield (s.1.insert v (d + 1), s.2.1.insert v u, v :: s.2.2))
          else
            pure (ForInStep.yield s))).run =
        let st' := l.foldl (fun (st : List Nat × Std.HashMap Nat Nat × Std.HashMap Nat Nat) v =>
          if !st.2.1.contains v then
            (v :: st.1, st.2.1.insert v (d + 1), st.2.2.insert v u)
          else st) (st.2.2, st.1, st.2.1)
        (st'.2.1, st'.2.2, st'.1) := by
      intro u st l
      induction l generalizing st with
      | nil => rfl
      | cons v vs ih =>
        simp only [List.forIn_cons, List.foldl_cons]
        by_cases hc : (!st.1.contains v) = true
        · simp only [hc, ↓reduceIte]
          exact ih (st.1.insert v (d + 1), st.2.1.insert v u, v :: st.2.2)
        · simp only [hc, Bool.false_eq_true, ↓reduceIte]
          exact ih st
    have houter_eq : ∀ (fr : List Nat) (st : Std.HashMap Nat Nat × Std.HashMap Nat Nat × List Nat),
        (forIn (m := Id) fr st (fun u s => do
          let s' ← forIn (m := Id) (dirAdj.getD u []) s (fun v s =>
            if !s.1.contains v then
              pure (ForInStep.yield (s.1.insert v (d + 1), s.2.1.insert v u, v :: s.2.2))
            else
              pure (ForInStep.yield s))
          pure (ForInStep.yield s'))).run =
        let st' := fr.foldl (fun (st : List Nat × Std.HashMap Nat Nat × Std.HashMap Nat Nat) u =>
          (dirAdj.getD u []).foldl (fun (st : List Nat × Std.HashMap Nat Nat × Std.HashMap Nat Nat) v =>
            if !st.2.1.contains v then
              (v :: st.1, st.2.1.insert v (d + 1), st.2.2.insert v u)
            else st) st) (st.2.2, st.1, st.2.1)
        (st'.2.1, st'.2.2, st'.1) := by
      intro fr
      induction fr with
      | nil => intro st; rfl
      | cons u us ih =>
        intro st
        simp only [List.forIn_cons, List.foldl_cons]
        change (forIn (m := Id) us ((forIn (m := Id) (dirAdj.getD u []) st _).run) _).run = _
        rw [hinner u st (dirAdj.getD u [])]
        exact ih _
    have h := houter_eq frontier (dist, parent, [])
    change ForInStep.yield (none, (forIn (m := Id) frontier (dist, parent, []) _).run) = _
    rw [h]
  have hloop : ∀ (len start : Nat) (dist parent : Std.HashMap Nat Nat) (frontier : List Nat),
      (∀ v k, dist[v]? = some k ↔ ∃ x ≤ LG.L, v = LG.key x y0 ∧ Nat.dist x x0 = k ∧ k ≤ start) →
      (∀ v, v ∈ frontier ↔ ∃ x ≤ LG.L, v = LG.key x y0 ∧ Nat.dist x x0 = start) →
      (∀ x ≤ LG.L, 0 < Nat.dist x x0 → Nat.dist x x0 ≤ start →
        parent.getD (LG.key x y0) (LG.key x y0) =
          if x0 < x then LG.key (x - 1) y0 else LG.key (x + 1) y0) →
      LG.L < start + len →
      let out := (forIn (m := Id) (List.range' start len) (none, dist, parent, frontier) stepBody).run
      let res := match out.1 with | some p => p | none => (out.2.1, out.2.2.1)
      (∀ v k, res.1[v]? = some k ↔ ∃ x ≤ LG.L, v = LG.key x y0 ∧ Nat.dist x x0 = k) ∧
      (∀ x ≤ LG.L, 0 < Nat.dist x x0 →
        res.2.getD (LG.key x y0) (LG.key x y0) =
          if x0 < x then LG.key (x - 1) y0 else LG.key (x + 1) y0) := by
    intro len
    induction len with
    | zero =>
      intro start dist parent frontier hdist _ hpar hL
      have hle_all : ∀ x ≤ LG.L, Nat.dist x x0 ≤ start := by
        intro x hx; unfold Nat.dist; omega
      change (∀ v k, dist[v]? = some k ↔ _) ∧ _
      refine ⟨fun v k => ?_, fun x hx hpos => hpar x hx hpos (hle_all x hx)⟩
      rw [hdist]
      constructor
      · rintro ⟨x, hx, rfl, hdx, _⟩; exact ⟨x, hx, rfl, hdx⟩
      · rintro ⟨x, hx, rfl, hdx⟩; exact ⟨x, hx, rfl, hdx, by rw [← hdx]; exact hle_all x hx⟩
    | succ len ih =>
      intro start dist parent frontier hdist hfront hpar hL
      by_cases hemp : frontier.isEmpty = true
      · have hstep0 : (stepBody start (none, dist, parent, frontier)).run =
            ForInStep.done (some (dist, parent), dist, parent, frontier) := by
          dsimp only [stepBody]; simp [hemp]
        have hout : (forIn (m := Id) (List.range' start (len + 1)) (none, dist, parent, frontier) stepBody).run =
            (some (dist, parent), dist, parent, frontier) := by
          rw [List.range'_succ]
          simp only [List.forIn_cons, bind, Id.run]
          rw [show stepBody start (none, dist, parent, frontier) = _ from hstep0]
          rfl
        dsimp only
        rw [hout]
        have hnone : ∀ x ≤ LG.L, Nat.dist x x0 ≠ start := by
          intro x hx hdx
          have hmem : LG.key x y0 ∈ frontier := (hfront _).mpr ⟨x, hx, rfl, hdx⟩
          rw [List.isEmpty_iff.mp hemp] at hmem
          simp at hmem
        have hle_all : ∀ x ≤ LG.L, Nat.dist x x0 ≤ start := by
          intro x hx
          by_contra hgt
          have hlt : start < Nat.dist x x0 := by omega
          have hex : ∃ xm ≤ LG.L, Nat.dist xm x0 = start := by
            unfold Nat.dist at hlt ⊢
            by_cases h : x0 < x
            · exact ⟨x0 + start, by omega, by omega⟩
            · exact ⟨x0 - start, by omega, by omega⟩
          rcases hex with ⟨xm, hxm, hdm⟩
          exact hnone xm hxm hdm
        refine ⟨fun v k => ?_, fun x hx hpos => hpar x hx hpos (hle_all x hx)⟩
        rw [hdist]
        constructor
        · rintro ⟨x, hx, rfl, hdx, _⟩; exact ⟨x, hx, rfl, hdx⟩
        · rintro ⟨x, hx, rfl, hdx⟩; exact ⟨x, hx, rfl, hdx, by rw [← hdx]; exact hle_all x hx⟩
      · have hempf : frontier.isEmpty = false := by cases hc : frontier.isEmpty <;> simp_all
        have hstep0 := hstepBody_eq start dist parent frontier hempf
        have hout : (forIn (m := Id) (List.range' start (len + 1)) (none, dist, parent, frontier) stepBody).run =
            let st := frontier.foldl (fun (st : List Nat × Std.HashMap Nat Nat × Std.HashMap Nat Nat) u =>
              (dirAdj.getD u []).foldl (fun (st : List Nat × Std.HashMap Nat Nat × Std.HashMap Nat Nat) v =>
                if !st.2.1.contains v then
                  (v :: st.1, st.2.1.insert v (start + 1), st.2.2.insert v u)
                else st) st) ([], dist, parent)
            (forIn (m := Id) (List.range' (start + 1) len) (none, st.2.1, st.2.2, st.1) stepBody).run := by
          rw [List.range'_succ]
          simp only [List.forIn_cons, bind, Id.run]
          rw [show stepBody start (none, dist, parent, frontier) = _ from hstep0]
        dsimp only
        rw [hout]
        have hstep := bfsFrom_step_inv dirAdj LG x0 y0 hx0 hy0 start dist parent frontier hdist hfront hpar
        exact ih (start + 1) _ _ _ hstep.1 hstep.2.1 hstep.2.2 (by omega)
  have hinit_dist : ∀ v k, (Std.HashMap.emptyWithCapacity.insert (LG.key x0 y0) 0)[v]? = some k ↔
      ∃ x ≤ LG.L, v = LG.key x y0 ∧ Nat.dist x x0 = k ∧ k ≤ 0 := by
    intro v k
    rw [Std.HashMap.getElem?_insert]
    by_cases heq : LG.key x0 y0 = v
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq]
      constructor
      · rintro rfl; exact ⟨x0, hx0, rfl, by simp [Nat.dist], le_rfl⟩
      · rintro ⟨x, hx, heq, hdx, _⟩
        obtain ⟨rfl, _⟩ := LG.hkey_inj x0 y0 x y0 hx0 hy0 hx hy0 heq
        simp [Nat.dist] at hdx; exact hdx
    · simp only [beq_iff_eq, heq, ↓reduceIte]
      have hne : (Std.HashMap.emptyWithCapacity : Std.HashMap Nat Nat)[v]? = none := by simp
      rw [hne]
      simp only [reduceCtorEq, false_iff]
      rintro ⟨x, hx, rfl, hdx, hle⟩
      have h0 : Nat.dist x x0 = 0 := by omega
      have hx_eq : x = x0 := Nat.eq_of_dist_eq_zero h0
      subst hx_eq; exact heq rfl
  have hinit_front : ∀ v, v ∈ [LG.key x0 y0] ↔ ∃ x ≤ LG.L, v = LG.key x y0 ∧ Nat.dist x x0 = 0 := by
    intro v
    simp only [List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨x0, hx0, rfl, Nat.dist_self x0⟩
    · rintro ⟨x, _, rfl, hdx⟩
      have hx_eq : x = x0 := Nat.eq_of_dist_eq_zero hdx
      rw [hx_eq]
  have hinit_par : ∀ x ≤ LG.L, 0 < Nat.dist x x0 → Nat.dist x x0 ≤ 0 →
      (∅ : Std.HashMap Nat Nat).getD (LG.key x y0) (LG.key x y0) =
        if x0 < x then LG.key (x - 1) y0 else LG.key (x + 1) y0 := by
    intro _ _ h1 h2; omega
  have hres := hloop dirAdj.size 0 (Std.HashMap.emptyWithCapacity.insert (LG.key x0 y0) 0) ∅ [LG.key x0 y0]
    hinit_dist hinit_front hinit_par (by simpa using LG.hsize)
  have hbfs_eq : bfsFrom dirAdj (LG.key x0 y0) =
      (let out := (forIn (m := Id) (List.range' 0 dirAdj.size)
        (none, Std.HashMap.emptyWithCapacity.insert (LG.key x0 y0) 0, ∅, [LG.key x0 y0]) stepBody).run
      match out.1 with | some p => p | none => (out.2.1, out.2.2.1)) := by
    unfold bfsFrom
    rw [List.range_eq_range']
    dsimp only [Id.run, bind, pure]
    suffices h :
      (forIn (m := Id) (List.range' 0 dirAdj.size)
          (none, Std.HashMap.emptyWithCapacity.insert (LG.key x0 y0) 0, ∅, [LG.key x0 y0])
          (fun d (__s : Option (Std.HashMap Nat Nat × Std.HashMap Nat Nat) × Std.HashMap Nat Nat × Std.HashMap Nat Nat × List Nat) =>
            have __s := __s.2; have dist := __s.1; have __s := __s.2; have parent := __s.1; have frontier := __s.2
            if frontier.isEmpty = true then pure (ForInStep.done (some (dist, parent), dist, parent, frontier))
            else
              have nextFrontier : List Nat := []
              do
              let __s ← forIn frontier (dist, parent, nextFrontier) fun u __s =>
                have dist := __s.1; have __s := __s.2; have parent := __s.1; have nextFrontier := __s.2
                do
                let __s ← forIn (dirAdj.getD u []) (dist, parent, nextFrontier) fun v __s =>
                  have dist := __s.1; have __s := __s.2; have parent := __s.1; have nextFrontier := __s.2
                  if (!dist.contains v) = true then
                    have dist := dist.insert v (d + 1)
                    have parent := parent.insert v u
                    have nextFrontier := v :: nextFrontier
                    pure (ForInStep.yield (dist, parent, nextFrontier))
                  else pure (ForInStep.yield (dist, parent, nextFrontier))
                have dist := __s.1; have __s := __s.2; have parent := __s.1; have nextFrontier := __s.2
                pure (ForInStep.yield (dist, parent, nextFrontier))
              have dist := __s.1; have __s := __s.2; have parent := __s.1; have nextFrontier := __s.2
              have frontier := nextFrontier
              pure (ForInStep.yield (none, dist, parent, frontier)))) =
      (forIn (m := Id) (List.range' 0 dirAdj.size)
          (none, Std.HashMap.emptyWithCapacity.insert (LG.key x0 y0) 0, ∅, [LG.key x0 y0]) stepBody) by
      dsimp only [Id.run, bind, pure] at h ⊢
      rw [h]
      split <;> simp [*]
    congr 1
  rw [hbfs_eq]
  exact hres

private lemma walk_parent_right (dirAdj : Std.HashMap Nat (List Nat)) (LG : LineGraph dirAdj)
    (y0 : Nat) (hy0 : y0 ≤ LG.M) (parent : Std.HashMap Nat Nat)
    (hpar : ∀ x ≤ LG.L, 0 < x → parent.getD (LG.key x y0) (LG.key x y0) = LG.key (x - 1) y0) :
    ∀ (steps x : Nat), x ≤ LG.L → steps ≤ x →
      (List.range steps).foldl (fun curr _ => parent.getD curr curr) (LG.key x y0) =
        LG.key (x - steps) y0
  | 0, x, _, _ => by simp
  | steps + 1, x, hx, hle => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [walk_parent_right dirAdj LG y0 hy0 parent hpar steps x hx (by omega)]
    rw [hpar (x - steps) (by omega) (by omega)]
    rw [Nat.sub_sub]

private lemma walk_parent_left (dirAdj : Std.HashMap Nat (List Nat)) (LG : LineGraph dirAdj)
    (y0 : Nat) (hy0 : y0 ≤ LG.M) (parent : Std.HashMap Nat Nat)
    (hpar : ∀ x ≤ LG.L, x < LG.L → parent.getD (LG.key x y0) (LG.key x y0) = LG.key (x + 1) y0) :
    ∀ (steps x : Nat), x + steps ≤ LG.L →
      (List.range steps).foldl (fun curr _ => parent.getD curr curr) (LG.key x y0) =
        LG.key (x + steps) y0
  | 0, x, _ => by simp
  | steps + 1, x, hle => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [walk_parent_left dirAdj LG y0 hy0 parent hpar steps x (by omega)]
    rw [hpar (x + steps) (by omega) (by omega)]
    rw [Nat.add_assoc]

private lemma middleNodes_line_spec (nodes : List Nat) (dirAdj : Std.HashMap Nat (List Nat))
    (LG : LineGraph dirAdj) (hL_even : LG.L % 2 = 0)
    (hnodes : ∀ u, u ∈ nodes ↔ ∃ x ≤ LG.L, ∃ y ≤ LG.M, u = LG.key x y) :
    ∀ u, u ∈ middleNodes nodes dirAdj ↔ ∃ y ≤ LG.M, u = LG.key (LG.L / 2) y := by
  -- Express middleNodes in terms of foldl
  have hfold1 : ∀ (ns : List Nat) (initM : Nat) (initR : List (Std.HashMap Nat Nat × Std.HashMap Nat Nat)),
      (forIn (m := Id) ns (initM, initR) (fun u st => do
        if (dirAdj.getD u []).length ≤ 1 then
          let res := bfsFrom dirAdj u
          let mut maxDist := st.1
          for (_, d) in res.1.toList do
            if d > maxDist then maxDist := d
          pure (ForInStep.yield (maxDist, res :: st.2))
        else
          pure (ForInStep.yield st))).run =
      ns.foldl (fun (st : Nat × List (Std.HashMap Nat Nat × Std.HashMap Nat Nat)) u =>
        if (dirAdj.getD u []).length ≤ 1 then
          let res := bfsFrom dirAdj u
          let m' := res.1.toList.foldl (fun m p => if p.2 > m then p.2 else m) st.1
          (m', res :: st.2)
        else st) (initM, initR) := by
    intro ns
    induction ns with
    | nil => intro _ _; rfl
    | cons u us ih =>
      intro initM initR
      simp only [List.forIn_cons, List.foldl_cons]
      have hinner : ∀ (ps : List (Nat × Nat)) (m : Nat),
          (forIn (m := Id) ps m (fun p m =>
            if p.2 > m then pure (ForInStep.yield p.2) else pure (ForInStep.yield m))).run =
          ps.foldl (fun m p => if p.2 > m then p.2 else m) m := by
        intro ps
        induction ps with
        | nil => intro _; rfl
        | cons p ps ihp =>
          intro m
          simp only [List.forIn_cons, List.foldl_cons]
          by_cases hgt : p.2 > m <;> simp [hgt, ihp]
      by_cases hdeg : (dirAdj.getD u []).length ≤ 1
      · simp only [hdeg, ↓reduceIte]
        have h1 := hinner (bfsFrom dirAdj u).1.toList initM
        change (forIn (m := Id) us ((forIn (m := Id) (bfsFrom dirAdj u).1.toList initM _).run, bfsFrom dirAdj u :: initR) _).run = _
        rw [h1]
        exact ih _ _
      · simp only [hdeg, ↓reduceIte]
        exact ih _ _
  have hmax_fold : ∀ (ps : List (Nat × Nat)) (m : Nat),
      (ps.foldl (fun m p => if p.2 > m then p.2 else m) m) ≥ m ∧
      (∀ p ∈ ps, p.2 ≤ ps.foldl (fun m p => if p.2 > m then p.2 else m) m) ∧
      ((ps.foldl (fun m p => if p.2 > m then p.2 else m) m) = m ∨
        ∃ p ∈ ps, p.2 = ps.foldl (fun m p => if p.2 > m then p.2 else m) m) := by
    intro ps
    induction ps with
    | nil => intro m; exact ⟨le_rfl, fun _ h => absurd h (by simp), Or.inl rfl⟩
    | cons p ps ih =>
      intro m
      simp only [List.foldl_cons]
      by_cases hgt : p.2 > m
      · simp only [hgt, ↓reduceIte]
        have h := ih p.2
        refine ⟨by omega, ?_, ?_⟩
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · exact h.1
          · exact h.2.1 q hq
        · rcases h.2.2 with heq | ⟨q, hq, heq⟩
          · exact Or.inr ⟨p, by simp, heq.symm⟩
          · exact Or.inr ⟨q, by simp [hq], heq⟩
      · simp only [hgt, ↓reduceIte]
        have h := ih m
        refine ⟨h.1, ?_, ?_⟩
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · omega
          · exact h.2.1 q hq
        · rcases h.2.2 with heq | ⟨q, hq, heq⟩
          · exact Or.inl heq
          · exact Or.inr ⟨q, by simp [hq], heq⟩
  -- Analyze stage 1 of middleNodes: maxDist = LG.L and bfsResults from endpoints
  have hstage1 : ∀ (ns : List Nat) (hns : ∀ u ∈ ns, u ∈ nodes)
      (initM : Nat) (hinitM : initM ≤ LG.L) (initR : List (Std.HashMap Nat Nat × Std.HashMap Nat Nat)),
      let st := ns.foldl (fun (st : Nat × List (Std.HashMap Nat Nat × Std.HashMap Nat Nat)) u =>
        if (dirAdj.getD u []).length ≤ 1 then
          let res := bfsFrom dirAdj u
          let m' := res.1.toList.foldl (fun m p => if p.2 > m then p.2 else m) st.1
          (m', res :: st.2)
        else st) (initM, initR)
      st.1 ≤ LG.L ∧
      (∀ u ∈ ns, (dirAdj.getD u []).length ≤ 1 → ∀ p ∈ (bfsFrom dirAdj u).1.toList, p.2 ≤ st.1) ∧
      (∀ r, r ∈ st.2 ↔ r ∈ initR ∨ ∃ u ∈ ns, (dirAdj.getD u []).length ≤ 1 ∧ r = bfsFrom dirAdj u) := by
    intro ns
    induction ns with
    | nil =>
      intro _ initM hinitM initR
      exact ⟨hinitM, fun _ h => absurd h (by simp), fun _ => by simp⟩
    | cons u us ih =>
      intro hns initM hinitM initR
      simp only [List.foldl_cons]
      by_cases hdeg : (dirAdj.getD u []).length ≤ 1
      · simp only [hdeg, ↓reduceIte]
        obtain ⟨xu, hxu, yu, hyu, hu_eq⟩ := (hnodes u).mp (hns u (by simp))
        have hbfs := bfsFrom_line_spec dirAdj LG xu yu hxu hyu
        rw [← hu_eq] at hbfs
        have hm := hmax_fold (bfsFrom dirAdj u).1.toList initM
        have hm_le : (bfsFrom dirAdj u).1.toList.foldl (fun m p => if p.2 > m then p.2 else m) initM ≤ LG.L := by
          rcases hm.2.2 with heq | ⟨p, hp, heq⟩
          · omega
          · rw [Std.HashMap.mem_toList_iff_getElem?_eq_some] at hp
            obtain ⟨x, hx, _, hdx⟩ := (hbfs.1 p.1 p.2).mp hp
            unfold Nat.dist at hdx
            omega
        have hres := ih (fun w hw => hns w (by simp [hw])) _ hm_le (bfsFrom dirAdj u :: initR)
        refine ⟨hres.1, ?_, ?_⟩
        · intro w hw hwdeg p hp
          rcases List.mem_cons.mp hw with rfl | hw
          · have hle1 := hm.2.1 p hp
            have hmono : ∀ (ls : List Nat) (m0 : Nat) (r0 : List (Std.HashMap Nat Nat × Std.HashMap Nat Nat)),
                m0 ≤ (ls.foldl (fun (st : Nat × List (Std.HashMap Nat Nat × Std.HashMap Nat Nat)) u =>
                  if (dirAdj.getD u []).length ≤ 1 then
                    let res := bfsFrom dirAdj u
                    let m' := res.1.toList.foldl (fun m p => if p.2 > m then p.2 else m) st.1
                    (m', res :: st.2)
                  else st) (m0, r0)).1 := by
              intro ls
              induction ls with
              | nil => intro m0 _; exact le_rfl
              | cons a as iha =>
                intro m0 r0
                simp only [List.foldl_cons]
                by_cases hda : (dirAdj.getD a []).length ≤ 1
                · simp only [hda, ↓reduceIte]
                  exact le_trans (hmax_fold _ m0).1 (iha _ _)
                · simp only [hda, ↓reduceIte]
                  exact iha _ _
            exact le_trans hle1 (hmono us _ _)
          · exact hres.2.1 w hw hwdeg p hp
        · intro r
          rw [hres.2.2 r]
          simp only [List.mem_cons]
          constructor
          · rintro ((rfl | hr) | ⟨w, hw, hwdeg, rfl⟩)
            · exact Or.inr ⟨u, Or.inl rfl, hdeg, rfl⟩
            · exact Or.inl hr
            · exact Or.inr ⟨w, Or.inr hw, hwdeg, rfl⟩
          · rintro (hr | ⟨w, rfl | hw, hwdeg, rfl⟩)
            · exact Or.inl (Or.inr hr)
            · exact Or.inl (Or.inl rfl)
            · exact Or.inr ⟨w, hw, hwdeg, rfl⟩
      · simp only [hdeg, ↓reduceIte]
        have hres := ih (fun w hw => hns w (by simp [hw])) initM hinitM initR
        refine ⟨hres.1, ?_, ?_⟩
        · intro w hw hwdeg p hp
          rcases List.mem_cons.mp hw with rfl | hw
          · exact absurd hwdeg hdeg
          · exact hres.2.1 w hw hwdeg p hp
        · intro r
          rw [hres.2.2 r]
          simp only [List.mem_cons]
          constructor
          · rintro (hr | ⟨w, hw, hwdeg, rfl⟩)
            · exact Or.inl hr
            · exact Or.inr ⟨w, Or.inr hw, hwdeg, rfl⟩
          · rintro (hr | ⟨w, rfl | hw, hwdeg, rfl⟩)
            · exact Or.inl hr
            · exact absurd hwdeg hdeg
            · exact Or.inr ⟨w, hw, hwdeg, rfl⟩
  have hs1 := hstage1 nodes (fun _ h => h) 0 (Nat.zero_le _) []
  set st1 := nodes.foldl (fun (st : Nat × List (Std.HashMap Nat Nat × Std.HashMap Nat Nat)) u =>
    if (dirAdj.getD u []).length ≤ 1 then
      let res := bfsFrom dirAdj u
      let m' := res.1.toList.foldl (fun m p => if p.2 > m then p.2 else m) st.1
      (m', res :: st.2)
    else st) (0, [])
  have hmax_eq : st1.1 = LG.L := by
    apply le_antisymm hs1.1
    have h0_mem : LG.key 0 0 ∈ nodes := (hnodes _).mpr ⟨0, Nat.zero_le _, 0, Nat.zero_le _, rfl⟩
    have hbfs0 := bfsFrom_line_spec dirAdj LG 0 0 (Nat.zero_le _) (Nat.zero_le _)
    have hL_in : (LG.key LG.L 0, LG.L) ∈ (bfsFrom dirAdj (LG.key 0 0)).1.toList := by
      rw [Std.HashMap.mem_toList_iff_getElem?_eq_some]
      exact (hbfs0.1 _ _).mpr ⟨LG.L, le_rfl, rfl, by simp [Nat.dist]⟩
    exact hs1.2.1 _ h0_mem (LG.hend0 0 (Nat.zero_le _)) _ hL_in
  -- Analyze stage 2 of middleNodes (HashSet accumulator)
  have hwalk_eq : ∀ (parent : Std.HashMap Nat Nat) (steps curr : Nat),
      (forIn (m := Id) (List.range steps) curr (fun _ c => pure (ForInStep.yield (parent.getD c c)))).run =
      (List.range steps).foldl (fun c _ => parent.getD c c) curr := by
    intro parent steps curr
    exact forIn_list_id_eq_foldl (List.range steps) curr (fun _ c => parent.getD c c)
  have hstage2_inner : ∀ (parent : Std.HashMap Nat Nat) (ps : List (Nat × Nat)) (mids : Std.HashSet Nat),
      (forIn (m := Id) ps mids (fun p ms =>
        if (p.2 == st1.1) = true then
          let curr := (forIn (m := Id) (List.range (st1.1 / 2)) p.1 (fun _ c => pure (ForInStep.yield (parent.getD c c)))).run
          pure (ForInStep.yield (ms.insert curr))
        else pure (ForInStep.yield ms))).run =
      ps.foldl (fun ms p =>
        if (p.2 == st1.1) = true then
          let curr := (List.range (st1.1 / 2)).foldl (fun c _ => parent.getD c c) p.1
          ms.insert curr
        else ms) mids := by
    intro parent ps mids
    have hf : (fun (p : Nat × Nat) (ms : Std.HashSet Nat) => (
        if (p.2 == st1.1) = true then
          let curr := (forIn (m := Id) (List.range (st1.1 / 2)) p.1 (fun _ c => pure (ForInStep.yield (parent.getD c c)))).run
          pure (ForInStep.yield (ms.insert curr))
        else pure (ForInStep.yield ms) : Id (ForInStep (Std.HashSet Nat)))) =
      (fun (p : Nat × Nat) (ms : Std.HashSet Nat) => (
        pure (ForInStep.yield (if (p.2 == st1.1) = true then
          let curr := (List.range (st1.1 / 2)).foldl (fun c _ => parent.getD c c) p.1
          ms.insert curr
        else ms)) : Id (ForInStep (Std.HashSet Nat)))) := by
      funext p ms
      by_cases hdeq : (p.2 == st1.1) = true
      · simp only [hdeq, ↓reduceIte, hwalk_eq]
      · simp [hdeq]
    rw [hf]
    exact forIn_list_id_eq_foldl ps mids _
  have hstage2_outer : ∀ (rs : List (Std.HashMap Nat Nat × Std.HashMap Nat Nat)) (mids : Std.HashSet Nat),
      (forIn (m := Id) rs mids (fun rp ms => do
        let ms' ← forIn (m := Id) rp.1.toList ms (fun p ms =>
          if (p.2 == st1.1) = true then
            let curr := (forIn (m := Id) (List.range (st1.1 / 2)) p.1 (fun _ c => pure (ForInStep.yield (rp.2.getD c c)))).run
            pure (ForInStep.yield (ms.insert curr))
          else pure (ForInStep.yield ms))
        pure (ForInStep.yield ms'))).run =
      rs.foldl (fun ms rp =>
        rp.1.toList.foldl (fun ms p =>
          if (p.2 == st1.1) = true then
            let curr := (List.range (st1.1 / 2)).foldl (fun c _ => rp.2.getD c c) p.1
            ms.insert curr
          else ms) ms) mids := by
    intro rs
    induction rs with
    | nil => intro _; rfl
    | cons rp rs ih =>
      intro mids
      simp only [List.forIn_cons, List.foldl_cons]
      change (forIn (m := Id) rs ((forIn (m := Id) rp.1.toList mids _).run) _).run = _
      rw [hstage2_inner rp.2 rp.1.toList mids]
      exact ih _
  have hmem_inner : ∀ (parent : Std.HashMap Nat Nat) (ps : List (Nat × Nat)) (mids : Std.HashSet Nat) (w : Nat),
      w ∈ ps.foldl (fun ms p =>
        if (p.2 == st1.1) = true then
          let curr := (List.range (st1.1 / 2)).foldl (fun c _ => parent.getD c c) p.1
          ms.insert curr
        else ms) mids ↔
      w ∈ mids ∨ ∃ p ∈ ps, p.2 = st1.1 ∧ w = (List.range (st1.1 / 2)).foldl (fun c _ => parent.getD c c) p.1 := by
    intro parent ps
    induction ps with
    | nil => intro mids w; simp
    | cons p ps ih =>
      intro mids w
      simp only [List.foldl_cons, ih]
      by_cases hdeq : p.2 = st1.1
      · simp only [beq_iff_eq, hdeq, ↓reduceIte]
        set curr := (List.range (st1.1 / 2)).foldl (fun c _ => parent.getD c c) p.1
        rw [Std.HashSet.mem_insert]
        constructor
        · rintro ((heq | hm) | ⟨q, hq, hqd, hw⟩)
          · exact Or.inr ⟨p, List.mem_cons_self, hdeq, (beq_iff_eq.mp heq).symm⟩
          · exact Or.inl hm
          · exact Or.inr ⟨q, List.mem_cons_of_mem p hq, hqd, hw⟩
        · rintro (hm | ⟨q, hq, hqd, hw⟩)
          · exact Or.inl (Or.inr hm)
          · rcases List.mem_cons.mp hq with rfl | hq
            · exact Or.inl (Or.inl (beq_iff_eq.mpr hw.symm))
            · exact Or.inr ⟨q, hq, hqd, hw⟩
      · simp only [beq_iff_eq, hdeq, ↓reduceIte]
        constructor
        · rintro (hm | ⟨q, hq, hqd, hw⟩)
          · exact Or.inl hm
          · exact Or.inr ⟨q, List.mem_cons_of_mem p hq, hqd, hw⟩
        · rintro (hm | ⟨q, hq, hqd, hw⟩)
          · exact Or.inl hm
          · rcases List.mem_cons.mp hq with rfl | hq
            · exact absurd hqd hdeq
            · exact Or.inr ⟨q, hq, hqd, hw⟩
  have hmem_outer : ∀ (rs : List (Std.HashMap Nat Nat × Std.HashMap Nat Nat)) (mids : Std.HashSet Nat) (w : Nat),
      w ∈ rs.foldl (fun ms rp =>
        rp.1.toList.foldl (fun ms p =>
          if (p.2 == st1.1) = true then
            let curr := (List.range (st1.1 / 2)).foldl (fun c _ => rp.2.getD c c) p.1
            ms.insert curr
          else ms) ms) mids ↔
      w ∈ mids ∨ ∃ rp ∈ rs, ∃ p ∈ rp.1.toList, p.2 = st1.1 ∧
        w = (List.range (st1.1 / 2)).foldl (fun c _ => rp.2.getD c c) p.1 := by
    intro rs
    induction rs with
    | nil => intro mids w; simp
    | cons rp rs ih =>
      intro mids w
      simp only [List.foldl_cons, ih, hmem_inner]
      constructor
      · rintro ((hm | ⟨p, hp, hd, hw⟩) | ⟨rq, hrq, p, hp, hd, hw⟩)
        · exact Or.inl hm
        · exact Or.inr ⟨rp, List.mem_cons_self, p, hp, hd, hw⟩
        · exact Or.inr ⟨rq, List.mem_cons_of_mem rp hrq, p, hp, hd, hw⟩
      · rintro (hm | ⟨rq, hrq, p, hp, hd, hw⟩)
        · exact Or.inl (Or.inl hm)
        · rcases List.mem_cons.mp hrq with rfl | hrq
          · exact Or.inl (Or.inr ⟨p, hp, hd, hw⟩)
          · exact Or.inr ⟨rq, hrq, p, hp, hd, hw⟩
  have hmid_eq : middleNodes nodes dirAdj =
      st1.2.foldl (fun ms rp =>
        rp.1.toList.foldl (fun ms p =>
          if (p.2 == st1.1) = true then
            let curr := (List.range (st1.1 / 2)).foldl (fun c _ => rp.2.getD c c) p.1
            ms.insert curr
          else ms) ms) ∅ := by
    have hfold1' : (forIn (m := Id) nodes (0, []) (fun u st => do
        if (dirAdj.getD u []).length ≤ 1 then
          let res := bfsFrom dirAdj u
          let mut maxDist := st.1
          for (_, d) in res.1.toList do
            if d > maxDist then maxDist := d
          pure (ForInStep.yield (maxDist, res :: st.2))
        else
          pure (ForInStep.yield st))).run = st1 := hfold1 nodes 0 []
    have hfold1'' : forIn (m := Id) nodes (0, []) (fun u st => do
        if (dirAdj.getD u []).length ≤ 1 then
          let res := bfsFrom dirAdj u
          let mut maxDist := st.1
          for (_, d) in res.1.toList do
            if d > maxDist then maxDist := d
          pure (ForInStep.yield (maxDist, res :: st.2))
        else
          pure (ForInStep.yield st)) = pure st1 := hfold1'
    unfold middleNodes
    change (do
      let st ← forIn (m := Id) nodes (0, []) (fun u st => do
        if (dirAdj.getD u []).length ≤ 1 then
          let res := bfsFrom dirAdj u
          let mut maxDist := st.1
          for (_, d) in res.1.toList do
            if d > maxDist then maxDist := d
          pure (ForInStep.yield (maxDist, res :: st.2))
        else
          pure (ForInStep.yield st))
      forIn (m := Id) st.2 (∅ : Std.HashSet Nat) (fun (rp : Std.HashMap Nat Nat × Std.HashMap Nat Nat) ms => do
        let ms' ← forIn (m := Id) rp.1.toList ms (fun (p : Nat × Nat) ms =>
          if (p.2 == st.1) = true then
            let curr := (forIn (m := Id) (List.range (st.1 / 2)) p.1 (fun _ c => pure (ForInStep.yield (rp.2.getD c c)))).run
            pure (ForInStep.yield (ms.insert curr))
          else pure (ForInStep.yield ms))
        pure (ForInStep.yield ms'))).run = _
    rw [hfold1'']
    exact hstage2_outer st1.2 ∅
  intro w
  rw [hmid_eq, hmem_outer]
  simp only [Std.HashSet.not_mem_empty, false_or, hmax_eq]
  constructor
  · rintro ⟨rp, hrp, p, hp, hpd, rfl⟩
    have hrp' := (hs1.2.2 rp).mp hrp
    simp only [List.not_mem_nil, false_or] at hrp'
    rcases hrp' with ⟨u, hu, _, rfl⟩
    obtain ⟨xu, hxu, yu, hyu, rfl⟩ := (hnodes u).mp hu
    have hbfs := bfsFrom_line_spec dirAdj LG xu yu hxu hyu
    rw [Std.HashMap.mem_toList_iff_getElem?_eq_some] at hp
    obtain ⟨xv, hxv, hv_eq, hdx⟩ := (hbfs.1 p.1 p.2).mp hp
    rw [hpd] at hdx
    rw [hv_eq]
    by_cases hL0 : LG.L = 0
    · have hxu0 : xu = 0 := by omega
      have hxv0 : xv = 0 := by omega
      subst hxv0
      refine ⟨yu, hyu, ?_⟩
      simp [hL0]
    · have hcases : (xu = 0 ∧ xv = LG.L) ∨ (xu = LG.L ∧ xv = 0) := by
        unfold Nat.dist at hdx; omega
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hwalk := walk_parent_right dirAdj LG yu hyu (bfsFrom dirAdj (LG.key 0 yu)).2
          (fun x hx hpos => by
            have := hbfs.2 x hx (by unfold Nat.dist; omega)
            simpa [hpos] using this) (LG.L / 2) LG.L le_rfl (by omega)
        rw [hwalk]
        refine ⟨yu, hyu, ?_⟩
        congr 1; omega
      · have hwalk := walk_parent_left dirAdj LG yu hyu (bfsFrom dirAdj (LG.key LG.L yu)).2
          (fun x hx hlt => by
            have := hbfs.2 x hx (by unfold Nat.dist; omega)
            have hnot : ¬ LG.L < x := by omega
            simpa [hnot] using this) (LG.L / 2) 0 (by omega)
        rw [hwalk]
        refine ⟨yu, hyu, ?_⟩
        congr 1; omega
  · rintro ⟨y, hy, rfl⟩
    have h0_mem : LG.key 0 y ∈ nodes := (hnodes _).mpr ⟨0, Nat.zero_le _, y, hy, rfl⟩
    have hbfs0 := bfsFrom_line_spec dirAdj LG 0 y (Nat.zero_le _) hy
    refine ⟨bfsFrom dirAdj (LG.key 0 y), (hs1.2.2 _).mpr (Or.inr ⟨LG.key 0 y, h0_mem, LG.hend0 y hy, rfl⟩),
      (LG.key LG.L y, LG.L), ?_, rfl, ?_⟩
    · rw [Std.HashMap.mem_toList_iff_getElem?_eq_some]
      exact (hbfs0.1 _ _).mpr ⟨LG.L, le_rfl, rfl, by simp [Nat.dist]⟩
    · have hwalk := walk_parent_right dirAdj LG y hy (bfsFrom dirAdj (LG.key 0 y)).2
        (fun x hx hpos => by
          have := hbfs0.2 x hx (by unfold Nat.dist; omega)
          simpa [hpos] using this) (LG.L / 2) LG.L le_rfl (by omega)
      rw [hwalk]
      congr 1; omega

private lemma nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ (l m : List α), l.Nodup → (∀ x ∈ l, x ∈ m) → l.length ≤ m.length
  | [], _, _, _ => Nat.zero_le _
  | a :: as, m, hnd, hsub => by
    have ha : a ∈ m := hsub a List.mem_cons_self
    have hnd' := List.nodup_cons.mp hnd
    have hsub' : ∀ x ∈ as, x ∈ m.erase a := by
      intro x hx
      have hne : x ≠ a := fun heq => hnd'.1 (heq ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
    have ih := nodup_length_le_of_subset as (m.erase a) hnd'.2 hsub'
    have her : (m.erase a).length + 1 = m.length := by
      rw [List.length_erase_of_mem ha]
      have hpos : 0 < m.length := List.length_pos_of_mem ha
      omega
    simp only [List.length_cons]
    omega

private def dualEdgesStep (m : Std.HashMap Nat (List Nat)) (p : Nat × List Nat) :
    Std.HashMap Nat (List Nat) :=
  let a := p.1
  let m := if (!m.contains a) = true then m.insert a [] else m
  p.2.foldl (fun m c =>
    let aNbrs := m.getD a []
    let m := if (!aNbrs.contains c) = true then m.insert a (c :: aNbrs) else m
    let cNbrs := m.getD c []
    if (!cNbrs.contains a) = true then m.insert c (a :: cNbrs) else m) m

private lemma dualEdges_fold_spec (xs : List (Nat × List Nat)) :
    let m := xs.foldl dualEdgesStep ∅
    (∀ u, u ∈ m ↔ u ∈ xs.map Prod.fst ∨ ∃ p ∈ xs, u ∈ p.snd) ∧
    (∀ u v, v ∈ m.getD u [] ↔
      (∃ p ∈ xs, p.fst = u ∧ v ∈ p.snd) ∨ (∃ p ∈ xs, p.fst = v ∧ u ∈ p.snd)) := by
  have hinner : ∀ (a : Nat) (cs : List Nat) (m0 : Std.HashMap Nat (List Nat)),
      let m1 := cs.foldl (fun m c =>
        let aNbrs := m.getD a []
        let m := if (!aNbrs.contains c) = true then m.insert a (c :: aNbrs) else m
        let cNbrs := m.getD c []
        if (!cNbrs.contains a) = true then m.insert c (a :: cNbrs) else m) m0
      (∀ u, u ∈ m1 ↔ u ∈ m0 ∨ (cs ≠ [] ∧ u = a) ∨ u ∈ cs) ∧
      (∀ u v, v ∈ m1.getD u [] ↔ v ∈ m0.getD u [] ∨ (u = a ∧ v ∈ cs) ∨ (v = a ∧ u ∈ cs)) := by
    intro a cs
    induction cs with
    | nil =>
      intro m0
      simp only [List.foldl_nil, ne_eq, not_true_eq_false, false_and, List.not_mem_nil, or_false,
        and_false, iff_self, implies_true, and_self]
    | cons c cs ih =>
      intro m0
      simp only [List.foldl_cons]
      set aNbrs := m0.getD a []
      set m1 := if (!aNbrs.contains c) = true then m0.insert a (c :: aNbrs) else m0
      set cNbrs := m1.getD c []
      set m2 := if (!cNbrs.contains a) = true then m1.insert c (a :: cNbrs) else m1
      have hm1_mem : ∀ u, u ∈ m1 ↔ u ∈ m0 ∨ (u = a ∧ c ∉ aNbrs) := by
        intro u
        dsimp only [m1]
        by_cases hc : c ∈ aNbrs
        · have hcf : (!aNbrs.contains c) = false := by simp [hc]
          simp [hc]
        · have hct : (!aNbrs.contains c) = true := by simp [hc]
          by_cases hua : a = u
          · subst hua; simp [hc, Std.HashMap.mem_insert]
          · simp [hc, hua, Ne.symm hua, Std.HashMap.mem_insert]
      have hm1_getD : ∀ u v, v ∈ m1.getD u [] ↔ v ∈ m0.getD u [] ∨ (u = a ∧ v = c) := by
        intro u v
        dsimp only [m1]
        by_cases hc : c ∈ aNbrs
        · have hcf : (!aNbrs.contains c) = false := by simp [hc]
          simp only [hcf, Bool.false_eq_true, ↓reduceIte]
          constructor
          · exact Or.inl
          · rintro (h | ⟨rfl, rfl⟩)
            · exact h
            · exact hc
        · have hct : (!aNbrs.contains c) = true := by simp [hc]
          simp only [hct, ↓reduceIte, Std.HashMap.getD_insert]
          by_cases hua : a = u
          · subst hua
            simp only [beq_self_eq_true, ↓reduceIte, List.mem_cons]
            tauto
          · simp only [beq_iff_eq, hua, ↓reduceIte]
            constructor
            · exact Or.inl
            · rintro (h | ⟨rfl, _⟩)
              · exact h
              · exact absurd rfl hua
      have hm2_mem : ∀ u, u ∈ m2 ↔ u ∈ m1 ∨ (u = c ∧ a ∉ cNbrs) := by
        intro u
        dsimp only [m2]
        by_cases ha : a ∈ cNbrs
        · have haf : (!cNbrs.contains a) = false := by simp [ha]
          simp [ha]
        · have hat : (!cNbrs.contains a) = true := by simp [ha]
          by_cases huc : c = u
          · subst huc; simp [ha, Std.HashMap.mem_insert]
          · simp [ha, huc, Ne.symm huc, Std.HashMap.mem_insert]
      have hm2_getD : ∀ u v, v ∈ m2.getD u [] ↔ v ∈ m1.getD u [] ∨ (u = c ∧ v = a) := by
        intro u v
        dsimp only [m2]
        by_cases ha : a ∈ cNbrs
        · have haf : (!cNbrs.contains a) = false := by simp [ha]
          simp only [haf, Bool.false_eq_true, ↓reduceIte]
          constructor
          · exact Or.inl
          · rintro (h | ⟨rfl, rfl⟩)
            · exact h
            · exact ha
        · have hat : (!cNbrs.contains a) = true := by simp [ha]
          simp only [hat, ↓reduceIte, Std.HashMap.getD_insert]
          by_cases huc : c = u
          · subst huc
            simp only [beq_self_eq_true, ↓reduceIte, List.mem_cons]
            tauto
          · simp only [beq_iff_eq, huc, ↓reduceIte]
            constructor
            · exact Or.inl
            · rintro (h | ⟨rfl, _⟩)
              · exact h
              · exact absurd rfl huc
      have hrec := ih m2
      refine ⟨fun u => ?_, fun u v => ?_⟩
      · rw [hrec.1 u, hm2_mem u, hm1_mem u]
        simp only [List.mem_cons, ne_eq, reduceCtorEq, not_false_eq_true, true_and]
        constructor
        · rintro (((hu | ⟨rfl, _⟩) | ⟨rfl, _⟩) | ⟨_, rfl⟩ | hu)
          · exact Or.inl hu
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inr hu))
        · rintro (hu | hua | huc | hu)
          · exact Or.inl (Or.inl (Or.inl hu))
          · subst hua
            by_cases hmem : u ∈ m0
            · exact Or.inl (Or.inl (Or.inl hmem))
            · have haNbrs : aNbrs = [] := by
                dsimp only [aNbrs]
                rw [Std.HashMap.getD_eq_getD_getElem?]
                have hnone : m0[u]? = none := Std.HashMap.getElem?_eq_none hmem
                rw [hnone]; rfl
              exact Or.inl (Or.inl (Or.inr ⟨rfl, by simp [haNbrs]⟩))
          · subst huc
            by_cases hmem : u ∈ m1
            · rcases (hm1_mem u).mp hmem with h | ⟨hca, hnc⟩
              · exact Or.inl (Or.inl (Or.inl h))
              · exact Or.inl (Or.inl (Or.inr ⟨hca, hnc⟩))
            · have hcNbrs : cNbrs = [] := by
                dsimp only [cNbrs]
                rw [Std.HashMap.getD_eq_getD_getElem?]
                have hnone : m1[u]? = none := Std.HashMap.getElem?_eq_none hmem
                rw [hnone]; rfl
              exact Or.inl (Or.inr ⟨rfl, by simp [hcNbrs]⟩)
          · exact Or.inr (Or.inr hu)
      · rw [hrec.2 u v, hm2_getD u v, hm1_getD u v]
        simp only [List.mem_cons]
        tauto
  -- Prove by induction on xs generalizing accumulator
  have hgen : ∀ (ys : List (Nat × List Nat)) (m0 : Std.HashMap Nat (List Nat)),
      let m1 := ys.foldl dualEdgesStep m0
      (∀ u, u ∈ m1 ↔ u ∈ m0 ∨ u ∈ ys.map Prod.fst ∨ ∃ p ∈ ys, u ∈ p.snd) ∧
      (∀ u v, v ∈ m1.getD u [] ↔ v ∈ m0.getD u [] ∨
        (∃ p ∈ ys, p.fst = u ∧ v ∈ p.snd) ∨ (∃ p ∈ ys, p.fst = v ∧ u ∈ p.snd)) := by
    intro ys
    induction ys with
    | nil => intro m0; simp
    | cons p ys ih =>
      intro m0
      simp only [List.foldl_cons, List.map_cons, List.mem_cons]
      dsimp only [dualEdgesStep]
      set m0' := if (!m0.contains p.1) = true then m0.insert p.1 [] else m0
      have hm0'_mem : ∀ u, u ∈ m0' ↔ u ∈ m0 ∨ u = p.1 := by
        intro u
        dsimp only [m0']
        by_cases hp : p.1 ∈ m0
        · have hf : (!m0.contains p.1) = false := by simp [Std.HashMap.contains_iff_mem.mpr hp]
          simp only [hf, Bool.false_eq_true, ↓reduceIte]
          exact ⟨Or.inl, fun h => h.elim id (fun heq => heq ▸ hp)⟩
        · have ht : (!m0.contains p.1) = true := by
            cases hc : m0.contains p.1
            · rfl
            · exact absurd (Std.HashMap.contains_iff_mem.mp hc) hp
          by_cases hpu : p.1 = u
          · subst hpu; simp [ht, Std.HashMap.mem_insert]
          · simp [ht, hpu, Ne.symm hpu, Std.HashMap.mem_insert]
      have hm0'_getD : ∀ u v, v ∈ m0'.getD u [] ↔ v ∈ m0.getD u [] := by
        intro u v
        dsimp only [m0']
        by_cases hp : p.1 ∈ m0
        · have hf : (!m0.contains p.1) = false := by simp [Std.HashMap.contains_iff_mem.mpr hp]
          simp [hf]
        · have ht : (!m0.contains p.1) = true := by
            cases hc : m0.contains p.1
            · rfl
            · exact absurd (Std.HashMap.contains_iff_mem.mp hc) hp
          simp only [ht, ↓reduceIte, Std.HashMap.getD_insert]
          by_cases hpu : p.1 = u
          · subst hpu
            simp only [beq_self_eq_true, ↓reduceIte, List.not_mem_nil, false_iff]
            rw [Std.HashMap.getD_eq_getD_getElem?, Std.HashMap.getElem?_eq_none hp]
            simp
          · simp [hpu]
      have hstep := hinner p.1 p.2 m0'
      have hrec := ih (dualEdgesStep m0 p)
      dsimp only [dualEdgesStep] at hrec
      refine ⟨fun u => ?_, fun u v => ?_⟩
      · rw [hrec.1 u, hstep.1 u, hm0'_mem u]
        constructor
        · rintro (((hu | rfl) | ⟨_, rfl⟩ | hu) | hu | ⟨q, hq, hu⟩)
          · exact Or.inl hu
          · exact Or.inr (Or.inl (Or.inl rfl))
          · exact Or.inr (Or.inl (Or.inl rfl))
          · exact Or.inr (Or.inr ⟨p, Or.inl rfl, hu⟩)
          · exact Or.inr (Or.inl (Or.inr hu))
          · exact Or.inr (Or.inr ⟨q, Or.inr hq, hu⟩)
        · rintro (hu | (rfl | hu) | ⟨q, rfl | hq, hu⟩)
          · exact Or.inl (Or.inl (Or.inl hu))
          · exact Or.inl (Or.inl (Or.inr rfl))
          · exact Or.inr (Or.inl hu)
          · exact Or.inl (Or.inr (Or.inr hu))
          · exact Or.inr (Or.inr ⟨q, hq, hu⟩)
      · rw [hrec.2 u v, hstep.2 u v, hm0'_getD u v]
        constructor
        · rintro ((hv | ⟨rfl, hv⟩ | ⟨rfl, hu⟩) | ⟨q, hq, hq1, hq2⟩ | ⟨q, hq, hq1, hq2⟩)
          · exact Or.inl hv
          · exact Or.inr (Or.inl ⟨p, Or.inl rfl, rfl, hv⟩)
          · exact Or.inr (Or.inr ⟨p, Or.inl rfl, rfl, hu⟩)
          · exact Or.inr (Or.inl ⟨q, Or.inr hq, hq1, hq2⟩)
          · exact Or.inr (Or.inr ⟨q, Or.inr hq, hq1, hq2⟩)
        · rintro (hv | ⟨q, rfl | hq, hq1, hq2⟩ | ⟨q, rfl | hq, hq1, hq2⟩)
          · exact Or.inl (Or.inl hv)
          · exact Or.inl (Or.inr (Or.inl ⟨hq1.symm, hq2⟩))
          · exact Or.inr (Or.inl ⟨q, hq, hq1, hq2⟩)
          · exact Or.inl (Or.inr (Or.inr ⟨hq1.symm, hq2⟩))
          · exact Or.inr (Or.inr ⟨q, hq, hq1, hq2⟩)
  have h := hgen xs ∅
  refine ⟨fun u => ?_, fun u v => ?_⟩
  · simpa using h.1 u
  · simpa using h.2 u v

private def buildAllEdges (dualEdges : Std.HashMap Nat (List Nat)) : List (Nat × Nat) :=
  dualEdges.toList.foldl (fun acc p =>
    p.2.foldl (fun acc v => if p.1 < v then (p.1, v) :: acc else acc) acc) []

private lemma buildAllEdges_mem_iff (dualEdges : Std.HashMap Nat (List Nat))
    (hgetD : ∀ u v, v ∈ dualEdges.getD u [] ↔ u ∈ dualEdges ∧ ∃ nbrs, dualEdges[u]? = some nbrs ∧ v ∈ nbrs) :
    ∀ e, e ∈ buildAllEdges dualEdges ↔ e.1 < e.2 ∧ e.2 ∈ dualEdges.getD e.1 [] := by
  have hinner : ∀ (u : Nat) (vs : List Nat) (acc : List (Nat × Nat)) (e : Nat × Nat),
      e ∈ vs.foldl (fun acc v => if u < v then (u, v) :: acc else acc) acc ↔
      e ∈ acc ∨ (e.1 = u ∧ e.1 < e.2 ∧ e.2 ∈ vs) := by
    intro u vs
    induction vs with
    | nil => intro acc e; simp
    | cons v vs ih =>
      intro acc e
      simp only [List.foldl_cons, ih, List.mem_cons]
      by_cases hlt : u < v
      · simp only [hlt, ↓reduceIte, List.mem_cons]
        constructor
        · rintro ((rfl | ha) | ⟨rfl, hlt', hv⟩)
          · exact Or.inr ⟨rfl, hlt, Or.inl rfl⟩
          · exact Or.inl ha
          · exact Or.inr ⟨rfl, hlt', Or.inr hv⟩
        · rintro (ha | ⟨he1, hlt', rfl | hv⟩)
          · exact Or.inl (Or.inr ha)
          · exact Or.inl (Or.inl (Prod.ext he1 rfl))
          · exact Or.inr ⟨he1, hlt', hv⟩
      · simp only [hlt, ↓reduceIte]
        constructor
        · rintro (ha | ⟨he1, hlt', hv⟩)
          · exact Or.inl ha
          · exact Or.inr ⟨he1, hlt', Or.inr hv⟩
        · rintro (ha | ⟨he1, hlt', rfl | hv⟩)
          · exact Or.inl ha
          · exact absurd (he1 ▸ hlt') hlt
          · exact Or.inr ⟨he1, hlt', hv⟩
  have houter : ∀ (ps : List (Nat × List Nat)) (acc : List (Nat × Nat)) (e : Nat × Nat),
      e ∈ ps.foldl (fun acc p => p.2.foldl (fun acc v => if p.1 < v then (p.1, v) :: acc else acc) acc) acc ↔
      e ∈ acc ∨ (e.1 < e.2 ∧ ∃ p ∈ ps, p.1 = e.1 ∧ e.2 ∈ p.2) := by
    intro ps
    induction ps with
    | nil => intro acc e; simp
    | cons p ps ih =>
      intro acc e
      simp only [List.foldl_cons, ih, hinner, List.mem_cons]
      constructor
      · rintro ((ha | ⟨he1, hlt, hv⟩) | ⟨hlt, q, hq, hq1, hq2⟩)
        · exact Or.inl ha
        · exact Or.inr ⟨hlt, p, Or.inl rfl, he1.symm, hv⟩
        · exact Or.inr ⟨hlt, q, Or.inr hq, hq1, hq2⟩
      · rintro (ha | ⟨hlt, q, rfl | hq, hq1, hq2⟩)
        · exact Or.inl (Or.inl ha)
        · exact Or.inl (Or.inr ⟨hq1.symm, hlt, hq2⟩)
        · exact Or.inr ⟨hlt, q, hq, hq1, hq2⟩
  intro e
  unfold buildAllEdges
  rw [houter]
  simp only [List.not_mem_nil, false_or]
  constructor
  · rintro ⟨hlt, p, hp, hp1, hp2⟩
    rw [Std.HashMap.mem_toList_iff_getElem?_eq_some] at hp
    refine ⟨hlt, (hgetD e.1 e.2).mpr ⟨?_, p.2, hp1 ▸ hp, hp2⟩⟩
    exact Std.HashMap.mem_iff_isSome_getElem?.mpr (by rw [← hp1, hp]; rfl)
  · rintro ⟨hlt, hv⟩
    obtain ⟨_, nbrs, hget, hvn⟩ := (hgetD e.1 e.2).mp hv
    exact ⟨hlt, (e.1, nbrs), Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hget, rfl, hvn⟩

private def buildEdgeRel (dualEdges : Std.HashMap Nat (List Nat)) :
    Std.HashMap (Nat × Nat) (List ((Nat × Nat) × Bool)) :=
  dualEdges.toList.foldl (fun er p =>
    p.2.foldl (fun er v =>
      p.2.foldl (fun er w =>
        if (v != w) = true then
          let e1 := normEdge p.1 v
          let e2 := normEdge p.1 w
          let isOrtho := (dualEdges.getD v []).any (fun z => z != p.1 && (dualEdges.getD w []).contains z)
          er.insert e1 ((e2, isOrtho) :: er.getD e1 [])
        else er) er) er) ∅

private lemma buildEdgeRel_mem_iff (dualEdges : Std.HashMap Nat (List Nat))
    (e1 : Nat × Nat) (q : (Nat × Nat) × Bool) :
    q ∈ (buildEdgeRel dualEdges).getD e1 [] ↔
    ∃ p ∈ dualEdges.toList, ∃ v ∈ p.2, ∃ w ∈ p.2, v ≠ w ∧
      e1 = normEdge p.1 v ∧ q.1 = normEdge p.1 w ∧
      q.2 = (dualEdges.getD v []).any (fun z => z != p.1 && (dualEdges.getD w []).contains z) := by
  have h1 : ∀ (u v : Nat) (ws : List Nat) (er : Std.HashMap (Nat × Nat) (List ((Nat × Nat) × Bool))),
      q ∈ (ws.foldl (fun er w =>
        if (v != w) = true then
          let e1' := normEdge u v
          let e2' := normEdge u w
          let isOrtho := (dualEdges.getD v []).any (fun z => z != u && (dualEdges.getD w []).contains z)
          er.insert e1' ((e2', isOrtho) :: er.getD e1' [])
        else er) er).getD e1 [] ↔
      q ∈ er.getD e1 [] ∨ ∃ w ∈ ws, v ≠ w ∧ e1 = normEdge u v ∧ q.1 = normEdge u w ∧
        q.2 = (dualEdges.getD v []).any (fun z => z != u && (dualEdges.getD w []).contains z) := by
    intro u v ws
    induction ws with
    | nil => intro er; simp
    | cons w ws ih =>
      intro er
      simp only [List.foldl_cons, ih, List.mem_cons]
      by_cases hne : v ≠ w
      · have hbt : (v != w) = true := by simp [hne]
        simp only [hbt, ↓reduceIte, Std.HashMap.getD_insert]
        by_cases he : normEdge u v = e1
        · subst he
          simp only [beq_self_eq_true, ↓reduceIte, List.mem_cons]
          constructor
          · rintro ((rfl | her) | ⟨w', hw', hne', _, hq1, hq2⟩)
            · exact Or.inr ⟨w, Or.inl rfl, hne, by trivial, rfl, rfl⟩
            · exact Or.inl her
            · exact Or.inr ⟨w', Or.inr hw', hne', by trivial, hq1, hq2⟩
          · rintro (her | ⟨w', rfl | hw', hne', _, hq1, hq2⟩)
            · exact Or.inl (Or.inr her)
            · exact Or.inl (Or.inl (Prod.ext hq1 hq2))
            · exact Or.inr ⟨w', hw', hne', by trivial, hq1, hq2⟩
        · simp only [beq_iff_eq, he, ↓reduceIte]
          constructor
          · rintro (her | ⟨w', hw', hne', he', hq1, hq2⟩)
            · exact Or.inl her
            · exact Or.inr ⟨w', Or.inr hw', hne', he', hq1, hq2⟩
          · rintro (her | ⟨w', rfl | hw', _, he', _, _⟩)
            · exact Or.inl her
            · exact absurd he'.symm he
            · exact Or.inr ⟨w', hw', ‹_›, he', ‹_›, ‹_›⟩
      · have hbf : (v != w) = false := by
          have heq : v = w := Classical.byContradiction hne
          subst heq; simp
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        constructor
        · rintro (her | ⟨w', hw', hne', he', hq1, hq2⟩)
          · exact Or.inl her
          · exact Or.inr ⟨w', Or.inr hw', hne', he', hq1, hq2⟩
        · rintro (her | ⟨w', rfl | hw', hne', he', hq1, hq2⟩)
          · exact Or.inl her
          · exact absurd hne' hne
          · exact Or.inr ⟨w', hw', hne', he', hq1, hq2⟩
  have h2 : ∀ (u : Nat) (vs ws : List Nat) (er : Std.HashMap (Nat × Nat) (List ((Nat × Nat) × Bool))),
      q ∈ (vs.foldl (fun er v =>
        ws.foldl (fun er w =>
          if (v != w) = true then
            let e1' := normEdge u v
            let e2' := normEdge u w
            let isOrtho := (dualEdges.getD v []).any (fun z => z != u && (dualEdges.getD w []).contains z)
            er.insert e1' ((e2', isOrtho) :: er.getD e1' [])
          else er) er) er).getD e1 [] ↔
      q ∈ er.getD e1 [] ∨ ∃ v ∈ vs, ∃ w ∈ ws, v ≠ w ∧ e1 = normEdge u v ∧ q.1 = normEdge u w ∧
        q.2 = (dualEdges.getD v []).any (fun z => z != u && (dualEdges.getD w []).contains z) := by
    intro u vs ws
    induction vs with
    | nil => intro er; simp
    | cons v vs ih =>
      intro er
      simp only [List.foldl_cons, ih, h1, List.mem_cons]
      constructor
      · rintro ((her | ⟨w, hw, hne, he1, hq1, hq2⟩) | ⟨v', hv', w, hw, hne, he1, hq1, hq2⟩)
        · exact Or.inl her
        · exact Or.inr ⟨v, Or.inl rfl, w, hw, hne, he1, hq1, hq2⟩
        · exact Or.inr ⟨v', Or.inr hv', w, hw, hne, he1, hq1, hq2⟩
      · rintro (her | ⟨v', rfl | hv', w, hw, hne, he1, hq1, hq2⟩)
        · exact Or.inl (Or.inl her)
        · exact Or.inl (Or.inr ⟨w, hw, hne, he1, hq1, hq2⟩)
        · exact Or.inr ⟨v', hv', w, hw, hne, he1, hq1, hq2⟩
  have h3 : ∀ (ps : List (Nat × List Nat)) (er : Std.HashMap (Nat × Nat) (List ((Nat × Nat) × Bool))),
      q ∈ (ps.foldl (fun er p =>
        p.2.foldl (fun er v =>
          p.2.foldl (fun er w =>
            if (v != w) = true then
              let e1' := normEdge p.1 v
              let e2' := normEdge p.1 w
              let isOrtho := (dualEdges.getD v []).any (fun z => z != p.1 && (dualEdges.getD w []).contains z)
              er.insert e1' ((e2', isOrtho) :: er.getD e1' [])
            else er) er) er) er).getD e1 [] ↔
      q ∈ er.getD e1 [] ∨ ∃ p ∈ ps, ∃ v ∈ p.2, ∃ w ∈ p.2, v ≠ w ∧ e1 = normEdge p.1 v ∧ q.1 = normEdge p.1 w ∧
        q.2 = (dualEdges.getD v []).any (fun z => z != p.1 && (dualEdges.getD w []).contains z) := by
    intro ps
    induction ps with
    | nil => intro er; simp
    | cons p ps ih =>
      intro er
      simp only [List.foldl_cons, ih, h2, List.mem_cons]
      constructor
      · rintro ((her | ⟨v, hv, w, hw, hne, he1, hq1, hq2⟩) | ⟨p', hp', v, hv, w, hw, hne, he1, hq1, hq2⟩)
        · exact Or.inl her
        · exact Or.inr ⟨p, Or.inl rfl, v, hv, w, hw, hne, he1, hq1, hq2⟩
        · exact Or.inr ⟨p', Or.inr hp', v, hv, w, hw, hne, he1, hq1, hq2⟩
      · rintro (her | ⟨p', rfl | hp', v, hv, w, hw, hne, he1, hq1, hq2⟩)
        · exact Or.inl (Or.inl her)
        · exact Or.inl (Or.inr ⟨v, hv, w, hw, hne, he1, hq1, hq2⟩)
        · exact Or.inr ⟨p', hp', v, hv, w, hw, hne, he1, hq1, hq2⟩
  unfold buildEdgeRel
  simpa using h3 dualEdges.toList ∅

private inductive EdgeReach {xs : List (Nat × List Nat)} (G : GridData xs) :
    Nat × Nat → Nat × Nat → Prop where
  | refl (e : Nat × Nat) : EdgeReach G e e
  | step {e1 e2 e3 : Nat × Nat} {u v w : Nat} :
      G.Adj u v → G.Adj u w → v ≠ w →
      e1 = normEdge u v → e2 = normEdge u w →
      EdgeReach G e2 e3 → EdgeReach G e1 e3

private lemma edgeReach_trans {xs : List (Nat × List Nat)} (G : GridData xs)
    {e1 e2 e3 : Nat × Nat} (h12 : EdgeReach G e1 e2) (h23 : EdgeReach G e2 e3) :
    EdgeReach G e1 e3 := by
  induction h12 with
  | refl _ => exact h23
  | step huv huw hvw he1 he2 _ ih => exact EdgeReach.step huv huw hvw he1 he2 (ih h23)

private lemma edgeReach_symm {xs : List (Nat × List Nat)} (G : GridData xs)
    {e1 e2 : Nat × Nat} (h : EdgeReach G e1 e2) : EdgeReach G e2 e1 := by
  induction h with
  | refl _ => exact EdgeReach.refl _
  | step huv huw hvw he1 he2 _ ih =>
    exact edgeReach_trans G ih (EdgeReach.step huw huv hvw.symm he2 he1 (EdgeReach.refl _))

private lemma edgeReach_single {xs : List (Nat × List Nat)} (G : GridData xs)
    {u v w : Nat} (huv : G.Adj u v) (huw : G.Adj u w) (hvw : v ≠ w) :
    EdgeReach G (normEdge u v) (normEdge u w) :=
  EdgeReach.step huv huw hvw rfl rfl (EdgeReach.refl _)

private lemma normEdge_symm (u v : Nat) : normEdge u v = normEdge v u := by
  unfold normEdge
  split_ifs with h1 h2
  · have : u = v := by omega
    subst this; rfl
  · rfl
  · rfl
  · omega

private lemma grid_edge_connected {xs : List (Nat × List Nat)} (G : GridData xs) :
    ∀ e1 e2, e1.1 < e1.2 → G.Adj e1.1 e1.2 → e2.1 < e2.2 → G.Adj e2.1 e2.2 →
      EdgeReach G e1 e2 := by
  -- Helper: any horizontal edge at (x, y)-(x+1, y) reaches (0, y)-(1, y)
  have hrow_to_0 : ∀ (y : Nat), y ≤ G.H → ∀ (x : Nat), x + 1 ≤ G.W →
      EdgeReach G (normEdge (G.keyAt x y) (G.keyAt (x + 1) y))
                  (normEdge (G.keyAt 0 y) (G.keyAt 1 y)) := by
    intro y hy x
    induction x with
    | zero => intro _; exact EdgeReach.refl _
    | succ x ih =>
      intro hx
      have h1 : G.Adj (G.keyAt (x + 1) y) (G.keyAt (x + 2) y) :=
        (G.adj_iff_dist (by omega) hy (by omega) hy).mpr (by unfold Nat.dist; omega)
      have h2 : G.Adj (G.keyAt (x + 1) y) (G.keyAt x y) :=
        (G.adj_iff_dist (by omega) hy (by omega) hy).mpr (by unfold Nat.dist; omega)
      have hne : G.keyAt (x + 2) y ≠ G.keyAt x y := by
        intro heq
        have := G.keyAt_inj (by omega) hy (by omega) hy heq
        omega
      have hstep := edgeReach_single G h1 h2 hne
      rw [normEdge_symm (G.keyAt (x + 1) y) (G.keyAt x y)] at hstep
      exact edgeReach_trans G hstep (ih (by omega))
  -- Helper: any vertical edge at (x, y)-(x, y+1) reaches (x, 0)-(x, 1)
  have hcol_to_0 : ∀ (x : Nat), x ≤ G.W → ∀ (y : Nat), y + 1 ≤ G.H →
      EdgeReach G (normEdge (G.keyAt x y) (G.keyAt x (y + 1)))
                  (normEdge (G.keyAt x 0) (G.keyAt x 1)) := by
    intro x hx y
    induction y with
    | zero => intro _; exact EdgeReach.refl _
    | succ y ih =>
      intro hy
      have h1 : G.Adj (G.keyAt x (y + 1)) (G.keyAt x (y + 2)) :=
        (G.adj_iff_dist hx (by omega) hx (by omega)).mpr (by unfold Nat.dist; omega)
      have h2 : G.Adj (G.keyAt x (y + 1)) (G.keyAt x y) :=
        (G.adj_iff_dist hx (by omega) hx (by omega)).mpr (by unfold Nat.dist; omega)
      have hne : G.keyAt x (y + 2) ≠ G.keyAt x y := by
        intro heq
        have := G.keyAt_inj hx (by omega) hx (by omega) heq
        omega
      have hstep := edgeReach_single G h1 h2 hne
      rw [normEdge_symm (G.keyAt x (y + 1)) (G.keyAt x y)] at hstep
      exact edgeReach_trans G hstep (ih (by omega))
  -- Helper: if W ≥ 1 and H ≥ 1, (0, y)-(1, y) reaches (0, 0)-(1, 0)
  have hrow0_to_origin : ∀ (hW : 1 ≤ G.W) (y : Nat), y ≤ G.H →
      EdgeReach G (normEdge (G.keyAt 0 y) (G.keyAt 1 y))
                  (normEdge (G.keyAt 0 0) (G.keyAt 1 0)) := by
    intro hW y
    induction y with
    | zero => intro _; exact EdgeReach.refl _
    | succ y ih =>
      intro hy
      have h1 : G.Adj (G.keyAt 0 (y + 1)) (G.keyAt 1 (y + 1)) :=
        (G.adj_iff_dist (by omega) hy (by omega) hy).mpr (by unfold Nat.dist; omega)
      have h2 : G.Adj (G.keyAt 0 (y + 1)) (G.keyAt 0 y) :=
        (G.adj_iff_dist (by omega) hy (by omega) (by omega)).mpr (by unfold Nat.dist; omega)
      have hne1 : G.keyAt 1 (y + 1) ≠ G.keyAt 0 y := by
        intro heq; have := G.keyAt_inj (by omega) hy (by omega) (by omega) heq; omega
      have h3 : G.Adj (G.keyAt 0 y) (G.keyAt 0 (y + 1)) := G.adj_symm h2
      have h4 : G.Adj (G.keyAt 0 y) (G.keyAt 1 y) :=
        (G.adj_iff_dist (by omega) (by omega) (by omega) (by omega)).mpr (by unfold Nat.dist; omega)
      have hne2 : G.keyAt 0 (y + 1) ≠ G.keyAt 1 y := by
        intro heq; have := G.keyAt_inj (by omega) hy (by omega) (by omega) heq; omega
      have s1 := edgeReach_single G h1 h2 hne1
      rw [normEdge_symm (G.keyAt 0 (y + 1)) (G.keyAt 0 y)] at s1
      have s2 := edgeReach_single G h3 h4 hne2
      exact edgeReach_trans G (edgeReach_trans G s1 s2) (ih (by omega))
  -- Helper: any edge e reaches a canonical base edge
  have hto_base : ∀ (e : Nat × Nat), e.1 < e.2 → G.Adj e.1 e.2 →
      (1 ≤ G.W ∧ EdgeReach G e (normEdge (G.keyAt 0 0) (G.keyAt 1 0))) ∨
      (G.W = 0 ∧ 1 ≤ G.H ∧ EdgeReach G e (normEdge (G.keyAt 0 0) (G.keyAt 0 1))) := by
    intro e hlt hadj
    have he_eq : e = normEdge e.1 e.2 := by
      unfold normEdge; simp [le_of_lt hlt]
    obtain ⟨x1, hx1, y1, hy1, h1eq⟩ := (G.inGrid_iff_exists_keyAt e.1).mp (G.adj_inGrid_left hadj)
    obtain ⟨x2, hx2, y2, hy2, h2eq⟩ := (G.inGrid_iff_exists_keyAt e.2).mp (G.adj_inGrid_right hadj)
    have hd := (G.adj_iff_dist hx1 hy1 hx2 hy2).mp (by rw [h1eq, h2eq]; exact hadj)
    have hcases : (Nat.dist x1 x2 = 1 ∧ y1 = y2) ∨ (x1 = x2 ∧ Nat.dist y1 y2 = 1) := by
      unfold Nat.dist at hd ⊢; omega
    rcases hcases with ⟨hdx, rfl⟩ | ⟨rfl, hdy⟩
    · -- Horizontal edge
      have hW : 1 ≤ G.W := by unfold Nat.dist at hdx; omega
      left
      refine ⟨hW, ?_⟩
      rw [he_eq, ← h1eq, ← h2eq]
      by_cases hlt_x : x1 < x2
      · have hx2_eq : x2 = x1 + 1 := by unfold Nat.dist at hdx; omega
        subst hx2_eq
        exact edgeReach_trans G (hrow_to_0 y1 hy1 x1 hx2) (hrow0_to_origin hW y1 hy1)
      · have hx1_eq : x1 = x2 + 1 := by unfold Nat.dist at hdx; omega
        subst hx1_eq
        rw [normEdge_symm]
        exact edgeReach_trans G (hrow_to_0 y1 hy1 x2 hx1) (hrow0_to_origin hW y1 hy1)
    · -- Vertical edge
      have hH : 1 ≤ G.H := by unfold Nat.dist at hdy; omega
      have hvert_reach : EdgeReach G e (normEdge (G.keyAt x1 0) (G.keyAt x1 1)) := by
        rw [he_eq, ← h1eq, ← h2eq]
        by_cases hlt_y : y1 < y2
        · have hy2_eq : y2 = y1 + 1 := by unfold Nat.dist at hdy; omega
          subst hy2_eq
          exact hcol_to_0 x1 hx1 y1 hy2
        · have hy1_eq : y1 = y2 + 1 := by unfold Nat.dist at hdy; omega
          subst hy1_eq
          rw [normEdge_symm]
          exact hcol_to_0 x1 hx1 y2 hy1
      by_cases hW0 : G.W = 0
      · right
        have hx10 : x1 = 0 := by omega
        subst hx10
        exact ⟨hW0, hH, hvert_reach⟩
      · left
        have hW : 1 ≤ G.W := by omega
        refine ⟨hW, ?_⟩
        -- From (x1, 0)-(x1, 1), connect to horizontal edge at y=0, then to (0,0)-(1,0)
        by_cases hx10 : x1 = 0
        · subst hx10
          have ha1 : G.Adj (G.keyAt 0 0) (G.keyAt 0 1) :=
            (G.adj_iff_dist (by omega) (by omega) (by omega) hH).mpr (by unfold Nat.dist; omega)
          have ha2 : G.Adj (G.keyAt 0 0) (G.keyAt 1 0) :=
            (G.adj_iff_dist (by omega) (by omega) hW (by omega)).mpr (by unfold Nat.dist; omega)
          have hne : G.keyAt 0 1 ≠ G.keyAt 1 0 := by
            intro heq; have := G.keyAt_inj (by omega) hH hW (by omega) heq; omega
          exact edgeReach_trans G hvert_reach (edgeReach_single G ha1 ha2 hne)
        · have hx1_pos : 1 ≤ x1 := by omega
          have ha1 : G.Adj (G.keyAt x1 0) (G.keyAt x1 1) :=
            (G.adj_iff_dist hx1 (by omega) hx1 hH).mpr (by unfold Nat.dist; omega)
          have ha2 : G.Adj (G.keyAt x1 0) (G.keyAt (x1 - 1) 0) :=
            (G.adj_iff_dist hx1 (by omega) (by omega) (by omega)).mpr (by unfold Nat.dist; omega)
          have hne : G.keyAt x1 1 ≠ G.keyAt (x1 - 1) 0 := by
            intro heq; have := G.keyAt_inj hx1 hH (by omega) (by omega) heq; omega
          have s1 := edgeReach_single G ha1 ha2 hne
          rw [normEdge_symm (G.keyAt x1 0) (G.keyAt (x1 - 1) 0)] at s1
          have hx1_eq : x1 - 1 + 1 = x1 := by omega
          have s2 := hrow_to_0 0 (Nat.zero_le _) (x1 - 1) (by omega)
          rw [hx1_eq] at s2
          exact edgeReach_trans G (edgeReach_trans G hvert_reach s1) s2
  intro e1 e2 hlt1 hadj1 hlt2 hadj2
  rcases hto_base e1 hlt1 hadj1 with ⟨hW1, hr1⟩ | ⟨hW0, _, hr1⟩
  · rcases hto_base e2 hlt2 hadj2 with ⟨_, hr2⟩ | ⟨hW0, _, _⟩
    · exact edgeReach_trans G hr1 (edgeReach_symm G hr2)
    · omega
  · rcases hto_base e2 hlt2 hadj2 with ⟨hW1, _⟩ | ⟨_, _, hr2⟩
    · omega
    · exact edgeReach_trans G hr1 (edgeReach_symm G hr2)

private def edgeDirRound (edgeRel : Std.HashMap (Nat × Nat) (List ((Nat × Nat) × Bool)))
    (st : Std.HashMap (Nat × Nat) Bool × List (Nat × Nat)) :
    Std.HashMap (Nat × Nat) Bool × List (Nat × Nat) :=
  if (!st.2.isEmpty) = true then
    let res := st.2.foldl (fun (acc : Std.HashMap (Nat × Nat) Bool × List (Nat × Nat)) e =>
      let dir := acc.1.getD e false
      (edgeRel.getD e []).foldl (fun (acc : Std.HashMap (Nat × Nat) Bool × List (Nat × Nat)) p =>
        if (!acc.1.contains p.1) = true then
          (acc.1.insert p.1 (xor dir p.2), p.1 :: acc.2)
        else acc) acc) (st.1, [])
    res
  else st

private lemma edgeDir_loop_spec {xs : List (Nat × List Nat)} (G : GridData xs)
    (allEdges : List (Nat × Nat))
    (hall : ∀ e, e ∈ allEdges ↔ e.1 < e.2 ∧ G.Adj e.1 e.2)
    (edgeRel : Std.HashMap (Nat × Nat) (List ((Nat × Nat) × Bool)))
    (her_sound : ∀ e1 e2 b, (e2, b) ∈ edgeRel.getD e1 [] →
      e2 ∈ allEdges ∧ b = xor (G.trueDir e1) (G.trueDir e2))
    (her_comp : ∀ u v w, G.Adj u v → G.Adj u w → v ≠ w →
      ∃ b, (normEdge u w, b) ∈ edgeRel.getD (normEdge u v) [])
    (startEdge : Nat × Nat) (hstart : startEdge ∈ allEdges) :
    let flip := G.trueDir startEdge
    let final := (List.range allEdges.length).foldl
      (fun st _ => edgeDirRound edgeRel st)
      ((∅ : Std.HashMap (Nat × Nat) Bool).insert startEdge false, [startEdge])
    ∀ e ∈ allEdges, final.1.getD e false = xor flip (G.trueDir e) := by
  intro flip
  -- Inner fold invariant over edgeRel.getD e []
  have hinner : ∀ (e : Nat × Nat) (he_dir : Nat × Nat → Bool)
      (ps : List ((Nat × Nat) × Bool))
      (hps : ∀ p ∈ ps, p.1 ∈ allEdges ∧ p.2 = xor (G.trueDir e) (G.trueDir p.1))
      (dir : Bool) (hdir : dir = xor flip (G.trueDir e))
      (ed : Std.HashMap (Nat × Nat) Bool) (nf : List (Nat × Nat))
      (hsound : ∀ e' b, ed[e']? = some b → e' ∈ allEdges ∧ b = xor flip (G.trueDir e'))
      (hnf_sub : ∀ e' ∈ nf, e' ∈ ed),
      let r := ps.foldl (fun (acc : Std.HashMap (Nat × Nat) Bool × List (Nat × Nat)) p =>
        if (!acc.1.contains p.1) = true then
          (acc.1.insert p.1 (xor dir p.2), p.1 :: acc.2)
        else acc) (ed, nf)
      (∀ e' b, r.1[e']? = some b → e' ∈ allEdges ∧ b = xor flip (G.trueDir e')) ∧
      (∀ (e' : Nat × Nat) (b : Bool), ed[e']? = some b → r.1[e']? = some b) ∧
      (∀ p ∈ ps, p.1 ∈ r.1) ∧
      (∀ e' ∈ r.2, e' ∈ r.1) ∧
      (∀ e', e' ∈ r.1 → e' ∉ ed → e' ∈ r.2) ∧
      ed.size ≤ r.1.size ∧
      (r.2.length > nf.length → ed.size + 1 ≤ r.1.size) := by
    intro e _ ps
    induction ps with
    | nil =>
      intro _ dir _ ed nf hsound hnf_sub
      simp only [List.foldl_nil]
      exact ⟨hsound, fun _ _ h => h, fun _ h => absurd h (by simp), hnf_sub,
        fun _ h1 h2 => absurd h1 h2, le_rfl, fun h => by omega⟩
    | cons p ps ih =>
      intro hps dir hdir ed nf hsound hnf_sub
      simp only [List.foldl_cons]
      have hp := hps p List.mem_cons_self
      have hps' : ∀ q ∈ ps, q.1 ∈ allEdges ∧ q.2 = xor (G.trueDir e) (G.trueDir q.1) :=
        fun q hq => hps q (List.mem_cons_of_mem p hq)
      by_cases hmem : p.1 ∈ ed
      · have hf : (!ed.contains p.1) = false := by simp [Std.HashMap.contains_iff_mem.mpr hmem]
        simp only [hf, Bool.false_eq_true, ↓reduceIte]
        have hr := ih hps' dir hdir ed nf hsound hnf_sub
        refine ⟨hr.1, hr.2.1, ?_, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2⟩
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp ((Std.HashMap.mem_iff_isSome_getElem? (m := ed)).mp hmem)
          exact Std.HashMap.mem_iff_isSome_getElem?.mpr (by rw [hr.2.1 _ _ hb]; rfl)
        · exact hr.2.2.1 q hq
      · have ht : (!ed.contains p.1) = true := by
          cases hc : ed.contains p.1
          · rfl
          · exact absurd (Std.HashMap.contains_iff_mem.mp hc) hmem
        simp only [ht, ↓reduceIte]
        have hxor_eq : xor dir p.2 = xor flip (G.trueDir p.1) := by
          rw [hdir, hp.2]
          cases flip <;> cases G.trueDir e <;> cases G.trueDir p.1 <;> rfl
        have hsound1 : ∀ e' b, (ed.insert p.1 (xor dir p.2))[e']? = some b →
            e' ∈ allEdges ∧ b = xor flip (G.trueDir e') := by
          intro e' b hb
          rw [Std.HashMap.getElem?_insert] at hb
          split at hb
          · rename_i heq
            simp only [beq_iff_eq] at heq; subst heq
            simp only [Option.some.injEq] at hb; subst hb
            exact ⟨hp.1, hxor_eq⟩
          · exact hsound e' b hb
        have hnf1 : ∀ e' ∈ p.1 :: nf, e' ∈ ed.insert p.1 (xor dir p.2) := by
          intro e' he'
          rw [Std.HashMap.mem_insert]
          rcases List.mem_cons.mp he' with rfl | he'
          · exact Or.inl (by simp)
          · exact Or.inr (hnf_sub e' he')
        have hr := ih hps' dir hdir (ed.insert p.1 (xor dir p.2)) (p.1 :: nf) hsound1 hnf1
        have hsz1 : (ed.insert p.1 (xor dir p.2)).size = ed.size + 1 := by
          rw [Std.HashMap.size_insert]
          simp [hmem]
        have hmono1 : ∀ (e' : Nat × Nat) (b : Bool), ed[e']? = some b → (ed.insert p.1 (xor dir p.2))[e']? = some b := by
          intro e' b hb
          rw [Std.HashMap.getElem?_insert]
          split
          · rename_i heq
            simp only [beq_iff_eq] at heq; subst heq
            exact absurd (Std.HashMap.mem_iff_isSome_getElem?.mpr (by rw [hb]; rfl)) hmem
          · exact hb
        refine ⟨hr.1, fun e' b hb => hr.2.1 e' b (hmono1 e' b hb), ?_, hr.2.2.2.1, ?_, ?_, ?_⟩
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · have hp1 : (ed.insert q.1 (xor dir q.2))[q.1]? = some (xor dir q.2) := by
              rw [Std.HashMap.getElem?_insert]; simp
            exact Std.HashMap.mem_iff_isSome_getElem?.mpr (by rw [hr.2.1 _ _ hp1]; rfl)
          · exact hr.2.2.1 q hq
        · intro e' hr1 hnot
          by_cases hmem1 : e' ∈ ed.insert p.1 (xor dir p.2)
          · rw [Std.HashMap.mem_insert] at hmem1
            rcases hmem1 with heq | hmem0
            · have heq' : e' = p.1 := (beq_iff_eq.mp heq).symm
              subst heq'
              -- p.1 is in p.1 :: nf, and foldl only prepends to nf
              have hsub_nf : ∀ (qs : List ((Nat × Nat) × Bool)) (m : Std.HashMap (Nat × Nat) Bool) (l : List (Nat × Nat)) x,
                  x ∈ l → x ∈ (qs.foldl (fun (acc : Std.HashMap (Nat × Nat) Bool × List (Nat × Nat)) p =>
                    if (!acc.1.contains p.1) = true then (acc.1.insert p.1 (xor dir p.2), p.1 :: acc.2) else acc) (m, l)).2 := by
                intro qs
                induction qs with
                | nil => intro _ _ _ hx; exact hx
                | cons q qs ihq =>
                  intro m l x hx
                  simp only [List.foldl_cons]
                  split
                  · exact ihq _ _ _ (List.mem_cons_of_mem q.1 hx)
                  · exact ihq _ _ _ hx
              exact hsub_nf ps _ _ _ List.mem_cons_self
            · exact absurd hmem0 hnot
          · exact hr.2.2.2.2.1 e' hr1 hmem1
        · have := hr.2.2.2.2.2.1; omega
        · intro _; have := hr.2.2.2.2.2.1; omega
  -- Outer fold invariant over frontier
  have houter : ∀ (fr : List (Nat × Nat))
      (ed : Std.HashMap (Nat × Nat) Bool) (nf : List (Nat × Nat))
      (hsound : ∀ e' b, ed[e']? = some b → e' ∈ allEdges ∧ b = xor flip (G.trueDir e'))
      (hfr_sub : ∀ e ∈ fr, e ∈ ed)
      (hnf_sub : ∀ e' ∈ nf, e' ∈ ed),
      let r := fr.foldl (fun (acc : Std.HashMap (Nat × Nat) Bool × List (Nat × Nat)) e =>
        let dir := acc.1.getD e false
        (edgeRel.getD e []).foldl (fun (acc : Std.HashMap (Nat × Nat) Bool × List (Nat × Nat)) p =>
          if (!acc.1.contains p.1) = true then
            (acc.1.insert p.1 (xor dir p.2), p.1 :: acc.2)
          else acc) acc) (ed, nf)
      (∀ e' b, r.1[e']? = some b → e' ∈ allEdges ∧ b = xor flip (G.trueDir e')) ∧
      (∀ (e' : Nat × Nat) (b : Bool), ed[e']? = some b → r.1[e']? = some b) ∧
      (∀ e ∈ fr, ∀ p ∈ edgeRel.getD e [], p.1 ∈ r.1) ∧
      (∀ e' ∈ r.2, e' ∈ r.1) ∧
      (∀ e', e' ∈ r.1 → e' ∉ ed → e' ∈ r.2) ∧
      ed.size ≤ r.1.size ∧
      (r.2.length > nf.length → ed.size + 1 ≤ r.1.size) := by
    intro fr
    induction fr with
    | nil =>
      intro ed nf hsound _ hnf_sub
      simp only [List.foldl_nil]
      exact ⟨hsound, fun _ _ h => h, fun _ h => absurd h (by simp), hnf_sub,
        fun _ h1 h2 => absurd h1 h2, le_rfl, fun h => by omega⟩
    | cons e fr ih =>
      intro ed nf hsound hfr_sub hnf_sub
      simp only [List.foldl_cons]
      have he_mem : e ∈ ed := hfr_sub e List.mem_cons_self
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp ((Std.HashMap.mem_iff_isSome_getElem? (m := ed)).mp he_mem)
      have hb_eq : ed.getD e false = xor flip (G.trueDir e) := by
        rw [Std.HashMap.getD_eq_getD_getElem?, hb]
        exact (hsound e b hb).2
      have h1 := hinner e (fun _ => false) (edgeRel.getD e [])
        (fun p hp => her_sound e p.1 p.2 hp) (ed.getD e false) hb_eq ed nf hsound hnf_sub
      set r1 := (edgeRel.getD e []).foldl (fun (acc : Std.HashMap (Nat × Nat) Bool × List (Nat × Nat)) p =>
        if (!acc.1.contains p.1) = true then
          (acc.1.insert p.1 (xor (ed.getD e false) p.2), p.1 :: acc.2)
        else acc) (ed, nf)
      have hfr1 : ∀ e' ∈ fr, e' ∈ r1.1 := by
        intro e' he'
        have hm := hfr_sub e' (List.mem_cons_of_mem e he')
        obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.mp ((Std.HashMap.mem_iff_isSome_getElem? (m := ed)).mp hm)
        exact Std.HashMap.mem_iff_isSome_getElem?.mpr (by rw [h1.2.1 _ _ hb']; rfl)
      have h2 := ih r1.1 r1.2 h1.1 hfr1 h1.2.2.2.1
      refine ⟨h2.1, fun e' b' hb' => h2.2.1 e' b' (h1.2.1 e' b' hb'), ?_, h2.2.2.2.1, ?_, ?_, ?_⟩
      · intro e' he' p hp
        rcases List.mem_cons.mp he' with rfl | he'
        · have hm := h1.2.2.1 p hp
          obtain ⟨bp, hbp⟩ := Option.isSome_iff_exists.mp ((Std.HashMap.mem_iff_isSome_getElem? (m := r1.1)).mp hm)
          exact Std.HashMap.mem_iff_isSome_getElem?.mpr (by rw [h2.2.1 _ _ hbp]; rfl)
        · exact h2.2.2.1 e' he' p hp
      · intro e' hr2 hnot
        by_cases hm1 : e' ∈ r1.1
        · have hin1 := h1.2.2.2.2.1 e' hm1 hnot
          have hsub_fr : ∀ (ls : List (Nat × Nat)) (m : Std.HashMap (Nat × Nat) Bool) (l : List (Nat × Nat)) x,
              x ∈ l → x ∈ (ls.foldl (fun (acc : Std.HashMap (Nat × Nat) Bool × List (Nat × Nat)) e =>
                let dir := acc.1.getD e false
                (edgeRel.getD e []).foldl (fun (acc : Std.HashMap (Nat × Nat) Bool × List (Nat × Nat)) p =>
                  if (!acc.1.contains p.1) = true then (acc.1.insert p.1 (xor dir p.2), p.1 :: acc.2) else acc) acc) (m, l)).2 := by
            intro ls
            induction ls with
            | nil => intro _ _ _ hx; exact hx
            | cons a ls ihls =>
              intro m l x hx
              simp only [List.foldl_cons]
              apply ihls
              have hsub_in : ∀ (qs : List ((Nat × Nat) × Bool)) (m0 : Std.HashMap (Nat × Nat) Bool) (l0 : List (Nat × Nat)) (d : Bool) y,
                  y ∈ l0 → y ∈ (qs.foldl (fun (acc : Std.HashMap (Nat × Nat) Bool × List (Nat × Nat)) p =>
                    if (!acc.1.contains p.1) = true then (acc.1.insert p.1 (xor d p.2), p.1 :: acc.2) else acc) (m0, l0)).2 := by
                intro qs
                induction qs with
                | nil => intro _ _ _ _ hy; exact hy
                | cons q qs ihq =>
                  intro m0 l0 d y hy
                  simp only [List.foldl_cons]
                  split
                  · exact ihq _ _ _ _ (List.mem_cons_of_mem q.1 hy)
                  · exact ihq _ _ _ _ hy
              exact hsub_in _ _ _ _ _ hx
          exact hsub_fr fr r1.1 r1.2 e' hin1
        · exact h2.2.2.2.2.1 e' hr2 hm1
      · exact le_trans h1.2.2.2.2.2.1 h2.2.2.2.2.2.1
      · intro hgt
        change (fr.foldl (fun (acc : Std.HashMap (Nat × Nat) Bool × List (Nat × Nat)) e =>
          let dir := acc.1.getD e false
          (edgeRel.getD e []).foldl (fun (acc : Std.HashMap (Nat × Nat) Bool × List (Nat × Nat)) p =>
            if (!acc.1.contains p.1) = true then
              (acc.1.insert p.1 (xor dir p.2), p.1 :: acc.2)
            else acc) acc) (r1.1, r1.2)).2.length > nf.length at hgt
        change ed.size + 1 ≤ (fr.foldl (fun (acc : Std.HashMap (Nat × Nat) Bool × List (Nat × Nat)) e =>
          let dir := acc.1.getD e false
          (edgeRel.getD e []).foldl (fun (acc : Std.HashMap (Nat × Nat) Bool × List (Nat × Nat)) p =>
            if (!acc.1.contains p.1) = true then
              (acc.1.insert p.1 (xor dir p.2), p.1 :: acc.2)
            else acc) acc) (r1.1, r1.2)).1.size
        by_cases hgt1 : r1.2.length > nf.length
        · have := h1.2.2.2.2.2.2 hgt1; have := h2.2.2.2.2.2.1; omega
        · have hgt2 : (fr.foldl (fun (acc : Std.HashMap (Nat × Nat) Bool × List (Nat × Nat)) e =>
            let dir := acc.1.getD e false
            (edgeRel.getD e []).foldl (fun (acc : Std.HashMap (Nat × Nat) Bool × List (Nat × Nat)) p =>
              if (!acc.1.contains p.1) = true then
                (acc.1.insert p.1 (xor dir p.2), p.1 :: acc.2)
              else acc) acc) (r1.1, r1.2)).2.length > r1.2.length := by omega
          have := h2.2.2.2.2.2.2 hgt2; have := h1.2.2.2.2.2.1; omega
  -- Loop invariant over k rounds
  have hrounds : ∀ (k : Nat) (ed : Std.HashMap (Nat × Nat) Bool) (fr : List (Nat × Nat)),
      (∀ (e' : Nat × Nat) (b : Bool), ed[e']? = some b → e' ∈ allEdges ∧ b = xor flip (G.trueDir e')) →
      (∀ e ∈ fr, e ∈ ed) →
      (∀ e ∈ ed, e ∉ fr → ∀ p ∈ edgeRel.getD e [], p.1 ∈ ed) →
      (fr = [] ∨ k + 1 ≤ ed.size) →
      ∀ (n : Nat),
      let fin := (List.range n).foldl (fun st _ => edgeDirRound edgeRel st) (ed, fr)
      (∀ (e' : Nat × Nat) (b : Bool), fin.1[e']? = some b → e' ∈ allEdges ∧ b = xor flip (G.trueDir e')) ∧
      (∀ (e' : Nat × Nat) (b : Bool), ed[e']? = some b → fin.1[e']? = some b) ∧
      (∀ e ∈ fin.2, e ∈ fin.1) ∧
      (∀ e ∈ fin.1, e ∉ fin.2 → ∀ p ∈ edgeRel.getD e [], p.1 ∈ fin.1) ∧
      (fin.2 = [] ∨ k + n + 1 ≤ fin.1.size) := by
    intro k ed fr hsound hfr hclosed hgrow n
    induction n generalizing k ed fr with
    | zero => exact ⟨hsound, fun _ _ h => h, hfr, hclosed, hgrow⟩
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hprev := ih k ed fr hsound hfr hclosed hgrow
      set st := (List.range n).foldl (fun st _ => edgeDirRound edgeRel st) (ed, fr)
      dsimp only [edgeDirRound]
      by_cases hemp : st.2.isEmpty = true
      · have hnil : st.2 = [] := List.isEmpty_iff.mp hemp
        simp only [hemp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact ⟨hprev.1, hprev.2.1, hprev.2.2.1, hprev.2.2.2.1, Or.inl hnil⟩
      · have hnt : (!st.2.isEmpty) = true := by
          cases hc : st.2.isEmpty
          · rfl
          · exact absurd hc hemp
        simp only [hnt, ↓reduceIte]
        have hstep := houter st.2 st.1 [] hprev.1 hprev.2.2.1 (fun _ h => absurd h (by simp))
        refine ⟨hstep.1, fun e' b hb => hstep.2.1 e' b (hprev.2.1 e' b hb), hstep.2.2.2.1, ?_, ?_⟩
        · intro e he hnotfr p hp
          by_cases hm0 : e ∈ st.1
          · by_cases hfr0 : e ∈ st.2
            · exact hstep.2.2.1 e hfr0 p hp
            · have hp0 := hprev.2.2.2.1 e hm0 hfr0 p hp
              obtain ⟨bp, hbp⟩ := Option.isSome_iff_exists.mp ((Std.HashMap.mem_iff_isSome_getElem? (m := st.1)).mp hp0)
              exact Std.HashMap.mem_iff_isSome_getElem?.mpr (by rw [hstep.2.1 _ _ hbp]; rfl)
          · exact absurd (hstep.2.2.2.2.1 e he hm0) hnotfr
        · rcases hprev.2.2.2.2 with hnil | hsz
          · rw [hnil] at hemp; exact absurd rfl hemp
          · set next := st.2.foldl (fun (acc : Std.HashMap (Nat × Nat) Bool × List (Nat × Nat)) e =>
              let dir := acc.1.getD e false
              (edgeRel.getD e []).foldl (fun (acc : Std.HashMap (Nat × Nat) Bool × List (Nat × Nat)) p =>
                if (!acc.1.contains p.1) = true then
                  (acc.1.insert p.1 (xor dir p.2), p.1 :: acc.2)
                else acc) acc) (st.1, [])
            by_cases hnil' : next.2 = []
            · exact Or.inl hnil'
            · right
              have hgt : next.2.length > ([] : List (Nat × Nat)).length := by
                cases hc : next.2 with
                | nil => exact absurd hc hnil'
                | cons _ _ => simp
              have hsz' := hstep.2.2.2.2.2.2 hgt
              omega
  -- Apply hrounds with k = 0, n = allEdges.length
  have hinit_sound : ∀ e' b, ((∅ : Std.HashMap (Nat × Nat) Bool).insert startEdge false)[e']? = some b →
      e' ∈ allEdges ∧ b = xor flip (G.trueDir e') := by
    intro e' b hb
    rw [Std.HashMap.getElem?_insert] at hb
    split at hb
    · rename_i heq
      simp only [beq_iff_eq] at heq; subst heq
      simp only [Option.some.injEq] at hb; subst hb
      exact ⟨hstart, by dsimp only [flip]; cases G.trueDir startEdge <;> rfl⟩
    · simp at hb
  have hinit_fr : ∀ e ∈ [startEdge], e ∈ (∅ : Std.HashMap (Nat × Nat) Bool).insert startEdge false := by
    intro e he
    simp only [List.mem_singleton] at he; subst he
    rw [Std.HashMap.mem_insert]; exact Or.inl (by simp)
  have hinit_closed : ∀ e ∈ (∅ : Std.HashMap (Nat × Nat) Bool).insert startEdge false,
      e ∉ [startEdge] → ∀ p ∈ edgeRel.getD e [], p.1 ∈ (∅ : Std.HashMap (Nat × Nat) Bool).insert startEdge false := by
    intro e he hnot
    rw [Std.HashMap.mem_insert] at he
    rcases he with heq | hmem
    · have : e = startEdge := (beq_iff_eq.mp heq).symm
      subst this; exact absurd List.mem_cons_self hnot
    · simp at hmem
  have hinit_grow : [startEdge] = [] ∨ 0 + 1 ≤ ((∅ : Std.HashMap (Nat × Nat) Bool).insert startEdge false).size := by
    right
    rw [Std.HashMap.size_insert]
    simp
  have hfin := hrounds 0 _ _ hinit_sound hinit_fr hinit_closed hinit_grow allEdges.length
  set fin := (List.range allEdges.length).foldl (fun st _ => edgeDirRound edgeRel st)
    ((∅ : Std.HashMap (Nat × Nat) Bool).insert startEdge false, [startEdge])
  have hfin_sz_le : fin.1.size ≤ allEdges.length := by
    rw [← Std.HashMap.length_keys]
    apply nodup_length_le_of_subset fin.1.keys allEdges
      (Std.HashMap.distinct_keys.imp (by intro a b h heq; subst heq; simp at h))
    intro e he
    rw [Std.HashMap.mem_keys] at he
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp ((Std.HashMap.mem_iff_isSome_getElem? (m := fin.1)).mp he)
    exact (hfin.1 e b hb).1
  have hfr_nil : fin.2 = [] := by
    rcases hfin.2.2.2.2 with hnil | hsz
    · exact hnil
    · omega
  have hfin_closed : ∀ e ∈ fin.1, ∀ p ∈ edgeRel.getD e [], p.1 ∈ fin.1 := by
    intro e he p hp
    exact hfin.2.2.2.1 e he (by rw [hfr_nil]; simp) p hp
  have hstart_in_fin : startEdge ∈ fin.1 := by
    have h0 : ((∅ : Std.HashMap (Nat × Nat) Bool).insert startEdge false)[startEdge]? = some false := by
      rw [Std.HashMap.getElem?_insert]; simp
    exact Std.HashMap.mem_iff_isSome_getElem?.mpr (by rw [hfin.2.1 _ _ h0]; rfl)
  -- By connectivity, every e ∈ allEdges is in fin.1
  have hall_in_fin : ∀ e ∈ allEdges, e ∈ fin.1 := by
    intro e he
    have hreach : EdgeReach G startEdge e :=
      grid_edge_connected G startEdge e ((hall startEdge).mp hstart).1 ((hall startEdge).mp hstart).2
        ((hall e).mp he).1 ((hall e).mp he).2
    have hprop : ∀ {e1 e2}, EdgeReach G e1 e2 → e1 ∈ fin.1 → e2 ∈ fin.1 := by
      intro e1 e2 hr
      induction hr with
      | refl _ => intro h; exact h
      | step huv huw hvw he1 he2 _ ih =>
        intro h1
        apply ih
        obtain ⟨b, hb⟩ := her_comp _ _ _ huv huw hvw
        rw [← he1, ← he2] at hb
        exact hfin_closed _ h1 _ hb
    exact hprop hreach hstart_in_fin
  dsimp only
  intro e he
  have hmem := hall_in_fin e he
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp ((Std.HashMap.mem_iff_isSome_getElem? (m := fin.1)).mp hmem)
  rw [Std.HashMap.getD_eq_getD_getElem?, hb]
  exact (hfin.1 e b hb).2

private def buildDirAdj (nodes : List Nat) (allEdges : List (Nat × Nat))
    (edgeDir : Std.HashMap (Nat × Nat) Bool) :
    Std.HashMap Nat (List Nat) × Std.HashMap Nat (List Nat) :=
  let init := nodes.foldl
    (fun (st : Std.HashMap Nat (List Nat) × Std.HashMap Nat (List Nat)) u =>
      (st.1.insert u [], st.2.insert u [])) (∅, ∅)
  allEdges.foldl (fun (st : Std.HashMap Nat (List Nat) × Std.HashMap Nat (List Nat)) e =>
    if edgeDir.getD e false = true then
      let d1 := st.2.insert e.1 (e.2 :: st.2.getD e.1 [])
      let d1 := d1.insert e.2 (e.1 :: d1.getD e.2 [])
      (st.1, d1)
    else
      let d0 := st.1.insert e.1 (e.2 :: st.1.getD e.1 [])
      let d0 := d0.insert e.2 (e.1 :: d0.getD e.2 [])
      (d0, st.2)) init

private lemma buildDirAdj_spec (nodes : List Nat) (allEdges : List (Nat × Nat))
    (edgeDir : Std.HashMap (Nat × Nat) Bool)
    (hsub : ∀ e ∈ allEdges, e.1 ∈ nodes ∧ e.2 ∈ nodes ∧ e.1 ≠ e.2) :
    let d := buildDirAdj nodes allEdges edgeDir
    (∀ u, u ∈ d.1 ↔ u ∈ nodes) ∧
    (∀ u, u ∈ d.2 ↔ u ∈ nodes) ∧
    (∀ u v, v ∈ d.1.getD u [] ↔ ∃ e ∈ allEdges, edgeDir.getD e false = false ∧ ((e.1 = u ∧ e.2 = v) ∨ (e.1 = v ∧ e.2 = u))) ∧
    (∀ u v, v ∈ d.2.getD u [] ↔ ∃ e ∈ allEdges, edgeDir.getD e false = true ∧ ((e.1 = u ∧ e.2 = v) ∨ (e.1 = v ∧ e.2 = u))) := by
  have hinit : ∀ (ns : List Nat) (a0 b0 : Std.HashMap Nat (List Nat)),
      let r := ns.foldl (fun (st : Std.HashMap Nat (List Nat) × Std.HashMap Nat (List Nat)) u =>
        (st.1.insert u [], st.2.insert u [])) (a0, b0)
      (∀ u, u ∈ r.1 ↔ u ∈ a0 ∨ u ∈ ns) ∧
      (∀ u, u ∈ r.2 ↔ u ∈ b0 ∨ u ∈ ns) ∧
      (∀ u v, v ∈ r.1.getD u [] ↔ u ∉ ns ∧ v ∈ a0.getD u []) ∧
      (∀ u v, v ∈ r.2.getD u [] ↔ u ∉ ns ∧ v ∈ b0.getD u []) := by
    intro ns
    induction ns with
    | nil => intro a0 b0; simp
    | cons x xs ih =>
      intro a0 b0
      simp only [List.foldl_cons, List.mem_cons]
      have hr := ih (a0.insert x []) (b0.insert x [])
      refine ⟨fun u => ?_, fun u => ?_, fun u v => ?_, fun u v => ?_⟩
      · rw [hr.1 u]; by_cases hxu : x = u
        · subst hxu; simp [Std.HashMap.mem_insert]
        · simp [hxu, Ne.symm hxu, Std.HashMap.mem_insert]
      · rw [hr.2.1 u]; by_cases hxu : x = u
        · subst hxu; simp [Std.HashMap.mem_insert]
        · simp [hxu, Ne.symm hxu, Std.HashMap.mem_insert]
      · rw [hr.2.2.1 u v, Std.HashMap.getD_insert]
        by_cases hxu : x = u
        · subst hxu; simp
        · simp [hxu, Ne.symm hxu]
      · rw [hr.2.2.2 u v, Std.HashMap.getD_insert]
        by_cases hxu : x = u
        · subst hxu; simp
        · simp [hxu, Ne.symm hxu]
  have hstep_ins : ∀ (m : Std.HashMap Nat (List Nat)) (a b : Nat), a ≠ b →
      let m1 := m.insert a (b :: m.getD a [])
      let m2 := m1.insert b (a :: m1.getD b [])
      (∀ u, u ∈ m2 ↔ u ∈ m ∨ u = a ∨ u = b) ∧
      (∀ u v, v ∈ m2.getD u [] ↔ v ∈ m.getD u [] ∨ (a = u ∧ b = v) ∨ (b = u ∧ a = v)) := by
    intro m a b hab
    refine ⟨fun u => ?_, fun u v => ?_⟩
    · by_cases hbu : b = u
      · subst hbu; simp [Std.HashMap.mem_insert]
      · by_cases hau : a = u
        · subst hau; simp [hbu, Std.HashMap.mem_insert]
        · simp [hbu, hau, Ne.symm hbu, Ne.symm hau, Std.HashMap.mem_insert]
    · simp only [Std.HashMap.getD_insert]
      by_cases hbu : b = u
      · subst hbu
        have hba : (a == b) = false := by simp [hab]
        simp only [beq_self_eq_true, ↓reduceIte, hba, Bool.false_eq_true, List.mem_cons]
        constructor
        · rintro (rfl | hv)
          · exact Or.inr (Or.inr ⟨by trivial, rfl⟩)
          · exact Or.inl hv
        · rintro (hv | ⟨rfl, _⟩ | ⟨_, rfl⟩)
          · exact Or.inr hv
          · exact absurd rfl hab
          · exact Or.inl rfl
      · by_cases hau : a = u
        · subst hau
          simp only [beq_iff_eq, hbu, ↓reduceIte, beq_self_eq_true, List.mem_cons]
          constructor
          · rintro (rfl | hv)
            · exact Or.inr (Or.inl ⟨by trivial, rfl⟩)
            · exact Or.inl hv
          · rintro (hv | ⟨_, rfl⟩ | ⟨hba, _⟩)
            · exact Or.inr hv
            · exact Or.inl rfl
            · exact False.elim hba
        · simp only [beq_iff_eq, hbu, hau, ↓reduceIte]
          constructor
          · exact Or.inl
          · rintro (hv | ⟨hf, _⟩ | ⟨hf, _⟩)
            · exact hv
            · exact False.elim hf
            · exact False.elim hf
  have hedges : ∀ (es : List (Nat × Nat)) (hes : ∀ e ∈ es, e.1 ∈ nodes ∧ e.2 ∈ nodes ∧ e.1 ≠ e.2)
      (a0 b0 : Std.HashMap Nat (List Nat))
      (ha0 : ∀ u, u ∈ a0 ↔ u ∈ nodes) (hb0 : ∀ u, u ∈ b0 ↔ u ∈ nodes),
      let r := es.foldl (fun (st : Std.HashMap Nat (List Nat) × Std.HashMap Nat (List Nat)) e =>
        if edgeDir.getD e false = true then
          let d1 := st.2.insert e.1 (e.2 :: st.2.getD e.1 [])
          let d1 := d1.insert e.2 (e.1 :: d1.getD e.2 [])
          (st.1, d1)
        else
          let d0 := st.1.insert e.1 (e.2 :: st.1.getD e.1 [])
          let d0 := d0.insert e.2 (e.1 :: d0.getD e.2 [])
          (d0, st.2)) (a0, b0)
      (∀ u, u ∈ r.1 ↔ u ∈ nodes) ∧
      (∀ u, u ∈ r.2 ↔ u ∈ nodes) ∧
      (∀ u v, v ∈ r.1.getD u [] ↔ v ∈ a0.getD u [] ∨ ∃ e ∈ es, edgeDir.getD e false = false ∧ ((e.1 = u ∧ e.2 = v) ∨ (e.1 = v ∧ e.2 = u))) ∧
      (∀ u v, v ∈ r.2.getD u [] ↔ v ∈ b0.getD u [] ∨ ∃ e ∈ es, edgeDir.getD e false = true ∧ ((e.1 = u ∧ e.2 = v) ∨ (e.1 = v ∧ e.2 = u))) := by
    intro es
    induction es with
    | nil => intro _ a0 b0 ha0 hb0; exact ⟨ha0, hb0, fun _ _ => by simp, fun _ _ => by simp⟩
    | cons e es ih =>
      intro hes a0 b0 ha0 hb0
      simp only [List.foldl_cons, List.mem_cons]
      have he := hes e List.mem_cons_self
      have hes' : ∀ e' ∈ es, e'.1 ∈ nodes ∧ e'.2 ∈ nodes ∧ e'.1 ≠ e'.2 :=
        fun e' he' => hes e' (List.mem_cons_of_mem e he')
      by_cases hdir : edgeDir.getD e false = true
      · simp only [hdir, ↓reduceIte]
        have hins := hstep_ins b0 e.1 e.2 he.2.2
        have hb1 : ∀ u, u ∈ (b0.insert e.1 (e.2 :: b0.getD e.1 [])).insert e.2 (e.1 :: (b0.insert e.1 (e.2 :: b0.getD e.1 [])).getD e.2 []) ↔ u ∈ nodes := by
          intro u; rw [hins.1 u, hb0 u]
          constructor
          · rintro (hu | rfl | rfl); exact hu; exact he.1; exact he.2.1
          · exact Or.inl
        have hr := ih hes' a0 _ ha0 hb1
        refine ⟨hr.1, hr.2.1, fun u v => ?_, fun u v => ?_⟩
        · rw [hr.2.2.1 u v]
          constructor
          · rintro (hv | ⟨e', he', hf, hpair⟩)
            · exact Or.inl hv
            · exact Or.inr ⟨e', Or.inr he', hf, hpair⟩
          · rintro (hv | ⟨e', rfl | he', hf, hpair⟩)
            · exact Or.inl hv
            · rw [hdir] at hf; exact absurd hf (by decide)
            · exact Or.inr ⟨e', he', hf, hpair⟩
        · rw [hr.2.2.2 u v, hins.2 u v]
          constructor
          · rintro ((hv | hpair | hpair) | ⟨e', he', ht, hpair⟩)
            · exact Or.inl hv
            · exact Or.inr ⟨e, Or.inl rfl, hdir, Or.inl hpair⟩
            · exact Or.inr ⟨e, Or.inl rfl, hdir, Or.inr ⟨hpair.2, hpair.1⟩⟩
            · exact Or.inr ⟨e', Or.inr he', ht, hpair⟩
          · rintro (hv | ⟨e', rfl | he', ht, hpair⟩)
            · exact Or.inl (Or.inl hv)
            · rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl (Or.inr (Or.inl ⟨h1, h2⟩))
              · exact Or.inl (Or.inr (Or.inr ⟨h2, h1⟩))
            · exact Or.inr ⟨e', he', ht, hpair⟩
      · have hdirf : edgeDir.getD e false = false := by cases hc : edgeDir.getD e false <;> simp_all
        simp only [hdirf, Bool.false_eq_true, ↓reduceIte]
        have hins := hstep_ins a0 e.1 e.2 he.2.2
        have ha1 : ∀ u, u ∈ (a0.insert e.1 (e.2 :: a0.getD e.1 [])).insert e.2 (e.1 :: (a0.insert e.1 (e.2 :: a0.getD e.1 [])).getD e.2 []) ↔ u ∈ nodes := by
          intro u; rw [hins.1 u, ha0 u]
          constructor
          · rintro (hu | rfl | rfl); exact hu; exact he.1; exact he.2.1
          · exact Or.inl
        have hr := ih hes' _ b0 ha1 hb0
        refine ⟨hr.1, hr.2.1, fun u v => ?_, fun u v => ?_⟩
        · rw [hr.2.2.1 u v, hins.2 u v]
          constructor
          · rintro ((hv | hpair | hpair) | ⟨e', he', hf, hpair⟩)
            · exact Or.inl hv
            · exact Or.inr ⟨e, Or.inl rfl, hdirf, Or.inl hpair⟩
            · exact Or.inr ⟨e, Or.inl rfl, hdirf, Or.inr ⟨hpair.2, hpair.1⟩⟩
            · exact Or.inr ⟨e', Or.inr he', hf, hpair⟩
          · rintro (hv | ⟨e', rfl | he', hf, hpair⟩)
            · exact Or.inl (Or.inl hv)
            · rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl (Or.inr (Or.inl ⟨h1, h2⟩))
              · exact Or.inl (Or.inr (Or.inr ⟨h2, h1⟩))
            · exact Or.inr ⟨e', he', hf, hpair⟩
        · rw [hr.2.2.2 u v]
          constructor
          · rintro (hv | ⟨e', he', ht, hpair⟩)
            · exact Or.inl hv
            · exact Or.inr ⟨e', Or.inr he', ht, hpair⟩
          · rintro (hv | ⟨e', rfl | he', ht, hpair⟩)
            · exact Or.inl hv
            · rw [hdirf] at ht; exact absurd ht (by decide)
            · exact Or.inr ⟨e', he', ht, hpair⟩
  unfold buildDirAdj
  have hi := hinit nodes ∅ ∅
  have he := hedges allEdges hsub _ _ (fun u => by simpa using hi.1 u) (fun u => by simpa using hi.2.1 u)
  refine ⟨he.1, he.2.1, fun u v => ?_, fun u v => ?_⟩
  · rw [he.2.2.1 u v, hi.2.2.1 u v]; simp
  · rw [he.2.2.2 u v, hi.2.2.2 u v]; simp

private lemma nodup_length_le_one_of_subsingleton (l : List Nat) (t : Nat)
    (hnd : l.Nodup) (hsub : ∀ v ∈ l, v = t) : l.length ≤ 1 := by
  cases l with
  | nil => simp
  | cons a rest =>
    cases rest with
    | nil => simp
    | cons b _ =>
      exfalso
      have ha : a = t := hsub a List.mem_cons_self
      have hb : b = t := hsub b (List.mem_cons_of_mem a List.mem_cons_self)
      have hnd' := List.nodup_cons.mp hnd
      exact hnd'.1 (by rw [ha, ← hb]; exact List.mem_cons_self)

private lemma dualEdges_nodup (xs : List (Nat × List Nat)) :
    ∀ u, ((xs.foldl dualEdgesStep ∅).getD u []).Nodup := by
  have hinner : ∀ (a : Nat) (cs : List Nat) (m0 : Std.HashMap Nat (List Nat)),
      (∀ u, (m0.getD u []).Nodup) →
      ∀ u, ((cs.foldl (fun m c =>
        let aNbrs := m.getD a []
        let m := if (!aNbrs.contains c) = true then m.insert a (c :: aNbrs) else m
        let cNbrs := m.getD c []
        if (!cNbrs.contains a) = true then m.insert c (a :: cNbrs) else m) m0).getD u []).Nodup := by
    intro a cs
    induction cs with
    | nil => intro m0 hm0 u; exact hm0 u
    | cons c cs ih =>
      intro m0 hm0
      simp only [List.foldl_cons]
      apply ih
      have hm1 : ∀ u, ((if (!(m0.getD a []).contains c) = true then m0.insert a (c :: m0.getD a []) else m0).getD u []).Nodup := by
        intro u
        by_cases hc : c ∈ m0.getD a []
        · have hf : (!(m0.getD a []).contains c) = false := by simp [hc]
          simp only [hf, Bool.false_eq_true, ↓reduceIte]; exact hm0 u
        · have ht : (!(m0.getD a []).contains c) = true := by simp [hc]
          simp only [ht, ↓reduceIte, Std.HashMap.getD_insert]
          by_cases hau : a = u
          · subst hau; simp only [beq_self_eq_true, ↓reduceIte, List.nodup_cons]; exact ⟨hc, hm0 a⟩
          · simp only [beq_iff_eq, hau, ↓reduceIte]; exact hm0 u
      set m1 := if (!(m0.getD a []).contains c) = true then m0.insert a (c :: m0.getD a []) else m0
      intro u
      by_cases ha : a ∈ m1.getD c []
      · have hf : (!(m1.getD c []).contains a) = false := by simp [ha]
        simp only [hf, Bool.false_eq_true, ↓reduceIte]; exact hm1 u
      · have ht : (!(m1.getD c []).contains a) = true := by simp [ha]
        simp only [ht, ↓reduceIte, Std.HashMap.getD_insert]
        by_cases hcu : c = u
        · subst hcu; simp only [beq_self_eq_true, ↓reduceIte, List.nodup_cons]; exact ⟨ha, hm1 c⟩
        · simp only [beq_iff_eq, hcu, ↓reduceIte]; exact hm1 u
  have hgen : ∀ (ys : List (Nat × List Nat)) (m0 : Std.HashMap Nat (List Nat)),
      (∀ u, (m0.getD u []).Nodup) →
      ∀ u, ((ys.foldl dualEdgesStep m0).getD u []).Nodup := by
    intro ys
    induction ys with
    | nil => intro m0 hm0 u; exact hm0 u
    | cons p ys ih =>
      intro m0 hm0
      simp only [List.foldl_cons]
      apply ih
      dsimp only [dualEdgesStep]
      apply hinner
      intro u
      by_cases hc : (!m0.contains p.1) = true
      · simp only [hc, ↓reduceIte, Std.HashMap.getD_insert]
        by_cases hpu : p.1 = u
        · subst hpu; simp
        · simp only [beq_iff_eq, hpu, ↓reduceIte]; exact hm0 u
      · simp only [hc]; exact hm0 u
  exact hgen xs ∅ (fun u => by simp)

private lemma buildAllEdges_nodup (dualEdges : Std.HashMap Nat (List Nat))
    (hnd : ∀ u, (dualEdges.getD u []).Nodup) :
    (buildAllEdges dualEdges).Nodup := by
  have hinner : ∀ (u : Nat) (vs : List Nat) (acc : List (Nat × Nat)),
      vs.Nodup → acc.Nodup → (∀ v ∈ vs, (u, v) ∉ acc) →
      (vs.foldl (fun acc v => if u < v then (u, v) :: acc else acc) acc).Nodup ∧
      ∀ e ∈ vs.foldl (fun acc v => if u < v then (u, v) :: acc else acc) acc, e ∈ acc ∨ e.1 = u := by
    intro u vs
    induction vs with
    | nil => intro acc _ hacc _; exact ⟨hacc, fun _ h => Or.inl h⟩
    | cons v vs ih =>
      intro acc hvs hacc hnot_acc
      simp only [List.foldl_cons]
      have hvs' := List.nodup_cons.mp hvs
      by_cases hlt : u < v
      · simp only [hlt, ↓reduceIte]
        have hnot : (u, v) ∉ acc := hnot_acc v List.mem_cons_self
        have hnot_next : ∀ w ∈ vs, (u, w) ∉ (u, v) :: acc := by
          intro w hw hmem
          rcases List.mem_cons.mp hmem with heq | hmem
          · cases heq; exact hvs'.1 hw
          · exact hnot_acc w (List.mem_cons_of_mem v hw) hmem
        have hih := ih ((u, v) :: acc) hvs'.2 (List.nodup_cons.mpr ⟨hnot, hacc⟩) hnot_next
        exact ⟨hih.1, fun e he => by
          rcases hih.2 e he with h | h
          · rcases List.mem_cons.mp h with rfl | h
            · exact Or.inr rfl
            · exact Or.inl h
          · exact Or.inr h⟩
      · simp only [hlt, ↓reduceIte]
        exact ih acc hvs'.2 hacc (fun w hw => hnot_acc w (List.mem_cons_of_mem v hw))
  have houter : ∀ (ps : List (Nat × List Nat)) (acc : List (Nat × Nat)),
      (ps.map Prod.fst).Nodup → (∀ p ∈ ps, p.2.Nodup) → acc.Nodup →
      (∀ p ∈ ps, ∀ e ∈ acc, e.1 ≠ p.1) →
      (ps.foldl (fun acc p => p.2.foldl (fun acc v => if p.1 < v then (p.1, v) :: acc else acc) acc) acc).Nodup := by
    intro ps
    induction ps with
    | nil => intro acc _ _ hacc _; exact hacc
    | cons p ps ih =>
      intro acc hkeys hvals hacc hdisj
      simp only [List.foldl_cons]
      simp only [List.map_cons, List.nodup_cons] at hkeys
      have h1 := hinner p.1 p.2 acc (hvals p List.mem_cons_self) hacc (fun v _ hmem =>
        hdisj p List.mem_cons_self (p.1, v) hmem rfl)
      apply ih _ hkeys.2 (fun q hq => hvals q (List.mem_cons_of_mem p hq)) h1.1
      intro q hq e he heq
      rcases h1.2 e he with hacc_e | he1
      · exact hdisj q (List.mem_cons_of_mem p hq) e hacc_e heq
      · exact hkeys.1 (List.mem_map.mpr ⟨q, hq, by rw [← heq, he1]⟩)
  unfold buildAllEdges
  apply houter dualEdges.toList []
  · rw [List.Nodup, List.pairwise_map]
    exact Std.HashMap.distinct_keys_toList.imp (fun {a b} h hab => by simp [hab] at h)
  · intro p hp
    rw [Std.HashMap.mem_toList_iff_getElem?_eq_some] at hp
    have hget : dualEdges.getD p.1 [] = p.2 := by
      rw [Std.HashMap.getD_eq_getD_getElem?, hp]; rfl
    rw [← hget]
    exact hnd p.1
  · exact List.nodup_nil
  · intro _ _ _ h; exact absurd h (by simp)

private lemma buildDirAdj_nodup (nodes : List Nat) (allEdges : List (Nat × Nat))
    (edgeDir : Std.HashMap (Nat × Nat) Bool)
    (hnd : allEdges.Nodup) (hlt : ∀ e ∈ allEdges, e.1 < e.2) :
    let d := buildDirAdj nodes allEdges edgeDir
    (∀ u, (d.1.getD u []).Nodup) ∧ (∀ u, (d.2.getD u []).Nodup) := by
  have hinit_nd : ∀ (ns : List Nat) (a0 b0 : Std.HashMap Nat (List Nat)),
      (∀ u, (a0.getD u []).Nodup) → (∀ u, (b0.getD u []).Nodup) →
      (∀ u, (a0.getD u []) = []) → (∀ u, (b0.getD u []) = []) →
      let r := ns.foldl (fun (st : Std.HashMap Nat (List Nat) × Std.HashMap Nat (List Nat)) u =>
        (st.1.insert u [], st.2.insert u [])) (a0, b0)
      (∀ u, r.1.getD u [] = []) ∧ (∀ u, r.2.getD u [] = []) := by
    intro ns
    induction ns with
    | nil => intro a0 b0 _ _ ha hb; exact ⟨ha, hb⟩
    | cons x xs ih =>
      intro a0 b0 _ _ ha hb
      simp only [List.foldl_cons]
      apply ih (a0.insert x []) (b0.insert x [])
      · intro u; rw [Std.HashMap.getD_insert]; split_ifs <;> simp [ha u]
      · intro u; rw [Std.HashMap.getD_insert]; split_ifs <;> simp [hb u]
      · intro u; rw [Std.HashMap.getD_insert]; split_ifs <;> simp [ha u]
      · intro u; rw [Std.HashMap.getD_insert]; split_ifs <;> simp [hb u]
  have hstep_nd : ∀ (m : Std.HashMap Nat (List Nat)) (a b : Nat),
      a ≠ b → (∀ u, (m.getD u []).Nodup) → b ∉ m.getD a [] → a ∉ m.getD b [] →
      let m1 := m.insert a (b :: m.getD a [])
      let m2 := m1.insert b (a :: m1.getD b [])
      ∀ u, (m2.getD u []).Nodup := by
    intro m a b hab hnd_m hba_not hab_not
    dsimp only
    intro u
    rw [Std.HashMap.getD_insert]
    by_cases hbu : b = u
    · subst hbu
      simp only [beq_self_eq_true, ↓reduceIte, List.nodup_cons, Std.HashMap.getD_insert]
      have hne : (a == b) = false := by simp [hab]
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hab_not, hnd_m b⟩
    · simp only [beq_iff_eq, hbu, ↓reduceIte, Std.HashMap.getD_insert]
      by_cases hau : a = u
      · subst hau
        simp only [↓reduceIte, List.nodup_cons]
        exact ⟨hba_not, hnd_m a⟩
      · simp only [hau, ↓reduceIte]
        exact hnd_m u
  have hedges_nd : ∀ (es : List (Nat × Nat)),
      es.Nodup → (∀ e ∈ es, e.1 < e.2) →
      ∀ (a0 b0 : Std.HashMap Nat (List Nat)),
      (∀ u, (a0.getD u []).Nodup) → (∀ u, (b0.getD u []).Nodup) →
      (∀ e ∈ es, e.2 ∉ a0.getD e.1 [] ∧ e.1 ∉ a0.getD e.2 []) →
      (∀ e ∈ es, e.2 ∉ b0.getD e.1 [] ∧ e.1 ∉ b0.getD e.2 []) →
      let r := es.foldl (fun (st : Std.HashMap Nat (List Nat) × Std.HashMap Nat (List Nat)) e =>
        if edgeDir.getD e false = true then
          let d1 := st.2.insert e.1 (e.2 :: st.2.getD e.1 [])
          let d1 := d1.insert e.2 (e.1 :: d1.getD e.2 [])
          (st.1, d1)
        else
          let d0 := st.1.insert e.1 (e.2 :: st.1.getD e.1 [])
          let d0 := d0.insert e.2 (e.1 :: d0.getD e.2 [])
          (d0, st.2)) (a0, b0)
      (∀ u, (r.1.getD u []).Nodup) ∧ (∀ u, (r.2.getD u []).Nodup) := by
    intro es
    induction es with
    | nil => intro _ _ a0 b0 ha hb _ _; exact ⟨ha, hb⟩
    | cons e es ih =>
      intro hes hlt_es a0 b0 ha hb hnot_a hnot_b
      simp only [List.foldl_cons]
      have hes' := List.nodup_cons.mp hes
      have he_lt := hlt_es e List.mem_cons_self
      have hlt_es' : ∀ e' ∈ es, e'.1 < e'.2 := fun e' he' => hlt_es e' (List.mem_cons_of_mem e he')
      have hne_e : e.1 ≠ e.2 := by omega
      have hmem_upd : ∀ (m : Std.HashMap Nat (List Nat)) (e' : Nat × Nat),
          e' ∈ es → e'.2 ∉ m.getD e'.1 [] → e'.1 ∉ m.getD e'.2 [] →
          let m1 := m.insert e.1 (e.2 :: m.getD e.1 [])
          let m2 := m1.insert e.2 (e.1 :: m1.getD e.2 [])
          e'.2 ∉ m2.getD e'.1 [] ∧ e'.1 ∉ m2.getD e'.2 [] := by
        intro m e' he' h1 h2
        have he'_lt := hlt_es' e' he'
        have hne_pair : e' ≠ e := fun heq => hes'.1 (heq ▸ he')
        have hmem_m2 : ∀ u v, v ∈ ((m.insert e.1 (e.2 :: m.getD e.1 [])).insert e.2 (e.1 :: (m.insert e.1 (e.2 :: m.getD e.1 [])).getD e.2 [])).getD u [] →
            v ∈ m.getD u [] ∨ (e.1 = u ∧ e.2 = v) ∨ (e.2 = u ∧ e.1 = v) := by
          intro u v hv
          rw [Std.HashMap.getD_insert] at hv
          by_cases h2u : e.2 = u
          · subst h2u
            simp only [beq_self_eq_true, ↓reduceIte, List.mem_cons, Std.HashMap.getD_insert] at hv
            have h12 : (e.1 == e.2) = false := by simp [hne_e]
            simp only [h12, Bool.false_eq_true, ↓reduceIte] at hv
            rcases hv with rfl | hv
            · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
            · exact Or.inl hv
          · simp only [beq_iff_eq, h2u, ↓reduceIte, Std.HashMap.getD_insert] at hv
            by_cases h1u : e.1 = u
            · subst h1u
              simp only [↓reduceIte, List.mem_cons] at hv
              rcases hv with rfl | hv
              · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
              · exact Or.inl hv
            · simp only [h1u, ↓reduceIte] at hv
              exact Or.inl hv
        constructor
        · intro hv
          rcases hmem_m2 e'.1 e'.2 hv with h | ⟨h1', h2'⟩ | ⟨h1', h2'⟩
          · exact h1 h
          · exact hne_pair (Prod.ext h1'.symm h2'.symm)
          · omega
        · intro hv
          rcases hmem_m2 e'.2 e'.1 hv with h | ⟨h1', h2'⟩ | ⟨h1', h2'⟩
          · exact h2 h
          · omega
          · exact hne_pair (Prod.ext h2'.symm h1'.symm)
      by_cases hdir : edgeDir.getD e false = true
      · simp only [hdir]
        apply ih hes'.2 hlt_es' a0 _ ha (hstep_nd b0 e.1 e.2 hne_e hb (hnot_b e List.mem_cons_self).1 (hnot_b e List.mem_cons_self).2)
        · intro e' he'; exact hnot_a e' (List.mem_cons_of_mem e he')
        · intro e' he'; exact hmem_upd b0 e' he' (hnot_b e' (List.mem_cons_of_mem e he')).1 (hnot_b e' (List.mem_cons_of_mem e he')).2
      · simp only [hdir]
        apply ih hes'.2 hlt_es' _ b0 (hstep_nd a0 e.1 e.2 hne_e ha (hnot_a e List.mem_cons_self).1 (hnot_a e List.mem_cons_self).2) hb
        · intro e' he'; exact hmem_upd a0 e' he' (hnot_a e' (List.mem_cons_of_mem e he')).1 (hnot_a e' (List.mem_cons_of_mem e he')).2
        · intro e' he'; exact hnot_b e' (List.mem_cons_of_mem e he')
  unfold buildDirAdj
  have hi := hinit_nd nodes ∅ ∅ (fun _ => by simp) (fun _ => by simp) (fun _ => by simp) (fun _ => by simp)
  exact hedges_nd allEdges hnd hlt _ _ (fun u => by rw [hi.1 u]; exact List.nodup_nil)
    (fun u => by rw [hi.2 u]; exact List.nodup_nil)
    (fun e _ => by rw [hi.1, hi.1]; simp)
    (fun e _ => by rw [hi.2, hi.2]; simp)

private lemma solvePart1_eq_pure (xs : List (Nat × List Nat)) :
    solvePart1 xs =
      let dualEdges := xs.foldl dualEdgesStep ∅
      let nodes := dualEdges.keys
      let allEdges := buildAllEdges dualEdges
      let edgeRel := buildEdgeRel dualEdges
      let edgeDir : Std.HashMap (Nat × Nat) Bool :=
        match allEdges.head? with
        | none => ∅
        | some startEdge =>
          ((List.range allEdges.length).foldl (fun st _ => edgeDirRound edgeRel st)
            ((∅ : Std.HashMap (Nat × Nat) Bool).insert startEdge false, [startEdge])).1
      let d := buildDirAdj nodes allEdges edgeDir
      let mids0 := middleNodes nodes d.1
      let mids1 := middleNodes nodes d.2
      (mids0.toList.find? (fun u => mids1.contains u)).getD (nodes.headD 0) := by
  -- Helper lemmas converting each do-loop in solvePart1 to its pure foldl
  have hdual : (forIn (m := Id) xs (∅ : Std.HashMap Nat (List Nat)) (fun p dualEdges => do
      let mut dualEdges := dualEdges
      if !dualEdges.contains p.1 then
        dualEdges := dualEdges.insert p.1 []
      for c in p.2 do
        let aNbrs := dualEdges.getD p.1 []
        if !aNbrs.contains c then
          dualEdges := dualEdges.insert p.1 (c :: aNbrs)
        let cNbrs := dualEdges.getD c []
        if !cNbrs.contains p.1 then
          dualEdges := dualEdges.insert c (p.1 :: cNbrs)
      pure (ForInStep.yield dualEdges))).run = xs.foldl dualEdgesStep ∅ := by
    have hstep : ∀ (p : Nat × List Nat) (m : Std.HashMap Nat (List Nat)),
        (do
          let mut dualEdges := m
          if !dualEdges.contains p.1 then
            dualEdges := dualEdges.insert p.1 []
          for c in p.2 do
            let aNbrs := dualEdges.getD p.1 []
            if !aNbrs.contains c then
              dualEdges := dualEdges.insert p.1 (c :: aNbrs)
            let cNbrs := dualEdges.getD c []
            if !cNbrs.contains p.1 then
              dualEdges := dualEdges.insert c (p.1 :: cNbrs)
          pure (ForInStep.yield dualEdges) : Id _).run = ForInStep.yield (dualEdgesStep m p) := by
      intro p m
      dsimp only [dualEdgesStep]
      set m0 := if (!m.contains p.1) = true then m.insert p.1 [] else m
      have hinner : ∀ (cs : List Nat) (acc : Std.HashMap Nat (List Nat)),
          (forIn (m := Id) cs acc (fun c dualEdges =>
            let aNbrs := dualEdges.getD p.1 []
            let dualEdges := if (!aNbrs.contains c) = true then dualEdges.insert p.1 (c :: aNbrs) else dualEdges
            let cNbrs := dualEdges.getD c []
            if (!cNbrs.contains p.1) = true then
              pure (ForInStep.yield (dualEdges.insert c (p.1 :: cNbrs)))
            else pure (ForInStep.yield dualEdges))).run =
          cs.foldl (fun dualEdges c =>
            let aNbrs := dualEdges.getD p.1 []
            let dualEdges := if (!aNbrs.contains c) = true then dualEdges.insert p.1 (c :: aNbrs) else dualEdges
            let cNbrs := dualEdges.getD c []
            if (!cNbrs.contains p.1) = true then dualEdges.insert c (p.1 :: cNbrs) else dualEdges) acc := by
        intro cs acc
        have hf : (fun (c : Nat) (dualEdges : Std.HashMap Nat (List Nat)) => (
            let aNbrs := dualEdges.getD p.1 []
            let dualEdges := if (!aNbrs.contains c) = true then dualEdges.insert p.1 (c :: aNbrs) else dualEdges
            let cNbrs := dualEdges.getD c []
            if (!cNbrs.contains p.1) = true then
              pure (ForInStep.yield (dualEdges.insert c (p.1 :: cNbrs)))
            else pure (ForInStep.yield dualEdges) : Id _)) =
          (fun c dualEdges => pure (ForInStep.yield (
            let aNbrs := dualEdges.getD p.1 []
            let dualEdges := if (!aNbrs.contains c) = true then dualEdges.insert p.1 (c :: aNbrs) else dualEdges
            let cNbrs := dualEdges.getD c []
            if (!cNbrs.contains p.1) = true then dualEdges.insert c (p.1 :: cNbrs) else dualEdges))) := by
          funext c d
          dsimp only
          by_cases h1 : (!(d.getD p.1 []).contains c) = true <;>
            simp only [h1, ↓reduceIte, Bool.false_eq_true] <;> split <;> rfl
        rw [hf]
        exact forIn_list_id_eq_foldl cs acc _
      have h := hinner p.2 m0
      have hbody_eq : (fun (c : Nat) (__s : Std.HashMap Nat (List Nat)) => (
          let dualEdges := __s
          let aNbrs := dualEdges.getD p.1 []
          if (!aNbrs.contains c) = true then
            let dualEdges := dualEdges.insert p.1 (c :: aNbrs)
            let cNbrs := dualEdges.getD c []
            if (!cNbrs.contains p.1) = true then pure (ForInStep.yield (dualEdges.insert c (p.1 :: cNbrs)))
            else pure (ForInStep.yield dualEdges)
          else
            let cNbrs := dualEdges.getD c []
            if (!cNbrs.contains p.1) = true then pure (ForInStep.yield (dualEdges.insert c (p.1 :: cNbrs)))
            else pure (ForInStep.yield dualEdges) : Id _)) =
        (fun c dualEdges =>
          let aNbrs := dualEdges.getD p.1 []
          let dualEdges := if (!aNbrs.contains c) = true then dualEdges.insert p.1 (c :: aNbrs) else dualEdges
          let cNbrs := dualEdges.getD c []
          if (!cNbrs.contains p.1) = true then pure (ForInStep.yield (dualEdges.insert c (p.1 :: cNbrs)))
          else pure (ForInStep.yield dualEdges)) := by
        funext c d
        dsimp only
        by_cases h1 : (!(d.getD p.1 []).contains c) = true <;>
          simp only [h1, ↓reduceIte, Bool.false_eq_true]
      by_cases h0 : (!m.contains p.1) = true
      · simp only [h0, ↓reduceIte]
        have hm0 : m0 = m.insert p.1 [] := by simp [m0, h0]
        rw [hm0] at h
        change ForInStep.yield (forIn (m := Id) p.2 (m.insert p.1 []) _).run = _
        rw [hbody_eq, h, ← hm0]
      · simp only [h0]
        have hm0 : m0 = m := by simp [m0, h0]
        rw [hm0] at h
        change ForInStep.yield (forIn (m := Id) p.2 m _).run = _
        rw [hbody_eq, h, ← hm0]
    have hf : (fun (p : Nat × List Nat) (dualEdges : Std.HashMap Nat (List Nat)) => (do
        let mut dualEdges := dualEdges
        if !dualEdges.contains p.1 then
          dualEdges := dualEdges.insert p.1 []
        for c in p.2 do
          let aNbrs := dualEdges.getD p.1 []
          if !aNbrs.contains c then
            dualEdges := dualEdges.insert p.1 (c :: aNbrs)
          let cNbrs := dualEdges.getD c []
          if !cNbrs.contains p.1 then
            dualEdges := dualEdges.insert c (p.1 :: cNbrs)
        pure (ForInStep.yield dualEdges) : Id _)) =
      (fun p m => pure (ForInStep.yield (dualEdgesStep m p))) := by
      funext p m; exact hstep p m
    rw [hf]
    exact forIn_list_id_eq_foldl xs ∅ (fun p m => dualEdgesStep m p)
  have hall : ∀ (dualEdges : Std.HashMap Nat (List Nat)),
      (forIn (m := Id) dualEdges.toList ([] : List (Nat × Nat)) (fun p allEdges => do
        let mut allEdges := allEdges
        for v in p.2 do
          if p.1 < v then
            allEdges := (p.1, v) :: allEdges
        pure (ForInStep.yield allEdges))).run = buildAllEdges dualEdges := by
    intro dualEdges
    have hstep : ∀ (p : Nat × List Nat) (acc : List (Nat × Nat)),
        (forIn (m := Id) p.2 acc (fun v allEdges =>
          if p.1 < v then pure (ForInStep.yield ((p.1, v) :: allEdges))
          else pure (ForInStep.yield allEdges))).run =
        p.2.foldl (fun allEdges v => if p.1 < v then (p.1, v) :: allEdges else allEdges) acc := by
      intro p acc
      have hf : (fun (v : Nat) (allEdges : List (Nat × Nat)) => (
          if p.1 < v then pure (ForInStep.yield ((p.1, v) :: allEdges))
          else pure (ForInStep.yield allEdges) : Id _)) =
        (fun v allEdges => pure (ForInStep.yield (if p.1 < v then (p.1, v) :: allEdges else allEdges))) := by
        funext v a; split <;> rfl
      rw [hf]
      exact forIn_list_id_eq_foldl p.2 acc _
    have hf : (fun (p : Nat × List Nat) (allEdges : List (Nat × Nat)) => (do
        let mut allEdges := allEdges
        for v in p.2 do
          if p.1 < v then
            allEdges := (p.1, v) :: allEdges
        pure (ForInStep.yield allEdges) : Id _)) =
      (fun p acc => pure (ForInStep.yield (p.2.foldl (fun acc v => if p.1 < v then (p.1, v) :: acc else acc) acc))) := by
      funext p acc
      change ForInStep.yield (forIn (m := Id) p.2 acc _).run = _
      rw [hstep p acc]; rfl
    rw [hf]
    exact forIn_list_id_eq_foldl dualEdges.toList [] _
  have her : ∀ (dualEdges : Std.HashMap Nat (List Nat)),
      (forIn (m := Id) dualEdges.toList (∅ : Std.HashMap (Nat × Nat) (List ((Nat × Nat) × Bool))) (fun p edgeRel => do
        let mut edgeRel := edgeRel
        for v in p.2 do
          for w in p.2 do
            if v != w then
              let e1 := normEdge p.1 v
              let e2 := normEdge p.1 w
              let isOrtho := (dualEdges.getD v []).any (fun z => z != p.1 && (dualEdges.getD w []).contains z)
              edgeRel := edgeRel.insert e1 ((e2, isOrtho) :: edgeRel.getD e1 [])
        pure (ForInStep.yield edgeRel))).run = buildEdgeRel dualEdges := by
    intro dualEdges
    have hw : ∀ (u v : Nat) (ws : List Nat) (er : Std.HashMap (Nat × Nat) (List ((Nat × Nat) × Bool))),
        (forIn (m := Id) ws er (fun w edgeRel =>
          if (v != w) = true then
            let e1 := normEdge u v
            let e2 := normEdge u w
            let isOrtho := (dualEdges.getD v []).any (fun z => z != u && (dualEdges.getD w []).contains z)
            pure (ForInStep.yield (edgeRel.insert e1 ((e2, isOrtho) :: edgeRel.getD e1 [])))
          else pure (ForInStep.yield edgeRel))).run =
        ws.foldl (fun edgeRel w =>
          if (v != w) = true then
            let e1 := normEdge u v
            let e2 := normEdge u w
            let isOrtho := (dualEdges.getD v []).any (fun z => z != u && (dualEdges.getD w []).contains z)
            edgeRel.insert e1 ((e2, isOrtho) :: edgeRel.getD e1 [])
          else edgeRel) er := by
      intro u v ws er
      have hf : (fun (w : Nat) (edgeRel : Std.HashMap (Nat × Nat) (List ((Nat × Nat) × Bool))) => (
          if (v != w) = true then
            let e1 := normEdge u v
            let e2 := normEdge u w
            let isOrtho := (dualEdges.getD v []).any (fun z => z != u && (dualEdges.getD w []).contains z)
            pure (ForInStep.yield (edgeRel.insert e1 ((e2, isOrtho) :: edgeRel.getD e1 [])))
          else pure (ForInStep.yield edgeRel) : Id _)) =
        (fun w edgeRel => pure (ForInStep.yield (
          if (v != w) = true then
            let e1 := normEdge u v
            let e2 := normEdge u w
            let isOrtho := (dualEdges.getD v []).any (fun z => z != u && (dualEdges.getD w []).contains z)
            edgeRel.insert e1 ((e2, isOrtho) :: edgeRel.getD e1 [])
          else edgeRel))) := by
        funext w e; split <;> rfl
      rw [hf]
      exact forIn_list_id_eq_foldl ws er _
    have hv : ∀ (u : Nat) (vs ws : List Nat) (er : Std.HashMap (Nat × Nat) (List ((Nat × Nat) × Bool))),
        (forIn (m := Id) vs er (fun v edgeRel => do
          let mut edgeRel := edgeRel
          for w in ws do
            if v != w then
              let e1 := normEdge u v
              let e2 := normEdge u w
              let isOrtho := (dualEdges.getD v []).any (fun z => z != u && (dualEdges.getD w []).contains z)
              edgeRel := edgeRel.insert e1 ((e2, isOrtho) :: edgeRel.getD e1 [])
          pure (ForInStep.yield edgeRel))).run =
        vs.foldl (fun er v =>
          ws.foldl (fun edgeRel w =>
            if (v != w) = true then
              let e1 := normEdge u v
              let e2 := normEdge u w
              let isOrtho := (dualEdges.getD v []).any (fun z => z != u && (dualEdges.getD w []).contains z)
              edgeRel.insert e1 ((e2, isOrtho) :: edgeRel.getD e1 [])
            else edgeRel) er) er := by
      intro u vs ws er
      have hf : (fun (v : Nat) (edgeRel : Std.HashMap (Nat × Nat) (List ((Nat × Nat) × Bool))) => (do
          let mut edgeRel := edgeRel
          for w in ws do
            if v != w then
              let e1 := normEdge u v
              let e2 := normEdge u w
              let isOrtho := (dualEdges.getD v []).any (fun z => z != u && (dualEdges.getD w []).contains z)
              edgeRel := edgeRel.insert e1 ((e2, isOrtho) :: edgeRel.getD e1 [])
          pure (ForInStep.yield edgeRel) : Id _)) =
        (fun v er => pure (ForInStep.yield (ws.foldl (fun edgeRel w =>
          if (v != w) = true then
            let e1 := normEdge u v
            let e2 := normEdge u w
            let isOrtho := (dualEdges.getD v []).any (fun z => z != u && (dualEdges.getD w []).contains z)
            edgeRel.insert e1 ((e2, isOrtho) :: edgeRel.getD e1 [])
          else edgeRel) er))) := by
        funext v e
        change ForInStep.yield (forIn (m := Id) ws e _).run = _
        rw [hw u v ws e]; rfl
      rw [hf]
      exact forIn_list_id_eq_foldl vs er _
    have hf : (fun (p : Nat × List Nat) (edgeRel : Std.HashMap (Nat × Nat) (List ((Nat × Nat) × Bool))) => (do
        let mut edgeRel := edgeRel
        for v in p.2 do
          for w in p.2 do
            if v != w then
              let e1 := normEdge p.1 v
              let e2 := normEdge p.1 w
              let isOrtho := (dualEdges.getD v []).any (fun z => z != p.1 && (dualEdges.getD w []).contains z)
              edgeRel := edgeRel.insert e1 ((e2, isOrtho) :: edgeRel.getD e1 [])
        pure (ForInStep.yield edgeRel) : Id _)) =
      (fun p er => pure (ForInStep.yield (
        p.2.foldl (fun er v =>
          p.2.foldl (fun edgeRel w =>
            if (v != w) = true then
              let e1 := normEdge p.1 v
              let e2 := normEdge p.1 w
              let isOrtho := (dualEdges.getD v []).any (fun z => z != p.1 && (dualEdges.getD w []).contains z)
              edgeRel.insert e1 ((e2, isOrtho) :: edgeRel.getD e1 [])
            else edgeRel) er) er))) := by
      funext p e
      change ForInStep.yield (forIn (m := Id) p.2 e _).run = _
      rw [hv p.1 p.2 p.2 e]; rfl
    rw [hf]
    exact forIn_list_id_eq_foldl dualEdges.toList ∅ _
  have hed : ∀ (edgeRel : Std.HashMap (Nat × Nat) (List ((Nat × Nat) × Bool)))
      (allEdges : List (Nat × Nat)) (startEdge : Nat × Nat),
      (forIn (m := Id) (List.range allEdges.length)
        ((∅ : Std.HashMap (Nat × Nat) Bool).insert startEdge false, [startEdge])
        (fun _ st => do
          let mut edgeDir := st.1
          let mut frontier := st.2
          if !frontier.isEmpty then
            let mut nextFrontier : List (Nat × Nat) := []
            for e in frontier do
              let dir := edgeDir.getD e false
              for (e', isOrtho) in edgeRel.getD e [] do
                if !edgeDir.contains e' then
                  edgeDir := edgeDir.insert e' (xor dir isOrtho)
                  nextFrontier := e' :: nextFrontier
            frontier := nextFrontier
          pure (ForInStep.yield (edgeDir, frontier)))).run =
      (List.range allEdges.length).foldl (fun st _ => edgeDirRound edgeRel st)
        ((∅ : Std.HashMap (Nat × Nat) Bool).insert startEdge false, [startEdge]) := by
    intro edgeRel allEdges startEdge
    have hf : (fun (_ : Nat) (st : Std.HashMap (Nat × Nat) Bool × List (Nat × Nat)) => (do
        let mut edgeDir := st.1
        let mut frontier := st.2
        if !frontier.isEmpty then
          let mut nextFrontier : List (Nat × Nat) := []
          for e in frontier do
            let dir := edgeDir.getD e false
            for (e', isOrtho) in edgeRel.getD e [] do
              if !edgeDir.contains e' then
                edgeDir := edgeDir.insert e' (xor dir isOrtho)
                nextFrontier := e' :: nextFrontier
          frontier := nextFrontier
        pure (ForInStep.yield (edgeDir, frontier)) : Id _)) =
      (fun _ st => pure (ForInStep.yield (edgeDirRound edgeRel st))) := by
      funext _ st
      dsimp only [edgeDirRound]
      by_cases hne : (!st.2.isEmpty) = true
      · simp only [hne, ↓reduceIte]
        have h1 : ∀ (dir : Bool) (ps : List ((Nat × Nat) × Bool))
            (acc : Std.HashMap (Nat × Nat) Bool × List (Nat × Nat)),
            (forIn (m := Id) ps acc (fun p s =>
              if (!s.1.contains p.1) = true then
                pure (ForInStep.yield (s.1.insert p.1 (xor dir p.2), p.1 :: s.2))
              else pure (ForInStep.yield s))).run =
            ps.foldl (fun (s : Std.HashMap (Nat × Nat) Bool × List (Nat × Nat)) p =>
              if (!s.1.contains p.1) = true then (s.1.insert p.1 (xor dir p.2), p.1 :: s.2) else s) acc := by
          intro dir ps acc
          have hg : (fun (p : (Nat × Nat) × Bool) (s : Std.HashMap (Nat × Nat) Bool × List (Nat × Nat)) => (
              if (!s.1.contains p.1) = true then
                pure (ForInStep.yield (s.1.insert p.1 (xor dir p.2), p.1 :: s.2))
              else pure (ForInStep.yield s) : Id _)) =
            (fun p s => pure (ForInStep.yield (
              if (!s.1.contains p.1) = true then (s.1.insert p.1 (xor dir p.2), p.1 :: s.2) else s))) := by
            funext p s; split <;> rfl
          rw [hg]; exact forIn_list_id_eq_foldl ps acc _
        have h2 : ∀ (fr : List (Nat × Nat)) (acc : Std.HashMap (Nat × Nat) Bool × List (Nat × Nat)),
            (forIn (m := Id) fr acc (fun e s => do
              let dir := s.1.getD e false
              let s' ← forIn (m := Id) (edgeRel.getD e []) s (fun p s =>
                if (!s.1.contains p.1) = true then
                  pure (ForInStep.yield (s.1.insert p.1 (xor dir p.2), p.1 :: s.2))
                else pure (ForInStep.yield s))
              pure (ForInStep.yield s'))).run =
            fr.foldl (fun (acc : Std.HashMap (Nat × Nat) Bool × List (Nat × Nat)) e =>
              let dir := acc.1.getD e false
              (edgeRel.getD e []).foldl (fun (acc : Std.HashMap (Nat × Nat) Bool × List (Nat × Nat)) p =>
                if (!acc.1.contains p.1) = true then (acc.1.insert p.1 (xor dir p.2), p.1 :: acc.2) else acc) acc) acc := by
          intro fr acc
          have hg : (fun (e : Nat × Nat) (s : Std.HashMap (Nat × Nat) Bool × List (Nat × Nat)) => (do
              let dir := s.1.getD e false
              let s' ← forIn (m := Id) (edgeRel.getD e []) s (fun p s =>
                if (!s.1.contains p.1) = true then
                  pure (ForInStep.yield (s.1.insert p.1 (xor dir p.2), p.1 :: s.2))
                else pure (ForInStep.yield s))
              pure (ForInStep.yield s') : Id _)) =
            (fun e s => pure (ForInStep.yield (
              let dir := s.1.getD e false
              (edgeRel.getD e []).foldl (fun (acc : Std.HashMap (Nat × Nat) Bool × List (Nat × Nat)) p =>
                if (!acc.1.contains p.1) = true then (acc.1.insert p.1 (xor dir p.2), p.1 :: acc.2) else acc) s))) := by
            funext e s
            change ForInStep.yield (forIn (m := Id) (edgeRel.getD e []) s _).run = _
            rw [h1 (s.1.getD e false) (edgeRel.getD e []) s]; rfl
          rw [hg]; exact forIn_list_id_eq_foldl fr acc _
        change ForInStep.yield (forIn (m := Id) st.2 (st.1, []) _).run = _
        rw [h2 st.2 (st.1, [])]; rfl
      · simp [hne]
    rw [hf]
    exact forIn_list_id_eq_foldl (List.range allEdges.length) _ (fun _ st => edgeDirRound edgeRel st)
  have hdir_init : ∀ (nodes : List Nat),
      (forIn (m := Id) nodes ((∅ : Std.HashMap Nat (List Nat)), (∅ : Std.HashMap Nat (List Nat)))
        (fun u st => pure (ForInStep.yield (st.1.insert u [], st.2.insert u [])))).run =
      nodes.foldl (fun (st : Std.HashMap Nat (List Nat) × Std.HashMap Nat (List Nat)) u =>
        (st.1.insert u [], st.2.insert u [])) (∅, ∅) := by
    intro nodes
    exact forIn_list_id_eq_foldl nodes ((∅ : Std.HashMap Nat (List Nat)), (∅ : Std.HashMap Nat (List Nat)))
      (fun u st => (st.1.insert u [], st.2.insert u []))
  have hdir_edges : ∀ (allEdges : List (Nat × Nat)) (edgeDir : Std.HashMap (Nat × Nat) Bool)
      (init : Std.HashMap Nat (List Nat) × Std.HashMap Nat (List Nat)),
      (forIn (m := Id) allEdges init (fun e st =>
        if edgeDir.getD e false = true then
          let d1 := st.2.insert e.1 (e.2 :: st.2.getD e.1 [])
          let d1 := d1.insert e.2 (e.1 :: d1.getD e.2 [])
          pure (ForInStep.yield (st.1, d1))
        else
          let d0 := st.1.insert e.1 (e.2 :: st.1.getD e.1 [])
          let d0 := d0.insert e.2 (e.1 :: d0.getD e.2 [])
          pure (ForInStep.yield (d0, st.2)))).run =
      allEdges.foldl (fun (st : Std.HashMap Nat (List Nat) × Std.HashMap Nat (List Nat)) e =>
        if edgeDir.getD e false = true then
          let d1 := st.2.insert e.1 (e.2 :: st.2.getD e.1 [])
          let d1 := d1.insert e.2 (e.1 :: d1.getD e.2 [])
          (st.1, d1)
        else
          let d0 := st.1.insert e.1 (e.2 :: st.1.getD e.1 [])
          let d0 := d0.insert e.2 (e.1 :: d0.getD e.2 [])
          (d0, st.2)) init := by
    intro allEdges edgeDir init
    have hf : (fun (e : Nat × Nat) (st : Std.HashMap Nat (List Nat) × Std.HashMap Nat (List Nat)) => (
        if edgeDir.getD e false = true then
          let d1 := st.2.insert e.1 (e.2 :: st.2.getD e.1 [])
          let d1 := d1.insert e.2 (e.1 :: d1.getD e.2 [])
          pure (ForInStep.yield (st.1, d1))
        else
          let d0 := st.1.insert e.1 (e.2 :: st.1.getD e.1 [])
          let d0 := d0.insert e.2 (e.1 :: d0.getD e.2 [])
          pure (ForInStep.yield (d0, st.2)) : Id _)) =
      (fun e st => pure (ForInStep.yield (
        if edgeDir.getD e false = true then
          let d1 := st.2.insert e.1 (e.2 :: st.2.getD e.1 [])
          let d1 := d1.insert e.2 (e.1 :: d1.getD e.2 [])
          (st.1, d1)
        else
          let d0 := st.1.insert e.1 (e.2 :: st.1.getD e.1 [])
          let d0 := d0.insert e.2 (e.1 :: d0.getD e.2 [])
          (d0, st.2)))) := by
      funext e st; split <;> rfl
    rw [hf]
    exact forIn_list_id_eq_foldl allEdges init _
  unfold solvePart1
  dsimp only [Id.run, bind, pure] at hdual hall her hed hdir_init hdir_edges ⊢
  rw [hdual]
  set dualEdges := xs.foldl dualEdgesStep ∅
  rw [hall dualEdges, her dualEdges]
  set allEdges := buildAllEdges dualEdges
  set edgeRel := buildEdgeRel dualEdges
  cases hhd : allEdges.head? with
  | none =>
    dsimp only
    rw [hdir_init dualEdges.keys, hdir_edges allEdges]
    rfl
  | some startEdge =>
    dsimp only
    rw [hed edgeRel allEdges startEdge, hdir_init dualEdges.keys, hdir_edges allEdges]
    rfl

private def splitDirsPure (xs : List (Nat × List Nat)) :
    List Nat × Std.HashMap Nat (List Nat) × Std.HashMap Nat (List Nat) :=
  let dualEdges := xs.foldl dualEdgesStep ∅
  let nodes := dualEdges.keys
  let allEdges := buildAllEdges dualEdges
  let edgeRel := buildEdgeRel dualEdges
  let edgeDir : Std.HashMap (Nat × Nat) Bool :=
    match allEdges.head? with
    | none => ∅
    | some startEdge =>
      ((List.range allEdges.length).foldl (fun st _ => edgeDirRound edgeRel st)
        ((∅ : Std.HashMap (Nat × Nat) Bool).insert startEdge false, [startEdge])).1
  let d := buildDirAdj nodes allEdges edgeDir
  (nodes, d.1, d.2)

private lemma grid_dirAdj_spec (xs : List (Nat × List Nat)) (G : GridData xs) :
    let sd := splitDirsPure xs
    (∀ u, u ∈ sd.1 ↔ G.InGrid u) ∧
    ∃ flip : Bool,
      (∀ u, u ∈ sd.2.1 ↔ G.InGrid u) ∧
      (∀ u, u ∈ sd.2.2 ↔ G.InGrid u) ∧
      (∀ u, (sd.2.1.getD u []).Nodup) ∧
      (∀ u, (sd.2.2.getD u []).Nodup) ∧
      G.W < sd.2.1.size ∧ G.H < sd.2.1.size ∧ G.W < sd.2.2.size ∧ G.H < sd.2.2.size ∧
      (∀ u v, v ∈ sd.2.1.getD u [] ↔ G.Adj u v ∧ xor flip (G.trueDir (normEdge u v)) = false) ∧
      (∀ u v, v ∈ sd.2.2.getD u [] ↔ G.Adj u v ∧ xor flip (G.trueDir (normEdge u v)) = true) := by
  unfold splitDirsPure
  set dualEdges := xs.foldl dualEdgesStep ∅
  set nodes := dualEdges.keys
  set allEdges := buildAllEdges dualEdges
  set edgeRel := buildEdgeRel dualEdges
  set edgeDir : Std.HashMap (Nat × Nat) Bool :=
    match allEdges.head? with
    | none => ∅
    | some startEdge =>
      ((List.range allEdges.length).foldl (fun st _ => edgeDirRound edgeRel st)
        ((∅ : Std.HashMap (Nat × Nat) Bool).insert startEdge false, [startEdge])).1
  set d := buildDirAdj nodes allEdges edgeDir
  have hdual_spec := dualEdges_fold_spec xs
  have hdual_mem : ∀ u, u ∈ dualEdges ↔ G.InGrid u := by
    intro u
    rw [hdual_spec.1 u]
    exact G.hkeys u
  have hdual_adj : ∀ u v, v ∈ dualEdges.getD u [] ↔ G.Adj u v := by
    intro u v
    rw [hdual_spec.2 u v]
    rfl
  have hnodes_mem : ∀ u, u ∈ nodes ↔ G.InGrid u := by
    intro u
    dsimp only [nodes]
    rw [Std.HashMap.mem_keys, hdual_mem u]
  have hgetD_iff : ∀ u v, v ∈ dualEdges.getD u [] ↔ u ∈ dualEdges ∧ ∃ nbrs, dualEdges[u]? = some nbrs ∧ v ∈ nbrs := by
    intro u v
    rw [Std.HashMap.getD_eq_getD_getElem?]
    cases hget : dualEdges[u]? with
    | none =>
      simp only [Option.getD_none, List.not_mem_nil, false_iff, not_and, not_exists]
      intro _ nbrs h; simp at h
    | some nbrs =>
      simp only [Option.getD_some, Option.some.injEq]
      constructor
      · intro hv
        exact ⟨Std.HashMap.mem_iff_isSome_getElem?.mpr (by rw [hget]; rfl), nbrs, rfl, hv⟩
      · rintro ⟨_, _, rfl, hv⟩; exact hv
  have hall_iff : ∀ e, e ∈ allEdges ↔ e.1 < e.2 ∧ G.Adj e.1 e.2 := by
    intro e
    dsimp only [allEdges]
    rw [buildAllEdges_mem_iff dualEdges hgetD_iff e, hdual_adj]
  have her_sound : ∀ e1 e2 b, (e2, b) ∈ edgeRel.getD e1 [] →
      e2 ∈ allEdges ∧ b = xor (G.trueDir e1) (G.trueDir e2) := by
    intro e1 e2 b hq
    dsimp only [edgeRel] at hq
    rw [buildEdgeRel_mem_iff] at hq
    rcases hq with ⟨p, hp, v, hv, w, hw, hvw, he1, he2, hb⟩
    dsimp only at he2 hb
    rw [Std.HashMap.mem_toList_iff_getElem?_eq_some] at hp
    have huv : G.Adj p.1 v := (hdual_adj p.1 v).mp ((hgetD_iff p.1 v).mpr ⟨Std.HashMap.mem_iff_isSome_getElem?.mpr (by rw [hp]; rfl), p.2, hp, hv⟩)
    have huw : G.Adj p.1 w := (hdual_adj p.1 w).mp ((hgetD_iff p.1 w).mpr ⟨Std.HashMap.mem_iff_isSome_getElem?.mpr (by rw [hp]; rfl), p.2, hp, hw⟩)
    have he2_mem : e2 ∈ allEdges := by
      rw [hall_iff, he2]
      have hne_uw : p.1 ≠ w := fun h => by rw [h] at huw; exact G.adj_irrefl w huw
      unfold normEdge
      split_ifs with hle
      · exact ⟨by omega, huw⟩
      · exact ⟨by omega, G.adj_symm huw⟩
    have hb_eq : b = xor (G.trueDir e1) (G.trueDir e2) := by
      rw [he1, he2, G.trueDir_normEdge, G.trueDir_normEdge]
      apply Bool.eq_iff_iff.mpr
      rw [hb, List.any_eq_true]
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.contains_eq_mem, decide_eq_true_eq, hdual_adj]
      have hortho := G.isOrtho_iff_xor huv huw hvw
      have hxor_iff : (G.trueDir (p.1, v) ^^ G.trueDir (p.1, w)) = true ↔ ¬G.trueDir (p.1, v) = G.trueDir (p.1, w) := by
        cases G.trueDir (p.1, v) <;> cases G.trueDir (p.1, w) <;> decide
      rw [← hxor_iff, ← hortho]
      exact ⟨fun ⟨z, hvz, hzu, hwz⟩ => ⟨z, hzu, hvz, hwz⟩, fun ⟨z, hzu, hvz, hwz⟩ => ⟨z, hvz, hzu, hwz⟩⟩
    exact ⟨he2_mem, hb_eq⟩
  have her_comp : ∀ u v w, G.Adj u v → G.Adj u w → v ≠ w →
      ∃ b, (normEdge u w, b) ∈ edgeRel.getD (normEdge u v) [] := by
    intro u v w huv huw hvw
    have hv' := (hgetD_iff u v).mp ((hdual_adj u v).mpr huv)
    have hw' := (hgetD_iff u w).mp ((hdual_adj u w).mpr huw)
    rcases hv' with ⟨_, nbrs, hget, hvn⟩
    rcases hw' with ⟨_, nbrs', hget', hwn⟩
    rw [hget] at hget'; cases hget'
    refine ⟨(dualEdges.getD v []).any (fun z => z != u && (dualEdges.getD w []).contains z), ?_⟩
    dsimp only [edgeRel]
    rw [buildEdgeRel_mem_iff]
    exact ⟨(u, nbrs), Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hget, v, hvn, w, hwn, hvw, rfl, rfl, rfl⟩
  -- Obtain the global flip : Bool such that ∀ e ∈ allEdges, edgeDir.getD e false = xor flip (G.trueDir e)
  have hflip : ∃ flip : Bool, ∀ e ∈ allEdges, edgeDir.getD e false = xor flip (G.trueDir e) := by
    cases hall_eq : allEdges with
    | nil => exact ⟨false, fun e he => absurd he (by simp)⟩
    | cons startEdge rest =>
      refine ⟨G.trueDir startEdge, ?_⟩
      have hstart : startEdge ∈ allEdges := by rw [hall_eq]; exact List.mem_cons_self
      have hspec := edgeDir_loop_spec G allEdges hall_iff edgeRel her_sound her_comp startEdge hstart
      have hed_eq : edgeDir = ((List.range allEdges.length).foldl (fun st _ => edgeDirRound edgeRel st)
          ((∅ : Std.HashMap (Nat × Nat) Bool).insert startEdge false, [startEdge])).1 := by
        dsimp only [edgeDir]
        rw [hall_eq]
        rfl
      rw [hed_eq]
      intro e he
      exact hspec e (by rw [hall_eq]; exact he)
  rcases hflip with ⟨flip, hflip_eq⟩
  -- Analyze d = buildDirAdj nodes allEdges edgeDir
  have hd_spec := buildDirAdj_spec nodes allEdges edgeDir (fun e he => by
    have ⟨hlt, hadj⟩ := (hall_iff e).mp he
    exact ⟨(hnodes_mem _).mpr (G.adj_inGrid_left hadj), (hnodes_mem _).mpr (G.adj_inGrid_right hadj), by omega⟩)
  -- Helper: size bounds for d.1 and d.2
  have hsz_W : ∀ (m : Std.HashMap Nat (List Nat)), (∀ u, u ∈ m ↔ G.InGrid u) → G.W < m.size := by
    intro m hm
    rw [← Std.HashMap.length_keys]
    let row0 := (List.range (G.W + 1)).map (fun x => G.keyAt x 0)
    have hnd : row0.Nodup := by
      dsimp only [row0]
      rw [List.nodup_map_iff_inj_on List.nodup_range]
      intro x1 hx1 x2 hx2 heq
      rw [List.mem_range] at hx1 hx2
      exact (G.keyAt_inj (by omega) (Nat.zero_le _) (by omega) (Nat.zero_le _) heq).1
    have hsub : ∀ u ∈ row0, u ∈ m.keys := by
      intro u hu
      dsimp only [row0] at hu
      rw [List.mem_map] at hu
      rcases hu with ⟨x, hx, rfl⟩
      rw [List.mem_range] at hx
      rw [Std.HashMap.mem_keys, hm]
      exact (G.inGrid_iff_exists_keyAt _).mpr ⟨x, by omega, 0, Nat.zero_le _, rfl⟩
    have hle := nodup_length_le_of_subset row0 m.keys hnd hsub
    have hlen : row0.length = G.W + 1 := by simp [row0]
    omega
  have hsz_H : ∀ (m : Std.HashMap Nat (List Nat)), (∀ u, u ∈ m ↔ G.InGrid u) → G.H < m.size := by
    intro m hm
    rw [← Std.HashMap.length_keys]
    let col0 := (List.range (G.H + 1)).map (fun y => G.keyAt 0 y)
    have hnd : col0.Nodup := by
      dsimp only [col0]
      rw [List.nodup_map_iff_inj_on List.nodup_range]
      intro y1 hy1 y2 hy2 heq
      rw [List.mem_range] at hy1 hy2
      exact (G.keyAt_inj (Nat.zero_le _) (by omega) (Nat.zero_le _) (by omega) heq).2
    have hsub : ∀ u ∈ col0, u ∈ m.keys := by
      intro u hu
      dsimp only [col0] at hu
      rw [List.mem_map] at hu
      rcases hu with ⟨y, hy, rfl⟩
      rw [List.mem_range] at hy
      rw [Std.HashMap.mem_keys, hm]
      exact (G.inGrid_iff_exists_keyAt _).mpr ⟨0, Nat.zero_le _, y, by omega, rfl⟩
    have hle := nodup_length_le_of_subset col0 m.keys hnd hsub
    have hlen : col0.length = G.H + 1 := by simp [col0]
    omega
  -- Helper: characterize d.1.getD and d.2.getD in terms of G.Adj and G.trueDir
  have hd1_adj : ∀ u v, v ∈ d.1.getD u [] ↔ G.Adj u v ∧ xor flip (G.trueDir (normEdge u v)) = false := by
    intro u v
    rw [hd_spec.2.2.1 u v]
    constructor
    · rintro ⟨e, he, hdir, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · have ⟨hlt, hadj⟩ := (hall_iff e).mp he
        have hne : normEdge e.1 e.2 = e := by unfold normEdge; simp [le_of_lt hlt]
        rw [hne, ← hflip_eq e he]
        exact ⟨hadj, hdir⟩
      · have ⟨hlt, hadj⟩ := (hall_iff e).mp he
        have hne : normEdge e.2 e.1 = e := by rw [normEdge_symm]; unfold normEdge; simp [le_of_lt hlt]
        rw [hne, ← hflip_eq e he]
        exact ⟨G.adj_symm hadj, hdir⟩
    · rintro ⟨hadj, hxor⟩
      have hne : u ≠ v := fun h => by subst h; exact G.adj_irrefl u hadj
      have he_mem : normEdge u v ∈ allEdges := by
        rw [hall_iff]; unfold normEdge
        split_ifs with hle
        · exact ⟨by omega, hadj⟩
        · exact ⟨by omega, G.adj_symm hadj⟩
      refine ⟨normEdge u v, he_mem, ?_, ?_⟩
      · rw [hflip_eq _ he_mem]; exact hxor
      · unfold normEdge; split_ifs <;> simp
  have hd2_adj : ∀ u v, v ∈ d.2.getD u [] ↔ G.Adj u v ∧ xor flip (G.trueDir (normEdge u v)) = true := by
    intro u v
    rw [hd_spec.2.2.2 u v]
    constructor
    · rintro ⟨e, he, hdir, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · have ⟨hlt, hadj⟩ := (hall_iff e).mp he
        have hne : normEdge e.1 e.2 = e := by unfold normEdge; simp [le_of_lt hlt]
        rw [hne, ← hflip_eq e he]
        exact ⟨hadj, hdir⟩
      · have ⟨hlt, hadj⟩ := (hall_iff e).mp he
        have hne : normEdge e.2 e.1 = e := by rw [normEdge_symm]; unfold normEdge; simp [le_of_lt hlt]
        rw [hne, ← hflip_eq e he]
        exact ⟨G.adj_symm hadj, hdir⟩
    · rintro ⟨hadj, hxor⟩
      have hne : u ≠ v := fun h => by subst h; exact G.adj_irrefl u hadj
      have he_mem : normEdge u v ∈ allEdges := by
        rw [hall_iff]; unfold normEdge
        split_ifs with hle
        · exact ⟨by omega, hadj⟩
        · exact ⟨by omega, G.adj_symm hadj⟩
      refine ⟨normEdge u v, he_mem, ?_, ?_⟩
      · rw [hflip_eq _ he_mem]; exact hxor
      · unfold normEdge; split_ifs <;> simp
  have hd_nd := buildDirAdj_nodup nodes allEdges edgeDir
    (buildAllEdges_nodup dualEdges (dualEdges_nodup xs))
    (fun e he => ((hall_iff e).mp he).1)
  have hd1_mem : ∀ u, u ∈ d.1 ↔ G.InGrid u := fun u => by rw [hd_spec.1 u, hnodes_mem u]
  have hd2_mem : ∀ u, u ∈ d.2 ↔ G.InGrid u := fun u => by rw [hd_spec.2.1 u, hnodes_mem u]
  exact ⟨hnodes_mem, flip, hd1_mem, hd2_mem, hd_nd.1, hd_nd.2,
    hsz_W d.1 hd1_mem, hsz_H d.1 hd1_mem, hsz_W d.2 hd2_mem, hsz_H d.2 hd2_mem, hd1_adj, hd2_adj⟩

private noncomputable def mkHorizLineGraph {xs : List (Nat × List Nat)} (G : GridData xs)
    (m : Std.HashMap Nat (List Nat))
    (hsz : G.W < m.size)
    (hadj_m : ∀ u v, v ∈ m.getD u [] ↔ G.Adj u v ∧ G.trueDir (normEdge u v) = false)
    (hnd_m : ∀ u, (m.getD u []).Nodup) : LineGraph m :=
  ⟨G.W, G.H, G.keyAt, fun _ _ _ _ => G.keyAt_inj, hsz, by
    intro x hx y hy v
    rw [hadj_m]
    constructor
    · rintro ⟨hadj, htd⟩
      obtain ⟨xv, hxv, yv, hyv, rfl⟩ := (G.inGrid_iff_exists_keyAt v).mp (G.adj_inGrid_right hadj)
      have hd := (G.adj_iff_dist hx hy hxv hyv).mp hadj
      rw [G.trueDir_normEdge] at htd
      have hcases : (Nat.dist x xv = 1 ∧ y = yv) ∨ (x = xv ∧ Nat.dist y yv = 1) := by
        unfold Nat.dist at hd ⊢; omega
      rcases hcases with ⟨hdx, rfl⟩ | ⟨rfl, hdy⟩
      · exact ⟨xv, hxv, hdx, rfl⟩
      · rw [G.trueDir_vert hx hy hyv hdy] at htd; exact absurd htd (by decide)
    · rintro ⟨xv, hxv, hdx, rfl⟩
      have hadj : G.Adj (G.keyAt x y) (G.keyAt xv y) :=
        (G.adj_iff_dist hx hy hxv hy).mpr (by unfold Nat.dist at hdx ⊢; omega)
      refine ⟨hadj, ?_⟩
      rw [G.trueDir_normEdge]
      exact G.trueDir_horiz hx hxv hy hdx, by
    intro y hy
    apply nodup_length_le_one_of_subsingleton (m.getD (G.keyAt 0 y) []) (G.keyAt 1 y) (hnd_m _)
    intro v hv
    obtain ⟨hadj, htd⟩ := (hadj_m _ _).mp hv
    obtain ⟨xv, hxv, yv, hyv, rfl⟩ := (G.inGrid_iff_exists_keyAt v).mp (G.adj_inGrid_right hadj)
    have hd := (G.adj_iff_dist (Nat.zero_le _) hy hxv hyv).mp hadj
    rw [G.trueDir_normEdge] at htd
    have hcases : (Nat.dist 0 xv = 1 ∧ y = yv) ∨ (0 = xv ∧ Nat.dist y yv = 1) := by
      unfold Nat.dist at hd ⊢; omega
    rcases hcases with ⟨hdx, rfl⟩ | ⟨h0, hdy⟩
    · have hxv1 : xv = 1 := by unfold Nat.dist at hdx; omega
      rw [hxv1]
    · subst h0; rw [G.trueDir_vert (Nat.zero_le _) hy hyv hdy] at htd; exact absurd htd (by decide)⟩

private noncomputable def mkVertLineGraph {xs : List (Nat × List Nat)} (G : GridData xs)
    (m : Std.HashMap Nat (List Nat))
    (hsz : G.H < m.size)
    (hadj_m : ∀ u v, v ∈ m.getD u [] ↔ G.Adj u v ∧ G.trueDir (normEdge u v) = true)
    (hnd_m : ∀ u, (m.getD u []).Nodup) : LineGraph m :=
  ⟨G.H, G.W, fun y x => G.keyAt x y, by
    intro y1 x1 y2 x2 hy1 hx1 hy2 hx2 heq
    have h := G.keyAt_inj hx1 hy1 hx2 hy2 heq
    exact ⟨h.2, h.1⟩, hsz, by
    intro y hy x hx v
    rw [hadj_m]
    constructor
    · rintro ⟨hadj, htd⟩
      obtain ⟨xv, hxv, yv, hyv, rfl⟩ := (G.inGrid_iff_exists_keyAt v).mp (G.adj_inGrid_right hadj)
      have hd := (G.adj_iff_dist hx hy hxv hyv).mp hadj
      rw [G.trueDir_normEdge] at htd
      have hcases : (Nat.dist x xv = 1 ∧ y = yv) ∨ (x = xv ∧ Nat.dist y yv = 1) := by
        unfold Nat.dist at hd ⊢; omega
      rcases hcases with ⟨hdx, rfl⟩ | ⟨rfl, hdy⟩
      · rw [G.trueDir_horiz hx hxv hy hdx] at htd; exact absurd htd (by decide)
      · exact ⟨yv, hyv, hdy, rfl⟩
    · rintro ⟨yv, hyv, hdy, rfl⟩
      have hadj : G.Adj (G.keyAt x y) (G.keyAt x yv) :=
        (G.adj_iff_dist hx hy hx hyv).mpr (by unfold Nat.dist at hdy ⊢; omega)
      refine ⟨hadj, ?_⟩
      rw [G.trueDir_normEdge]
      exact G.trueDir_vert hx hy hyv hdy, by
    intro x hx
    apply nodup_length_le_one_of_subsingleton (m.getD (G.keyAt x 0) []) (G.keyAt x 1) (hnd_m _)
    intro v hv
    obtain ⟨hadj, htd⟩ := (hadj_m _ _).mp hv
    obtain ⟨xv, hxv, yv, hyv, rfl⟩ := (G.inGrid_iff_exists_keyAt v).mp (G.adj_inGrid_right hadj)
    have hd := (G.adj_iff_dist hx (Nat.zero_le _) hxv hyv).mp hadj
    rw [G.trueDir_normEdge] at htd
    have hcases : (Nat.dist x xv = 1 ∧ 0 = yv) ∨ (x = xv ∧ Nat.dist 0 yv = 1) := by
      unfold Nat.dist at hd ⊢; omega
    rcases hcases with ⟨hdx, h0⟩ | ⟨rfl, hdy⟩
    · subst h0; rw [G.trueDir_horiz hx hxv (Nat.zero_le _) hdx] at htd; exact absurd htd (by decide)
    · have hyv1 : yv = 1 := by unfold Nat.dist at hdy; omega
      rw [hyv1]⟩

private lemma solvePart1_eq_middle (xs : List (Nat × List Nat)) (G : GridData xs)
    (hW_even : G.W % 2 = 0) (hH_even : G.H % 2 = 0) :
    solvePart1 xs = G.keyAt (G.W / 2) (G.H / 2) := by
  rw [solvePart1_eq_pure]
  have hsd := grid_dirAdj_spec xs G
  change (let sd := splitDirsPure xs
    let mids0 := middleNodes sd.1 sd.2.1
    let mids1 := middleNodes sd.1 sd.2.2
    (mids0.toList.find? (fun u => mids1.contains u)).getD (sd.1.headD 0)) = G.keyAt (G.W / 2) (G.H / 2)
  set sd := splitDirsPure xs
  rcases hsd with ⟨hnodes_mem, flip, _, _, hnd1, hnd2, hW1, hH1, hW2, hH2, hd1_adj, hd2_adj⟩
  have hmids_common : ∀ u, (u ∈ middleNodes sd.1 sd.2.1 ∧ u ∈ middleNodes sd.1 sd.2.2) ↔ u = G.keyAt (G.W / 2) (G.H / 2) := by
    have hnodes_H : ∀ u, u ∈ sd.1 ↔ ∃ x ≤ G.W, ∃ y ≤ G.H, u = G.keyAt x y := by
      intro u; rw [hnodes_mem u, G.inGrid_iff_exists_keyAt u]
      exact ⟨fun ⟨x, hx, y, hy, h⟩ => ⟨x, hx, y, hy, h.symm⟩, fun ⟨x, hx, y, hy, h⟩ => ⟨x, hx, y, hy, h.symm⟩⟩
    have hnodes_V : ∀ u, u ∈ sd.1 ↔ ∃ y ≤ G.H, ∃ x ≤ G.W, u = G.keyAt x y := by
      intro u; rw [hnodes_H u]
      exact ⟨fun ⟨x, hx, y, hy, h⟩ => ⟨y, hy, x, hx, h⟩, fun ⟨y, hy, x, hx, h⟩ => ⟨x, hx, y, hy, h⟩⟩
    cases flip with
    | false =>
      let LG0 := mkHorizLineGraph G sd.2.1 hW1 (fun u v => by simpa using hd1_adj u v) hnd1
      let LG1 := mkVertLineGraph G sd.2.2 hH2 (fun u v => by simpa using hd2_adj u v) hnd2
      have hm0 := middleNodes_line_spec sd.1 sd.2.1 LG0 hW_even hnodes_H
      have hm1 := middleNodes_line_spec sd.1 sd.2.2 LG1 hH_even hnodes_V
      intro u
      rw [hm0 u, hm1 u]
      dsimp only [LG0, LG1, mkHorizLineGraph, mkVertLineGraph]
      constructor
      · rintro ⟨⟨y, hy, rfl⟩, ⟨x, hx, heq⟩⟩
        have hxy := G.keyAt_inj (Nat.div_le_self _ _) hy hx (Nat.div_le_self _ _) heq
        rw [hxy.2]
      · rintro rfl
        exact ⟨⟨G.H / 2, Nat.div_le_self _ _, rfl⟩, ⟨G.W / 2, Nat.div_le_self _ _, rfl⟩⟩
    | true =>
      let LG0 := mkVertLineGraph G sd.2.1 hH1 (fun u v => by rw [hd1_adj u v]; simp) hnd1
      let LG1 := mkHorizLineGraph G sd.2.2 hW2 (fun u v => by rw [hd2_adj u v]; simp) hnd2
      have hm0 := middleNodes_line_spec sd.1 sd.2.1 LG0 hH_even hnodes_V
      have hm1 := middleNodes_line_spec sd.1 sd.2.2 LG1 hW_even hnodes_H
      intro u
      rw [hm0 u, hm1 u]
      dsimp only [LG0, LG1, mkHorizLineGraph, mkVertLineGraph]
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, ⟨y, hy, heq⟩⟩
        have hxy := G.keyAt_inj hx (Nat.div_le_self _ _) (Nat.div_le_self _ _) hy heq
        rw [hxy.1]
      · rintro rfl
        exact ⟨⟨G.W / 2, Nat.div_le_self _ _, rfl⟩, ⟨G.H / 2, Nat.div_le_self _ _, rfl⟩⟩
  set mids0 := middleNodes sd.1 sd.2.1
  set mids1 := middleNodes sd.1 sd.2.2
  have hmid_in : G.keyAt (G.W / 2) (G.H / 2) ∈ mids0 ∧ G.keyAt (G.W / 2) (G.H / 2) ∈ mids1 :=
    (hmids_common (G.keyAt (G.W / 2) (G.H / 2))).mpr rfl
  have hfind : mids0.toList.find? (fun u => mids1.contains u) = some (G.keyAt (G.W / 2) (G.H / 2)) := by
    cases hf : mids0.toList.find? (fun u => mids1.contains u) with
    | none =>
      exfalso
      have hnone := List.find?_eq_none.mp hf (G.keyAt (G.W / 2) (G.H / 2)) (Std.HashSet.mem_toList.mpr hmid_in.1)
      simp [Std.HashSet.contains_iff_mem.mpr hmid_in.2] at hnone
    | some u =>
      have hu_mem := Std.HashSet.mem_toList.mp (List.mem_of_find?_eq_some hf)
      have hu_pred := Std.HashSet.contains_iff_mem.mp (List.find?_some hf)
      have hu_eq : u = G.keyAt (G.W / 2) (G.H / 2) := (hmids_common u).mp ⟨hu_mem, hu_pred⟩
      rw [hu_eq]
  dsimp only
  rw [hfind]
  rfl

private lemma part1_correct_proof (xs : List (Nat × List Nat)) :
    (∃ r, specPart1 xs r) → specPart1 xs (solvePart1 xs) := by
  rintro ⟨r, grid, hkeys, huniq_key, huniq_pos, hadj,
    left, hleft, right, hright, top, htop, bottom, hbottom, middle, hmiddle,
    hleft_x, htop_y, hright_even, hbottom_even, hbounds, hfull, hmid_x, hmid_y, hr_eq⟩
  let G : GridData xs := {
    grid := grid, left := left, right := right, top := top, bottom := bottom
    hkeys := hkeys, huniq_key := huniq_key, huniq_pos := huniq_pos, hadj := hadj
    hleft_mem := hleft, hright_mem := hright, htop_mem := htop, hbottom_mem := hbottom
    hleft_x := hleft_x, htop_y := htop_y
    hbound := hbounds, hfull := hfull
  }
  have hmid_eq : middle.fst = G.keyAt (G.W / 2) (G.H / 2) := by
    change middle.fst = G.keyAt (right.snd.fst / 2) (bottom.snd.snd / 2)
    rw [← hmid_x, ← hmid_y]
    exact (G.keyAt_eq_of_mem hmiddle).symm
  have hsol : solvePart1 xs = middle.fst := by
    rw [hmid_eq]
    exact solvePart1_eq_middle xs G hright_even hbottom_even
  rw [hsol]
  exact ⟨grid, hkeys, huniq_key, huniq_pos, hadj,
    left, hleft, right, hright, top, htop, bottom, hbottom, middle, hmiddle,
    hleft_x, htop_y, hright_even, hbottom_even, hbounds, hfull, hmid_x, hmid_y, rfl⟩


/-! ### Part 1 Sample Proof -/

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

private theorem toNat!_of_digits (s : String) (n : Nat)
    (hne : s ≠ "")
    (hdig : ∀ c ∈ s.toList, c.isDigit = true)
    (hval : Nat.ofDigitChars 10 (s.toList.filter (fun x => x != '_')) 0 = n) :
    s.toNat! = n := by
  have h : s.toNat? = some n := by
    rw [String.toNat?_eq_some_ofDigitChars (String.isNat_of_isDigit hne hdig), hval]
  unfold String.toNat? String.Slice.toNat? at h
  unfold String.toNat! String.Slice.toNat!
  split at h
  · rename_i hnat
    simp only [Option.some.injEq] at h
    simp only [hnat, ↓reduceIte]
    exact h
  · simp at h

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

private theorem splitOn_eq_of_step {fuel s sep out}
    (hsep : (sep == "") = false)
    (h : stepSplitOnAux fuel s sep 0 0 0 [] = Sum.inr out) :
    s.splitOn sep = out := by
  unfold String.splitOn
  simp only [hsep, Bool.false_eq_true, ↓reduceIte]
  exact splitOnAux_step_inr h

private def sampleParsed : List (Nat × List Nat) :=
  [(7, [8]), (6, [9, 8]), (1, [4, 6]), (5, [7, 6, 2]), (9, [2, 4]), (3, [1]), (8, [3])]

set_option maxRecDepth 4000 in
private theorem parse_sample_eq : parse sampleInputPart1 = sampleParsed := by
  unfold parse sampleParsed
  have hlines : sampleInputPart1.splitOn "\n" =
      ["7-8", "   6-9,8", "   1-4,6", "   5-7,6,2", "   9-2,4", "   3-1", "   8-3"] := by
    unfold sampleInputPart1
    exact splitOn_eq_of_step (fuel := 80) (by decide) (by decide)
  rw [hlines]
  have ht1 : ("7-8").trimAscii.toString = "7-8" :=
    trimAscii_toString_eq "7-8" "" "7-8" (by decide) (by decide) (by decide) (by decide)
  have ht2 : ("   6-9,8").trimAscii.toString = "6-9,8" :=
    trimAscii_toString_eq "   6-9,8" "   " "6-9,8" (by decide) (by decide) (by decide) (by decide)
  have ht3 : ("   1-4,6").trimAscii.toString = "1-4,6" :=
    trimAscii_toString_eq "   1-4,6" "   " "1-4,6" (by decide) (by decide) (by decide) (by decide)
  have ht4 : ("   5-7,6,2").trimAscii.toString = "5-7,6,2" :=
    trimAscii_toString_eq "   5-7,6,2" "   " "5-7,6,2" (by decide) (by decide) (by decide) (by decide)
  have ht5 : ("   9-2,4").trimAscii.toString = "9-2,4" :=
    trimAscii_toString_eq "   9-2,4" "   " "9-2,4" (by decide) (by decide) (by decide) (by decide)
  have ht6 : ("   3-1").trimAscii.toString = "3-1" :=
    trimAscii_toString_eq "   3-1" "   " "3-1" (by decide) (by decide) (by decide) (by decide)
  have ht7 : ("   8-3").trimAscii.toString = "8-3" :=
    trimAscii_toString_eq "   8-3" "   " "8-3" (by decide) (by decide) (by decide) (by decide)
  simp only [List.filterMap_cons, List.filterMap_nil, ht1, ht2, ht3, ht4, ht5, ht6, ht7]
  have he1 : ("7-8").isEmpty = false := by decide
  have he2 : ("6-9,8").isEmpty = false := by decide
  have he3 : ("1-4,6").isEmpty = false := by decide
  have he4 : ("5-7,6,2").isEmpty = false := by decide
  have he5 : ("9-2,4").isEmpty = false := by decide
  have he6 : ("3-1").isEmpty = false := by decide
  have he7 : ("8-3").isEmpty = false := by decide
  simp only [he1, he2, he3, he4, he5, he6, he7, Bool.false_eq_true, ↓reduceIte,
    List.map_cons, List.map_nil]
  have hs1 : ("7-8").splitOn "-" = ["7", "8"] := splitOn_eq_of_step (fuel := 10) (by decide) (by decide)
  have hs2 : ("6-9,8").splitOn "-" = ["6", "9,8"] := splitOn_eq_of_step (fuel := 10) (by decide) (by decide)
  have hs3 : ("1-4,6").splitOn "-" = ["1", "4,6"] := splitOn_eq_of_step (fuel := 10) (by decide) (by decide)
  have hs4 : ("5-7,6,2").splitOn "-" = ["5", "7,6,2"] := splitOn_eq_of_step (fuel := 10) (by decide) (by decide)
  have hs5 : ("9-2,4").splitOn "-" = ["9", "2,4"] := splitOn_eq_of_step (fuel := 10) (by decide) (by decide)
  have hs6 : ("3-1").splitOn "-" = ["3", "1"] := splitOn_eq_of_step (fuel := 10) (by decide) (by decide)
  have hs7 : ("8-3").splitOn "-" = ["8", "3"] := splitOn_eq_of_step (fuel := 10) (by decide) (by decide)
  have hc1 : ("8").splitOn "," = ["8"] := splitOn_eq_of_step (fuel := 10) (by decide) (by decide)
  have hc2 : ("9,8").splitOn "," = ["9", "8"] := splitOn_eq_of_step (fuel := 10) (by decide) (by decide)
  have hc3 : ("4,6").splitOn "," = ["4", "6"] := splitOn_eq_of_step (fuel := 10) (by decide) (by decide)
  have hc4 : ("7,6,2").splitOn "," = ["7", "6", "2"] := splitOn_eq_of_step (fuel := 10) (by decide) (by decide)
  have hc5 : ("2,4").splitOn "," = ["2", "4"] := splitOn_eq_of_step (fuel := 10) (by decide) (by decide)
  have hc6 : ("1").splitOn "," = ["1"] := splitOn_eq_of_step (fuel := 10) (by decide) (by decide)
  have hc7 : ("3").splitOn "," = ["3"] := splitOn_eq_of_step (fuel := 10) (by decide) (by decide)
  have hn1 : ("1").toNat! = 1 := toNat!_of_digits "1" 1 (by decide) (by decide) (by decide)
  have hn2 : ("2").toNat! = 2 := toNat!_of_digits "2" 2 (by decide) (by decide) (by decide)
  have hn3 : ("3").toNat! = 3 := toNat!_of_digits "3" 3 (by decide) (by decide) (by decide)
  have hn4 : ("4").toNat! = 4 := toNat!_of_digits "4" 4 (by decide) (by decide) (by decide)
  have hn5 : ("5").toNat! = 5 := toNat!_of_digits "5" 5 (by decide) (by decide) (by decide)
  have hn6 : ("6").toNat! = 6 := toNat!_of_digits "6" 6 (by decide) (by decide) (by decide)
  have hn7 : ("7").toNat! = 7 := toNat!_of_digits "7" 7 (by decide) (by decide) (by decide)
  have hn8 : ("8").toNat! = 8 := toNat!_of_digits "8" 8 (by decide) (by decide) (by decide)
  have hn9 : ("9").toNat! = 9 := toNat!_of_digits "9" 9 (by decide) (by decide) (by decide)
  simp only [hs1, hs2, hs3, hs4, hs5, hs6, hs7, List.getElem!_cons_zero, List.getElem!_cons_succ,
    hc1, hc2, hc3, hc4, hc5, hc6, hc7, List.map_cons, List.map_nil,
    hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8, hn9]

private def sampleGrid : List (Nat × (Nat × Nat)) :=
  [(3, (0, 0)), (1, (1, 0)), (4, (2, 0)),
   (8, (0, 1)), (6, (1, 1)), (9, (2, 1)),
   (7, (0, 2)), (5, (1, 2)), (2, (2, 2))]

private def sampleGridData : GridData sampleParsed where
  grid := sampleGrid
  left := (3, (0, 0))
  right := (4, (2, 0))
  top := (3, (0, 0))
  bottom := (7, (0, 2))
  hkeys := by
    intro k
    constructor
    · intro h
      have h' : k ∈ [7, 6, 1, 5, 9, 3, 8, 2, 4] := by
        simp only [sampleParsed, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
          or_false, exists_eq_or_imp, exists_eq_left] at h ⊢
        rcases h with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) |
          (rfl | (rfl | rfl) | (rfl | rfl) | (rfl | rfl | rfl) | (rfl | rfl) | rfl | rfl) <;>
          simp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h'
      rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · rintro ⟨a, ha, rfl⟩
      simp only [sampleGrid, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  huniq_key := by decide
  huniq_pos := by decide
  hadj := by decide
  hleft_mem := by decide
  hright_mem := by decide
  htop_mem := by decide
  hbottom_mem := by decide
  hleft_x := rfl
  htop_y := rfl
  hbound := by decide
  hfull := by decide

private lemma part1_sample_proof : solvePart1 (parse sampleInputPart1) = 6 := by
  rw [parse_sample_eq]
  have h := solvePart1_eq_middle sampleParsed sampleGridData rfl rfl
  have hkey : sampleGridData.keyAt 1 1 = 6 :=
    sampleGridData.keyAt_eq_of_mem (a := (6, (1, 1))) (by decide)
  rw [h, ← hkey]; rfl

/-! ### Part 2 Correctness Proof -/

private def buildCoordsPure (dir0Adj dir1Adj : Std.HashMap Nat (List Nat)) (corner : Nat) :
    Std.HashMap Nat (Nat × Nat) × Nat × Nat :=
  let rowDist := (bfsFrom dir0Adj corner).1
  rowDist.toList.foldl (fun (st : Std.HashMap Nat (Nat × Nat) × Nat × Nat) p =>
    let maxX' := if p.2 > st.2.1 then p.2 else st.2.1
    let colDist := (bfsFrom dir1Adj p.1).1
    let r := colDist.toList.foldl (fun (s : Std.HashMap Nat (Nat × Nat) × Nat) q =>
      (s.1.insert q.1 (p.2, q.2), if q.2 > s.2 then q.2 else s.2)) (st.1, st.2.2)
    (r.1, maxX', r.2)) (∅, 0, 0)

private def solvePart2Pure (xs : List (Nat × List Nat)) (fixed : List (Nat × (Nat × Nat)))
    (resultIndex : Nat) : Nat × Nat :=
  let sd := splitDirsPure xs
  let corner := (sd.1.find? (fun u => (sd.2.1.getD u []).length ≤ 1 && (sd.2.2.getD u []).length ≤ 1)).getD (sd.1.headD 0)
  let c := buildCoordsPure sd.2.1 sd.2.2 corner
  let coords := c.1
  let maxX := c.2.1
  let maxY := c.2.2
  match fixed with
  | [] => coords.getD resultIndex (0, 0)
  | (k0, (fx0, fy0)) :: _ =>
    let p0 := coords.getD k0 (0, 0)
    let corners : List (Nat × Nat) := [(0, 0), (maxX, 0), (0, maxY), (maxX, maxY)]
    match (List.range 8).find? (fun sym =>
      let s0 := applySym sym p0
      let dx : Int := (fx0 : Int) - s0.1
      let dy : Int := (fy0 : Int) - s0.2
      let okFixed := fixed.all (fun (k, (fx, fy)) =>
        let s := applySym sym (coords.getD k (0, 0))
        s.1 + dx == (fx : Int) && s.2 + dy == (fy : Int))
      let okNonNeg := corners.all (fun c =>
        let s := applySym sym c
        s.1 + dx ≥ 0 && s.2 + dy ≥ 0)
      okFixed && okNonNeg) with
    | some sym =>
      let s0 := applySym sym p0
      let dx : Int := (fx0 : Int) - s0.1
      let dy : Int := (fy0 : Int) - s0.2
      let sr := applySym sym (coords.getD resultIndex (0, 0))
      ((sr.1 + dx).toNat, (sr.2 + dy).toNat)
    | none => (0, 0)

private lemma forIn_early_return_eq_find? {α β : Type} (l : List α) (pred : α → Bool)
    (res : α → β) :
    (forIn (m := Id) l ((none : Option β), ()) (fun a _ =>
        if pred a = true then ForInStep.done (some (res a), ())
        else ForInStep.yield (none, ()))).1 =
    (l.find? pred).map res := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.forIn_cons, List.find?_cons, bind]
    by_cases hp : pred a = true
    · simp only [hp, ↓reduceIte]; rfl
    · have hpf : pred a = false := by cases hc : pred a <;> simp_all
      simp only [hpf, Bool.false_eq_true, ↓reduceIte]
      exact ih

private lemma solvePart2_eq_pure (xs : List (Nat × List Nat))
    (fixed : List (Nat × (Nat × Nat))) (resultIndex : Nat) :
    solvePart2 xs fixed resultIndex = solvePart2Pure xs fixed resultIndex := by
  -- Reuse the exact same 6 loop reductions for splitDirsPure
  have hdual : (forIn (m := Id) xs (∅ : Std.HashMap Nat (List Nat)) (fun p dualEdges => do
      let mut dualEdges := dualEdges
      if !dualEdges.contains p.1 then
        dualEdges := dualEdges.insert p.1 []
      for c in p.2 do
        let aNbrs := dualEdges.getD p.1 []
        if !aNbrs.contains c then
          dualEdges := dualEdges.insert p.1 (c :: aNbrs)
        let cNbrs := dualEdges.getD c []
        if !cNbrs.contains p.1 then
          dualEdges := dualEdges.insert c (p.1 :: cNbrs)
      pure (ForInStep.yield dualEdges))).run = xs.foldl dualEdgesStep ∅ := by
    have hstep : ∀ (p : Nat × List Nat) (m : Std.HashMap Nat (List Nat)),
        (do
          let mut dualEdges := m
          if !dualEdges.contains p.1 then
            dualEdges := dualEdges.insert p.1 []
          for c in p.2 do
            let aNbrs := dualEdges.getD p.1 []
            if !aNbrs.contains c then
              dualEdges := dualEdges.insert p.1 (c :: aNbrs)
            let cNbrs := dualEdges.getD c []
            if !cNbrs.contains p.1 then
              dualEdges := dualEdges.insert c (p.1 :: cNbrs)
          pure (ForInStep.yield dualEdges) : Id _).run = ForInStep.yield (dualEdgesStep m p) := by
      intro p m
      dsimp only [dualEdgesStep]
      set m0 := if (!m.contains p.1) = true then m.insert p.1 [] else m
      have hinner : ∀ (cs : List Nat) (acc : Std.HashMap Nat (List Nat)),
          (forIn (m := Id) cs acc (fun c dualEdges =>
            let aNbrs := dualEdges.getD p.1 []
            let dualEdges := if (!aNbrs.contains c) = true then dualEdges.insert p.1 (c :: aNbrs) else dualEdges
            let cNbrs := dualEdges.getD c []
            if (!cNbrs.contains p.1) = true then
              pure (ForInStep.yield (dualEdges.insert c (p.1 :: cNbrs)))
            else pure (ForInStep.yield dualEdges))).run =
          cs.foldl (fun dualEdges c =>
            let aNbrs := dualEdges.getD p.1 []
            let dualEdges := if (!aNbrs.contains c) = true then dualEdges.insert p.1 (c :: aNbrs) else dualEdges
            let cNbrs := dualEdges.getD c []
            if (!cNbrs.contains p.1) = true then dualEdges.insert c (p.1 :: cNbrs) else dualEdges) acc := by
        intro cs acc
        have hf : (fun (c : Nat) (dualEdges : Std.HashMap Nat (List Nat)) => (
            let aNbrs := dualEdges.getD p.1 []
            let dualEdges := if (!aNbrs.contains c) = true then dualEdges.insert p.1 (c :: aNbrs) else dualEdges
            let cNbrs := dualEdges.getD c []
            if (!cNbrs.contains p.1) = true then
              pure (ForInStep.yield (dualEdges.insert c (p.1 :: cNbrs)))
            else pure (ForInStep.yield dualEdges) : Id _)) =
          (fun c dualEdges => pure (ForInStep.yield (
            let aNbrs := dualEdges.getD p.1 []
            let dualEdges := if (!aNbrs.contains c) = true then dualEdges.insert p.1 (c :: aNbrs) else dualEdges
            let cNbrs := dualEdges.getD c []
            if (!cNbrs.contains p.1) = true then dualEdges.insert c (p.1 :: cNbrs) else dualEdges))) := by
          funext c d; dsimp only
          by_cases h1 : (!(d.getD p.1 []).contains c) = true <;>
            simp only [h1, ↓reduceIte, Bool.false_eq_true] <;> split <;> rfl
        rw [hf]; exact forIn_list_id_eq_foldl cs acc _
      have h := hinner p.2 m0
      have hbody_eq : (fun (c : Nat) (__s : Std.HashMap Nat (List Nat)) => (
          let dualEdges := __s
          let aNbrs := dualEdges.getD p.1 []
          if (!aNbrs.contains c) = true then
            let dualEdges := dualEdges.insert p.1 (c :: aNbrs)
            let cNbrs := dualEdges.getD c []
            if (!cNbrs.contains p.1) = true then pure (ForInStep.yield (dualEdges.insert c (p.1 :: cNbrs)))
            else pure (ForInStep.yield dualEdges)
          else
            let cNbrs := dualEdges.getD c []
            if (!cNbrs.contains p.1) = true then pure (ForInStep.yield (dualEdges.insert c (p.1 :: cNbrs)))
            else pure (ForInStep.yield dualEdges) : Id _)) =
        (fun c dualEdges =>
          let aNbrs := dualEdges.getD p.1 []
          let dualEdges := if (!aNbrs.contains c) = true then dualEdges.insert p.1 (c :: aNbrs) else dualEdges
          let cNbrs := dualEdges.getD c []
          if (!cNbrs.contains p.1) = true then pure (ForInStep.yield (dualEdges.insert c (p.1 :: cNbrs)))
          else pure (ForInStep.yield dualEdges)) := by
        funext c d; dsimp only
        by_cases h1 : (!(d.getD p.1 []).contains c) = true <;>
          simp only [h1, ↓reduceIte, Bool.false_eq_true]
      by_cases h0 : (!m.contains p.1) = true
      · simp only [h0, ↓reduceIte]
        have hm0 : m0 = m.insert p.1 [] := by simp [m0, h0]
        rw [hm0] at h
        change ForInStep.yield (forIn (m := Id) p.2 (m.insert p.1 []) _).run = _
        rw [hbody_eq, h, ← hm0]
      · simp only [h0]
        have hm0 : m0 = m := by simp [m0, h0]
        rw [hm0] at h
        change ForInStep.yield (forIn (m := Id) p.2 m _).run = _
        rw [hbody_eq, h, ← hm0]
    have hf : (fun (p : Nat × List Nat) (dualEdges : Std.HashMap Nat (List Nat)) => (do
        let mut dualEdges := dualEdges
        if !dualEdges.contains p.1 then
          dualEdges := dualEdges.insert p.1 []
        for c in p.2 do
          let aNbrs := dualEdges.getD p.1 []
          if !aNbrs.contains c then
            dualEdges := dualEdges.insert p.1 (c :: aNbrs)
          let cNbrs := dualEdges.getD c []
          if !cNbrs.contains p.1 then
            dualEdges := dualEdges.insert c (p.1 :: cNbrs)
        pure (ForInStep.yield dualEdges) : Id _)) =
      (fun p m => pure (ForInStep.yield (dualEdgesStep m p))) := by
      funext p m; exact hstep p m
    rw [hf]; exact forIn_list_id_eq_foldl xs ∅ (fun p m => dualEdgesStep m p)
  have hall : ∀ (dualEdges : Std.HashMap Nat (List Nat)),
      (forIn (m := Id) dualEdges.toList ([] : List (Nat × Nat)) (fun p allEdges => do
        let mut allEdges := allEdges
        for v in p.2 do
          if p.1 < v then
            allEdges := (p.1, v) :: allEdges
        pure (ForInStep.yield allEdges))).run = buildAllEdges dualEdges := by
    intro dualEdges
    have hstep : ∀ (p : Nat × List Nat) (acc : List (Nat × Nat)),
        (forIn (m := Id) p.2 acc (fun v allEdges =>
          if p.1 < v then pure (ForInStep.yield ((p.1, v) :: allEdges))
          else pure (ForInStep.yield allEdges))).run =
        p.2.foldl (fun allEdges v => if p.1 < v then (p.1, v) :: allEdges else allEdges) acc := by
      intro p acc
      have hf : (fun (v : Nat) (allEdges : List (Nat × Nat)) => (
          if p.1 < v then pure (ForInStep.yield ((p.1, v) :: allEdges))
          else pure (ForInStep.yield allEdges) : Id _)) =
        (fun v allEdges => pure (ForInStep.yield (if p.1 < v then (p.1, v) :: allEdges else allEdges))) := by
        funext v a; split <;> rfl
      rw [hf]; exact forIn_list_id_eq_foldl p.2 acc _
    have hf : (fun (p : Nat × List Nat) (allEdges : List (Nat × Nat)) => (do
        let mut allEdges := allEdges
        for v in p.2 do
          if p.1 < v then
            allEdges := (p.1, v) :: allEdges
        pure (ForInStep.yield allEdges) : Id _)) =
      (fun p acc => pure (ForInStep.yield (p.2.foldl (fun acc v => if p.1 < v then (p.1, v) :: acc else acc) acc))) := by
      funext p acc
      change ForInStep.yield (forIn (m := Id) p.2 acc _).run = _
      rw [hstep p acc]; rfl
    rw [hf]; exact forIn_list_id_eq_foldl dualEdges.toList [] _
  have her : ∀ (dualEdges : Std.HashMap Nat (List Nat)),
      (forIn (m := Id) dualEdges.toList (∅ : Std.HashMap (Nat × Nat) (List ((Nat × Nat) × Bool))) (fun p edgeRel => do
        let mut edgeRel := edgeRel
        for v in p.2 do
          for w in p.2 do
            if v != w then
              let e1 := normEdge p.1 v
              let e2 := normEdge p.1 w
              let isOrtho := (dualEdges.getD v []).any (fun z => z != p.1 && (dualEdges.getD w []).contains z)
              edgeRel := edgeRel.insert e1 ((e2, isOrtho) :: edgeRel.getD e1 [])
        pure (ForInStep.yield edgeRel))).run = buildEdgeRel dualEdges := by
    intro dualEdges
    have hw : ∀ (u v : Nat) (ws : List Nat) (er : Std.HashMap (Nat × Nat) (List ((Nat × Nat) × Bool))),
        (forIn (m := Id) ws er (fun w edgeRel =>
          if (v != w) = true then
            let e1 := normEdge u v
            let e2 := normEdge u w
            let isOrtho := (dualEdges.getD v []).any (fun z => z != u && (dualEdges.getD w []).contains z)
            pure (ForInStep.yield (edgeRel.insert e1 ((e2, isOrtho) :: edgeRel.getD e1 [])))
          else pure (ForInStep.yield edgeRel))).run =
        ws.foldl (fun edgeRel w =>
          if (v != w) = true then
            let e1 := normEdge u v
            let e2 := normEdge u w
            let isOrtho := (dualEdges.getD v []).any (fun z => z != u && (dualEdges.getD w []).contains z)
            edgeRel.insert e1 ((e2, isOrtho) :: edgeRel.getD e1 [])
          else edgeRel) er := by
      intro u v ws er
      have hf : (fun (w : Nat) (edgeRel : Std.HashMap (Nat × Nat) (List ((Nat × Nat) × Bool))) => (
          if (v != w) = true then
            let e1 := normEdge u v
            let e2 := normEdge u w
            let isOrtho := (dualEdges.getD v []).any (fun z => z != u && (dualEdges.getD w []).contains z)
            pure (ForInStep.yield (edgeRel.insert e1 ((e2, isOrtho) :: edgeRel.getD e1 [])))
          else pure (ForInStep.yield edgeRel) : Id _)) =
        (fun w edgeRel => pure (ForInStep.yield (
          if (v != w) = true then
            let e1 := normEdge u v
            let e2 := normEdge u w
            let isOrtho := (dualEdges.getD v []).any (fun z => z != u && (dualEdges.getD w []).contains z)
            edgeRel.insert e1 ((e2, isOrtho) :: edgeRel.getD e1 [])
          else edgeRel))) := by
        funext w e; split <;> rfl
      rw [hf]; exact forIn_list_id_eq_foldl ws er _
    have hv : ∀ (u : Nat) (vs ws : List Nat) (er : Std.HashMap (Nat × Nat) (List ((Nat × Nat) × Bool))),
        (forIn (m := Id) vs er (fun v edgeRel => do
          let mut edgeRel := edgeRel
          for w in ws do
            if v != w then
              let e1 := normEdge u v
              let e2 := normEdge u w
              let isOrtho := (dualEdges.getD v []).any (fun z => z != u && (dualEdges.getD w []).contains z)
              edgeRel := edgeRel.insert e1 ((e2, isOrtho) :: edgeRel.getD e1 [])
          pure (ForInStep.yield edgeRel))).run =
        vs.foldl (fun er v =>
          ws.foldl (fun edgeRel w =>
            if (v != w) = true then
              let e1 := normEdge u v
              let e2 := normEdge u w
              let isOrtho := (dualEdges.getD v []).any (fun z => z != u && (dualEdges.getD w []).contains z)
              edgeRel.insert e1 ((e2, isOrtho) :: edgeRel.getD e1 [])
            else edgeRel) er) er := by
      intro u vs ws er
      have hf : (fun (v : Nat) (edgeRel : Std.HashMap (Nat × Nat) (List ((Nat × Nat) × Bool))) => (do
          let mut edgeRel := edgeRel
          for w in ws do
            if v != w then
              let e1 := normEdge u v
              let e2 := normEdge u w
              let isOrtho := (dualEdges.getD v []).any (fun z => z != u && (dualEdges.getD w []).contains z)
              edgeRel := edgeRel.insert e1 ((e2, isOrtho) :: edgeRel.getD e1 [])
          pure (ForInStep.yield edgeRel) : Id _)) =
        (fun v er => pure (ForInStep.yield (ws.foldl (fun edgeRel w =>
          if (v != w) = true then
            let e1 := normEdge u v
            let e2 := normEdge u w
            let isOrtho := (dualEdges.getD v []).any (fun z => z != u && (dualEdges.getD w []).contains z)
            edgeRel.insert e1 ((e2, isOrtho) :: edgeRel.getD e1 [])
          else edgeRel) er))) := by
        funext v e
        change ForInStep.yield (forIn (m := Id) ws e _).run = _
        rw [hw u v ws e]; rfl
      rw [hf]; exact forIn_list_id_eq_foldl vs er _
    have hf : (fun (p : Nat × List Nat) (edgeRel : Std.HashMap (Nat × Nat) (List ((Nat × Nat) × Bool))) => (do
        let mut edgeRel := edgeRel
        for v in p.2 do
          for w in p.2 do
            if v != w then
              let e1 := normEdge p.1 v
              let e2 := normEdge p.1 w
              let isOrtho := (dualEdges.getD v []).any (fun z => z != p.1 && (dualEdges.getD w []).contains z)
              edgeRel := edgeRel.insert e1 ((e2, isOrtho) :: edgeRel.getD e1 [])
        pure (ForInStep.yield edgeRel) : Id _)) =
      (fun p er => pure (ForInStep.yield (
        p.2.foldl (fun er v =>
          p.2.foldl (fun edgeRel w =>
            if (v != w) = true then
              let e1 := normEdge p.1 v
              let e2 := normEdge p.1 w
              let isOrtho := (dualEdges.getD v []).any (fun z => z != p.1 && (dualEdges.getD w []).contains z)
              edgeRel.insert e1 ((e2, isOrtho) :: edgeRel.getD e1 [])
            else edgeRel) er) er))) := by
      funext p e
      change ForInStep.yield (forIn (m := Id) p.2 e _).run = _
      rw [hv p.1 p.2 p.2 e]; rfl
    rw [hf]; exact forIn_list_id_eq_foldl dualEdges.toList ∅ _
  have hed : ∀ (edgeRel : Std.HashMap (Nat × Nat) (List ((Nat × Nat) × Bool)))
      (allEdges : List (Nat × Nat)) (startEdge : Nat × Nat),
      (forIn (m := Id) (List.range allEdges.length)
        ((∅ : Std.HashMap (Nat × Nat) Bool).insert startEdge false, [startEdge])
        (fun _ st => do
          let mut edgeDir := st.1
          let mut frontier := st.2
          if !frontier.isEmpty then
            let mut nextFrontier : List (Nat × Nat) := []
            for e in frontier do
              let dir := edgeDir.getD e false
              for (e', isOrtho) in edgeRel.getD e [] do
                if !edgeDir.contains e' then
                  edgeDir := edgeDir.insert e' (xor dir isOrtho)
                  nextFrontier := e' :: nextFrontier
            frontier := nextFrontier
          pure (ForInStep.yield (edgeDir, frontier)))).run =
      (List.range allEdges.length).foldl (fun st _ => edgeDirRound edgeRel st)
        ((∅ : Std.HashMap (Nat × Nat) Bool).insert startEdge false, [startEdge]) := by
    intro edgeRel allEdges startEdge
    have hf : (fun (_ : Nat) (st : Std.HashMap (Nat × Nat) Bool × List (Nat × Nat)) => (do
        let mut edgeDir := st.1
        let mut frontier := st.2
        if !frontier.isEmpty then
          let mut nextFrontier : List (Nat × Nat) := []
          for e in frontier do
            let dir := edgeDir.getD e false
            for (e', isOrtho) in edgeRel.getD e [] do
              if !edgeDir.contains e' then
                edgeDir := edgeDir.insert e' (xor dir isOrtho)
                nextFrontier := e' :: nextFrontier
          frontier := nextFrontier
        pure (ForInStep.yield (edgeDir, frontier)) : Id _)) =
      (fun _ st => pure (ForInStep.yield (edgeDirRound edgeRel st))) := by
      funext _ st
      dsimp only [edgeDirRound]
      by_cases hne : (!st.2.isEmpty) = true
      · simp only [hne, ↓reduceIte]
        have h1 : ∀ (dir : Bool) (ps : List ((Nat × Nat) × Bool))
            (acc : Std.HashMap (Nat × Nat) Bool × List (Nat × Nat)),
            (forIn (m := Id) ps acc (fun p s =>
              if (!s.1.contains p.1) = true then
                pure (ForInStep.yield (s.1.insert p.1 (xor dir p.2), p.1 :: s.2))
              else pure (ForInStep.yield s))).run =
            ps.foldl (fun (s : Std.HashMap (Nat × Nat) Bool × List (Nat × Nat)) p =>
              if (!s.1.contains p.1) = true then (s.1.insert p.1 (xor dir p.2), p.1 :: s.2) else s) acc := by
          intro dir ps acc
          have hg : (fun (p : (Nat × Nat) × Bool) (s : Std.HashMap (Nat × Nat) Bool × List (Nat × Nat)) => (
              if (!s.1.contains p.1) = true then
                pure (ForInStep.yield (s.1.insert p.1 (xor dir p.2), p.1 :: s.2))
              else pure (ForInStep.yield s) : Id _)) =
            (fun p s => pure (ForInStep.yield (
              if (!s.1.contains p.1) = true then (s.1.insert p.1 (xor dir p.2), p.1 :: s.2) else s))) := by
            funext p s; split <;> rfl
          rw [hg]; exact forIn_list_id_eq_foldl ps acc _
        have h2 : ∀ (fr : List (Nat × Nat)) (acc : Std.HashMap (Nat × Nat) Bool × List (Nat × Nat)),
            (forIn (m := Id) fr acc (fun e s => do
              let dir := s.1.getD e false
              let s' ← forIn (m := Id) (edgeRel.getD e []) s (fun p s =>
                if (!s.1.contains p.1) = true then
                  pure (ForInStep.yield (s.1.insert p.1 (xor dir p.2), p.1 :: s.2))
                else pure (ForInStep.yield s))
              pure (ForInStep.yield s'))).run =
            fr.foldl (fun (acc : Std.HashMap (Nat × Nat) Bool × List (Nat × Nat)) e =>
              let dir := acc.1.getD e false
              (edgeRel.getD e []).foldl (fun (acc : Std.HashMap (Nat × Nat) Bool × List (Nat × Nat)) p =>
                if (!acc.1.contains p.1) = true then (acc.1.insert p.1 (xor dir p.2), p.1 :: acc.2) else acc) acc) acc := by
          intro fr acc
          have hg : (fun (e : Nat × Nat) (s : Std.HashMap (Nat × Nat) Bool × List (Nat × Nat)) => (do
              let dir := s.1.getD e false
              let s' ← forIn (m := Id) (edgeRel.getD e []) s (fun p s =>
                if (!s.1.contains p.1) = true then
                  pure (ForInStep.yield (s.1.insert p.1 (xor dir p.2), p.1 :: s.2))
                else pure (ForInStep.yield s))
              pure (ForInStep.yield s') : Id _)) =
            (fun e s => pure (ForInStep.yield (
              let dir := s.1.getD e false
              (edgeRel.getD e []).foldl (fun (acc : Std.HashMap (Nat × Nat) Bool × List (Nat × Nat)) p =>
                if (!acc.1.contains p.1) = true then (acc.1.insert p.1 (xor dir p.2), p.1 :: acc.2) else acc) s))) := by
            funext e s
            change ForInStep.yield (forIn (m := Id) (edgeRel.getD e []) s _).run = _
            rw [h1 (s.1.getD e false) (edgeRel.getD e []) s]; rfl
          rw [hg]; exact forIn_list_id_eq_foldl fr acc _
        change ForInStep.yield (forIn (m := Id) st.2 (st.1, []) _).run = _
        rw [h2 st.2 (st.1, [])]; rfl
      · simp [hne]
    rw [hf]; exact forIn_list_id_eq_foldl (List.range allEdges.length) _ (fun _ st => edgeDirRound edgeRel st)
  have hdir_init : ∀ (nodes : List Nat),
      (forIn (m := Id) nodes ((∅ : Std.HashMap Nat (List Nat)), (∅ : Std.HashMap Nat (List Nat)))
        (fun u st => pure (ForInStep.yield (st.1.insert u [], st.2.insert u [])))).run =
      nodes.foldl (fun (st : Std.HashMap Nat (List Nat) × Std.HashMap Nat (List Nat)) u =>
        (st.1.insert u [], st.2.insert u [])) (∅, ∅) := by
    intro nodes
    exact forIn_list_id_eq_foldl nodes ((∅ : Std.HashMap Nat (List Nat)), (∅ : Std.HashMap Nat (List Nat)))
      (fun u st => (st.1.insert u [], st.2.insert u []))
  have hdir_edges : ∀ (allEdges : List (Nat × Nat)) (edgeDir : Std.HashMap (Nat × Nat) Bool)
      (init : Std.HashMap Nat (List Nat) × Std.HashMap Nat (List Nat)),
      (forIn (m := Id) allEdges init (fun e st =>
        if edgeDir.getD e false = true then
          let d1 := st.2.insert e.1 (e.2 :: st.2.getD e.1 [])
          let d1 := d1.insert e.2 (e.1 :: d1.getD e.2 [])
          pure (ForInStep.yield (st.1, d1))
        else
          let d0 := st.1.insert e.1 (e.2 :: st.1.getD e.1 [])
          let d0 := d0.insert e.2 (e.1 :: d0.getD e.2 [])
          pure (ForInStep.yield (d0, st.2)))).run =
      allEdges.foldl (fun (st : Std.HashMap Nat (List Nat) × Std.HashMap Nat (List Nat)) e =>
        if edgeDir.getD e false = true then
          let d1 := st.2.insert e.1 (e.2 :: st.2.getD e.1 [])
          let d1 := d1.insert e.2 (e.1 :: d1.getD e.2 [])
          (st.1, d1)
        else
          let d0 := st.1.insert e.1 (e.2 :: st.1.getD e.1 [])
          let d0 := d0.insert e.2 (e.1 :: d0.getD e.2 [])
          (d0, st.2)) init := by
    intro allEdges edgeDir init
    have hf : (fun (e : Nat × Nat) (st : Std.HashMap Nat (List Nat) × Std.HashMap Nat (List Nat)) => (
        if edgeDir.getD e false = true then
          let d1 := st.2.insert e.1 (e.2 :: st.2.getD e.1 [])
          let d1 := d1.insert e.2 (e.1 :: d1.getD e.2 [])
          pure (ForInStep.yield (st.1, d1))
        else
          let d0 := st.1.insert e.1 (e.2 :: st.1.getD e.1 [])
          let d0 := d0.insert e.2 (e.1 :: d0.getD e.2 [])
          pure (ForInStep.yield (d0, st.2)) : Id _)) =
      (fun e st => pure (ForInStep.yield (
        if edgeDir.getD e false = true then
          let d1 := st.2.insert e.1 (e.2 :: st.2.getD e.1 [])
          let d1 := d1.insert e.2 (e.1 :: d1.getD e.2 [])
          (st.1, d1)
        else
          let d0 := st.1.insert e.1 (e.2 :: st.1.getD e.1 [])
          let d0 := d0.insert e.2 (e.1 :: d0.getD e.2 [])
          (d0, st.2)))) := by
      funext e st; split <;> rfl
    rw [hf]; exact forIn_list_id_eq_foldl allEdges init _
  have hcoords : ∀ (dir0Adj dir1Adj : Std.HashMap Nat (List Nat)) (corner : Nat),
      (forIn (m := Id) (bfsFrom dir0Adj corner).1.toList ((∅ : Std.HashMap Nat (Nat × Nat)), 0, 0) (fun p st => do
        let mut coords := st.1
        let mut maxX := st.2.1
        let mut maxY := st.2.2
        if p.2 > maxX then maxX := p.2
        let colDist := (bfsFrom dir1Adj p.1).1
        for (v, y) in colDist.toList do
          if y > maxY then maxY := y
          coords := coords.insert v (p.2, y)
        pure (ForInStep.yield (coords, maxX, maxY)))).run = buildCoordsPure dir0Adj dir1Adj corner := by
    intro dir0Adj dir1Adj corner
    have hinner : ∀ (x : Nat) (qs : List (Nat × Nat)) (acc : Std.HashMap Nat (Nat × Nat) × Nat),
        (forIn (m := Id) qs acc (fun q s =>
          let maxY := if q.2 > s.2 then q.2 else s.2
          pure (ForInStep.yield (s.1.insert q.1 (x, q.2), maxY)))).run =
        qs.foldl (fun (s : Std.HashMap Nat (Nat × Nat) × Nat) q =>
          (s.1.insert q.1 (x, q.2), if q.2 > s.2 then q.2 else s.2)) acc := by
      intro x qs acc
      exact forIn_list_id_eq_foldl qs acc (fun q s => (s.1.insert q.1 (x, q.2), if q.2 > s.2 then q.2 else s.2))
    have hstep : ∀ (p : Nat × Nat) (st : Std.HashMap Nat (Nat × Nat) × Nat × Nat),
        (do
          let mut coords := st.1
          let mut maxX := st.2.1
          let mut maxY := st.2.2
          if p.2 > maxX then maxX := p.2
          let colDist := (bfsFrom dir1Adj p.1).1
          for (v, y) in colDist.toList do
            if y > maxY then maxY := y
            coords := coords.insert v (p.2, y)
          pure (ForInStep.yield (coords, maxX, maxY)) : Id _).run =
        ForInStep.yield (
          let maxX' := if p.2 > st.2.1 then p.2 else st.2.1
          let r := (bfsFrom dir1Adj p.1).1.toList.foldl (fun (s : Std.HashMap Nat (Nat × Nat) × Nat) q =>
            (s.1.insert q.1 (p.2, q.2), if q.2 > s.2 then q.2 else s.2)) (st.1, st.2.2)
          (r.1, maxX', r.2)) := by
      intro p st
      have hbody_eq : (fun (q : Nat × Nat) (s : Std.HashMap Nat (Nat × Nat) × Nat) => (
          if q.2 > s.2 then pure (ForInStep.yield (s.1.insert q.1 (p.2, q.2), q.2))
          else pure (ForInStep.yield (s.1.insert q.1 (p.2, q.2), s.2)) : Id _)) =
        (fun q s => pure (ForInStep.yield (s.1.insert q.1 (p.2, q.2), if q.2 > s.2 then q.2 else s.2))) := by
        funext q s; split <;> rfl
      by_cases hx : p.2 > st.2.1
      · simp only [hx, ↓reduceIte]
        have h := hinner p.2 (bfsFrom dir1Adj p.1).1.toList (st.1, st.2.2)
        change ForInStep.yield (let r := (forIn (m := Id) (bfsFrom dir1Adj p.1).1.toList (st.1, st.2.2) _).run; (r.1, p.2, r.2)) = _
        rw [hbody_eq, h]
      · simp only [hx, ↓reduceIte]
        have h := hinner p.2 (bfsFrom dir1Adj p.1).1.toList (st.1, st.2.2)
        change ForInStep.yield (let r := (forIn (m := Id) (bfsFrom dir1Adj p.1).1.toList (st.1, st.2.2) _).run; (r.1, st.2.1, r.2)) = _
        rw [hbody_eq, h]
    have hf : (fun (p : Nat × Nat) (st : Std.HashMap Nat (Nat × Nat) × Nat × Nat) => (do
        let mut coords := st.1
        let mut maxX := st.2.1
        let mut maxY := st.2.2
        if p.2 > maxX then maxX := p.2
        let colDist := (bfsFrom dir1Adj p.1).1
        for (v, y) in colDist.toList do
          if y > maxY then maxY := y
          coords := coords.insert v (p.2, y)
        pure (ForInStep.yield (coords, maxX, maxY)) : Id _)) =
      (fun p st => pure (ForInStep.yield (
        let maxX' := if p.2 > st.2.1 then p.2 else st.2.1
        let r := (bfsFrom dir1Adj p.1).1.toList.foldl (fun (s : Std.HashMap Nat (Nat × Nat) × Nat) q =>
          (s.1.insert q.1 (p.2, q.2), if q.2 > s.2 then q.2 else s.2)) (st.1, st.2.2)
        (r.1, maxX', r.2)))) := by
      funext p st; exact hstep p st
    rw [hf]
    exact forIn_list_id_eq_foldl (bfsFrom dir0Adj corner).1.toList (∅, 0, 0) _
  have hbuildDir : ∀ (nodes : List Nat) (allEdges : List (Nat × Nat)) (edgeDir : Std.HashMap (Nat × Nat) Bool),
      allEdges.foldl (fun (st : Std.HashMap Nat (List Nat) × Std.HashMap Nat (List Nat)) e =>
        if edgeDir.getD e false = true then
          let d1 := st.2.insert e.1 (e.2 :: st.2.getD e.1 [])
          let d1 := d1.insert e.2 (e.1 :: d1.getD e.2 [])
          (st.1, d1)
        else
          let d0 := st.1.insert e.1 (e.2 :: st.1.getD e.1 [])
          let d0 := d0.insert e.2 (e.1 :: d0.getD e.2 [])
          (d0, st.2))
        (nodes.foldl (fun (st : Std.HashMap Nat (List Nat) × Std.HashMap Nat (List Nat)) u =>
          (st.1.insert u [], st.2.insert u [])) (∅, ∅)) =
      buildDirAdj nodes allEdges edgeDir := fun _ _ _ => rfl
  unfold solvePart2 solvePart2Pure splitDirsPure
  dsimp only [Id.run, bind, pure] at hdual hall her hed hdir_init hdir_edges hcoords ⊢
  rw [hdual]
  set dualEdges := xs.foldl dualEdgesStep ∅
  rw [hall dualEdges, her dualEdges]
  set allEdges := buildAllEdges dualEdges
  set edgeRel := buildEdgeRel dualEdges
  have hfin : ∀ (f0 : Nat × Nat × Nat) (frest : List (Nat × Nat × Nat))
      (c : Std.HashMap Nat (Nat × Nat) × Nat × Nat),
      (forIn (m := Id) (List.range 8) ((none : Option (Nat × Nat)), ()) (fun sym _ =>
          let s0 := applySym sym (c.1.getD f0.1 (0, 0))
          let dx : Int := (f0.2.1 : Int) - s0.1
          let dy : Int := (f0.2.2 : Int) - s0.2
          let okFixed := (f0 :: frest).all (fun x =>
            let s := applySym sym (c.1.getD x.1 (0, 0))
            s.1 + dx == (x.2.1 : Int) && s.2 + dy == (x.2.2 : Int))
          let okNonNeg := ([(0, 0), (c.2.1, 0), (0, c.2.2), (c.2.1, c.2.2)] : List (Nat × Nat)).all (fun pt =>
            let s := applySym sym pt
            s.1 + dx ≥ 0 && s.2 + dy ≥ 0)
          if okFixed && okNonNeg then
            let sr := applySym sym (c.1.getD resultIndex (0, 0))
            ForInStep.done (some (((sr.1 + dx).toNat, (sr.2 + dy).toNat)), ())
          else ForInStep.yield (none, ()))).1 =
      ((List.range 8).find? (fun sym =>
          let s0 := applySym sym (c.1.getD f0.1 (0, 0))
          let dx : Int := (f0.2.1 : Int) - s0.1
          let dy : Int := (f0.2.2 : Int) - s0.2
          let okFixed := (f0 :: frest).all (fun x =>
            let s := applySym sym (c.1.getD x.1 (0, 0))
            s.1 + dx == (x.2.1 : Int) && s.2 + dy == (x.2.2 : Int))
          let okNonNeg := ([(0, 0), (c.2.1, 0), (0, c.2.2), (c.2.1, c.2.2)] : List (Nat × Nat)).all (fun pt =>
            let s := applySym sym pt
            s.1 + dx ≥ 0 && s.2 + dy ≥ 0)
          okFixed && okNonNeg)).map (fun sym =>
          let s0 := applySym sym (c.1.getD f0.1 (0, 0))
          let dx : Int := (f0.2.1 : Int) - s0.1
          let dy : Int := (f0.2.2 : Int) - s0.2
          let sr := applySym sym (c.1.getD resultIndex (0, 0))
          ((sr.1 + dx).toNat, (sr.2 + dy).toNat)) := by
    intro f0 frest c
    exact forIn_early_return_eq_find? (List.range 8) _ _
  dsimp only at hfin
  cases hhd : allEdges.head? with
  | none =>
    dsimp only
    rw [hdir_init dualEdges.keys, hdir_edges allEdges, hbuildDir, hcoords]
    cases fixed with
    | nil => rfl
    | cons f0 frest =>
      dsimp only
      rw [hfin f0 frest]
      cases (List.range 8).find? _ <;> rfl
  | some startEdge =>
    dsimp only
    rw [hed edgeRel allEdges startEdge, hdir_init dualEdges.keys, hdir_edges allEdges, hbuildDir, hcoords]
    cases fixed with
    | nil => rfl
    | cons f0 frest =>
      dsimp only
      rw [hfin f0 frest]
      cases (List.range 8).find? _ <;> rfl

private lemma buildCoordsPure_spec (dir0Adj dir1Adj : Std.HashMap Nat (List Nat))
    (L0 L1 : Nat) (K : Nat → Nat → Nat)
    (LG0 : LineGraph dir0Adj) (LG1 : LineGraph dir1Adj)
    (hL0 : LG0.L = L0) (hM0 : LG0.M = L1) (hK0 : LG0.key = K)
    (hL1 : LG1.L = L1) (hM1 : LG1.M = L0) (hK1 : LG1.key = fun y x => K x y)
    (c0 c1 : Nat) (hc0 : c0 = 0 ∨ c0 = L0) (hc1 : c1 = 0 ∨ c1 = L1) :
    let c := buildCoordsPure dir0Adj dir1Adj (K c0 c1)
    (∀ i ≤ L0, ∀ j ≤ L1, c.1[K i j]? = some (Nat.dist i c0, Nat.dist j c1)) ∧
    c.2.1 = L0 ∧ c.2.2 = L1 := by
  have hc0_le : c0 ≤ L0 := by rcases hc0 with rfl | rfl <;> omega
  have hc1_le : c1 ≤ L1 := by rcases hc1 with rfl | rfl <;> omega
  have hbfs0 := bfsFrom_line_spec dir0Adj LG0 c0 c1 (hL0 ▸ hc0_le) (hM0 ▸ hc1_le)
  rw [hL0, hK0] at hbfs0
  have hrow_iff : ∀ u x, (u, x) ∈ (bfsFrom dir0Adj (K c0 c1)).1.toList ↔
      ∃ i ≤ L0, u = K i c1 ∧ Nat.dist i c0 = x := by
    intro u x
    rw [Std.HashMap.mem_toList_iff_getElem?_eq_some]
    exact hbfs0.1 u x
  have hcol_iff : ∀ i (hi : i ≤ L0) v y, (v, y) ∈ (bfsFrom dir1Adj (K i c1)).1.toList ↔
      ∃ j ≤ L1, v = K i j ∧ Nat.dist j c1 = y := by
    intro i hi v y
    have hbfs1 := bfsFrom_line_spec dir1Adj LG1 c1 i (hL1 ▸ hc1_le) (hM1 ▸ hi)
    rw [hL1, hK1] at hbfs1
    rw [Std.HashMap.mem_toList_iff_getElem?_eq_some]
    exact hbfs1.1 v y
  have hK_inj : ∀ i1 j1 i2 j2, i1 ≤ L0 → j1 ≤ L1 → i2 ≤ L0 → j2 ≤ L1 →
      K i1 j1 = K i2 j2 → i1 = i2 ∧ j1 = j2 := by
    intro i1 j1 i2 j2 hi1 hj1 hi2 hj2 heq
    have := LG0.hkey_inj i1 j1 i2 j2 (hL0 ▸ hi1) (hM0 ▸ hj1) (hL0 ▸ hi2) (hM0 ▸ hj2)
    rw [hK0] at this; exact this heq
  -- Inner fold invariant over colDist.toList
  have hinner : ∀ (i : Nat) (hi : i ≤ L0) (qs : List (Nat × Nat))
      (hqs : ∀ q ∈ qs, ∃ j ≤ L1, q.1 = K i j ∧ Nat.dist j c1 = q.2)
      (m0 : Std.HashMap Nat (Nat × Nat)) (my0 : Nat)
      (hm0 : ∀ (v : Nat) (p : Nat × Nat), m0[v]? = some p → ∃ i' ≤ L0, ∃ j' ≤ L1, v = K i' j' ∧ p = (Nat.dist i' c0, Nat.dist j' c1))
      (hmy0 : my0 ≤ L1),
      let r := qs.foldl (fun (s : Std.HashMap Nat (Nat × Nat) × Nat) q =>
        (s.1.insert q.1 (Nat.dist i c0, q.2), if q.2 > s.2 then q.2 else s.2)) (m0, my0)
      (∀ (v : Nat) (p : Nat × Nat), r.1[v]? = some p → ∃ i' ≤ L0, ∃ j' ≤ L1, v = K i' j' ∧ p = (Nat.dist i' c0, Nat.dist j' c1)) ∧
      (∀ (v : Nat) (p : Nat × Nat), m0[v]? = some p → r.1[v]? = some p) ∧
      (∀ q ∈ qs, r.1[q.1]? = some (Nat.dist i c0, q.2)) ∧
      my0 ≤ r.2 ∧ r.2 ≤ L1 ∧ (∀ q ∈ qs, q.2 ≤ r.2) := by
    intro i hi qs
    induction qs with
    | nil =>
      intro _ m0 my0 hm0 hmy0
      exact ⟨hm0, fun _ _ h => h, fun _ h => absurd h (by simp), le_rfl, hmy0, fun _ h => absurd h (by simp)⟩
    | cons q qs ih =>
      intro hqs m0 my0 hm0 hmy0
      simp only [List.foldl_cons]
      obtain ⟨jq, hjq, hq1, hq2⟩ := hqs q List.mem_cons_self
      have hq2_le : q.2 ≤ L1 := by unfold Nat.dist at hq2; omega
      have hqs' : ∀ q' ∈ qs, ∃ j ≤ L1, q'.1 = K i j ∧ Nat.dist j c1 = q'.2 :=
        fun q' hq' => hqs q' (List.mem_cons_of_mem q hq')
      have hm1 : ∀ v p, (m0.insert q.1 (Nat.dist i c0, q.2))[v]? = some p →
          ∃ i' ≤ L0, ∃ j' ≤ L1, v = K i' j' ∧ p = (Nat.dist i' c0, Nat.dist j' c1) := by
        intro v p hp
        rw [Std.HashMap.getElem?_insert] at hp
        split at hp
        · rename_i heq
          simp only [beq_iff_eq] at heq; subst heq
          simp only [Option.some.injEq] at hp; subst hp
          exact ⟨i, hi, jq, hjq, hq1, by rw [hq2]⟩
        · exact hm0 v p hp
      have hm1_mono : ∀ (v : Nat) (p : Nat × Nat), m0[v]? = some p →
          (m0.insert q.1 (Nat.dist i c0, q.2))[v]? = some p := by
        intro v p hp
        rw [Std.HashMap.getElem?_insert]
        split
        · rename_i heq
          simp only [beq_iff_eq] at heq; subst heq
          obtain ⟨i', hi', j', hj', hv_eq, hp_eq⟩ := hm0 q.1 p hp
          rw [hq1] at hv_eq
          obtain ⟨rfl, rfl⟩ := hK_inj i jq i' j' hi hjq hi' hj' hv_eq
          rw [hp_eq, hq2]
        · exact hp
      have hmy1_le : (if q.2 > my0 then q.2 else my0) ≤ L1 := by split_ifs <;> omega
      have hr := ih hqs' _ _ hm1 hmy1_le
      refine ⟨hr.1, fun v p hp => hr.2.1 v p (hm1_mono v p hp), ?_, ?_, hr.2.2.2.2.1, ?_⟩
      · intro q' hq'
        rcases List.mem_cons.mp hq' with rfl | hq'
        · apply hr.2.1
          rw [Std.HashMap.getElem?_insert]; simp
        · exact hr.2.2.1 q' hq'
      · have hle := hr.2.2.2.1; by_cases hgt : q.2 > my0 <;> simp only [hgt, ↓reduceIte] at hle ⊢ <;> omega
      · intro q' hq'
        rcases List.mem_cons.mp hq' with rfl | hq'
        · have hle := hr.2.2.2.1; by_cases hgt : q'.2 > my0 <;> simp only [hgt, ↓reduceIte] at hle ⊢ <;> omega
        · exact hr.2.2.2.2.2 q' hq'
  -- Outer fold invariant over rowDist.toList
  have houter : ∀ (ps : List (Nat × Nat))
      (hps : ∀ p ∈ ps, ∃ i ≤ L0, p.1 = K i c1 ∧ Nat.dist i c0 = p.2)
      (m0 : Std.HashMap Nat (Nat × Nat)) (mx0 my0 : Nat)
      (hm0 : ∀ (v : Nat) (p : Nat × Nat), m0[v]? = some p → ∃ i' ≤ L0, ∃ j' ≤ L1, v = K i' j' ∧ p = (Nat.dist i' c0, Nat.dist j' c1))
      (hmx0 : mx0 ≤ L0) (hmy0 : my0 ≤ L1),
      let r := ps.foldl (fun (st : Std.HashMap Nat (Nat × Nat) × Nat × Nat) p =>
        let maxX' := if p.2 > st.2.1 then p.2 else st.2.1
        let colDist := (bfsFrom dir1Adj p.1).1
        let r := colDist.toList.foldl (fun (s : Std.HashMap Nat (Nat × Nat) × Nat) q =>
          (s.1.insert q.1 (p.2, q.2), if q.2 > s.2 then q.2 else s.2)) (st.1, st.2.2)
        (r.1, maxX', r.2)) (m0, mx0, my0)
      (∀ (v : Nat) (p : Nat × Nat), r.1[v]? = some p → ∃ i' ≤ L0, ∃ j' ≤ L1, v = K i' j' ∧ p = (Nat.dist i' c0, Nat.dist j' c1)) ∧
      (∀ (v : Nat) (p : Nat × Nat), m0[v]? = some p → r.1[v]? = some p) ∧
      (∀ p ∈ ps, ∀ i ≤ L0, p.1 = K i c1 → ∀ j ≤ L1, r.1[K i j]? = some (Nat.dist i c0, Nat.dist j c1)) ∧
      mx0 ≤ r.2.1 ∧ r.2.1 ≤ L0 ∧ (∀ p ∈ ps, p.2 ≤ r.2.1) ∧
      my0 ≤ r.2.2 ∧ r.2.2 ≤ L1 ∧ (ps ≠ [] → r.2.2 = L1) := by
    intro ps
    induction ps with
    | nil =>
      intro _ m0 mx0 my0 hm0 hmx0 hmy0
      exact ⟨hm0, fun _ _ h => h, fun _ h => absurd h (by simp), le_rfl, hmx0, fun _ h => absurd h (by simp),
        le_rfl, hmy0, fun h => absurd rfl h⟩
    | cons p ps ih =>
      intro hps m0 mx0 my0 hm0 hmx0 hmy0
      simp only [List.foldl_cons]
      obtain ⟨ip, hip, hp1, hp2⟩ := hps p List.mem_cons_self
      have hp2_le : p.2 ≤ L0 := by unfold Nat.dist at hp2; omega
      have hps' : ∀ p' ∈ ps, ∃ i ≤ L0, p'.1 = K i c1 ∧ Nat.dist i c0 = p'.2 :=
        fun p' hp' => hps p' (List.mem_cons_of_mem p hp')
      have hcol_p : ∀ q ∈ (bfsFrom dir1Adj p.1).1.toList, ∃ j ≤ L1, q.1 = K ip j ∧ Nat.dist j c1 = q.2 := by
        intro q hq; rw [hp1] at hq; exact (hcol_iff ip hip q.1 q.2).mp hq
      have h1 := hinner ip hip (bfsFrom dir1Adj p.1).1.toList hcol_p m0 my0 hm0 hmy0
      rw [hp2] at h1
      have hmx1_le : (if p.2 > mx0 then p.2 else mx0) ≤ L0 := by split_ifs <;> omega
      have h2 := ih hps' _ _ _ h1.1 hmx1_le h1.2.2.2.2.1
      refine ⟨h2.1, fun v q hq => h2.2.1 v q (h1.2.1 v q hq), ?_, ?_, h2.2.2.2.2.1, ?_, ?_, h2.2.2.2.2.2.2.2.1, ?_⟩
      · intro p' hp' i hi hp'1 j hj
        rcases List.mem_cons.mp hp' with rfl | hp'
        · rw [hp1] at hp'1
          obtain ⟨rfl, _⟩ := hK_inj ip c1 i c1 hip hc1_le hi hc1_le hp'1
          have hq_in : (K ip j, Nat.dist j c1) ∈ (bfsFrom dir1Adj p'.1).1.toList := by
            rw [hp1]; exact (hcol_iff ip hip _ _).mpr ⟨j, hj, rfl, rfl⟩
          have hmem1 := h1.2.2.1 (K ip j, Nat.dist j c1) hq_in
          dsimp only at hmem1
          rw [hp2]
          exact h2.2.1 _ _ hmem1
        · exact h2.2.2.1 p' hp' i hi hp'1 j hj
      · have hle := h2.2.2.2.1; by_cases hgt : p.2 > mx0 <;> simp only [hgt, ↓reduceIte] at hle ⊢ <;> omega
      · intro p' hp'
        rcases List.mem_cons.mp hp' with rfl | hp'
        · have hle := h2.2.2.2.1; by_cases hgt : p'.2 > mx0 <;> simp only [hgt, ↓reduceIte] at hle ⊢ <;> omega
        · exact h2.2.2.2.2.2.1 p' hp'
      · exact le_trans h1.2.2.2.1 h2.2.2.2.2.2.2.1
      · intro _
        apply le_antisymm h2.2.2.2.2.2.2.2.1
        have hj_far : ∃ j ≤ L1, Nat.dist j c1 = L1 := by
          rcases hc1 with rfl | rfl
          · exact ⟨L1, le_rfl, by simp [Nat.dist]⟩
          · exact ⟨0, Nat.zero_le _, by simp [Nat.dist]⟩
        rcases hj_far with ⟨jf, hjf, hdjf⟩
        have hq_in : (K ip jf, L1) ∈ (bfsFrom dir1Adj p.1).1.toList := by
          rw [hp1]; exact (hcol_iff ip hip _ _).mpr ⟨jf, hjf, rfl, hdjf⟩
        have hle1 := h1.2.2.2.2.2 (K ip jf, L1) hq_in
        exact le_trans hle1 h2.2.2.2.2.2.2.1
  unfold buildCoordsPure
  have ho := houter (bfsFrom dir0Adj (K c0 c1)).1.toList (fun p hp => (hrow_iff p.1 p.2).mp hp)
    ∅ 0 0 (fun _ _ h => by simp at h) (Nat.zero_le _) (Nat.zero_le _)
  refine ⟨fun i hi j hj => ?_, ?_, ?_⟩
  · have hp_in : (K i c1, Nat.dist i c0) ∈ (bfsFrom dir0Adj (K c0 c1)).1.toList :=
      (hrow_iff _ _).mpr ⟨i, hi, rfl, rfl⟩
    exact ho.2.2.1 _ hp_in i hi rfl j hj
  · apply le_antisymm ho.2.2.2.2.1
    have hi_far : ∃ i ≤ L0, Nat.dist i c0 = L0 := by
      rcases hc0 with rfl | rfl
      · exact ⟨L0, le_rfl, by simp [Nat.dist]⟩
      · exact ⟨0, Nat.zero_le _, by simp [Nat.dist]⟩
    rcases hi_far with ⟨if_, hif, hdif⟩
    have hp_in : (K if_ c1, L0) ∈ (bfsFrom dir0Adj (K c0 c1)).1.toList :=
      (hrow_iff _ _).mpr ⟨if_, hif, rfl, hdif⟩
    exact ho.2.2.2.2.2.1 _ hp_in
  · apply ho.2.2.2.2.2.2.2.2
    intro hnil
    have hp_in : (K c0 c1, 0) ∈ (bfsFrom dir0Adj (K c0 c1)).1.toList :=
      (hrow_iff _ _).mpr ⟨c0, hc0_le, rfl, Nat.dist_self c0⟩
    rw [hnil] at hp_in; simp at hp_in

private lemma applySym_nonneg (sym L0 L1 : Nat) (hsym : sym < 8) (dx dy : Int)
    (hcorners : ∀ c ∈ ([(0, 0), (L0, 0), (0, L1), (L0, L1)] : List (Nat × Nat)),
      (applySym sym c).1 + dx ≥ 0 ∧ (applySym sym c).2 + dy ≥ 0)
    (x y : Nat) (hx : x ≤ L0) (hy : y ≤ L1) :
    (applySym sym (x, y)).1 + dx ≥ 0 ∧ (applySym sym (x, y)).2 + dy ≥ 0 := by
  have h00 := hcorners (0, 0) (by simp)
  have h10 := hcorners (L0, 0) (by simp)
  have h01 := hcorners (0, L1) (by simp)
  have h11 := hcorners (L0, L1) (by simp)
  unfold applySym at h00 h10 h01 h11 ⊢
  match sym with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
    simp only at h00 h10 h01 h11 ⊢; omega
  | _ + 8 => omega

private lemma applySym_inj (sym : Nat) (hsym : sym < 8) (p1 p2 : Nat × Nat)
    (h : applySym sym p1 = applySym sym p2) : p1 = p2 := by
  unfold applySym at h
  match sym with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (by omega) (by omega)
  | _ + 8 => omega

private lemma dist_toNat_add (a b d : Int) (ha : a + d ≥ 0) (hb : b + d ≥ 0) :
    Nat.dist (a + d).toNat (b + d).toNat = (a - b).natAbs := by
  unfold Nat.dist; omega

private lemma dist_dist_endpoint (a b c L : Nat) (ha : a ≤ L) (hb : b ≤ L) (hc : c = 0 ∨ c = L) :
    Nat.dist (Nat.dist a c) (Nat.dist b c) = Nat.dist a b := by
  rcases hc with rfl | rfl <;> (unfold Nat.dist; omega)

private lemma applySym_dist (sym : Nat) (hsym : sym < 8) (dx dy : Int) (p1 p2 : Nat × Nat)
    (h1 : (applySym sym p1).1 + dx ≥ 0 ∧ (applySym sym p1).2 + dy ≥ 0)
    (h2 : (applySym sym p2).1 + dx ≥ 0 ∧ (applySym sym p2).2 + dy ≥ 0) :
    Nat.dist ((applySym sym p1).1 + dx).toNat ((applySym sym p2).1 + dx).toNat +
    Nat.dist ((applySym sym p1).2 + dy).toNat ((applySym sym p2).2 + dy).toNat =
    Nat.dist p1.1 p2.1 + Nat.dist p1.2 p2.2 := by
  rw [dist_toNat_add _ _ dx h1.1 h2.1, dist_toNat_add _ _ dy h1.2 h2.2]
  have hnat : ∀ (u v : Nat), Nat.dist u v = ((u : Int) - (v : Int)).natAbs := fun u v => by
    unfold Nat.dist; omega
  rw [hnat p1.1 p2.1, hnat p1.2 p2.2]
  unfold applySym
  match sym with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
    simp only; try omega
  | _ + 8 => omega

private lemma applySym_rect (sym L0 L1 : Nat) (hsym : sym < 8) (dx dy : Int)
    (hcorners : ∀ c ∈ ([(0, 0), (L0, 0), (0, L1), (L0, L1)] : List (Nat × Nat)),
      (applySym sym c).1 + dx ≥ 0 ∧ (applySym sym c).2 + dy ≥ 0) :
    let tr := fun p : Nat × Nat => (((applySym sym p).1 + dx).toNat, ((applySym sym p).2 + dy).toNat)
    ∃ cl cr ct cb : Nat × Nat,
      (cl.1 ≤ L0 ∧ cl.2 ≤ L1) ∧ (cr.1 ≤ L0 ∧ cr.2 ≤ L1) ∧
      (ct.1 ≤ L0 ∧ ct.2 ≤ L1) ∧ (cb.1 ≤ L0 ∧ cb.2 ≤ L1) ∧
      (∀ x ≤ L0, ∀ y ≤ L1,
        (tr (x, y)).1 ≥ (tr cl).1 ∧ (tr (x, y)).1 ≤ (tr cr).1 ∧
        (tr (x, y)).2 ≤ (tr cb).2 ∧ (tr (x, y)).2 ≥ (tr ct).2) ∧
      (∀ X Y, (X ≤ (tr cr).1 ∧ X ≥ (tr cl).1 ∧ Y ≤ (tr cb).2 ∧ Y ≥ (tr ct).2) →
        ∃ x ≤ L0, ∃ y ≤ L1, tr (x, y) = (X, Y)) := by
  have h00 := hcorners (0, 0) (by simp)
  have h10 := hcorners (L0, 0) (by simp)
  have h01 := hcorners (0, L1) (by simp)
  have h11 := hcorners (L0, L1) (by simp)
  dsimp only
  match sym with
  | 0 =>
    refine ⟨(0, 0), (L0, 0), (0, 0), (0, L1), ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ?_, ?_⟩
    · intro x hx y hy; unfold applySym at h00 h10 h01 h11 ⊢; simp only at h00 h10 h01 h11 ⊢; omega
    · intro X Y hXY; unfold applySym at h00 h10 h01 h11 hXY ⊢; simp only at h00 h10 h01 h11 hXY ⊢
      exact ⟨X - dx.toNat, by omega, Y - dy.toNat, by omega, Prod.ext (by omega) (by omega)⟩
  | 1 =>
    refine ⟨(L0, 0), (0, 0), (0, 0), (0, L1), ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ?_, ?_⟩
    · intro x hx y hy; unfold applySym at h00 h10 h01 h11 ⊢; simp only at h00 h10 h01 h11 ⊢; omega
    · intro X Y hXY; unfold applySym at h00 h10 h01 h11 hXY ⊢; simp only at h00 h10 h01 h11 hXY ⊢
      exact ⟨dx.toNat - X, by omega, Y - dy.toNat, by omega, Prod.ext (by omega) (by omega)⟩
  | 2 =>
    refine ⟨(0, 0), (L0, 0), (0, L1), (0, 0), ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ?_, ?_⟩
    · intro x hx y hy; unfold applySym at h00 h10 h01 h11 ⊢; simp only at h00 h10 h01 h11 ⊢; omega
    · intro X Y hXY; unfold applySym at h00 h10 h01 h11 hXY ⊢; simp only at h00 h10 h01 h11 hXY ⊢
      exact ⟨X - dx.toNat, by omega, dy.toNat - Y, by omega, Prod.ext (by omega) (by omega)⟩
  | 3 =>
    refine ⟨(L0, 0), (0, 0), (0, L1), (0, 0), ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ?_, ?_⟩
    · intro x hx y hy; unfold applySym at h00 h10 h01 h11 ⊢; simp only at h00 h10 h01 h11 ⊢; omega
    · intro X Y hXY; unfold applySym at h00 h10 h01 h11 hXY ⊢; simp only at h00 h10 h01 h11 hXY ⊢
      exact ⟨dx.toNat - X, by omega, dy.toNat - Y, by omega, Prod.ext (by omega) (by omega)⟩
  | 4 =>
    refine ⟨(0, 0), (0, L1), (0, 0), (L0, 0), ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ?_, ?_⟩
    · intro x hx y hy; unfold applySym at h00 h10 h01 h11 ⊢; simp only at h00 h10 h01 h11 ⊢; omega
    · intro X Y hXY; unfold applySym at h00 h10 h01 h11 hXY ⊢; simp only at h00 h10 h01 h11 hXY ⊢
      exact ⟨Y - dy.toNat, by omega, X - dx.toNat, by omega, Prod.ext (by omega) (by omega)⟩
  | 5 =>
    refine ⟨(0, L1), (0, 0), (0, 0), (L0, 0), ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ?_, ?_⟩
    · intro x hx y hy; unfold applySym at h00 h10 h01 h11 ⊢; simp only at h00 h10 h01 h11 ⊢; omega
    · intro X Y hXY; unfold applySym at h00 h10 h01 h11 hXY ⊢; simp only at h00 h10 h01 h11 hXY ⊢
      exact ⟨Y - dy.toNat, by omega, dx.toNat - X, by omega, Prod.ext (by omega) (by omega)⟩
  | 6 =>
    refine ⟨(0, 0), (0, L1), (L0, 0), (0, 0), ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ?_, ?_⟩
    · intro x hx y hy; unfold applySym at h00 h10 h01 h11 ⊢; simp only at h00 h10 h01 h11 ⊢; omega
    · intro X Y hXY; unfold applySym at h00 h10 h01 h11 hXY ⊢; simp only at h00 h10 h01 h11 hXY ⊢
      exact ⟨dy.toNat - Y, by omega, X - dx.toNat, by omega, Prod.ext (by omega) (by omega)⟩
  | 7 =>
    refine ⟨(0, L1), (0, 0), (L0, 0), (0, 0), ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ?_, ?_⟩
    · intro x hx y hy; unfold applySym at h00 h10 h01 h11 ⊢; simp only at h00 h10 h01 h11 ⊢; omega
    · intro X Y hXY; unfold applySym at h00 h10 h01 h11 hXY ⊢; simp only at h00 h10 h01 h11 hXY ⊢
      exact ⟨dy.toNat - Y, by omega, dx.toNat - X, by omega, Prod.ext (by omega) (by omega)⟩
  | _ + 8 => omega

private lemma part2_correct_general (xs : List (Nat × List Nat))
    (fixed : List (Nat × (Nat × Nat))) (resultIndex : Nat) :
    (∃ r, specPart2 xs fixed resultIndex r) →
    specPart2 xs fixed resultIndex (solvePart2 xs fixed resultIndex) := by
  rintro ⟨r, grid, hkeys, huniq_key, huniq_pos, hadj,
    ⟨left, hleft, right, hright, top, htop, bottom, hbottom, hbound, hfull⟩,
    hfixed, ⟨resEntry, hres_mem, hres_idx, hr_eq⟩⟩
  set xMin := left.snd.fst
  set xMax := right.snd.fst
  set yMin := top.snd.snd
  set yMax := bottom.snd.snd
  have hxMin_le : xMin ≤ xMax := (hbound left hleft).2.1
  have hyMin_le : yMin ≤ yMax := (hbound bottom hbottom).2.2.2
  -- Shift grid to [0..xMax - xMin] × [0..yMax - yMin] to construct GridData xs
  let shift (a : Nat × (Nat × Nat)) : Nat × (Nat × Nat) := (a.1, (a.2.1 - xMin, a.2.2 - yMin))
  let grid0 := grid.map shift
  have hshift_inj : ∀ a ∈ grid, ∀ b ∈ grid, shift a = shift b → a = b := by
    intro a ha b hb heq
    have hba := hbound a ha; have hbb := hbound b hb
    simp only [shift, Prod.mk.injEq] at heq
    exact (huniq_key a ha b hb).mp heq.1
  let G : GridData xs := {
    grid := grid0
    left := shift left, right := shift right, top := shift top, bottom := shift bottom
    hkeys := fun k => by
      rw [hkeys k]; constructor
      · rintro ⟨a, ha, rfl⟩; exact ⟨shift a, List.mem_map.mpr ⟨a, ha, rfl⟩, rfl⟩
      · rintro ⟨a', ha', rfl⟩
        rcases List.mem_map.mp ha' with ⟨a, ha, rfl⟩
        exact ⟨a, ha, rfl⟩
    huniq_key := fun a' ha' b' hb' => by
      rcases List.mem_map.mp ha' with ⟨a, ha, rfl⟩
      rcases List.mem_map.mp hb' with ⟨b, hb, rfl⟩
      constructor
      · intro h; exact congrArg shift ((huniq_key a ha b hb).mp h)
      · intro h; exact congrArg Prod.fst h
    huniq_pos := fun a' ha' b' hb' => by
      rcases List.mem_map.mp ha' with ⟨a, ha, rfl⟩
      rcases List.mem_map.mp hb' with ⟨b, hb, rfl⟩
      have hba := hbound a ha; have hbb := hbound b hb
      constructor
      · intro h
        simp only [shift, Prod.mk.injEq] at h
        have hsnd : a.snd = b.snd := Prod.ext (by omega) (by omega)
        exact congrArg shift ((huniq_pos a ha b hb).mp hsnd)
      · intro h; exact congrArg Prod.snd h
    hadj := fun a' ha' b' hb' => by
      rcases List.mem_map.mp ha' with ⟨a, ha, rfl⟩
      rcases List.mem_map.mp hb' with ⟨b, hb, rfl⟩
      have hba := hbound a ha; have hbb := hbound b hb
      have hdist_eq : Nat.dist (a.2.1 - xMin) (b.2.1 - xMin) + Nat.dist (a.2.2 - yMin) (b.2.2 - yMin) =
          Nat.dist a.2.1 b.2.1 + Nat.dist a.2.2 b.2.2 := by
        unfold Nat.dist; omega
      simpa only [shift, hdist_eq] using hadj a ha b hb
    hleft_mem := List.mem_map.mpr ⟨left, hleft, rfl⟩
    hright_mem := List.mem_map.mpr ⟨right, hright, rfl⟩
    htop_mem := List.mem_map.mpr ⟨top, htop, rfl⟩
    hbottom_mem := List.mem_map.mpr ⟨bottom, hbottom, rfl⟩
    hleft_x := by simp [shift, xMin]
    htop_y := by simp [shift, yMin]
    hbound := fun a' ha' => by
      rcases List.mem_map.mp ha' with ⟨a, ha, rfl⟩
      have hba := hbound a ha
      exact ⟨by dsimp [shift]; omega, by dsimp [shift]; omega⟩
    hfull := fun x hx y hy => by
      dsimp [shift] at hx hy
      obtain ⟨a, ha, hasnd⟩ := hfull (x + xMin) (y + yMin) ⟨by omega, by omega, by omega, by omega⟩
      exact ⟨shift a, List.mem_map.mpr ⟨a, ha, rfl⟩, by dsimp [shift]; rw [hasnd]; exact Prod.ext (by omega) (by omega)⟩
  }
  have hGW : G.W = xMax - xMin := rfl
  have hGH : G.H = yMax - yMin := rfl
  have hkey_grid : ∀ x ≤ G.W, ∀ y ≤ G.H, (G.keyAt x y, (x + xMin, y + yMin)) ∈ grid := by
    intro x hx y hy
    have hm := G.keyAt_spec hx hy
    rcases List.mem_map.mp hm with ⟨a, ha, haeq⟩
    have hba := hbound a ha
    simp only [shift, Prod.mk.injEq, xMin, yMin] at haeq
    have ha_eq : a = (G.keyAt x y, (x + xMin, y + yMin)) :=
      Prod.ext haeq.1 (Prod.ext (by dsimp only [xMin]; omega) (by dsimp only [yMin]; omega))
    exact ha_eq ▸ ha
  -- Apply grid_dirAdj_spec to G
  rw [solvePart2_eq_pure]
  have hsd := grid_dirAdj_spec xs G
  set sd := splitDirsPure xs
  rcases hsd with ⟨hnodes_mem, flip, _, _, hnd1, hnd2, hW1, hH1, hW2, hH2, hd1_adj, hd2_adj⟩
  -- Unify horizontal/vertical orientation into (L0, L1, K, LG0, LG1)
  have hmain : ∀ (L0 L1 : Nat) (K : Nat → Nat → Nat)
      (LG0 : LineGraph sd.2.1) (LG1 : LineGraph sd.2.2)
      (hL0 : LG0.L = L0) (hM0 : LG0.M = L1) (hK0 : LG0.key = K)
      (hL1 : LG1.L = L1) (hM1 : LG1.M = L0) (hK1 : LG1.key = fun y x => K x y)
      (hK_inGrid : ∀ u, G.InGrid u ↔ ∃ i ≤ L0, ∃ j ≤ L1, u = K i j)
      (hK_adj : ∀ i1 j1 i2 j2, i1 ≤ L0 → j1 ≤ L1 → i2 ≤ L0 → j2 ≤ L1 →
        (G.Adj (K i1 j1) (K i2 j2) ↔ Nat.dist i1 i2 + Nat.dist j1 j2 = 1))
      (hK_to_grid : ∃ (sym0 : Nat), sym0 < 8 ∧ ∃ (dx0 dy0 : Int),
        ∀ i ≤ L0, ∀ j ≤ L1, (K i j, (((applySym sym0 (i, j)).1 + dx0).toNat, ((applySym sym0 (i, j)).2 + dy0).toNat)) ∈ grid ∧
          (applySym sym0 (i, j)).1 + dx0 ≥ 0 ∧ (applySym sym0 (i, j)).2 + dy0 ≥ 0),
      specPart2 xs fixed resultIndex (solvePart2Pure xs fixed resultIndex) := by
    intro L0 L1 K LG0 LG1 hL0 hM0 hK0 hL1 hM1 hK1 hK_inGrid hK_adj hK_to_grid
    unfold solvePart2Pure
    rw [show splitDirsPure xs = sd from rfl]
    dsimp only
    have hK_inj : ∀ i1 j1 i2 j2, i1 ≤ L0 → j1 ≤ L1 → i2 ≤ L0 → j2 ≤ L1 →
        K i1 j1 = K i2 j2 → i1 = i2 ∧ j1 = j2 := by
      intro i1 j1 i2 j2 hi1 hj1 hi2 hj2 heq
      have := LG0.hkey_inj i1 j1 i2 j2 (hL0 ▸ hi1) (hM0 ▸ hj1) (hL0 ▸ hi2) (hM0 ▸ hj2)
      rw [hK0] at this; exact this heq
    -- Corner finding: K 0 0 satisfies the corner predicate, so find? returns some corner = K c0 c1
    have h00_mem : K 0 0 ∈ sd.1 := (hnodes_mem _).mpr ((hK_inGrid _).mpr ⟨0, Nat.zero_le _, 0, Nat.zero_le _, rfl⟩)
    have h00_deg0 : (sd.2.1.getD (K 0 0) []).length ≤ 1 := by
      have := LG0.hend0 0 (Nat.zero_le _); rw [hK0] at this; exact this
    have h00_deg1 : (sd.2.2.getD (K 0 0) []).length ≤ 1 := by
      have := LG1.hend0 0 (Nat.zero_le _); rw [hK1] at this; exact this
    have hcorner_ex : ∃ c0 c1, (c0 = 0 ∨ c0 = L0) ∧ (c1 = 0 ∨ c1 = L1) ∧
        (sd.1.find? (fun u => (sd.2.1.getD u []).length ≤ 1 && (sd.2.2.getD u []).length ≤ 1)).getD (sd.1.headD 0) = K c0 c1 := by
      cases hf : sd.1.find? (fun u => (sd.2.1.getD u []).length ≤ 1 && (sd.2.2.getD u []).length ≤ 1) with
      | none =>
        exfalso
        have hnone := List.find?_eq_none.mp hf (K 0 0) h00_mem
        simp [h00_deg0, h00_deg1] at hnone
      | some u =>
        have hu_mem := List.mem_of_find?_eq_some hf
        have hu_pred := List.find?_some hf
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hu_pred
        obtain ⟨c0, hc0, c1, hc1, rfl⟩ := (hK_inGrid u).mp ((hnodes_mem u).mp hu_mem)
        have hc0_end : c0 = 0 ∨ c0 = L0 := by
          by_contra hnot
          have hpos : 0 < c0 ∧ c0 < L0 := by omega
          have hm1 : K (c0 - 1) c1 ∈ sd.2.1.getD (K c0 c1) [] := by
            have := (LG0.hadj c0 (hL0 ▸ hc0) c1 (hM0 ▸ hc1) (K (c0 - 1) c1)).mpr
            rw [hL0, hK0] at this
            exact this ⟨c0 - 1, by omega, by unfold Nat.dist; omega, rfl⟩
          have hm2 : K (c0 + 1) c1 ∈ sd.2.1.getD (K c0 c1) [] := by
            have := (LG0.hadj c0 (hL0 ▸ hc0) c1 (hM0 ▸ hc1) (K (c0 + 1) c1)).mpr
            rw [hL0, hK0] at this
            exact this ⟨c0 + 1, by omega, by unfold Nat.dist; omega, rfl⟩
          have hne : K (c0 - 1) c1 ≠ K (c0 + 1) c1 := by
            intro heq; have := hK_inj (c0 - 1) c1 (c0 + 1) c1 (by omega) hc1 (by omega) hc1 heq; omega
          cases hl : sd.2.1.getD (K c0 c1) [] with
          | nil => rw [hl] at hm1; simp at hm1
          | cons a rest =>
            cases rest with
            | nil =>
              rw [hl] at hm1 hm2
              simp only [List.mem_singleton] at hm1 hm2
              exact hne (hm1.trans hm2.symm)
            | cons b bs => rw [hl] at hu_pred; simp at hu_pred
        have hc1_end : c1 = 0 ∨ c1 = L1 := by
          by_contra hnot
          have hpos : 0 < c1 ∧ c1 < L1 := by omega
          have hm1 : K c0 (c1 - 1) ∈ sd.2.2.getD (K c0 c1) [] := by
            have := (LG1.hadj c1 (hL1 ▸ hc1) c0 (hM1 ▸ hc0) (K c0 (c1 - 1))).mpr
            rw [hL1, hK1] at this
            exact this ⟨c1 - 1, by omega, by unfold Nat.dist; omega, rfl⟩
          have hm2 : K c0 (c1 + 1) ∈ sd.2.2.getD (K c0 c1) [] := by
            have := (LG1.hadj c1 (hL1 ▸ hc1) c0 (hM1 ▸ hc0) (K c0 (c1 + 1))).mpr
            rw [hL1, hK1] at this
            exact this ⟨c1 + 1, by omega, by unfold Nat.dist; omega, rfl⟩
          have hne : K c0 (c1 - 1) ≠ K c0 (c1 + 1) := by
            intro heq; have := hK_inj c0 (c1 - 1) c0 (c1 + 1) hc0 (by omega) hc0 (by omega) heq; omega
          cases hl : sd.2.2.getD (K c0 c1) [] with
          | nil => rw [hl] at hm1; simp at hm1
          | cons a rest =>
            cases rest with
            | nil =>
              rw [hl] at hm1 hm2
              simp only [List.mem_singleton] at hm1 hm2
              exact hne (hm1.trans hm2.symm)
            | cons b bs => rw [hl] at hu_pred; simp at hu_pred
        exact ⟨c0, c1, hc0_end, hc1_end, rfl⟩
    rcases hcorner_ex with ⟨c0, c1, hc0, hc1, hcorner_eq⟩
    rw [hcorner_eq]
    have hbc := buildCoordsPure_spec sd.2.1 sd.2.2 L0 L1 K LG0 LG1 hL0 hM0 hK0 hL1 hM1 hK1 c0 c1 hc0 hc1
    set c := buildCoordsPure sd.2.1 sd.2.2 (K c0 c1)
    have hcoords_getD : ∀ i ≤ L0, ∀ j ≤ L1, c.1.getD (K i j) (0, 0) = (Nat.dist i c0, Nat.dist j c1) := by
      intro i hi j hj
      rw [Std.HashMap.getD_eq_getD_getElem?, hbc.1 i hi j hj]; rfl
    have hmaxX : c.2.1 = L0 := hbc.2.1
    have hmaxY : c.2.2 = L1 := hbc.2.2
    -- Helper: given any sym < 8 and dx dy satisfying corners ≥ 0 and fixed, build a valid specPart2 witness!
    have hsound_sym : ∀ (sym : Nat), sym < 8 → ∀ (dx dy : Int),
        (∀ pt ∈ ([(0, 0), (L0, 0), (0, L1), (L0, L1)] : List (Nat × Nat)),
          (applySym sym pt).1 + dx ≥ 0 ∧ (applySym sym pt).2 + dy ≥ 0) →
        (∀ a ∈ fixed,
          let s := applySym sym (c.1.getD a.1 (0, 0))
          s.1 + dx = (a.2.1 : Int) ∧ s.2 + dy = (a.2.2 : Int)) →
        specPart2 xs fixed resultIndex
          (((applySym sym (c.1.getD resultIndex (0, 0))).1 + dx).toNat,
           ((applySym sym (c.1.getD resultIndex (0, 0))).2 + dy).toNat) := by
      intro sym hsym dx dy hcorn hfix_ok
      let tr := fun p : Nat × Nat => (((applySym sym p).1 + dx).toNat, ((applySym sym p).2 + dy).toNat)
      let grid' := grid0.map (fun a => (a.1, tr (c.1.getD a.1 (0, 0))))
      have hcoord_le : ∀ i ≤ L0, ∀ j ≤ L1, Nat.dist i c0 ≤ L0 ∧ Nat.dist j c1 ≤ L1 := by
        intro i hi j hj; rcases hc0 with rfl | rfl <;> rcases hc1 with rfl | rfl <;> (unfold Nat.dist; omega)
      have hcoord_dist : ∀ i1 j1 i2 j2, i1 ≤ L0 → j1 ≤ L1 → i2 ≤ L0 → j2 ≤ L1 →
          Nat.dist (Nat.dist i1 c0) (Nat.dist i2 c0) + Nat.dist (Nat.dist j1 c1) (Nat.dist j2 c1) =
          Nat.dist i1 i2 + Nat.dist j1 j2 := by
        intro i1 j1 i2 j2 hi1 hj1 hi2 hj2
        rw [dist_dist_endpoint i1 i2 c0 L0 hi1 hi2 hc0, dist_dist_endpoint j1 j2 c1 L1 hj1 hj2 hc1]
      have hcoord_inj : ∀ i1 j1 i2 j2, i1 ≤ L0 → j1 ≤ L1 → i2 ≤ L0 → j2 ≤ L1 →
          (Nat.dist i1 c0, Nat.dist j1 c1) = (Nat.dist i2 c0, Nat.dist j2 c1) → i1 = i2 ∧ j1 = j2 := by
        intro i1 j1 i2 j2 hi1 hj1 hi2 hj2 heq
        simp only [Prod.mk.injEq] at heq
        rcases hc0 with rfl | rfl <;> rcases hc1 with rfl | rfl <;> (unfold Nat.dist at heq; omega)
      have hcoord_surj : ∀ cx ≤ L0, ∀ cy ≤ L1, ∃ i ≤ L0, ∃ j ≤ L1, (Nat.dist i c0, Nat.dist j c1) = (cx, cy) := by
        intro cx hcx cy hcy
        rcases hc0 with hc0' | hc0' <;> rcases hc1 with hc1' | hc1'
        · exact ⟨cx, hcx, cy, hcy, by rw [hc0', hc1']; simp [Nat.dist]⟩
        · exact ⟨cx, hcx, L1 - cy, by omega, by rw [hc0', hc1']; exact Prod.ext (by simp [Nat.dist]) (by unfold Nat.dist; omega)⟩
        · exact ⟨L0 - cx, by omega, cy, hcy, by rw [hc0', hc1']; exact Prod.ext (by unfold Nat.dist; omega) (by simp [Nat.dist])⟩
        · exact ⟨L0 - cx, by omega, L1 - cy, by omega, by rw [hc0', hc1']; exact Prod.ext (by unfold Nat.dist; omega) (by unfold Nat.dist; omega)⟩
      have hgrid'_mem_iff : ∀ a', a' ∈ grid' ↔ ∃ i ≤ L0, ∃ j ≤ L1, a' = (K i j, tr (Nat.dist i c0, Nat.dist j c1)) := by
        intro a'
        constructor
        · intro ha'
          rcases List.mem_map.mp ha' with ⟨a, ha, rfl⟩
          have hin : G.InGrid a.1 := ⟨a, ha, rfl⟩
          obtain ⟨i, hi, j, hj, ha1⟩ := (hK_inGrid a.1).mp hin
          refine ⟨i, hi, j, hj, ?_⟩
          rw [ha1, hcoords_getD i hi j hj]
        · rintro ⟨i, hi, j, hj, rfl⟩
          obtain ⟨a, ha, ha1⟩ := (hK_inGrid (K i j)).mpr ⟨i, hi, j, hj, rfl⟩
          refine List.mem_map.mpr ⟨a, ha, ?_⟩
          rw [ha1, hcoords_getD i hi j hj]
      refine ⟨grid', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro k
        rw [G.hkeys k]
        constructor
        · rintro ⟨a, ha, rfl⟩; exact ⟨(a.1, tr (c.1.getD a.1 (0, 0))), List.mem_map.mpr ⟨a, ha, rfl⟩, rfl⟩
        · rintro ⟨a', ha', rfl⟩
          rcases List.mem_map.mp ha' with ⟨a, ha, rfl⟩; exact ⟨a, ha, rfl⟩
      · intro a' ha' b' hb'
        rcases List.mem_map.mp ha' with ⟨a, ha, rfl⟩
        rcases List.mem_map.mp hb' with ⟨b, hb, rfl⟩
        constructor
        · intro h; dsimp only at h; rw [h]
        · intro h; exact congrArg Prod.fst h
      · intro a' ha' b' hb'
        obtain ⟨i1, hi1, j1, hj1, rfl⟩ := (hgrid'_mem_iff a').mp ha'
        obtain ⟨i2, hi2, j2, hj2, rfl⟩ := (hgrid'_mem_iff b').mp hb'
        constructor
        · intro h
          have hle1 := hcoord_le i1 hi1 j1 hj1
          have hle2 := hcoord_le i2 hi2 j2 hj2
          have hnn1 := applySym_nonneg sym L0 L1 hsym dx dy hcorn _ _ hle1.1 hle1.2
          have hnn2 := applySym_nonneg sym L0 L1 hsym dx dy hcorn _ _ hle2.1 hle2.2
          simp only [tr, Prod.mk.injEq] at h
          have heq_s : applySym sym (Nat.dist i1 c0, Nat.dist j1 c1) = applySym sym (Nat.dist i2 c0, Nat.dist j2 c1) :=
            Prod.ext (by omega) (by omega)
          have heq_p := applySym_inj sym hsym _ _ heq_s
          obtain ⟨rfl, rfl⟩ := hcoord_inj i1 j1 i2 j2 hi1 hj1 hi2 hj2 heq_p
          rfl
        · intro h; exact congrArg Prod.snd h
      · intro a' ha' b' hb'
        obtain ⟨i1, hi1, j1, hj1, rfl⟩ := (hgrid'_mem_iff a').mp ha'
        obtain ⟨i2, hi2, j2, hj2, rfl⟩ := (hgrid'_mem_iff b').mp hb'
        have hle1 := hcoord_le i1 hi1 j1 hj1
        have hle2 := hcoord_le i2 hi2 j2 hj2
        have hnn1 := applySym_nonneg sym L0 L1 hsym dx dy hcorn _ _ hle1.1 hle1.2
        have hnn2 := applySym_nonneg sym L0 L1 hsym dx dy hcorn _ _ hle2.1 hle2.2
        dsimp only [tr]
        rw [applySym_dist sym hsym dx dy _ _ hnn1 hnn2, hcoord_dist i1 j1 i2 j2 hi1 hj1 hi2 hj2]
        exact (hK_adj i1 j1 i2 j2 hi1 hj1 hi2 hj2).symm
      · obtain ⟨cl, cr, ct, cb, hcl, hcr, hct, hcb, hrect_b, hrect_f⟩ :=
          applySym_rect sym L0 L1 hsym dx dy hcorn
        obtain ⟨il, hil, jl, hjl, hcl_eq⟩ := hcoord_surj cl.1 hcl.1 cl.2 hcl.2
        obtain ⟨ir, hir, jr, hjr, hcr_eq⟩ := hcoord_surj cr.1 hcr.1 cr.2 hcr.2
        obtain ⟨it, hit, jt, hjt, hct_eq⟩ := hcoord_surj ct.1 hct.1 ct.2 hct.2
        obtain ⟨ib, hib, jb, hjb, hcb_eq⟩ := hcoord_surj cb.1 hcb.1 cb.2 hcb.2
        refine ⟨(K il jl, tr cl), (hgrid'_mem_iff _).mpr ⟨il, hil, jl, hjl, by rw [hcl_eq]⟩,
                (K ir jr, tr cr), (hgrid'_mem_iff _).mpr ⟨ir, hir, jr, hjr, by rw [hcr_eq]⟩,
                (K it jt, tr ct), (hgrid'_mem_iff _).mpr ⟨it, hit, jt, hjt, by rw [hct_eq]⟩,
                (K ib jb, tr cb), (hgrid'_mem_iff _).mpr ⟨ib, hib, jb, hjb, by rw [hcb_eq]⟩, ?_, ?_⟩
        · intro a' ha'
          obtain ⟨i, hi, j, hj, rfl⟩ := (hgrid'_mem_iff a').mp ha'
          have hle := hcoord_le i hi j hj
          exact hrect_b _ hle.1 _ hle.2
        · intro X Y hXY
          obtain ⟨cx, hcx, cy, hcy, htr_eq⟩ := hrect_f X Y hXY
          obtain ⟨i, hi, j, hj, hceq⟩ := hcoord_surj cx hcx cy hcy
          exact ⟨(K i j, tr (Nat.dist i c0, Nat.dist j c1)), (hgrid'_mem_iff _).mpr ⟨i, hi, j, hj, rfl⟩, by
            dsimp only [tr]; rw [hceq]; exact htr_eq⟩
      · intro a ha
        have hag : a ∈ grid := hfixed a ha
        have hok := hfix_ok a ha
        have hin : G.InGrid a.1 := ⟨shift a, List.mem_map.mpr ⟨a, hag, rfl⟩, rfl⟩
        obtain ⟨i, hi, j, hj, ha1⟩ := (hK_inGrid a.1).mp hin
        refine (hgrid'_mem_iff a).mpr ⟨i, hi, j, hj, ?_⟩
        apply Prod.ext ha1
        rw [← hcoords_getD i hi j hj, ← ha1]
        dsimp only [tr]
        exact Prod.ext (by omega) (by omega)
      · have hin : G.InGrid resultIndex := ⟨shift resEntry, List.mem_map.mpr ⟨resEntry, hres_mem, rfl⟩, hres_idx⟩
        obtain ⟨i, hi, j, hj, hr1⟩ := (hK_inGrid resultIndex).mp hin
        refine ⟨(resultIndex, tr (c.1.getD resultIndex (0, 0))), ?_, rfl, rfl⟩
        rw [hr1, hcoords_getD i hi j hj]
        exact (hgrid'_mem_iff _).mpr ⟨i, hi, j, hj, rfl⟩
    -- Now split on fixed = [] vs fixed = (k0, (fx0, fy0)) :: frest
    rcases fixed with _ | ⟨⟨k0, ⟨fx0, fy0⟩⟩, frest⟩
    · -- sym = 0, dx = 0, dy = 0 gives tr = id
      have h := hsound_sym 0 (by omega) 0 0 (fun pt _ => by simp [applySym]) (fun a ha => by simp at ha)
      have heq : ∀ p : Nat × Nat, (((applySym 0 p).1 + 0).toNat, ((applySym 0 p).2 + 0).toNat) = p :=
        fun ⟨a, b⟩ => by simp [applySym]
      rw [heq] at h; exact h
    · -- Show there EXISTS a valid sym* < 8 passing the find? predicate
      rcases hK_to_grid with ⟨sym0, hsym0, dx0, dy0, hsym0_spec⟩
      -- Compose sym0 with the corner reflection (c0, c1) to get sym* < 8 and (dx*, dy*)
      have hcompose : ∃ symStar < 8, ∃ dxStar dyStar : Int,
          ∀ i ≤ L0, ∀ j ≤ L1,
            (applySym symStar (Nat.dist i c0, Nat.dist j c1)).1 + dxStar = (applySym sym0 (i, j)).1 + dx0 ∧
            (applySym symStar (Nat.dist i c0, Nat.dist j c1)).2 + dyStar = (applySym sym0 (i, j)).2 + dy0 := by
        rcases hc0 with hc0' | hc0' <;> rcases hc1 with hc1' | hc1' <;> simp only [hc0', hc1']
        · exact ⟨sym0, hsym0, dx0, dy0, fun i _ j _ => by simp [Nat.dist]⟩
        · match sym0 with
          | 0 => exact ⟨2, by omega, dx0, dy0 + L1, fun i _ j hj => by unfold applySym Nat.dist; simp; omega⟩
          | 1 => exact ⟨3, by omega, dx0, dy0 + L1, fun i _ j hj => by unfold applySym Nat.dist; simp; omega⟩
          | 2 => exact ⟨0, by omega, dx0, dy0 - L1, fun i _ j hj => by unfold applySym Nat.dist; simp; omega⟩
          | 3 => exact ⟨1, by omega, dx0, dy0 - L1, fun i _ j hj => by unfold applySym Nat.dist; simp; omega⟩
          | 4 => exact ⟨5, by omega, dx0 + L1, dy0, fun i _ j hj => by unfold applySym Nat.dist; simp; omega⟩
          | 5 => exact ⟨4, by omega, dx0 - L1, dy0, fun i _ j hj => by unfold applySym Nat.dist; simp; omega⟩
          | 6 => exact ⟨7, by omega, dx0 + L1, dy0, fun i _ j hj => by unfold applySym Nat.dist; simp; omega⟩
          | 7 => exact ⟨6, by omega, dx0 - L1, dy0, fun i _ j hj => by unfold applySym Nat.dist; simp; omega⟩
          | _ + 8 => omega
        · match sym0 with
          | 0 => exact ⟨1, by omega, dx0 + L0, dy0, fun i hi j _ => by unfold applySym Nat.dist; simp; omega⟩
          | 1 => exact ⟨0, by omega, dx0 - L0, dy0, fun i hi j _ => by unfold applySym Nat.dist; simp; omega⟩
          | 2 => exact ⟨3, by omega, dx0 + L0, dy0, fun i hi j _ => by unfold applySym Nat.dist; simp; omega⟩
          | 3 => exact ⟨2, by omega, dx0 - L0, dy0, fun i hi j _ => by unfold applySym Nat.dist; simp; omega⟩
          | 4 => exact ⟨6, by omega, dx0, dy0 + L0, fun i hi j _ => by unfold applySym Nat.dist; simp; omega⟩
          | 5 => exact ⟨7, by omega, dx0, dy0 + L0, fun i hi j _ => by unfold applySym Nat.dist; simp; omega⟩
          | 6 => exact ⟨4, by omega, dx0, dy0 - L0, fun i hi j _ => by unfold applySym Nat.dist; simp; omega⟩
          | 7 => exact ⟨5, by omega, dx0, dy0 - L0, fun i hi j _ => by unfold applySym Nat.dist; simp; omega⟩
          | _ + 8 => omega
        · match sym0 with
          | 0 => exact ⟨3, by omega, dx0 + L0, dy0 + L1, fun i hi j hj => by unfold applySym Nat.dist; simp; omega⟩
          | 1 => exact ⟨2, by omega, dx0 - L0, dy0 + L1, fun i hi j hj => by unfold applySym Nat.dist; simp; omega⟩
          | 2 => exact ⟨1, by omega, dx0 + L0, dy0 - L1, fun i hi j hj => by unfold applySym Nat.dist; simp; omega⟩
          | 3 => exact ⟨0, by omega, dx0 - L0, dy0 - L1, fun i hi j hj => by unfold applySym Nat.dist; simp; omega⟩
          | 4 => exact ⟨7, by omega, dx0 + L1, dy0 + L0, fun i hi j hj => by unfold applySym Nat.dist; simp; omega⟩
          | 5 => exact ⟨6, by omega, dx0 - L1, dy0 + L0, fun i hi j hj => by unfold applySym Nat.dist; simp; omega⟩
          | 6 => exact ⟨5, by omega, dx0 + L1, dy0 - L0, fun i hi j hj => by unfold applySym Nat.dist; simp; omega⟩
          | 7 => exact ⟨4, by omega, dx0 - L1, dy0 - L0, fun i hi j hj => by unfold applySym Nat.dist; simp; omega⟩
          | _ + 8 => omega
      rcases hcompose with ⟨symStar, hsymStar, dxStar, dyStar, hstar_eq⟩
      have hstar_grid : ∀ a ∈ grid,
          (applySym symStar (c.1.getD a.1 (0, 0))).1 + dxStar = (a.2.1 : Int) ∧
          (applySym symStar (c.1.getD a.1 (0, 0))).2 + dyStar = (a.2.2 : Int) := by
        intro a ha
        have hin : G.InGrid a.1 := ⟨shift a, List.mem_map.mpr ⟨a, ha, rfl⟩, rfl⟩
        obtain ⟨i, hi, j, hj, ha1⟩ := (hK_inGrid a.1).mp hin
        have hspec := hsym0_spec i hi j hj
        have ha_eq : a = (K i j, (((applySym sym0 (i, j)).1 + dx0).toNat, ((applySym sym0 (i, j)).2 + dy0).toNat)) :=
          (huniq_key a ha _ hspec.1).mp ha1
        rw [ha1, hcoords_getD i hi j hj]
        have heq := hstar_eq i hi j hj
        have ha21 : a.2.1 = ((applySym sym0 (i, j)).1 + dx0).toNat := by rw [ha_eq]
        have ha22 : a.2.2 = ((applySym sym0 (i, j)).2 + dy0).toNat := by rw [ha_eq]
        rw [ha21, ha22, heq.1, heq.2]
        exact ⟨by omega, by omega⟩
      have hf0_in : (k0, (fx0, fy0)) ∈ grid := hfixed _ List.mem_cons_self
      have hf0_star := hstar_grid (k0, (fx0, fy0)) hf0_in
      simp only at hf0_star
      have hdx_eq : (fx0 : Int) - (applySym symStar (c.1.getD k0 (0, 0))).1 = dxStar := by omega
      have hdy_eq : (fy0 : Int) - (applySym symStar (c.1.getD k0 (0, 0))).2 = dyStar := by omega
      have hstar_pred : (let s0 := applySym symStar (c.1.getD k0 (0, 0))
          let dx : Int := (fx0 : Int) - s0.1
          let dy : Int := (fy0 : Int) - s0.2
          let okFixed := ((k0, (fx0, fy0)) :: frest).all (fun x =>
            let s := applySym symStar (c.1.getD x.1 (0, 0))
            s.1 + dx == (x.2.1 : Int) && s.2 + dy == (x.2.2 : Int))
          let okNonNeg := ([(0, 0), (c.2.1, 0), (0, c.2.2), (c.2.1, c.2.2)] : List (Nat × Nat)).all (fun pt =>
            let s := applySym symStar pt
            s.1 + dx ≥ 0 && s.2 + dy ≥ 0)
          okFixed && okNonNeg) = true := by
        dsimp only
        rw [hdx_eq, hdy_eq, hmaxX, hmaxY, Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
        constructor
        · intro a ha
          have hag := hfixed a ha
          have hst := hstar_grid a hag
          simp [hst.1, hst.2]
        · intro pt hpt
          have hpt_le : pt.1 ≤ L0 ∧ pt.2 ≤ L1 := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hpt
            rcases hpt with rfl | rfl | rfl | rfl <;> exact ⟨by omega, by omega⟩
          have hsurj : ∃ i ≤ L0, ∃ j ≤ L1, (Nat.dist i c0, Nat.dist j c1) = pt := by
            rcases hc0 with hc0' | hc0' <;> rcases hc1 with hc1' | hc1'
            · exact ⟨pt.1, hpt_le.1, pt.2, hpt_le.2, by rw [hc0', hc1']; simp [Nat.dist]⟩
            · exact ⟨pt.1, hpt_le.1, L1 - pt.2, by omega, by rw [hc0', hc1']; exact Prod.ext (by simp [Nat.dist]) (by unfold Nat.dist; omega)⟩
            · exact ⟨L0 - pt.1, by omega, pt.2, hpt_le.2, by rw [hc0', hc1']; exact Prod.ext (by unfold Nat.dist; omega) (by simp [Nat.dist])⟩
            · exact ⟨L0 - pt.1, by omega, L1 - pt.2, by omega, by rw [hc0', hc1']; exact Prod.ext (by unfold Nat.dist; omega) (by unfold Nat.dist; omega)⟩
          rcases hsurj with ⟨i, hi, j, hj, hpt_eq⟩
          rw [← hpt_eq]
          have heq := hstar_eq i hi j hj
          have hnn := hsym0_spec i hi j hj
          simp [heq.1, heq.2, hnn.2.1, hnn.2.2]
      -- Now match on (List.range 8).find?
      dsimp only
      split
      · rename_i sym hfind
        have hsym_lt : sym < 8 := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
        have hsym_ok := List.find?_some hfind
        simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq, hmaxX, hmaxY] at hsym_ok
        exact hsound_sym sym hsym_lt
          ((fx0 : Int) - (applySym sym (c.1.getD k0 (0, 0))).1)
          ((fy0 : Int) - (applySym sym (c.1.getD k0 (0, 0))).2)
          hsym_ok.2 hsym_ok.1
      · rename_i hfind
        exfalso
        have hnone := List.find?_eq_none.mp hfind symStar (List.mem_range.mpr hsymStar)
        exact absurd hstar_pred hnone
  -- Instantiate hmain for flip = false and flip = true
  cases flip with
  | false =>
    let LG0 := mkHorizLineGraph G sd.2.1 hW1 (fun u v => by simpa using hd1_adj u v) hnd1
    let LG1 := mkVertLineGraph G sd.2.2 hH2 (fun u v => by simpa using hd2_adj u v) hnd2
    exact hmain G.W G.H G.keyAt LG0 LG1 rfl rfl rfl rfl rfl rfl
      (fun u => by
        rw [G.inGrid_iff_exists_keyAt u]
        exact ⟨fun ⟨x, hx, y, hy, h⟩ => ⟨x, hx, y, hy, h.symm⟩, fun ⟨x, hx, y, hy, h⟩ => ⟨x, hx, y, hy, h.symm⟩⟩)
      (fun i1 j1 i2 j2 hi1 hj1 hi2 hj2 => G.adj_iff_dist hi1 hj1 hi2 hj2)
      ⟨0, by omega, (xMin : Int), (yMin : Int), fun i hi j hj => by
        simp only [applySym]
        have h1 : ((i : Int) + (xMin : Int)).toNat = i + xMin := by omega
        have h2 : ((j : Int) + (yMin : Int)).toNat = j + yMin := by omega
        rw [h1, h2]
        exact ⟨hkey_grid i hi j hj, by omega, by omega⟩⟩
  | true =>
    let LG0 := mkVertLineGraph G sd.2.1 hH1 (fun u v => by rw [hd1_adj u v]; simp) hnd1
    let LG1 := mkHorizLineGraph G sd.2.2 hW2 (fun u v => by rw [hd2_adj u v]; simp) hnd2
    exact hmain G.H G.W (fun y x => G.keyAt x y) LG0 LG1 rfl rfl rfl rfl rfl rfl
      (fun u => by
        rw [G.inGrid_iff_exists_keyAt u]
        exact ⟨fun ⟨x, hx, y, hy, h⟩ => ⟨y, hy, x, hx, h.symm⟩, fun ⟨y, hy, x, hx, h⟩ => ⟨x, hx, y, hy, h.symm⟩⟩)
      (fun i1 j1 i2 j2 hi1 hj1 hi2 hj2 => by
        rw [G.adj_iff_dist hj1 hi1 hj2 hi2, Nat.add_comm])
      ⟨4, by omega, (xMin : Int), (yMin : Int), fun i hi j hj => by
        simp only [applySym]
        have h1 : ((j : Int) + (xMin : Int)).toNat = j + xMin := by omega
        have h2 : ((i : Int) + (yMin : Int)).toNat = i + yMin := by omega
        rw [h1, h2]
        exact ⟨hkey_grid j hj i hi, by omega, by omega⟩⟩

private lemma part2_sample_proof :
    solvePart2 (parse sampleInputPart2) [⟨1, ⟨11, 20⟩⟩, ⟨2, ⟨10, 22⟩⟩, ⟨3, ⟨12, 20⟩⟩] 7 = ⟨12, 22⟩ := by
  have hparse2 : parse sampleInputPart2 = sampleParsed := parse_sample_eq
  rw [hparse2]
  let sampleFixed2 : List (Nat × (Nat × Nat)) := [⟨1, ⟨11, 20⟩⟩, ⟨2, ⟨10, 22⟩⟩, ⟨3, ⟨12, 20⟩⟩]
  have hex : ∃ r, specPart2 sampleParsed sampleFixed2 7 r := by
    let g : List (Nat × (Nat × Nat)) :=
      [(3, (12, 20)), (1, (11, 20)), (4, (10, 20)),
       (8, (12, 21)), (6, (11, 21)), (9, (10, 21)),
       (7, (12, 22)), (5, (11, 22)), (2, (10, 22))]
    refine ⟨(12, 22), g, ?_, by decide, by decide, by decide,
      ⟨(4, (10, 20)), by decide, (3, (12, 20)), by decide, (3, (12, 20)), by decide, (7, (12, 22)), by decide,
       by decide, ?_⟩, by decide, ⟨(7, (12, 22)), by decide, rfl, rfl⟩⟩
    · intro k
      constructor
      · intro h
        have h' : k ∈ [7, 6, 1, 5, 9, 3, 8, 2, 4] := by
          simp only [sampleParsed, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
            or_false, exists_eq_or_imp, exists_eq_left] at h ⊢
          rcases h with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) |
            (rfl | (rfl | rfl) | (rfl | rfl) | (rfl | rfl | rfl) | (rfl | rfl) | rfl | rfl) <;>
            simp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h'
        rcases h' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      · rintro ⟨a, ha, rfl⟩
        simp only [g, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    · intro x y ⟨hx1, hx2, hy1, hy2⟩
      simp only at hx1 hx2 hy1 hy2
      have hx : x = 10 ∨ x = 11 ∨ x = 12 := by omega
      have hy : y = 20 ∨ y = 21 ∨ y = 22 := by omega
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> decide
  have hspec := part2_correct_general sampleParsed sampleFixed2 7 hex
  rcases hspec with ⟨grid, hkeys, huniq_key, huniq_pos, hadj,
    ⟨left, hleft, right, hright, top, htop, bottom, hbottom, hbound, hfull⟩,
    hfixed, ⟨r7, hr7_mem, hr7_k, hr7_pos⟩⟩
  have h1_mem : (1, (11, 20)) ∈ grid := hfixed _ (by simp [sampleFixed2])
  have h2_mem : (2, (10, 22)) ∈ grid := hfixed _ (by simp [sampleFixed2])
  have h3_mem : (3, (12, 20)) ∈ grid := hfixed _ (by simp [sampleFixed2])
  have hkey_in : ∀ k ∈ ([1, 2, 3, 4, 5, 6, 7, 8, 9] : List Nat), ∃ a ∈ grid, a.1 = k := by
    intro k hk
    rw [← hkeys k]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hkey_mem_9 : ∀ a ∈ grid, a.1 ∈ ([1, 2, 3, 4, 5, 6, 7, 8, 9] : List Nat) := by
    intro a ha
    have h := (hkeys a.1).mpr ⟨a, ha, rfl⟩
    simp only [sampleParsed, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false, exists_eq_or_imp, exists_eq_left] at h ⊢
    rcases h with (h | h | h | h | h | h | h) |
      (h | (h | h) | (h | h) | (h | h | h) | (h | h) | h | h) <;> simp [h]
  -- Bounding box must be [10..12] × [20..22] because grid has at most 9 distinct keys
  have hb1 := hbound _ h1_mem
  have hb2 := hbound _ h2_mem
  have hb3 := hbound _ h3_mem
  have hrect_card : (right.2.1 - left.2.1 + 1) * (bottom.2.2 - top.2.2 + 1) ≤ 9 := by
    let xs_r := (List.range (right.2.1 - left.2.1 + 1)).map (· + left.2.1)
    let ys_r := (List.range (bottom.2.2 - top.2.2 + 1)).map (· + top.2.2)
    let pts := xs_r.flatMap (fun x => ys_r.map (fun y => (x, y)))
    have hpts_len : pts.length = (right.2.1 - left.2.1 + 1) * (bottom.2.2 - top.2.2 + 1) := by
      simp [pts, xs_r, ys_r, List.length_flatMap, Function.comp_def, List.map_const', List.sum_replicate]
    have hpts_nd : pts.Nodup := by
      dsimp only [pts]
      rw [List.nodup_flatMap]
      refine ⟨fun x _ => (List.nodup_range.map (fun a b h => by omega)).map (fun y1 y2 h => by injection h), ?_⟩
      apply List.Pairwise.imp_of_mem (R := (· ≠ ·))
      · intro x1 x2 _ _ hne p hp1 hp2
        rcases List.mem_map.mp hp1 with ⟨y1, _, rfl⟩
        rcases List.mem_map.mp hp2 with ⟨y2, _, heq⟩
        exact hne (congrArg Prod.fst heq).symm
      · exact List.nodup_range.map (fun a b h => by omega)
    let f : Nat × Nat → Nat := fun p =>
      if h : p.1 ≤ right.2.1 ∧ p.1 ≥ left.2.1 ∧ p.2 ≤ bottom.2.2 ∧ p.2 ≥ top.2.2 then
        (Classical.choose (hfull p.1 p.2 h)).1
      else 0
    have hf_inj : ∀ p1 ∈ pts, ∀ p2 ∈ pts, f p1 = f p2 → p1 = p2 := by
      intro p1 hp1 p2 hp2 heq
      have hp1_b : p1.1 ≤ right.2.1 ∧ p1.1 ≥ left.2.1 ∧ p1.2 ≤ bottom.2.2 ∧ p1.2 ≥ top.2.2 := by
        simp only [pts, xs_r, ys_r, List.mem_flatMap, List.mem_map, List.mem_range] at hp1
        rcases hp1 with ⟨x, ⟨dx, hdx, rfl⟩, y, ⟨dy, hdy, rfl⟩, rfl⟩; omega
      have hp2_b : p2.1 ≤ right.2.1 ∧ p2.1 ≥ left.2.1 ∧ p2.2 ≤ bottom.2.2 ∧ p2.2 ≥ top.2.2 := by
        simp only [pts, xs_r, ys_r, List.mem_flatMap, List.mem_map, List.mem_range] at hp2
        rcases hp2 with ⟨x, ⟨dx, hdx, rfl⟩, y, ⟨dy, hdy, rfl⟩, rfl⟩; omega
      dsimp only [f] at heq
      simp only [hp1_b, hp2_b, and_self, ↓reduceDIte] at heq
      have h1s := Classical.choose_spec (hfull p1.1 p1.2 hp1_b)
      have h2s := Classical.choose_spec (hfull p2.1 p2.2 hp2_b)
      have heq_a := (huniq_key _ h1s.1 _ h2s.1).mp heq
      have heq_s := congrArg Prod.snd heq_a
      rw [h1s.2, h2s.2] at heq_s
      exact Prod.ext (congrArg Prod.fst heq_s) (congrArg Prod.snd heq_s)
    have hmap_nd : (pts.map f).Nodup := (List.nodup_map_iff_inj_on hpts_nd).mpr hf_inj
    have hmap_sub : ∀ k ∈ pts.map f, k ∈ ([1, 2, 3, 4, 5, 6, 7, 8, 9] : List Nat) := by
      intro k hk
      rcases List.mem_map.mp hk with ⟨p, hp, rfl⟩
      have hp_b : p.1 ≤ right.2.1 ∧ p.1 ≥ left.2.1 ∧ p.2 ≤ bottom.2.2 ∧ p.2 ≥ top.2.2 := by
        simp only [pts, xs_r, ys_r, List.mem_flatMap, List.mem_map, List.mem_range] at hp
        rcases hp with ⟨x, ⟨dx, hdx, rfl⟩, y, ⟨dy, hdy, rfl⟩, rfl⟩; omega
      dsimp only [f]
      simp only [hp_b, and_self, ↓reduceDIte]
      exact hkey_mem_9 _ (Classical.choose_spec (hfull p.1 p.2 hp_b)).1
    have hle := nodup_length_le_of_subset (pts.map f) [1, 2, 3, 4, 5, 6, 7, 8, 9] hmap_nd hmap_sub
    rw [List.length_map, hpts_len] at hle
    exact hle
  simp only at hb1 hb2 hb3
  have hbox : left.2.1 = 10 ∧ right.2.1 = 12 ∧ top.2.2 = 20 ∧ bottom.2.2 = 22 := by
    have hW_ge : right.2.1 - left.2.1 + 1 ≥ 3 := by omega
    have hH_ge : bottom.2.2 - top.2.2 + 1 ≥ 3 := by omega
    have hW_eq : right.2.1 - left.2.1 + 1 = 3 := by nlinarith
    have hH_eq : bottom.2.2 - top.2.2 + 1 = 3 := by nlinarith
    omega
  rcases hbox with ⟨hleft_eq, hright_eq, htop_eq, hbottom_eq⟩
  -- Now pin 6 = (11, 21), 8 = (12, 21), 7 = (12, 22)
  obtain ⟨r6, hr6_mem, hr6_k⟩ := hkey_in 6 (by simp)
  obtain ⟨r8, hr8_mem, hr8_k⟩ := hkey_in 8 (by simp)
  obtain ⟨r5, hr5_mem, hr5_k⟩ := hkey_in 5 (by simp)
  obtain ⟨r9, hr9_mem, hr9_k⟩ := hkey_in 9 (by simp)
  have hd_61 : Nat.dist r6.2.1 11 + Nat.dist r6.2.2 20 = 1 :=
    (hadj r6 hr6_mem _ h1_mem).mpr (by rw [hr6_k]; decide)
  have hd_65 : Nat.dist r6.2.1 r5.2.1 + Nat.dist r6.2.2 r5.2.2 = 1 :=
    (hadj r6 hr6_mem r5 hr5_mem).mpr (by rw [hr6_k, hr5_k]; decide)
  have hd_68 : Nat.dist r6.2.1 r8.2.1 + Nat.dist r6.2.2 r8.2.2 = 1 :=
    (hadj r6 hr6_mem r8 hr8_mem).mpr (by rw [hr6_k, hr8_k]; decide)
  have hd_69 : Nat.dist r6.2.1 r9.2.1 + Nat.dist r6.2.2 r9.2.2 = 1 :=
    (hadj r6 hr6_mem r9 hr9_mem).mpr (by rw [hr6_k, hr9_k]; decide)
  have hr6_b := hbound r6 hr6_mem
  have hr5_b := hbound r5 hr5_mem
  have hr8_b := hbound r8 hr8_mem
  have hr9_b := hbound r9 hr9_mem
  rw [hleft_eq, hright_eq, htop_eq, hbottom_eq] at hr6_b hr5_b hr8_b hr9_b
  have h15_ne : (11, 20) ≠ r5.2 := fun h => by
    have := (huniq_pos _ h1_mem r5 hr5_mem).mp h; have := congrArg Prod.fst this; simp [hr5_k] at this
  have h18_ne : (11, 20) ≠ r8.2 := fun h => by
    have := (huniq_pos _ h1_mem r8 hr8_mem).mp h; have := congrArg Prod.fst this; simp [hr8_k] at this
  have h19_ne : (11, 20) ≠ r9.2 := fun h => by
    have := (huniq_pos _ h1_mem r9 hr9_mem).mp h; have := congrArg Prod.fst this; simp [hr9_k] at this
  have h58_ne : r5.2 ≠ r8.2 := fun h => by
    have := (huniq_pos r5 hr5_mem r8 hr8_mem).mp h; have := congrArg Prod.fst this; omega
  have h59_ne : r5.2 ≠ r9.2 := fun h => by
    have := (huniq_pos r5 hr5_mem r9 hr9_mem).mp h; have := congrArg Prod.fst this; omega
  have h89_ne : r8.2 ≠ r9.2 := fun h => by
    have := (huniq_pos r8 hr8_mem r9 hr9_mem).mp h; have := congrArg Prod.fst this; omega
  have hr6_pos : r6.2 = (11, 21) := by
    -- r6 is adjacent to (11, 20) in [10..12] × [20..22], and has 4 distinct neighbors in [10..12] × [20..22]
    have h6_cand : r6.2 = (10, 20) ∨ r6.2 = (12, 20) ∨ r6.2 = (11, 21) := by
      unfold Nat.dist at hd_61
      rcases r6 with ⟨k6, x6, y6⟩; simp only [Prod.mk.injEq] at hr6_b hd_61 ⊢; omega
    rcases h6_cand with h6 | h6 | h6
    · -- (10, 20) only has 2 neighbors in [10..12] × [20..22], contradiction with 3 neighbors besides (11,20)
      exfalso; rw [h6] at hd_65 hd_68 hd_69
      have hnbr1020 : ∀ (p : Nat × Nat), p.1 ≥ 10 ∧ p.1 ≤ 12 ∧ p.2 ≤ 22 ∧ p.2 ≥ 20 →
          Nat.dist 10 p.1 + Nat.dist 20 p.2 = 1 → p = (11, 20) ∨ p = (10, 21) := by
        intro ⟨x, y⟩ hb hd; unfold Nat.dist at hd; simp only [Prod.mk.injEq]; omega
      have hp5 := hnbr1020 r5.2 hr5_b hd_65
      have hp8 := hnbr1020 r8.2 hr8_b hd_68
      rcases hp5 with h5 | h5
      · exact h15_ne h5.symm
      · rcases hp8 with h8 | h8
        · exact h18_ne h8.symm
        · exact h58_ne (h5.trans h8.symm)
    · -- (12, 20) is already occupied by 3
      exfalso
      have := (huniq_pos r6 hr6_mem _ h3_mem).mp h6
      have := congrArg Prod.fst this; simp [hr6_k] at this
    · exact h6
  have hd_83 : Nat.dist r8.2.1 12 + Nat.dist r8.2.2 20 = 1 :=
    (hadj r8 hr8_mem _ h3_mem).mpr (by rw [hr8_k]; decide)
  have hr8_pos : r8.2 = (12, 21) := by
    rw [hr6_pos] at hd_68
    rcases r8 with ⟨_, x8, y8⟩
    simp only [ne_eq, Prod.mk.injEq, not_and] at hr8_b h18_ne hd_68 hd_83 ⊢
    unfold Nat.dist at hd_68 hd_83; omega
  have hd_78 : Nat.dist r7.2.1 12 + Nat.dist r7.2.2 21 = 1 := by
    have := (hadj r7 hr7_mem r8 hr8_mem).mpr (by rw [hr7_k, hr8_k]; decide)
    rw [hr8_pos] at this; exact this
  have hr7_b := hbound r7 hr7_mem
  rw [hleft_eq, hright_eq, htop_eq, hbottom_eq] at hr7_b
  have h73_ne : r7.2 ≠ (12, 20) := fun h => by
    have := (huniq_pos r7 hr7_mem _ h3_mem).mp h; have := congrArg Prod.fst this; simp [hr7_k] at this
  have h76_ne : r7.2 ≠ (11, 21) := fun h => by
    have := (huniq_pos r7 hr7_mem r6 hr6_mem).mp (h.trans hr6_pos.symm); have := congrArg Prod.fst this; omega
  rw [← hr7_pos]
  rcases r7 with ⟨_, x7, y7⟩
  simp only [ne_eq, Prod.mk.injEq, not_and] at hr7_b h73_ne h76_ne hd_78 ⊢
  unfold Nat.dist at hd_78; omega

theorem correctness : Correctness where
  part1_correct := part1_correct_proof
  part2_correct := fun xs h => part2_correct_general xs fullFixed 2026 h
  part1_sample := part1_sample_proof
  part2_sample := part2_sample_proof

end AdventOfCode2026.Day06
