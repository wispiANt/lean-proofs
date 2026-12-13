module

public import Mathlib

/-!
# Multigraph decompositions

A multigraph on a finite type `V` is a multiplicity function `G : V → V → ℕ`
(symmetric, loopless: `IsMultigraph`). This module proves

* `exists_balanced_orientation`: a multigraph with every degree even has an
  orientation `D` (`D x y + D y x = G x y`) with out-degree = in-degree everywhere;
* `bipartite_perfect_matchings`: a `k`-regular bipartite multigraph `B : A → W → ℕ`
  (every row sum and every column sum `k`) is the sum of `k` perfect matchings
  (bijections `A ≃ W`), via Mathlib's Hall theorem;
* `petersen_perm` / `petersen`: a `2k`-regular multigraph is the sum of `k` 2-factors;
  each 2-factor is given by a fixed-point-free permutation `σ`, with edge multiplicity
  `[σ x = y] + [σ y = x]`.
-/

@[expose] public section

namespace SarvateZhang

namespace MG

open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A symmetric loopless multiplicity function. -/
structure IsMultigraph (G : V → V → ℕ) : Prop where
  symm : ∀ x y, G x y = G y x
  loopless : ∀ x, G x x = 0

/-- Degree (out-degree when `G` is a digraph). -/
def deg (G : V → V → ℕ) (x : V) : ℕ := ∑ y, G x y

/-- In-degree. -/
def indeg (G : V → V → ℕ) (x : V) : ℕ := ∑ y, G y x

/-- `D` orients `G`: each edge `xy` of `G` is used once as an arc, in one direction. -/
def IsOrientation (G D : V → V → ℕ) : Prop := ∀ x y, D x y + D y x = G x y

/-- Out-degree equals in-degree at every vertex. -/
def IsBalanced (D : V → V → ℕ) : Prop := ∀ x, deg D x = indeg D x

/-- A spanning 2-regular sub-multigraph. -/
def IsTwoFactor (F : V → V → ℕ) : Prop := IsMultigraph F ∧ ∀ x, deg F x = 2

/-- The single arc `a → b`. -/
def arc (a b : V) : V → V → ℕ := fun x y => if x = a ∧ y = b then 1 else 0

/-- The single edge `ab`. -/
def edge (a b : V) : V → V → ℕ := arc a b + arc b a

/-- Sum of all degrees. -/
def total (G : V → V → ℕ) : ℕ := ∑ x, deg G x

theorem deg_add (G H : V → V → ℕ) (x : V) : deg (G + H) x = deg G x + deg H x := by
  simp [deg, Finset.sum_add_distrib]

theorem indeg_add (G H : V → V → ℕ) (x : V) : indeg (G + H) x = indeg G x + indeg H x := by
  simp [indeg, Finset.sum_add_distrib]

theorem total_add (G H : V → V → ℕ) : total (G + H) = total G + total H := by
  simp [total, deg_add, Finset.sum_add_distrib]

theorem deg_arc (a b x : V) : deg (arc a b) x = if x = a then 1 else 0 := by
  unfold deg arc
  by_cases h : x = a
  · subst h; simp
  · simp [h]

theorem indeg_arc (a b x : V) : indeg (arc a b) x = if x = b then 1 else 0 := by
  unfold indeg arc
  by_cases h : x = b
  · subst h; simp
  · simp [h]

theorem deg_edge (a b x : V) :
    deg (edge a b) x = (if x = a then 1 else 0) + (if x = b then 1 else 0) := by
  simp only [edge, deg_add, deg_arc]

theorem total_edge (a b : V) : total (edge a b) = 2 := by
  simp [total, deg_edge, Finset.sum_add_distrib]

theorem arc_swap (a b x y : V) : arc a b y x = arc b a x y := by
  unfold arc
  by_cases h1 : x = b <;> by_cases h2 : y = a <;> simp [h1, h2]

theorem edge_swap (a b x y : V) : edge a b y x = edge a b x y := by
  have := arc_swap a b x y
  have := arc_swap b a x y
  simp only [edge, Pi.add_apply]
  omega

theorem edge_ne_zero {v u x y : V} (h : edge v u x y ≠ 0) :
    (x = v ∧ y = u) ∨ (x = u ∧ y = v) := by
  simp only [edge, Pi.add_apply, arc] at h
  by_cases h1 : x = v ∧ y = u
  · exact Or.inl h1
  · by_cases h2 : x = u ∧ y = v
    · exact Or.inr h2
    · rw [if_neg h1, if_neg h2] at h
      exact absurd rfl h

theorem edge_le_one {v u : V} (hvu : v ≠ u) (x y : V) : edge v u x y ≤ 1 := by
  simp only [edge, Pi.add_apply, arc]
  split_ifs <;> simp_all

theorem edge_diag {a b : V} (hab : a ≠ b) (x : V) : edge a b x x = 0 := by
  by_contra h
  rcases edge_ne_zero h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hab (h1.symm.trans h2)
  · exact hab (h2.symm.trans h1)

/-- A multigraph edge in the support of `edge v u` has positive multiplicity. -/
theorem pos_of_edge {G : V → V → ℕ} (hG : IsMultigraph G) {v u x y : V}
    (hpos : G v u ≠ 0) (h : edge v u x y ≠ 0) : G x y ≠ 0 := by
  rcases edge_ne_zero h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hpos
  · rw [hG.symm]; exact hpos

/-! ## Balanced orientation -/

/-- Splitting-off step: if `G' + vu + vw = G + uw` and `D'` orients `G'` with an arc `u → w`,
replace that arc by `u → v → w`. -/
theorem reroute {G G' D' : V → V → ℕ} {v a b : V}
    (hrel : G' + edge v a + edge v b = G + edge a b)
    (hD' : IsOrientation G' D') (hbal : IsBalanced D') (hab : 1 ≤ D' a b) :
    ∃ D, IsOrientation G D ∧ IsBalanced D := by
  obtain ⟨D0, rfl⟩ : ∃ D0, D' = D0 + arc a b := by
    refine ⟨fun x y => D' x y - arc a b x y, ?_⟩
    funext x y
    simp only [Pi.add_apply, arc]
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h; omega
    · omega
  refine ⟨D0 + arc a v + arc v b, ?_, ?_⟩
  · intro x y
    have h1 := hD' x y
    have h2 := congrFun (congrFun hrel x) y
    have s1 := arc_swap a v x y
    have s2 := arc_swap v b x y
    have s3 := arc_swap a b x y
    simp only [Pi.add_apply, edge] at h1 h2 ⊢
    omega
  · intro x
    have h := hbal x
    simp only [deg_add, indeg_add, deg_arc, indeg_arc] at h ⊢
    split_ifs at h ⊢ <;> omega

/-- Doubled edge `vu`: orient one copy each way. -/
theorem double_extend {G G' D' : V → V → ℕ} {v a : V}
    (hrel : G' + edge v a + edge v a = G)
    (hD' : IsOrientation G' D') (hbal : IsBalanced D') :
    ∃ D, IsOrientation G D ∧ IsBalanced D := by
  refine ⟨D' + arc v a + arc a v, ?_, ?_⟩
  · intro x y
    have h1 := hD' x y
    have h2 := congrFun (congrFun hrel x) y
    have s1 := arc_swap v a x y
    have s2 := arc_swap a v x y
    simp only [Pi.add_apply, edge] at h1 h2 ⊢
    omega
  · intro x
    have h := hbal x
    simp only [deg_add, indeg_add, deg_arc, indeg_arc] at h ⊢
    split_ifs at h ⊢ <;> omega

/-- Every multigraph with all degrees even has a balanced (Euler) orientation. -/
theorem exists_balanced_orientation (G : V → V → ℕ) (hG : IsMultigraph G)
    (heven : ∀ x, Even (deg G x)) : ∃ D, IsOrientation G D ∧ IsBalanced D := by
  suffices h : ∀ T (G : V → V → ℕ), total G = T → IsMultigraph G → (∀ x, Even (deg G x)) →
      ∃ D, IsOrientation G D ∧ IsBalanced D from h _ G rfl hG heven
  intro T
  induction T using Nat.strong_induction_on with
  | _ T ih =>
  intro G hT hG heven
  by_cases hz : ∀ x y, G x y = 0
  · exact ⟨0, fun x y => by simp [hz x y], fun x => by simp [deg, indeg]⟩
  push_neg at hz
  obtain ⟨v, u, hvu⟩ := hz
  have hvu' : v ≠ u := by
    rintro rfl; exact hvu (hG.loopless v)
  by_cases h2 : 2 ≤ G v u
  · -- remove a doubled edge vu
    have hsym := hG.symm u v
    have hle : ∀ x y, edge v u x y + edge v u x y ≤ G x y := by
      intro x y
      by_cases he : edge v u x y = 0
      · omega
      · have h1 := edge_le_one hvu' x y
        rcases edge_ne_zero he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    obtain ⟨G', hrel⟩ : ∃ G', G' + edge v u + edge v u = G := by
      refine ⟨fun x y => G x y - (edge v u x y + edge v u x y), ?_⟩
      funext x y
      have := hle x y
      simp only [Pi.add_apply]
      omega
    have htot : total G' + 4 = total G := by
      rw [← hrel, total_add, total_add, total_edge]
    have hG' : IsMultigraph G' := by
      constructor
      · intro x y
        have e1 := congrFun (congrFun hrel x) y
        have e2 := congrFun (congrFun hrel y) x
        have s := edge_swap v u x y
        have := hG.symm x y
        simp only [Pi.add_apply] at e1 e2
        omega
      · intro x
        have e1 := congrFun (congrFun hrel x) x
        have := hG.loopless x
        simp only [Pi.add_apply] at e1
        omega
    have hev : ∀ x, Even (deg G' x) := by
      intro x
      have e1 : deg (G' + edge v u + edge v u) x = deg G x := by rw [hrel]
      have := heven x
      rw [deg_add, deg_add, deg_edge] at e1
      rw [Nat.even_iff] at this ⊢
      split_ifs at e1 <;> omega
    obtain ⟨D', hD', hbal⟩ := ih (total G') (by omega) G' rfl hG' hev
    exact double_extend hrel hD' hbal
  · -- a second neighbour w ≠ u of v
    have hw : ∃ w, w ≠ u ∧ G v w ≠ 0 := by
      by_contra hno
      push_neg at hno
      have hdeg : deg G v = G v u := by
        unfold deg
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
        rw [Finset.sum_eq_zero (fun y hy => hno y (Finset.ne_of_mem_erase hy))]
        simp
      have := heven v
      rw [hdeg, Nat.even_iff] at this
      omega
    obtain ⟨w, hwu, hvw⟩ := hw
    have hvw' : v ≠ w := by
      rintro rfl; exact hvw (hG.loopless v)
    have huw : u ≠ w := fun h => hwu h.symm
    have hle : ∀ x y, edge v u x y + edge v w x y ≤ G x y := by
      intro x y
      have a1 := edge_le_one hvu' x y
      have a2 := edge_le_one hvw' x y
      by_cases he1 : edge v u x y = 0
      · by_cases he2 : edge v w x y = 0
        · omega
        · have := pos_of_edge hG hvw he2; omega
      · by_cases he2 : edge v w x y = 0
        · have := pos_of_edge hG hvu he1; omega
        · exfalso
          rcases edge_ne_zero he1 with ⟨r1, r2⟩ | ⟨r1, r2⟩ <;>
            rcases edge_ne_zero he2 with ⟨r3, r4⟩ | ⟨r3, r4⟩
          · exact huw (r2.symm.trans r4)
          · exact hvw' (r1.symm.trans r3)
          · exact hvu' (r1.symm.trans r3).symm
          · exact huw (r1.symm.trans r3)
    obtain ⟨G', hrel⟩ : ∃ G', G' + edge v u + edge v w = G + edge u w := by
      refine ⟨fun x y => G x y + edge u w x y - (edge v u x y + edge v w x y), ?_⟩
      funext x y
      have := hle x y
      simp only [Pi.add_apply]
      omega
    have htot : total G' + 4 = total G + 2 := by
      have := congrArg total hrel
      simp only [total_add, total_edge] at this
      omega
    have hG' : IsMultigraph G' := by
      constructor
      · intro x y
        have e1 := congrFun (congrFun hrel x) y
        have e2 := congrFun (congrFun hrel y) x
        have s1 := edge_swap v u x y
        have s2 := edge_swap v w x y
        have s3 := edge_swap u w x y
        have := hG.symm x y
        simp only [Pi.add_apply] at e1 e2
        omega
      · intro x
        have e1 := congrFun (congrFun hrel x) x
        have := hG.loopless x
        have := edge_diag huw x
        simp only [Pi.add_apply] at e1
        omega
    have hev : ∀ x, Even (deg G' x) := by
      intro x
      have e1 : deg (G' + edge v u + edge v w) x = deg (G + edge u w) x := by rw [hrel]
      have := heven x
      rw [deg_add, deg_add, deg_add, deg_edge, deg_edge, deg_edge] at e1
      rw [Nat.even_iff] at this ⊢
      split_ifs at e1 <;> omega
    obtain ⟨D', hD', hbal⟩ := ih (total G') (by omega) G' rfl hG' hev
    have huw1 : 1 ≤ D' u w ∨ 1 ≤ D' w u := by
      have e1 := congrFun (congrFun hrel u) w
      have := hD' u w
      have z1 : edge v u u w = 0 := by
        by_contra hc
        rcases edge_ne_zero hc with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hvu' h1.symm
        · exact hvw' h2.symm
      have z2 : edge v w u w = 0 := by
        by_contra hc
        rcases edge_ne_zero hc with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hvu' h1.symm
        · exact huw h1
      simp only [Pi.add_apply] at e1
      have hn : edge u w u w = 1 := by
        simp [edge, arc, huw]
      omega
    rcases huw1 with h | h
    · exact reroute hrel hD' hbal h
    · have hrel' : G' + edge v w + edge v u = G + edge w u := by
        funext x y
        have e1 := congrFun (congrFun hrel x) y
        have s := edge_swap u w x y
        have t1 : edge w u x y = edge u w x y := by
          simp only [edge, Pi.add_apply]; omega
        simp only [Pi.add_apply] at e1 ⊢
        omega
      exact reroute hrel' hD' hbal h

/-! ## Bipartite regular multigraphs: perfect matchings via Hall -/

/-- A `k`-regular bipartite multigraph (all row and column sums `k`) is the sum of `k`
perfect matchings: `B x y` counts the bijections `σ i` with `σ i x = y`. -/
theorem bipartite_perfect_matchings {A W : Type*} [Fintype A] [Fintype W]
    [DecidableEq A] [DecidableEq W] :
    ∀ (k : ℕ) (B : A → W → ℕ), (∀ x, ∑ y, B x y = k) → (∀ y, ∑ x, B x y = k) →
      ∃ σ : Fin k → (A ≃ W), ∀ x y, B x y = ∑ i, if σ i x = y then 1 else 0 := by
  intro k
  induction k with
  | zero =>
    intro B hrow _
    refine ⟨Fin.elim0, fun x y => ?_⟩
    have := hrow x
    rw [Finset.sum_eq_zero_iff] at this
    simp [this y (Finset.mem_univ y)]
  | succ k ih =>
    intro B hrow hcol
    have hall : ∀ S : Finset A,
        S.card ≤ (S.biUnion (fun x => Finset.univ.filter (fun y => B x y ≠ 0))).card := by
      intro S
      have h1 : ∑ x ∈ S, ∑ y, B x y = ∑ x ∈ S,
          ∑ y ∈ S.biUnion (fun x => Finset.univ.filter (fun y => B x y ≠ 0)), B x y := by
        refine Finset.sum_congr rfl fun x hx => ?_
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
        by_contra hne
        exact hy (Finset.mem_biUnion.2 ⟨x, hx, Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩⟩)
      have h2 : ∑ x ∈ S, ∑ y ∈ S.biUnion (fun x => Finset.univ.filter (fun y => B x y ≠ 0)),
          B x y ≤ ∑ x, ∑ y ∈ S.biUnion (fun x => Finset.univ.filter (fun y => B x y ≠ 0)),
          B x y :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      have h3 : ∑ x, ∑ y ∈ S.biUnion (fun x => Finset.univ.filter (fun y => B x y ≠ 0)),
          B x y = ∑ y ∈ S.biUnion (fun x => Finset.univ.filter (fun y => B x y ≠ 0)),
          ∑ x, B x y := Finset.sum_comm
      have h4 : ∑ y ∈ S.biUnion (fun x => Finset.univ.filter (fun y => B x y ≠ 0)),
          ∑ x, B x y = (S.biUnion (fun x => Finset.univ.filter (fun y => B x y ≠ 0))).card
            * (k + 1) := by
        rw [Finset.sum_congr rfl fun y _ => hcol y]; simp
      have h5 : ∑ x ∈ S, ∑ y, B x y = S.card * (k + 1) := by
        rw [Finset.sum_congr rfl fun x _ => hrow x]; simp
      have h6 : S.card * (k + 1) ≤
          (S.biUnion (fun x => Finset.univ.filter (fun y => B x y ≠ 0))).card * (k + 1) := by
        omega
      exact Nat.le_of_mul_le_mul_right h6 (Nat.succ_pos k)
    obtain ⟨f, hinj, hf⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective
      (fun x : A => Finset.univ.filter (fun y => B x y ≠ 0))).1 hall
    have hcard : Fintype.card A = Fintype.card W := by
      have e1 : ∑ x, ∑ y, B x y = Fintype.card A * (k + 1) := by
        rw [Finset.sum_congr rfl fun x _ => hrow x]; simp
      have e2 : ∑ y, ∑ x, B x y = Fintype.card W * (k + 1) := by
        rw [Finset.sum_congr rfl fun y _ => hcol y]; simp
      rw [Finset.sum_comm] at e1
      exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k) (e1.symm.trans e2)
    have hbij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, hcard⟩
    obtain ⟨τ, hτ⟩ : ∃ τ : A ≃ W, ∀ x, B x (τ x) ≠ 0 :=
      ⟨Equiv.ofBijective f hbij, fun x => (Finset.mem_filter.1 (hf x)).2⟩
    obtain ⟨B', hB'⟩ : ∃ B' : A → W → ℕ, ∀ x y, B x y = B' x y + (if τ x = y then 1 else 0) := by
      refine ⟨fun x y => B x y - (if τ x = y then 1 else 0), fun x y => ?_⟩
      dsimp only
      split_ifs with h
      · have := hτ x; rw [h] at this; omega
      · omega
    have hrow' : ∀ x, ∑ y, B' x y = k := by
      intro x
      have h := hrow x
      simp only [hB', Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
      omega
    have hcol' : ∀ y, ∑ x, B' x y = k := by
      intro y
      have h := hcol y
      simp only [hB', Finset.sum_add_distrib, Equiv.apply_eq_iff_eq_symm_apply,
        Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
      omega
    obtain ⟨σ, hσ⟩ := ih B' hrow' hcol'
    refine ⟨(Fin.cons τ σ : Fin (k + 1) → (A ≃ W)), fun x y => ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [hB' x y, hσ x y]
    omega

/-! ## Petersen: 2k-regular multigraphs are unions of k 2-factors -/

/-- Petersen, permutation form: a `2k`-regular multigraph is the sum over `i < k` of the
2-factors `x ~ σ i x` for fixed-point-free permutations `σ i`. -/
theorem petersen_perm (k : ℕ) (G : V → V → ℕ) (hG : IsMultigraph G)
    (hdeg : ∀ x, deg G x = 2 * k) :
    ∃ σ : Fin k → Equiv.Perm V, (∀ i x, σ i x ≠ x) ∧
      ∀ x y, G x y = ∑ i, ((if σ i x = y then 1 else 0) + (if σ i y = x then 1 else 0)) := by
  obtain ⟨D, hD, hbal⟩ := exists_balanced_orientation G hG (fun x => ⟨k, by rw [hdeg]; ring⟩)
  have hsplit : ∀ x, deg G x = deg D x + indeg D x := by
    intro x
    unfold deg indeg
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => (hD x y).symm
  have hout : ∀ x, ∑ y, D x y = k := by
    intro x
    have h1 := hbal x
    have h2 := hsplit x
    rw [hdeg] at h2
    unfold deg indeg at h1 h2
    omega
  have hin : ∀ y, ∑ x, D x y = k := by
    intro y
    have h1 := hbal y
    have h2 := hsplit y
    rw [hdeg] at h2
    unfold deg indeg at h1 h2
    omega
  obtain ⟨σ, hσ⟩ := bipartite_perfect_matchings k D hout hin
  refine ⟨σ, fun i x hix => ?_, fun x y => ?_⟩
  · have h0 : D x x = 0 := by
      have := hD x x
      rw [hG.loopless] at this
      omega
    have h1 := hσ x x
    have h2 : (if σ i x = x then 1 else 0) ≤ ∑ j, (if σ j x = x then 1 else 0) :=
      Finset.single_le_sum (f := fun j => if σ j x = x then 1 else 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    rw [if_pos hix] at h2
    omega
  · rw [← hD x y, hσ x y, hσ y x, Finset.sum_add_distrib]

/-- Petersen: a `2k`-regular multigraph is the sum of `k` 2-factors. -/
theorem petersen (k : ℕ) (G : V → V → ℕ) (hG : IsMultigraph G)
    (hdeg : ∀ x, deg G x = 2 * k) :
    ∃ F : Fin k → V → V → ℕ, (∀ i, IsTwoFactor (F i)) ∧ ∀ x y, G x y = ∑ i, F i x y := by
  obtain ⟨σ, hder, hsum⟩ := petersen_perm k G hG hdeg
  refine ⟨fun i x y => (if σ i x = y then 1 else 0) + (if σ i y = x then 1 else 0),
    fun i => ⟨⟨fun x y => ?_, fun x => ?_⟩, fun x => ?_⟩, hsum⟩
  · dsimp only; omega
  · simp [hder i x]
  · have e2 : ∑ y, (if σ i y = x then 1 else 0) = 1 := by
      rw [Equiv.sum_comp (σ i) (fun z => if z = x then 1 else 0)]
      simp
    have e1 : ∑ y, (if σ i x = y then 1 else 0) = 1 := by simp
    simp only [deg, Finset.sum_add_distrib, e1, e2]

/-- Each 2-factor of a decomposition lies inside `G`. -/
theorem le_of_sum_eq {ι : Type*} [Fintype ι] {G : V → V → ℕ} {F : ι → V → V → ℕ}
    (h : ∀ x y, G x y = ∑ i, F i x y) (i : ι) (x y : V) : F i x y ≤ G x y := by
  rw [h x y]
  exact Finset.single_le_sum (f := fun j => F j x y) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)

#print axioms exists_balanced_orientation
#print axioms bipartite_perfect_matchings
#print axioms petersen_perm
#print axioms petersen

end MG

end SarvateZhang
