module

public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.Algebra.Monoid.FunOnFinite
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Weighted setup.

`poly H x = ∑_{E∈H} ∏_{i∈E} xᵢ` on the standard simplex. A maximiser of
minimal support is pair-covered, since an uncovered pair gives an affine
segment along which the maximum is constant. In a cancellative 5-graph a
pair-covered support has no two edges sharing four vertices. -/
set_option linter.unusedSectionVars false

namespace CancellativeFive.Weighted

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Rank-five cancellative families, as in `CancellativeFive.Valid`. -/
def Canc (H : Finset (Finset V)) : Prop :=
  (∀ E ∈ H, E.card = 5) ∧ ∀ A ∈ H, ∀ B ∈ H, ∀ C ∈ H, A ∪ B = A ∪ C → B = C

/-- The edge polynomial. -/
def poly (H : Finset (Finset V)) (x : V → ℝ) : ℝ := ∑ E ∈ H, ∏ i ∈ E, x i

/-- Nonzero support, positive on the simplex. -/
noncomputable def supp (x : V → ℝ) : Finset V := univ.filter fun i => x i ≠ 0

/-- The standard simplex. -/
def Simplex (V : Type*) [Fintype V] : Set (V → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

theorem isCompact_simplex : IsCompact (Simplex V) := by
  apply Metric.isCompact_of_isClosed_isBounded
  · have h1 : IsClosed {x : V → ℝ | ∀ i, 0 ≤ x i} := by
      have e : {x : V → ℝ | ∀ i, 0 ≤ x i} = ⋂ i, {x | 0 ≤ x i} := by ext; simp
      rw [e]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed {x : V → ℝ | ∑ i, x i = 1} :=
      isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
    exact h1.inter h2
  · refine (Metric.isBounded_closedBall (x := (0 : V → ℝ)) (r := 1)).subset ?_
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hx.1 i)]
    calc x i = ∑ j ∈ {i}, x j := by simp
      _ ≤ ∑ j, x j := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => hx.1 j
      _ = 1 := hx.2

/-- `x` maximises `poly H` on the standard simplex. -/
def IsMax (H : Finset (Finset V)) (x : V → ℝ) : Prop :=
  x ∈ Simplex V ∧ ∀ y ∈ Simplex V, poly H y ≤ poly H x

theorem continuous_poly (H : Finset (Finset V)) : Continuous (poly H) := by
  unfold poly
  exact continuous_finsetSum _ fun E _ => continuous_finsetProd _ fun i _ => continuous_apply i

theorem exists_max [Nonempty V] (H : Finset (Finset V)) : ∃ x, IsMax H x := by
  obtain ⟨i⟩ := ‹Nonempty V›
  have ne : (Simplex V).Nonempty := ⟨fun j => if j = i then 1 else 0, by
    constructor
    · intro j; dsimp only; split_ifs <;> norm_num
    · simp⟩
  obtain ⟨x, hx, hmax⟩ := isCompact_simplex.exists_isMaxOn ne
    (continuous_poly H).continuousOn
  exact ⟨x, hx, fun y hy => hmax hy⟩

/-- A maximiser whose support is as small as possible among maximisers. -/
def IsMinMax (H : Finset (Finset V)) (x : V → ℝ) : Prop :=
  IsMax H x ∧ ∀ y, IsMax H y → (supp x).card ≤ (supp y).card

theorem exists_minMax [Nonempty V] (H : Finset (Finset V)) : ∃ x, IsMinMax H x := by
  classical
  have ex : ∃ k, ∃ y, IsMax H y ∧ (supp y).card = k := by
    obtain ⟨y, hy⟩ := exists_max H; exact ⟨_, y, hy, rfl⟩
  obtain ⟨x, hx, hk⟩ := Nat.find_spec ex
  refine ⟨x, hx, fun y hy => ?_⟩
  rw [hk]; exact Nat.find_min' ex ⟨y, hy, rfl⟩

/-! ### Affine merge of an uncovered pair -/

/-- Moving `ε` of mass from `j` to `i`. -/
def shift (x : V → ℝ) (i j : V) (ε : ℝ) : V → ℝ :=
  fun k => if k = i then x i + ε else if k = j then x j - ε else x k

/-- Partial derivative of `poly H` in coordinate `i`. -/
def dpoly (H : Finset (Finset V)) (x : V → ℝ) (i : V) : ℝ :=
  ∑ E ∈ H.filter (i ∈ ·), ∏ k ∈ E.erase i, x k

theorem prod_shift_of_not_mem {x : V → ℝ} {i j : V} {ε : ℝ} {E : Finset V}
    (hi : i ∉ E) (hj : j ∉ E) : ∏ k ∈ E, shift x i j ε k = ∏ k ∈ E, x k := by
  apply prod_congr rfl
  intro k hk
  have : k ≠ i := fun h => hi (h ▸ hk)
  have : k ≠ j := fun h => hj (h ▸ hk)
  simp [shift, *]

theorem prod_shift_left {x : V → ℝ} {i j : V} {ε : ℝ} {E : Finset V} (hij : i ≠ j)
    (hi : i ∈ E) (hj : j ∉ E) :
    ∏ k ∈ E, shift x i j ε k = ∏ k ∈ E, x k + ε * ∏ k ∈ E.erase i, x k := by
  rw [← mul_prod_erase E _ hi, ← mul_prod_erase E x hi]
  have : ∏ k ∈ E.erase i, shift x i j ε k = ∏ k ∈ E.erase i, x k := by
    apply prod_congr rfl
    intro k hk
    have h1 : k ≠ i := ne_of_mem_erase hk
    have h2 : k ≠ j := fun h => hj (h ▸ mem_of_mem_erase hk)
    simp [shift, h1, h2]
  rw [this]; simp [shift]; ring

theorem prod_shift_right {x : V → ℝ} {i j : V} {ε : ℝ} {E : Finset V} (hij : i ≠ j)
    (hi : i ∉ E) (hj : j ∈ E) :
    ∏ k ∈ E, shift x i j ε k = ∏ k ∈ E, x k - ε * ∏ k ∈ E.erase j, x k := by
  rw [← mul_prod_erase E _ hj, ← mul_prod_erase E x hj]
  have : ∏ k ∈ E.erase j, shift x i j ε k = ∏ k ∈ E.erase j, x k := by
    apply prod_congr rfl
    intro k hk
    have h1 : k ≠ j := ne_of_mem_erase hk
    have h2 : k ≠ i := fun h => hi (h ▸ mem_of_mem_erase hk)
    simp [shift, h1, h2]
  rw [this]; simp [shift, hij.symm]; ring

/-- Along an uncovered pair the polynomial is affine. -/
theorem poly_shift {H : Finset (Finset V)} {x : V → ℝ} {i j : V} (hij : i ≠ j)
    (hn : ∀ E ∈ H, ¬ (i ∈ E ∧ j ∈ E)) (ε : ℝ) :
    poly H (shift x i j ε) = poly H x + ε * (dpoly H x i - dpoly H x j) := by
  unfold poly dpoly
  rw [mul_sub, mul_sum, mul_sum, sum_filter, sum_filter, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro E hE
  by_cases hi : i ∈ E
  · have hj : j ∉ E := fun hj => hn E hE ⟨hi, hj⟩
    rw [prod_shift_left hij hi hj]; simp [hi, hj]
  · by_cases hj : j ∈ E
    · rw [prod_shift_right hij hi hj]; simp [hi, hj]; ring
    · rw [prod_shift_of_not_mem hi hj]; simp [hi, hj]

theorem shift_mem {x : V → ℝ} (hx : x ∈ Simplex V) {i j : V} (hij : i ≠ j) {ε : ℝ}
    (h1 : -x i ≤ ε) (h2 : ε ≤ x j) : shift x i j ε ∈ Simplex V := by
  constructor
  · intro k
    unfold shift
    split_ifs
    · linarith
    · linarith
    · exact hx.1 k
  · have e : ∀ k, shift x i j ε k = x k + (if k = i then ε else 0) - (if k = j then ε else 0) := by
      intro k; unfold shift; split_ifs with h h' <;> simp_all
    simp only [e, sum_sub_distrib, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, hx.2]
    ring

/-- **Affine merge.** At a maximiser, emptying `j` into `i` along an uncovered pair
gives another maximiser. -/
theorem merge {H : Finset (Finset V)} {x : V → ℝ} (hx : IsMax H x) {i j : V} (hij : i ≠ j)
    (hi : 0 < x i) (hj : 0 < x j) (hn : ∀ E ∈ H, ¬ (i ∈ E ∧ j ∈ E)) :
    IsMax H (shift x i j (x j)) := by
  set c := dpoly H x i - dpoly H x j
  have up := hx.2 _ (shift_mem hx.1 hij (by linarith) le_rfl)
  have dn := hx.2 _ (shift_mem hx.1 hij le_rfl (by linarith))
  rw [poly_shift hij hn] at up dn
  have c0 : c = 0 := by
    have a : x j * c ≤ 0 := by linarith
    have b : -x i * c ≤ 0 := by linarith
    nlinarith
  refine ⟨shift_mem hx.1 hij (by linarith) le_rfl, fun y hy => ?_⟩
  have c0' : dpoly H x i - dpoly H x j = 0 := c0
  rw [poly_shift hij hn, c0', mul_zero, add_zero]
  exact hx.2 y hy

theorem supp_shift {x : V → ℝ} {i j : V} (hij : i ≠ j) (hi : 0 < x i) (hj : 0 < x j) :
    supp (shift x i j (x j)) = (supp x).erase j := by
  ext k
  simp only [supp, mem_filter, mem_univ, true_and, mem_erase, shift]
  by_cases hk : k = i
  · subst hk; simp [hij]; constructor <;> intro <;> linarith
  · by_cases hk' : k = j
    · subst hk'; simp [hk]
    · simp [hk, hk']

/-- **Pair coverage.** At a maximiser of minimal support, every pair of support
vertices lies in an edge. -/
theorem pair_cover {H : Finset (Finset V)} {x : V → ℝ} (hx : IsMinMax H x) {i j : V}
    (hij : i ≠ j) (hi : i ∈ supp x) (hj : j ∈ supp x) : ∃ E ∈ H, i ∈ E ∧ j ∈ E := by
  by_contra hn
  push Not at hn
  have pos : ∀ k ∈ supp x, 0 < x k := fun k hk =>
    lt_of_le_of_ne (hx.1.1.1 k) (Ne.symm (mem_filter.mp hk).2)
  have hm := merge hx.1 hij (pos i hi) (pos j hj) (fun E hE h => hn E hE h.1 h.2)
  have := hx.2 _ hm
  rw [supp_shift hij (pos i hi) (pos j hj), card_erase_of_mem hj] at this
  have : 0 < (supp x).card := card_pos.mpr ⟨j, hj⟩
  omega

/-- A maximiser whose support is pair-covered by edges inside it. Minimal-support
maximisers are such (`IsMinMax.toCov`), but so are other maximisers. -/
def IsCovMax (H : Finset (Finset V)) (x : V → ℝ) : Prop :=
  IsMax H x ∧ ∀ i ∈ supp x, ∀ j ∈ supp x, i ≠ j → ∃ E ∈ H, E ⊆ supp x ∧ i ∈ E ∧ j ∈ E

theorem IsCovMax.pair {H : Finset (Finset V)} {x : V → ℝ} (hx : IsCovMax H x) {i j : V}
    (hij : i ≠ j) (hi : i ∈ supp x) (hj : j ∈ supp x) : ∃ E ∈ H, i ∈ E ∧ j ∈ E := by
  obtain ⟨E, hE, _, h⟩ := hx.2 i hi j hj hij
  exact ⟨E, hE, h⟩

/-- **Four-set uniqueness.** In a cancellative 5-graph, two distinct edges inside a
pair-covered set share at most three vertices. -/
theorem four_unique {H : Finset (Finset V)} (hc : Canc H) {S : Finset V}
    (cov : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∃ G ∈ H, i ∈ G ∧ j ∈ G)
    {E F : Finset V} (hE : E ∈ H) (hF : F ∈ H) (hES : E ⊆ S) (hFS : F ⊆ S)
    (h4 : 4 ≤ (E ∩ F).card) : E = F := by
  by_contra hne
  have cE := hc.1 E hE
  have cF := hc.1 F hF
  have dE := card_sdiff_add_card_inter E F
  have dF := card_sdiff_add_card_inter F E
  rw [inter_comm] at dF
  have i5 : (E ∩ F).card ≤ 5 := cE ▸ card_le_card inter_subset_left
  have sE : (E \ F).card ≤ 1 := by omega
  have sF : (F \ E).card ≤ 1 := by omega
  have nE : (E \ F).Nonempty := by
    rw [nonempty_iff_ne_empty]; intro h
    have : E ⊆ F := sdiff_eq_empty_iff_subset.mp h
    exact hne (eq_of_subset_of_card_le this (by omega))
  have nF : (F \ E).Nonempty := by
    rw [nonempty_iff_ne_empty]; intro h
    have : F ⊆ E := sdiff_eq_empty_iff_subset.mp h
    exact hne (eq_of_subset_of_card_le this (by omega)).symm
  obtain ⟨a, ha⟩ := nE
  obtain ⟨b, hb⟩ := nF
  have hab : a ≠ b := by
    rintro rfl; exact (mem_sdiff.mp ha).2 (mem_sdiff.mp hb).1
  obtain ⟨G, hG, aG, bG⟩ := cov a (hES (mem_sdiff.mp ha).1) b (hFS (mem_sdiff.mp hb).1) hab
  have onlyE : ∀ k ∈ E \ F, k = a := fun k hk => card_le_one.mp sE k hk a ha
  have onlyF : ∀ k ∈ F \ E, k = b := fun k hk => card_le_one.mp sF k hk b hb
  apply hne
  apply hc.2 G hG E hE F hF
  ext k
  simp only [mem_union]
  constructor
  · rintro (h | h)
    · exact .inl h
    · by_cases hk : k ∈ F
      · exact .inr hk
      · exact .inl (onlyE k (mem_sdiff.mpr ⟨h, hk⟩) ▸ aG)
  · rintro (h | h)
    · exact .inl h
    · by_cases hk : k ∈ E
      · exact .inr hk
      · exact .inl (onlyF k (mem_sdiff.mpr ⟨h, hk⟩) ▸ bG)

end CancellativeFive.Weighted
