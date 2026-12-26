module

public import CancellativeFive.Weighted

@[expose] public section

/-! Pair coverage inside the support.

Edges meeting a zero coordinate do not contribute to `poly`, so a minimal-support
maximiser of `H` is also one of the subfamily of edges inside its support, and
`pair_cover` for that subfamily gives a covering edge inside the support. -/
set_option linter.unusedSectionVars false

namespace CancellativeFive.Weighted

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Edges inside the support of `x`. -/
noncomputable def inSupp (H : Finset (Finset V)) (x : V → ℝ) : Finset (Finset V) :=
  H.filter fun E => E ⊆ supp x

theorem poly_inSupp_le (H : Finset (Finset V)) (x y : V → ℝ) (hy : y ∈ Simplex V) :
    poly (inSupp H x) y ≤ poly H y :=
  sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
    prod_nonneg fun i _ => hy.1 i

theorem poly_inSupp_eq (H : Finset (Finset V)) (x : V → ℝ) :
    poly (inSupp H x) x = poly H x := by
  unfold poly inSupp
  rw [sum_filter]
  refine sum_congr rfl fun E _ => ?_
  split_ifs with h
  · rfl
  · obtain ⟨k, hk, hk'⟩ := not_subset.mp h
    have : x k = 0 := by
      by_contra h0; exact hk' (mem_filter.mpr ⟨mem_univ _, h0⟩)
    exact (prod_eq_zero hk this).symm

theorem minMax_inSupp {H : Finset (Finset V)} {x : V → ℝ} (hx : IsMinMax H x) :
    IsMinMax (inSupp H x) x := by
  have mx : IsMax (inSupp H x) x := ⟨hx.1.1, fun y hy => by
    rw [poly_inSupp_eq]; exact (poly_inSupp_le H x y hy).trans (hx.1.2 y hy)⟩
  refine ⟨mx, fun y hy => hx.2 y ⟨hy.1, fun z hz => ?_⟩⟩
  have a := hx.1.2 z hz
  have b := hy.2 x hx.1.1
  have c := poly_inSupp_le H x y hy.1
  rw [poly_inSupp_eq] at b
  linarith

/-- **Pair coverage inside the support.** -/
theorem pair_cover_in {H : Finset (Finset V)} {x : V → ℝ} (hx : IsMinMax H x) {i j : V}
    (hij : i ≠ j) (hi : i ∈ supp x) (hj : j ∈ supp x) :
    ∃ E ∈ H, E ⊆ supp x ∧ i ∈ E ∧ j ∈ E := by
  obtain ⟨E, hE, h⟩ := pair_cover (minMax_inSupp hx) hij hi hj
  exact ⟨E, (mem_filter.mp hE).1, (mem_filter.mp hE).2, h⟩

theorem IsMinMax.toCov {H : Finset (Finset V)} {x : V → ℝ} (hx : IsMinMax H x) :
    IsCovMax H x :=
  ⟨hx.1, fun _ hi _ hj hij => pair_cover_in hx hij hi hj⟩

theorem covMax_inSupp {H : Finset (Finset V)} {x : V → ℝ} (hx : IsCovMax H x) :
    IsCovMax (inSupp H x) x := by
  refine ⟨⟨hx.1.1, fun y hy => ?_⟩, fun i hi j hj hij => ?_⟩
  · rw [poly_inSupp_eq]; exact (poly_inSupp_le H x y hy).trans (hx.1.2 y hy)
  · obtain ⟨E, hE, hES, h⟩ := hx.2 i hi j hj hij
    exact ⟨E, mem_filter.mpr ⟨hE, hES⟩, hES, h⟩

theorem pair_cover_cov {H : Finset (Finset V)} {x : V → ℝ} (hx : IsCovMax H x) {i j : V}
    (hij : i ≠ j) (hi : i ∈ supp x) (hj : j ∈ supp x) :
    ∃ E ∈ H, E ⊆ supp x ∧ i ∈ E ∧ j ∈ E :=
  hx.2 i hi j hj hij

end CancellativeFive.Weighted
