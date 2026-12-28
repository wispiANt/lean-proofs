module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Tactic

@[expose] public section

open Finset
open scoped BigOperators InnerProductSpace

namespace WindowSlices

variable {A E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

/-- Orthogonal component projections sum to the projection onto their join.
This applies in particular to the bidegrees of bounded total degree. -/
theorem orthogonal_projection_join (s : Finset A) (H : A → Submodule ℝ E)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ u ∈ H i, ∀ v ∈ H j, ⟪u,v⟫_ℝ = 0)
    (f : E) :
    (s.sup H).starProjection f = ∑ i ∈ s, (H i).starProjection f := by
  classical
  let z := ∑ i ∈ s, (H i).starProjection f
  have hmem : z ∈ s.sup H := Submodule.sum_mem _ fun i hi =>
    (le_sup hi : H i ≤ s.sup H) ((H i).starProjection_apply_mem f)
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem ?_
  intro u hu
  have hincl : s.sup H ≤ (ℝ ∙ (f-z))ᗮ := by
    apply Finset.sup_le_iff.mpr
    intro i hi v hv
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    rw [inner_sub_left]
    unfold z
    rw [sum_inner,sum_eq_single i]
    · simpa only [inner_sub_left] using (H i).starProjection_inner_eq_zero f v hv
    · intro j hj hij
      exact horth j hj i hi hij _ ((H j).starProjection_apply_mem f) v hv
    · exact fun h => (h hi).elim
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hincl hu)

/-- Pythagoras for the component projections of an orthogonal finite join. -/
theorem orthogonal_projection_join_energy (s : Finset A) (H : A → Submodule ℝ E)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ u ∈ H i, ∀ v ∈ H j, ⟪u,v⟫_ℝ = 0)
    (f : E) :
    ‖(s.sup H).starProjection f‖^2 = ∑ i ∈ s, ‖(H i).starProjection f‖^2 := by
  classical
  rw [orthogonal_projection_join s H horth,← real_inner_self_eq_norm_sq,sum_inner]
  refine sum_congr rfl fun i hi => ?_
  rw [inner_sum,sum_eq_single i,real_inner_self_eq_norm_sq]
  · intro j hj hij
    exact horth i hi j hj hij.symm _ ((H i).starProjection_apply_mem f) _
      ((H j).starProjection_apply_mem f)
  · exact fun h => (h hi).elim

/-- A uniform estimate against unit vectors in a degree subspace controls
the norm of the component projection. -/
theorem projection_norm_of_unit_pairing (H : Submodule ℝ E) (f : E) {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ g ∈ H, ‖g‖ = 1 → |⟪f,g⟫_ℝ| ≤ C) :
    ‖H.starProjection f‖ ≤ C := by
  let v := H.starProjection f
  have hv : v ∈ H := H.starProjection_apply_mem f
  change ‖v‖ ≤ C
  by_cases hz : v = 0
  · simpa [hz] using hC
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hz
  let g : E := ‖v‖⁻¹ • v
  have hg : g ∈ H := H.smul_mem _ hv
  have hgn : ‖g‖ = 1 := by
    unfold g
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_mul_cancel₀ hn.ne']
  have hp := h g hg hgn
  have he : ⟪f,g⟫_ℝ = ‖v‖ := by
    rw [show ⟪f,g⟫_ℝ = ⟪v,g⟫_ℝ by
      have h := H.starProjection_inner_eq_zero f g hg
      rwa [inner_sub_left,sub_eq_zero] at h]
    unfold g
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq]
    field_simp
  rwa [he,abs_of_nonneg (norm_nonneg _)] at hp

/-- A finite orthogonal sum keeps the common squared norm estimate, with
one factor for the number of included subspaces. -/
theorem orthogonal_projection_join_bound (s : Finset A) (H : A → Submodule ℝ E)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ u ∈ H i, ∀ v ∈ H j, ⟪u,v⟫_ℝ = 0)
    (f : E) {C : ℝ} (h : ∀ i ∈ s, ‖(H i).starProjection f‖^2 ≤ C) :
    ‖(s.sup H).starProjection f‖^2 ≤ s.card * C := by
  rw [orthogonal_projection_join_energy s H horth]
  exact (sum_le_sum h).trans_eq (by simp)

end WindowSlices
