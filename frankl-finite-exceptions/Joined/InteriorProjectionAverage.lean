module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Tactic

@[expose] public section

open Finset
open scoped BigOperators InnerProductSpace

namespace WindowSlices

variable {G E F : Type*} [Fintype G]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Pull back the conditional projections via the adjoints of the restriction
maps and weight them according to the block law. -/
noncomputable def blockProjectionAverage (w : G → ℝ) (R : G → E →ₗ[ℝ] F)
    (H : G → Submodule ℝ F) : E →ₗ[ℝ] E :=
  ∑ g, w g • (LinearMap.adjoint (R g)).comp
    (((H g).starProjection.toLinearMap).comp (R g))

theorem block_projection_average_pairing (w : G → ℝ) (R : G → E →ₗ[ℝ] F)
    (H : G → Submodule ℝ F) (u v : E) :
    ⟪u, blockProjectionAverage w R H v⟫_ℝ =
      ∑ g, w g * ⟪R g u, (H g).starProjection (R g v)⟫_ℝ := by
  simp only [blockProjectionAverage,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply,
    inner_sum,real_inner_smul_right,LinearMap.adjoint_inner_right,ContinuousLinearMap.coe_coe]

theorem block_projection_average_energy (w : G → ℝ) (R : G → E →ₗ[ℝ] F)
    (H : G → Submodule ℝ F) (v : E) :
    ⟪v, blockProjectionAverage w R H v⟫_ℝ =
      ∑ g, w g * ‖(H g).starProjection (R g v)‖^2 := by
  rw [block_projection_average_pairing]
  exact sum_congr rfl fun g _ => by
    rw [← Submodule.inner_starProjection_left_eq_right]
    congr 1
    exact (Submodule.re_inner_starProjection_eq_normSq (H g) (R g v))

/-- Testing the averaged operator on one vector bounds its scalar from below
on that vector's degree. The test only needs the favorable configurations. -/
theorem block_projection_scalar_lower (w : G → ℝ) (R : G → E →ₗ[ℝ] F)
    (H : G → Submodule ℝ F) (hw : ∀ g, 0 ≤ w g) (good : Finset G)
    (v : E) (hv : v ≠ 0) {a s : ℝ}
    (hs : blockProjectionAverage w R H v = s • v)
    (hgood : ∀ g ∈ good, R g v ∈ H g ∧ a * ‖v‖^2 ≤ ‖R g v‖^2) :
    a * ∑ g ∈ good, w g ≤ s := by
  have hv₂ : 0 < ‖v‖^2 := pow_pos (norm_pos_iff.mpr hv) _
  apply le_of_mul_le_mul_right _ hv₂
  calc
    _ = ∑ g ∈ good, w g * (a * ‖v‖^2) := by rw [← sum_mul]; ring
    _ ≤ ∑ g ∈ good, w g * ‖(H g).starProjection (R g v)‖^2 := by
      refine sum_le_sum fun g hg => mul_le_mul_of_nonneg_left ?_ (hw g)
      obtain ⟨hm,hb⟩ := hgood g hg
      rwa [Submodule.starProjection_eq_self_iff.mpr hm]
    _ ≤ ∑ g, w g * ‖(H g).starProjection (R g v)‖^2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun g _ _ => mul_nonneg (hw g) (sq_nonneg _))
    _ = _ := by rw [← block_projection_average_energy,hs,real_inner_smul_right,real_inner_self_eq_norm_sq]

/-- Concavity converts the average of the conditional-density powers to the
same power of the ambient density. -/
theorem weighted_conditional_power {A : Type*} [Fintype A] (w d : A → ℝ)
    (hw : ∀ a, 0 ≤ w a) (hd : ∀ a, 0 ≤ d a) (hm : ∑ a, w a = 1)
    {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    (∑ a, w a * (d a)^p) ≤ (∑ a, w a * d a)^p := by
  exact (Real.concaveOn_rpow hp hp').le_map_sum (fun a _ => hw a) hm (fun a _ => hd a)

/-- The final conditional-to-ambient pairing estimate in §2.10. -/
theorem block_projection_pairing_bound (w d : G → ℝ) (R : G → E →ₗ[ℝ] F)
    (H : G → Submodule ℝ F) (hw : ∀ g, 0 ≤ w g) (hd : ∀ g, 0 ≤ d g)
    (hm : ∑ g, w g = 1) (u v : E) {s C p : ℝ}
    (hs : 0 < s) (hC : 0 ≤ C) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hscalar : blockProjectionAverage w R H v = s • v)
    (hpair : ∀ g, |⟪R g u, (H g).starProjection (R g v)⟫_ℝ| ≤ C * (d g)^p) :
    |⟪u,v⟫_ℝ| ≤ (C/s) * (∑ g, w g * d g)^p := by
  apply le_of_mul_le_mul_left _ hs
  calc
    _ = |⟪u,blockProjectionAverage w R H v⟫_ℝ| := by
      rw [hscalar,real_inner_smul_right,abs_mul,abs_of_pos hs]
    _ ≤ ∑ g, w g * |⟪R g u, (H g).starProjection (R g v)⟫_ℝ| := by
      rw [block_projection_average_pairing]
      simpa only [abs_mul,abs_of_nonneg (hw _)] using
        abs_sum_le_sum_abs (fun g => w g * ⟪R g u, (H g).starProjection (R g v)⟫_ℝ) univ
    _ ≤ ∑ g, w g * (C * (d g)^p) :=
      sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (hpair g) (hw g)
    _ = C * ∑ g, w g * (d g)^p := by rw [mul_sum]; exact sum_congr rfl fun g _ => by ring
    _ ≤ C * (∑ g, w g * d g)^p :=
      mul_le_mul_of_nonneg_left (weighted_conditional_power w d hw hd hm hp hp') hC
    _ = _ := by field_simp

end WindowSlices
