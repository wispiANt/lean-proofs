module

public import Mathlib.Analysis.MeanInequalitiesPow
public import Joined.OverlapWeightedNorm

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowSlices

/-- Finite Jensen for a subprobability row. The missing mass is assigned
the value zero. -/
theorem submarkov_row_moment {V : Type*} [Fintype V] {p : ℝ}
    (hp : 1 ≤ p) (w f : V → ℝ) (hw : ∀ y, 0 ≤ w y) (hrow : (∑ y, w y) ≤ 1) :
    |∑ y, w y * f y|^p ≤ ∑ y, w y * |f y|^p := by
  let W : Option V → ℝ := fun i => i.elim (1-∑ y, w y) w
  let F : Option V → ℝ := fun i => i.elim 0 (fun y => |f y|)
  have hW (i : Option V) : 0 ≤ W i := by
    cases i <;> simp [W,sub_nonneg.mpr hrow,hw]
  have hF (i : Option V) : 0 ≤ F i := by cases i <;> simp [F,abs_nonneg]
  have hs : (∑ i, W i) = 1 := by rw [Fintype.sum_option]; simp [W]
  have h := Real.rpow_arith_mean_le_arith_mean_rpow univ W F (fun i _ => hW i) hs
    (fun i _ => hF i) hp
  rw [Fintype.sum_option, Fintype.sum_option] at h
  have hp0 : 0 < p := by linarith
  simp only [W,F,Option.elim_none,Option.elim_some, mul_zero, zero_add,
    Real.zero_rpow hp0.ne'] at h
  refine (Real.rpow_le_rpow (abs_nonneg _) ?_ hp0.le).trans h
  simpa only [abs_mul,abs_of_nonneg (hw _)] using abs_sum_le_sum_abs (fun y => w y*f y) univ

/-- A kernel of subprobability rows with output marginal dominated by the
specified output weights is an (L^p) contraction. -/
theorem weighted_submarkov_pnorm {U V : Type*} [Fintype U] [Fintype V]
    {p : ℝ} (hp : 1 ≤ p) (μ : U → ℝ) (ν : V → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (P : U → V → ℝ)
    (hP : ∀ x y, 0 ≤ P x y) (hrow : ∀ x, (∑ y, P x y) ≤ 1)
    (hcol : ∀ y, (∑ x, μ x * P x y) ≤ ν y) (f : V → ℝ) :
    weightedPNorm μ p (fun x => ∑ y, P x y * f y) ≤ weightedPNorm ν p f := by
  unfold weightedPNorm
  apply Real.rpow_le_rpow (sum_nonneg (fun x _ => mul_nonneg (hμ x) (Real.rpow_nonneg (abs_nonneg _) _))) _ (by positivity)
  calc
    _ ≤ ∑ x, μ x * ∑ y, P x y * |f y|^p :=
      sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (submarkov_row_moment hp (P x) f (hP x) (hrow x)) (hμ x)
    _ = ∑ y, (∑ x, μ x * P x y) * |f y|^p := by
      simp_rw [mul_sum, sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by ring
    _ ≤ _ :=
      sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hcol y) (Real.rpow_nonneg (abs_nonneg _) _)

end WindowSlices
