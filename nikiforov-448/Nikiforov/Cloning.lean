module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace Nikiforov.Cloning

/-- Reduced coefficient in the finite supporting inequality, γ = p - 2. -/
def coefficient (γ t : ℝ) := 2*|t|^γ - |t|^γ/t + γ - (γ+1)*t

theorem opposite {γ t : ℝ} (hg : 1 ≤ γ) (ht : t < 0) : 0 < coefficient γ t := by
  have hp := Real.rpow_nonneg (abs_nonneg t) γ
  have hn := div_nonpos_of_nonneg_of_nonpos hp ht.le
  unfold coefficient
  linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ γ+1 by linarith) ht.le]

theorem same {γ t : ℝ} (hg : 1 ≤ γ) (ht : 0 < t) : 0 ≤ coefficient γ t := by
  have h := one_add_mul_self_le_rpow_one_add (show -1 ≤ t-1 by linarith) hg
  rw [show 1+(t-1) = t by ring] at h
  have h' : 0 ≤ (t-1)*(t^(γ-1)-1) := by
    rcases le_total t 1 with he | he
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr he)
        (sub_nonpos.mpr (Real.rpow_le_one ht.le he (sub_nonneg.mpr hg)))
    exact mul_nonneg (sub_nonneg.mpr he)
      (sub_nonneg.mpr (Real.one_le_rpow he (sub_nonneg.mpr hg)))
  rw [Real.rpow_sub_one ht.ne'] at h'
  rw [coefficient, abs_of_pos ht]
  linarith [show t * (t^γ / t) = t^γ by field_simp]

theorem residual {γ t : ℝ} (hg : 1 ≤ γ) (ht : t ≠ 0) :
    0 ≤ t * (|t|^(γ+2) - 1 - (γ+2)*(t-1) - (γ+1+|t|^γ)*(t-1)^2) := by
  have hc : 0 ≤ coefficient γ t := ht.lt_or_gt.elim
    (fun h => (opposite hg h).le) (same hg)
  refine le_trans (mul_nonneg (sq_nonneg t) hc) (le_of_eq ?_)
  rw [coefficient, Real.rpow_add (abs_pos.mpr ht), Real.rpow_two, sq_abs]
  field_simp
  ring

end Nikiforov.Cloning
