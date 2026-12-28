module

public import Mathlib.Analysis.Complex.Exponential
public import Joined.SparseLattice

@[expose] public section

/-! Integrable Gaussian domination of a cubic log-profile error. -/

open Finset

namespace Diffuse

private theorem abs_exp_sub_one_bound (e : ℝ) :
    |Real.exp e - 1| ≤ |e| * Real.exp |e| := by
  rcases le_total 0 e with he | he
  · rw [abs_of_nonneg he, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp he))]
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-e)) (Real.exp_nonneg e)
    rw [Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos e).ne'] at h
    nlinarith
  · rw [abs_of_nonpos he, abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr he))]
    have h₁ := Real.add_one_le_exp e
    have h₂ := mul_le_mul_of_nonneg_left (Real.one_le_exp (neg_nonneg.mpr he)) (neg_nonneg.mpr he)
    linarith

private theorem cubic_le_gaussian_exp (x : ℝ) :
    1 + |x| ^ 3 ≤ 130 * Real.exp (x ^ 2 / 8) := by
  have hquartic : |x| ^ 3 ≤ 1 + |x| ^ 4 := by
    rcases le_total |x| 1 with hx | hx
    · have hc := pow_le_pow_left₀ (abs_nonneg x) hx 3
      exact hc.trans (by simpa using add_le_add_right (pow_nonneg (abs_nonneg x) 4) (1 : ℝ))
    · have hc := mul_le_mul_of_nonneg_right hx (pow_nonneg (abs_nonneg x) 3)
      nlinarith
  have h := Real.quadratic_le_exp_of_nonneg (show 0 ≤ x ^ 2 / 8 by positivity)
  have ha : |x| ^ 4 = x ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, pow_mul, sq_abs]
  rw [ha] at hquartic
  nlinarith [Real.one_le_exp (show 0 ≤ x ^ 2 / 8 by positivity)]

/-- A cubic bound on the log profile, together with a quadratic
envelope, gives an integrable bound on the absolute atom error. -/
theorem split_profile_exp_error (x e ε A : ℝ) (hε : 0 ≤ ε)
    (hsmall : |e| ≤ ε * (1 + |x| ^ 3)) (henv : |e| ≤ A + x ^ 2 / 8) :
    |Real.exp (-(x ^ 2 / 2) + e) - splitGaussianKernel x| ≤
      130 * ε * Real.exp A * splitGaussianKernel (x / Real.sqrt 2) := by
  have h₁ := mul_le_mul (hsmall) (Real.exp_le_exp.mpr henv) (Real.exp_nonneg _) (by positivity)
  have h₂ := mul_le_mul_of_nonneg_left
    ((abs_exp_sub_one_bound e).trans h₁) (Real.exp_nonneg (-(x ^ 2 / 2)))
  rw [show Real.exp (-(x ^ 2 / 2) + e) - splitGaussianKernel x =
    Real.exp (-(x ^ 2 / 2)) * (Real.exp e - 1) by rw [splitGaussianKernel, Nat.cast_ofNat, Real.exp_add, mul_sub, mul_one],
    abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
  refine h₂.trans ?_
  have h₃ := mul_le_mul_of_nonneg_left (cubic_le_gaussian_exp x)
    (show 0 ≤ ε * Real.exp (A + x ^ 2 / 8) * Real.exp (-(x ^ 2 / 2)) by positivity)
  calc
    _ = (ε * Real.exp (A + x ^ 2 / 8) * Real.exp (-(x ^ 2 / 2))) * (1 + |x| ^ 3) := by ring
    _ ≤ _ := h₃
    _ = _ := by
      have harg : A + x ^ 2 / 8 + -(x ^ 2 / 2) + x ^ 2 / 8 = A + -(x ^ 2 / 2 / 2) := by ring
      have heq := congrArg Real.exp harg
      simp only [Real.exp_add] at heq
      rw [splitGaussianKernel, Nat.cast_ofNat, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      calc
        _ = 130 * ε * (Real.exp A * Real.exp (x ^ 2 / 8) * Real.exp (-(x ^ 2 / 2)) * Real.exp (x ^ 2 / 8)) := by rw [Real.exp_add A]; ring
        _ = _ := by rw [heq]; ring

end Diffuse
