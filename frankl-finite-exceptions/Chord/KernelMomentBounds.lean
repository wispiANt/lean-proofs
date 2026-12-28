module

public import Chord.ChordCurveWeight

@[expose] public section

/-! Bounds for the first kernel moment and variation in the mean.
They control the mean derivative of the weight on both half-lines. -/

open Set MeasureTheory

namespace Chord.AnalyticKernel

private theorem integrand_nonneg_on_pos (m : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ integrand m r := by
  unfold integrand
  exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (Real.one_le_exp_iff.mpr hr))

private theorem integrand_nonpos_on_neg (m : ℝ) {r : ℝ} (hr : r ≤ 0) :
    integrand m r ≤ 0 := by
  unfold integrand
  exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hr))

theorem g₁_over_sg_le_one (m : ℝ) {s : ℝ} (hs : s ≠ 0) :
    g₁ m s/(s*g m s) ≤ 1 := by
  have hC₀ : Continuous (integrand m) := by unfold integrand; fun_prop
  have hC₁ : Continuous (fun r => r*integrand m r) := continuous_id.mul hC₀
  have hC₂ : Continuous (fun r => s*integrand m r) := hC₀.const_mul s
  rcases lt_or_gt_of_ne hs with h | h
  · have hsg : s*g m s < 0 := mul_neg_of_neg_of_pos h (g_pos m hs)
    rw [div_le_iff_of_neg hsg,one_mul]
    unfold g₁ g
    rw [← intervalIntegral.integral_const_mul,intervalIntegral.integral_symm (a := s) (b := 0),
      intervalIntegral.integral_symm (a := s) (b := 0)]
    apply neg_le_neg
    apply intervalIntegral.integral_mono_on h.le (hC₁.intervalIntegrable _ _) (hC₂.intervalIntegrable _ _)
    exact fun r hr => mul_le_mul_of_nonpos_right hr.1 (integrand_nonpos_on_neg m hr.2)
  · have hsg : 0 < s*g m s := mul_pos h (g_pos m hs)
    rw [div_le_one hsg]
    unfold g₁ g
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on h.le (hC₁.intervalIntegrable _ _) (hC₂.intervalIntegrable _ _)
    exact fun r hr => mul_le_mul_of_nonneg_right hr.2 (integrand_nonneg_on_pos m hr.1)

theorem g₁_abs_le (m s : ℝ) : |g₁ m s| ≤ |s| *g m s := by
  by_cases hs : s = 0
  · subst s
    simp [g₁,g]
  have hq := g₁_over_sg_le_one m hs
  have hp := g₁_over_sg_pos m hs
  have hsg : s*g m s ≠ 0 := mul_ne_zero hs (g_pos m hs).ne'
  have hEq : |g₁ m s| = (g₁ m s/(s*g m s))*(|s| *g m s) := by
    calc
      _ = |(g₁ m s/(s*g m s))*(s*g m s)| := by rw [div_mul_cancel₀ _ hsg]
      _ = _ := by rw [abs_mul,abs_of_pos hp,abs_mul,abs_of_pos (g_pos m hs)]
  rw [hEq]
  exact mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (g_pos m hs).le) hq

theorem g_ge_mean_shift (m m' s : ℝ) :
    Real.exp (-|m'-m| *|s|)*g m s ≤ g m' s := by
  let C := Real.exp (-|m'-m| *|s|)
  have hC (r : ℝ) (hr : |r| ≤ |s|) :
      C * Real.exp (-m*r) ≤ Real.exp (-m'*r) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hb := (le_abs_self ((m'-m)*r)).trans_eq (abs_mul _ _)
    have hh := mul_le_mul_of_nonneg_left hr (abs_nonneg (m'-m))
    linarith only [hb,hh]
  have hI (z : ℝ) : Continuous (integrand z) := by unfold integrand; fun_prop
  rcases le_total 0 s with hs | hs
  · unfold g
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hs ((hI m).const_mul C |>.intervalIntegrable _ _)
      ((hI m').intervalIntegrable _ _)
    intro r hr
    change C*(Real.exp (-m*r)*(Real.exp r-1)) ≤ Real.exp (-m'*r)*(Real.exp r-1)
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr (Real.one_le_exp_iff.mpr hr.1))
    exact hC r (by simpa only [abs_of_nonneg hr.1,abs_of_nonneg hs] using hr.2)
  · unfold g
    rw [← intervalIntegral.integral_const_mul,intervalIntegral.integral_symm (a := s) (b := 0),
      intervalIntegral.integral_symm (a := s) (b := 0)]
    apply neg_le_neg
    apply intervalIntegral.integral_mono_on hs ((hI m').intervalIntegrable _ _)
      ((hI m).const_mul C |>.intervalIntegrable _ _)
    intro r hr
    change Real.exp (-m'*r)*(Real.exp r-1) ≤ C*(Real.exp (-m*r)*(Real.exp r-1))
    rw [← mul_assoc]
    apply mul_le_mul_of_nonpos_right _ (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hr.2))
    exact hC r (by simpa only [abs_of_nonpos hr.2,abs_of_nonpos hs,neg_le_neg_iff] using hr.1)

end Chord.AnalyticKernel
