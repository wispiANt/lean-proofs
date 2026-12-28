module

public import Chord.ChordCurveDomination
public import Chord.RatioKernelChange

@[expose] public section

/-! Bounds at the half-line endpoints for the integration-by-parts
factor g/g'. -/

open MeasureTheory Set

namespace Chord.AnalyticKernel

private theorem halfKernel_le_length_or_rate {m a : ℝ} (hm : 0 < m) (ha : 0 ≤ a) :
    Real.exp (-m*a)*halfKernel m a ≤
      (1-Real.exp (-a))*a ∧
      Real.exp (-m*a)*halfKernel m a ≤ (1-Real.exp (-a))/m := by
  let Y := 1-Real.exp (-a)
  have hY : 0 ≤ Y := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha))
  have hC : Continuous (fun r : ℝ => Real.exp (m*(r-a))*(1-Real.exp (-r))) := by fun_prop
  have he : Real.exp (-m*a)*halfKernel m a =
      ∫ r in (0 : ℝ)..a, Real.exp (m*(r-a))*(1-Real.exp (-r)) := by
    unfold halfKernel
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro r _
    dsimp only
    rw [← mul_assoc,← Real.exp_add,show -m*a+m*r=m*(r-a) by ring]
  rw [he]
  have hYcomp (r : ℝ) (hr : r ∈ Icc 0 a) : 1-Real.exp (-r) ≤ Y := by
    exact sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg hr.2)) 1
  have hUpper (r : ℝ) (hr : r ∈ Icc 0 a) :
      Real.exp (m*(r-a))*(1-Real.exp (-r)) ≤ Y*Real.exp (m*(r-a)) := by
    rw [mul_comm Y]
    exact mul_le_mul_of_nonneg_left (hYcomp r hr) (Real.exp_pos _).le
  constructor
  · have h := intervalIntegral.integral_mono_on (μ := volume) ha (hC.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) (fun r hr =>
          (hUpper r hr).trans (mul_le_of_le_one_right hY
            (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hm.le (sub_nonpos.mpr hr.2)))))
    simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm a] using h
  · have h := intervalIntegral.integral_mono_on (μ := volume) ha (hC.intervalIntegrable _ _)
        ((continuous_const.mul (by fun_prop : Continuous (fun r : ℝ => Real.exp (m*(r-a))))).intervalIntegrable _ _)
        hUpper
    have hInt : (∫ r in (0 : ℝ)..a, Real.exp (m*(r-a))) = (1-Real.exp (-m*a))/m := by
      have hEq (r : ℝ) : Real.exp (m*(r-a)) = Real.exp (-m*a)*Real.exp (m*r) := by
        rw [← Real.exp_add]
        congr 1
        ring
      simp_rw [hEq]
      rw [intervalIntegral.integral_const_mul,exp_integral hm.ne']
      rw [← mul_div_assoc,mul_sub,mul_one,← Real.exp_add,show -m*a+m*a=0 by ring,Real.exp_zero]
    change (∫ u in (0 : ℝ)..a, Real.exp (m*(u-a))*(1-Real.exp (-u))) ≤
      (∫ u in (0 : ℝ)..a, Y*Real.exp (m*(u-a))) at h
    rw [intervalIntegral.integral_const_mul,hInt] at h
    apply h.trans
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hY (by linarith only [Real.exp_pos (-m*a)])) hm.le

theorem kernelRatio_halfLine_bounds (pos : Bool) {m a : ℝ}
    (hm : m ∈ Ioo (0 : ℝ) 1) (ha : 0 < a) :
    let s := if pos then a else -a
    let α := if pos then 1-m else m
    |kernelRatio m s| ≤ a ∧ |kernelRatio m s| ≤ 1/α := by
  intro s α
  let Y := 1-Real.exp (-a)
  have hY : 0 < Y := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha))
  have hα : 0 < α := by cases pos <;> simp [α,hm.1,sub_pos.mpr hm.2]
  have hEq : |kernelRatio m s| = Real.exp (-α*a)*halfKernel α a/Y := by
    have hs : s ≠ 0 := by cases pos <;> simp [s,ha.ne']
    have hNum : 0 < Real.exp (-α*a)*halfKernel α a :=
      mul_pos (Real.exp_pos _) (halfKernel_pos α ha)
    unfold kernelRatio
    cases pos
    · simp only [s,α,Bool.false_eq_true,ite_false,halfKernel_eq_g_neg] at *
      have hi : Real.exp (-m*a)*integrand m (-a) = -Y := by
        unfold integrand Y
        rw [← mul_assoc,← Real.exp_add,show -m*a+ -m * -a=0 by ring,Real.exp_zero,one_mul]
        ring
      rw [← mul_div_mul_left _ _ (Real.exp_pos (-m*a)).ne',hi,div_neg,abs_neg,
        abs_of_pos (div_pos hNum hY)]
    · simp only [s,α,ite_true,halfKernel_eq_g_pos] at *
      have hi : Real.exp (-(1-m)*a)*integrand m a = Y := by
        unfold integrand Y
        rw [← mul_assoc,← Real.exp_add,show -(1-m)*a+ -m*a = -a by ring,
          mul_sub,mul_one,← Real.exp_add,neg_add_cancel,Real.exp_zero]
      rw [← mul_div_mul_left _ _ (Real.exp_pos (-(1-m)*a)).ne',hi,
        abs_of_pos (div_pos hNum hY)]
  rw [hEq]
  have h := halfKernel_le_length_or_rate hα ha.le
  refine ⟨(div_le_iff₀ hY).mpr (by simpa only [mul_comm] using h.1),?_⟩
  apply (div_le_iff₀ hY).mpr
  simpa only [one_div,one_mul,mul_comm,div_eq_mul_inv,Y] using h.2

end Chord.AnalyticKernel
