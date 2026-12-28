module

public import Chord.NormalizedKernel
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

@[expose] public section

/-! Exact compact and tail formulas for the scaled zeroth and first
kernel moments. The denominators use 1−m on both signs. -/

open MeasureTheory Set

namespace Chord.AnalyticKernel

open Chord

theorem mean_mul_psi (a m : ℝ) : m*psi a m = 1-Real.exp (-m*a) := by
  by_cases hm : m = 0
  · simp [hm]
  unfold psi
  rw [exp_integral (neg_ne_zero.mpr hm)]
  field_simp [hm]
  ring

private theorem integral_exp_first_moment {c : ℝ} (hc : c ≠ 0) (a : ℝ) :
    (∫ r in (0 : ℝ)..a, r*Real.exp (c*r)) =
      (a*Real.exp (c*a))/c-(Real.exp (c*a)-1)/c^2 := by
  let F (r : ℝ) := Real.exp (c*r)/c
  have hD (r : ℝ) : HasDerivAt F (Real.exp (c*r)) r := by
    have h := (((hasDerivAt_id r).const_mul c).exp).div_const c
    simpa [F,id_eq,mul_comm, hc, mul_div_cancel_right₀] using h
  have hF : Continuous F := by unfold F; fun_prop
  have hE : Continuous (fun r : ℝ => Real.exp (c*r)) := by fun_prop
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := fun r : ℝ => r) (v := F) (u' := fun _ => 1) (v' := fun r => Real.exp (c*r))
    (a := 0) (b := a) continuous_id.continuousOn hF.continuousOn
    (fun r _ => hasDerivAt_id r) (fun r _ => hD r)
    (continuous_const.intervalIntegrable _ _) (hE.intervalIntegrable _ _)
  simp only [zero_mul,sub_zero,one_mul] at h
  rw [h]
  unfold F
  rw [intervalIntegral.integral_div,exp_integral hc]
  ring

theorem compact_scaled_g_neg {m : ℝ} (hm : m ≠ 1) (a : ℝ) :
    Real.exp (-m*a)*g m (-a) = (psi a m-(1-Real.exp (-a)))/(1-m) := by
  have hR : 1-m ≠ 0 := sub_ne_zero.mpr hm.symm
  rw [kernelMoment_zero_neg]
  unfold kernelMoment
  simp only [pow_zero,one_mul]
  have he (r : ℝ) : Real.exp (-m*(a-r))*(1-Real.exp (-r)) =
      Real.exp (-m*(a-r))-Real.exp (-m*(a-r))*Real.exp (-r) := by ring
  simp_rw [he]
  have hC : Continuous (fun r : ℝ => Real.exp (-m*(a-r))) := by fun_prop
  have hC' : Continuous (fun r : ℝ => Real.exp (-m*(a-r))*Real.exp (-r)) := by fun_prop
  rw [intervalIntegral.integral_sub (hC.intervalIntegrable _ _) (hC'.intervalIntegrable _ _)]
  have hψ := intervalIntegral.integral_comp_sub_left (fun r : ℝ => Real.exp (-m*r))
    (a := (0 : ℝ)) (b := a) a
  rw [sub_self,sub_zero] at hψ
  rw [hψ]
  change psi a m-(∫ r in 0..a, Real.exp (-m*(a-r))*Real.exp (-r)) = _
  have h₂ : (∫ r in 0..a, Real.exp (-m*(a-r))*Real.exp (-r)) =
      (Real.exp (-m*a)-Real.exp (-a))/(1-m) := by
    have h (r : ℝ) : Real.exp (-m*(a-r))*Real.exp (-r) =
        Real.exp (-m*a)*Real.exp (-(1-m)*r) := by
      rw [← Real.exp_add,← Real.exp_add]
      congr 1
      ring
    simp_rw [h]
    rw [intervalIntegral.integral_const_mul,exp_integral (neg_ne_zero.mpr hR),
      ← mul_div_assoc,mul_sub,mul_one,← Real.exp_add,
      show -m*a+ -(1-m)*a = -a by ring]
    rw [div_neg,← neg_div,neg_sub]
  have hq : Real.exp (-m*a) = 1-m*psi a m := by linarith only [mean_mul_psi a m]
  rw [h₂,hq]
  field_simp [hR]
  ring

theorem compact_scaled_g_one_neg {m : ℝ} (hm : m ≠ 1) (a : ℝ) :
    -(Real.exp (-m*a)*g₁ m (-a)) =
      psi₂ a m+a*Real.exp (-a)/(1-m)+(m*psi a m-(1-Real.exp (-a)))/(1-m)^2 := by
  have hR : 1-m ≠ 0 := sub_ne_zero.mpr hm.symm
  rw [kernelMoment_one_neg]
  unfold kernelMoment
  simp only [pow_one]
  have h (r : ℝ) : r*Real.exp (-m*(a-r))*(1-Real.exp (-r)) =
      r*Real.exp (-m*(a-r))-Real.exp (-m*a)*(r*Real.exp (-(1-m)*r)) := by
    have he : Real.exp (-m*(a-r))*Real.exp (-r) =
        Real.exp (-m*a)*Real.exp (-(1-m)*r) := by
      rw [← Real.exp_add,← Real.exp_add]
      congr 1
      ring
    rw [mul_sub,mul_one,mul_assoc r,he]
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),intervalIntegral.integral_const_mul]
  have hψ := intervalIntegral.integral_comp_sub_left (fun r : ℝ => (a-r)*Real.exp (-m*r))
    (a := (0 : ℝ)) (b := a) a
  simp only [sub_self,sub_zero,sub_sub_cancel] at hψ
  rw [hψ,integral_exp_first_moment (neg_ne_zero.mpr hR)]
  change psi₂ a m-Real.exp (-m*a)*_ = _
  have he : Real.exp (-m*a)*Real.exp (-(1-m)*a) = Real.exp (-a) := by
    rw [← Real.exp_add,show -m*a+ -(1-m)*a = -a by ring]
  rw [mean_mul_psi]
  field_simp [hR]
  ring_nf at he ⊢
  linear_combination (a-m*a+1)*he

theorem compact_scaled_g_one_pos {m : ℝ} (hm : m ≠ 1) (a : ℝ) :
    Real.exp (-(1-m)*a)*g₁ m a =
      a/(1-m)-(1-Real.exp (-(1-m)*a))/(1-m)^2-
        Real.exp (-(1-m)*a)*(a*psi a m-psi₂ a m) := by
  have hR : 1-m ≠ 0 := sub_ne_zero.mpr hm.symm
  have h (r : ℝ) : r*integrand m r = r*Real.exp ((1-m)*r)-r*Real.exp (-m*r) := by
    unfold integrand
    rw [mul_sub,mul_one,← Real.exp_add,show -m*r+r=(1-m)*r by ring,mul_sub]
  unfold g₁
  simp_rw [h]
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),integral_exp_first_moment hR]
  have hψ : a*psi a m-psi₂ a m = ∫ r in (0 : ℝ)..a, r*Real.exp (-m*r) := by
    unfold psi psi₂
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
    apply intervalIntegral.integral_congr
    intro r _
    dsimp only
    ring
  rw [hψ]
  have he : Real.exp (-(1-m)*a)*Real.exp ((1-m)*a) = 1 := by
    rw [← Real.exp_add,show -(1-m)*a+(1-m)*a=0 by ring,Real.exp_zero]
  field_simp [hR]
  ring_nf at he ⊢
  linear_combination (a-m*a-1)*he

end Chord.AnalyticKernel
