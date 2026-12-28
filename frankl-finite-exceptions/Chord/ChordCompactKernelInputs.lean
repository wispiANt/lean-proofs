module

public import Chord.LowerEOriginIdentify
public import Chord.CompactKernelMoments

@[expose] public section

/-! Common real kernel inputs for compact E and C certificates on
either half-line. -/

namespace Chord.AnalyticKernel

theorem compact_scaled_g_pos {m : ℝ} (hm : m ≠ 1) (a : ℝ) :
    Real.exp (-(1-m)*a)*g m a =
      (1-Real.exp (-(1-m)*a))/(1-m)-Real.exp (-(1-m)*a)*psi a m := by
  have hm' : 1-m ≠ 0 := sub_ne_zero.mpr hm.symm
  have h (r : ℝ) : integrand m r = Real.exp ((1-m)*r)-Real.exp (-m*r) := by
    unfold integrand
    rw [mul_sub,mul_one,← Real.exp_add,show -m*r+r=(1-m)*r by ring]
  unfold g
  simp_rw [h]
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),exp_integral hm']
  change Real.exp (-(1-m)*a)*((Real.exp ((1-m)*a)-1)/(1-m)-psi a m) = _
  rw [mul_sub,← mul_div_assoc,mul_sub,mul_one,← Real.exp_add,
    show -(1-m)*a+(1-m)*a=0 by ring,Real.exp_zero]

theorem compact_kernel_inputs (pos : Bool) {a m δ K : ℝ} (ha : 0 < a) (hm : m < 1)
    (hK : let s := if pos then a else -a
      let t := lowerEOriginMean pos m
      K = (1-m)*Real.exp (-(t*a))*g m s) :
    let s := if pos then a else -a
    let Y := 1-Real.exp (-a)
    let dt := lowerEOriginMean pos δ
    0 < K ∧ 0 < Y ∧
      |kernelRatio m s| = K/((1-m)*Y) ∧ kernelRatio m s/s = K/((1-m)*a*Y) ∧
      curveJ m δ s = K*(1-dt*Y)/((1-m)*Y^2) := by
  intro s Y dt
  let q := Real.exp (-(lowerEOriginMean pos m*a))
  let P := psi 1 a
  let Z := normalizedMoment 0 (lowerEOriginMean pos m) a
  have hR : 0 < 1-m := sub_pos.mpr hm
  have hs : s ≠ 0 := by cases pos <;> simp [s,ha.ne']
  have hK' : 0 < K := by
    rw [hK]
    exact mul_pos (mul_pos hR (Real.exp_pos _)) (g_pos m hs)
  have hY : Y = a*P := one_sub_exp_neg_eq_mul_psi a
  obtain ⟨hP,_,hG,hρ,hJ,_⟩ := curve_origin_variables pos m δ a ha
  change q*g m s = a^2*Z at hG
  change |kernelRatio m s| = a*Z/P at hρ
  change curveJ m δ s = Z*(1-dt*a*P)/P^2 at hJ
  have hZ : K = (1-m)*(a^2*Z) := by
    change K = (1-m)*q*g m s at hK
    rwa [mul_assoc,hG] at hK
  have hAbs : |kernelRatio m s| = K/((1-m)*Y) := by
    rw [hρ,hZ,hY]
    field_simp [ha.ne',hR.ne',hP.ne']
  refine ⟨hK',hY ▸ mul_pos ha hP,hAbs,?_,?_⟩
  · have hSign : 0 ≤ kernelRatio m s/s := by
      have hg := g_nonneg m s
      unfold kernelRatio integrand
      cases pos
      · change 0 ≤ (g m (-a)/(Real.exp (-m*(-a))*(Real.exp (-a)-1)))/(-a)
        exact div_nonneg_iff.mpr (Or.inr ⟨
          (div_nonpos_of_nonneg_of_nonpos hg (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
            (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha.le))))),neg_nonpos.mpr ha.le⟩)
      · change 0 ≤ (g m a/(Real.exp (-m*a)*(Real.exp a-1)))/a
        exact div_nonneg (div_nonneg hg (mul_nonneg (Real.exp_pos _).le
          (sub_nonneg.mpr (Real.one_le_exp_iff.mpr ha.le)))) ha.le
    rw [← abs_of_nonneg hSign,abs_div,hAbs]
    have hs' : |s| = a := by cases pos <;> simp [s,abs_of_pos ha]
    rw [hs',div_div,mul_right_comm (1-m) Y a]
  · rw [hJ,hZ,hY]
    field_simp [ha.ne',hR.ne',hP.ne']

end Chord.AnalyticKernel
