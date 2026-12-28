module

public import Chord.LowerEOriginIdentify

@[expose] public section

/-! Derivatives of the negative-half-line factors in the curvature tests. -/

namespace Chord.AnalyticKernel

noncomputable def negativeRatio (m a : ℝ) : ℝ := -kernelRatio m (-a)
noncomputable def negativeKernelQuotient (m a : ℝ) : ℝ := negativeRatio m a/(1-Real.exp (-a))

theorem hasDerivAt_negativeRatio (m : ℝ) {a : ℝ} (ha : 0 < a) :
    HasDerivAt (negativeRatio m)
      (1+(1-m)*negativeRatio m a-negativeKernelQuotient m a) a := by
  have hy : 0 < 1-Real.exp (-a) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha))
  have h := ((hasDerivAt_kernelRatio m (neg_ne_zero.mpr ha.ne')).comp a
    ((hasDerivAt_id a).neg)).neg
  convert h using 1
  · rfl
  · unfold negativeKernelQuotient negativeRatio logKernelSlope
    rw [show Real.exp (-a)-1 = -(1-Real.exp (-a)) by ring]
    field_simp [hy.ne']
    ring

theorem hasDerivAt_negativeKernelQuotient (m : ℝ) {a : ℝ} (ha : 0 < a) :
    HasDerivAt (negativeKernelQuotient m)
      ((1-2*negativeKernelQuotient m a+(2-m)*negativeRatio m a)/(1-Real.exp (-a))) a := by
  have hy : 0 < 1-Real.exp (-a) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha))
  have hY := (((hasDerivAt_id a).neg).exp).const_sub 1
  convert (hasDerivAt_negativeRatio m ha).div hY hy.ne' using 1
  · rfl
  · unfold negativeKernelQuotient
    simp only [Pi.neg_apply,id_eq,mul_neg,mul_one,neg_neg]
    field_simp [hy.ne']
    ring

theorem curveJ_neg_eq_quotient (m δ : ℝ) {a : ℝ} (ha : 0 < a) :
    curveJ m δ (-a) = negativeKernelQuotient m a*(1-δ*(1-Real.exp (-a))) := by
  have hy : 0 < 1-Real.exp (-a) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha))
  unfold curveJ negativeKernelQuotient negativeRatio
  rw [show Real.exp (-a)-1 = -(1-Real.exp (-a)) by ring]
  field_simp [hy.ne']
  ring

theorem hasDerivAt_curveW_neg {d : ℕ} (m : ℝ) {a V : ℝ} (hV : 0 ≤ V) :
    HasDerivAt (fun t => curveW d m V (-t))
      ((1+1/(d : ℝ))*V*(-integrand m (-a))/(curveDenominator d m V (-a))^2) a := by
  let G (t : ℝ) := g m (-t)
  let N (t : ℝ) := curveDenominator d m V (-t)
  have hG : HasDerivAt G (-integrand m (-a)) a := by
    have h := (hasDerivAt_g m (-a)).comp a ((hasDerivAt_id a).neg)
    change HasDerivAt G (integrand m (-a)*(-1)) a at h
    simpa only [mul_neg_one] using h
  have hN : HasDerivAt N ((V/(d : ℝ))*(-integrand m (-a))) a :=
    (hG.const_mul (V/(d : ℝ))).const_add 1
  have hP : 0 < N a := curveDenominator_pos d m (-a) hV
  have h := (hG.div hN hP.ne').const_mul ((1+1/(d : ℝ))*V)
  convert h using 1
  · rfl
  · unfold N G curveDenominator
    field_simp [hP.ne']
    ring

end Chord.AnalyticKernel
