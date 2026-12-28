module

public import Chord.ChordNegativeCurvatureGrowth

@[expose] public section

/-! Derivative of (j) on the negative half-line in the coordinates
used by the curvature certificates. -/

namespace Chord.AnalyticKernel

noncomputable def negativeJDerivative (m δ a : ℝ) : ℝ :=
  let Y := 1-Real.exp (-a)
  let Q := negativeKernelQuotient m a
  let ρ := negativeRatio m a
  ((1-2*Q+(2-m)*ρ)/Y)*(1-δ*Y)-δ*Q*(1-Y)

theorem hasDerivAt_curveJ_negative {m δ a : ℝ} (ha : 0 < a) :
    HasDerivAt (fun a => curveJ m δ (-a)) (negativeJDerivative m δ a) a := by
  let Y (a : ℝ) := 1-Real.exp (-a)
  have hY : HasDerivAt Y (Real.exp (-a)) a := by
    simpa only [Y,Pi.neg_apply,id_eq,mul_neg,mul_one,neg_neg] using
      (((hasDerivAt_id a).neg).exp).const_sub 1
  have h := (hasDerivAt_negativeKernelQuotient m ha).mul ((hY.const_mul δ).const_sub 1)
  have hEq : (fun a => negativeKernelQuotient m a*(1-δ*Y a)) =ᶠ[nhds a]
      fun a => curveJ m δ (-a) := Filter.Eventually.mono (lt_mem_nhds ha)
        (fun x hx => (curveJ_neg_eq_quotient m δ hx).symm)
  have h' := h.congr_of_eventuallyEq hEq.symm
  convert h' using 1
  unfold negativeJDerivative Y
  ring

theorem negativeRatio_mul_negativeJDerivative {m δ a : ℝ} (ha : 0 < a) :
    let Y := 1-Real.exp (-a)
    let Q := negativeKernelQuotient m a
    let ρ := negativeRatio m a
    ρ*negativeJDerivative m δ a =
      Q*(1-2*Q+(2-m)*ρ)*(1-δ*Y)-δ*Q^2*Y*(1-Y) := by
  intro Y Q ρ
  have hY : 0 < Y := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ha))
  have hR : ρ = Q*Y := by
    change ρ = (ρ/Y)*Y
    rw [div_mul_cancel₀ _ hY.ne']
  unfold negativeJDerivative
  change ρ*((1-2*Q+(2-m)*ρ)/Y*(1-δ*Y)-δ*Q*(1-Y)) = _
  rw [hR]
  field_simp [hY.ne'] <;> ring

end Chord.AnalyticKernel
