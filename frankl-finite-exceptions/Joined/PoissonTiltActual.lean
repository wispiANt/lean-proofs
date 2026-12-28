module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Probability.Moments.MGFAnalytic
public import Joined.PoissonComplexExponent
public import Joined.PoissonExponentMonotone
public import Joined.PoissonTiltRegularity

@[expose] public section

/-! The integration conditions apply to the actual and reference
Poisson exponents without extra regularity assumptions. -/

open Set MeasureTheory ProbabilityTheory Filter

noncomputable section

namespace Diffuse

private theorem poisson_quadratic_analytic_tilt (sign d : ℝ) (hd : 0 < d ∧ d < 1)
    (H : ℝ → ℝ) (hH : ∀ y, AnalyticAt ℝ H y) (h₀ : H 0 = 0) (hd₀ : deriv H 0 = 0)
    (hn : ∀ y ≥ 0, 0 ≤ H y) (hm : MonotoneOn H (Ici 0)) :
    TiltIntegralConditions sign d (fun y => 1-Real.exp (-H y))
      (fun y => Real.exp (-H y)*deriv H y) := by
  have h₁ (y : ℝ) := (hH y).differentiableAt.hasDerivAt
  have h₂ (y : ℝ) := (hH y).deriv.differentiableAt.hasDerivAt
  have hC : Continuous (deriv H) := continuous_iff_continuousAt.mpr fun y => (hH y).deriv.continuousAt
  have hCC : Continuous (deriv (deriv H)) :=
    continuous_iff_continuousAt.mpr fun y => (hH y).deriv.deriv.continuousAt
  obtain ⟨v,hv,hmax⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_isMaxOn
    (nonempty_Icc.mpr (by norm_num)) hCC.norm.continuousOn
  let B := ‖deriv (deriv H) v‖
  have hB : 0 ≤ B := norm_nonneg _
  have hbd₁ (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) : ‖deriv H y‖ ≤ B*y := by
    have h := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun t (_ : t ∈ Icc (0:ℝ) 1) => (h₂ t).hasDerivWithinAt)
      (fun t ht => hmax (Ico_subset_Icc_self ht)) y hy
    simpa only [hd₀,sub_zero] using h
  have hbd₂ (y : ℝ) (hy : y ∈ Ioc (0:ℝ) 1) : H y ≤ B*y^2 := by
    have h := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun t (_ : t ∈ Icc (0:ℝ) y) => (h₁ t).hasDerivWithinAt)
      (fun t ht => (hbd₁ t ⟨ht.1,ht.2.le.trans hy.2⟩).trans
        (mul_le_mul_of_nonneg_left ht.2.le hB)) y ⟨hy.1.le,le_rfl⟩
    rw [h₀,sub_zero,sub_zero,Real.norm_of_nonneg (hn y hy.1.le)] at h
    simpa only [pow_two,mul_assoc] using h
  refine poisson_tilt_conditions_of_bounds sign d hd H (deriv H) h₁ hC hn ?_ B hB hbd₂ ?_
  · intro y hy
    rw [← (hH y).differentiableAt.derivWithin (uniqueDiffOn_Ici 0 y hy)]
    exact hm.derivWithin_nonneg
  · intro y hy
    exact (le_abs_self _).trans (hbd₁ y ⟨hy.1.le,hy.2⟩)

theorem poisson_tilt_actual_conditions (κ : Measure ℝ) [IsFiniteMeasure κ]
    (hκ : κ (Icc (-1:ℝ) 1)ᶜ = 0) (sign d : ℝ) (hd : 0 < d ∧ d < 1) :
    TiltIntegralConditions sign d (tiltPrimitive κ sign)
      (fun y => Real.exp (-poissonExponent κ (sign*y)) *
        deriv (fun t => poissonExponent κ (sign*t)) y) := by
  let H (y : ℝ) := poissonExponent κ (sign*y)
  let m := mgf id (poissonKernelMeasure κ)
  have hH : H = fun y => (sign*y)^2*m (sign*y) := by
    funext y
    exact poissonKernel_mgf κ hκ _
  have hm (y : ℝ) : AnalyticAt ℝ m y := by
    apply analyticAt_mgf
    simp [poissonKernel_integrableExpSet κ hκ]
  have hab (y : ℝ) : AnalyticAt ℝ (fun t : ℝ => sign*t) y :=
    analyticAt_const.mul analyticAt_id
  apply poisson_quadratic_analytic_tilt sign d hd H
  · intro y
    rw [hH]
    exact ((hab y).pow 2).mul ((hm (sign*y)).comp (hab y))
  · simp [hH]
  · rw [hH]
    have h := (((hasDerivAt_id (0:ℝ)).const_mul sign).pow 2).mul
      (((hm (sign*0)).differentiableAt.hasDerivAt).comp 0 ((hasDerivAt_id (0:ℝ)).const_mul sign))
    simpa [Function.comp_def,Pi.pow_def,Pi.mul_def] using h.deriv
  · intro y _
    exact (poissonExponent_abs_bound κ hκ _).1
  · exact poissonExponent_signed_mono κ hκ sign

end Diffuse
