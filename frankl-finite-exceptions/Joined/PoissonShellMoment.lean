module

public import Joined.PoissonSmallJumps

@[expose] public section

/-! The shell contribution to the first moment at a stationary cut. -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section

namespace Diffuse

theorem poisson_stationary_shell_integral (κ : Measure ℝ) [IsFiniteMeasure κ]
    {ε : ℝ} (hε : 0 < ε) (P Q : ProbabilityMeasure ℝ) (b L : ℝ) (r : ℝ≥0)
    (hQ : (Q : Measure ℝ) (Icc (-1:ℝ) 1)ᶜ = 0)
    (he : (poissonLevyMeasure κ).restrict (poissonMarkShell ε) = (r:ℝ≥0∞) • (Q : Measure ℝ))
    (hL : ∀ᵐ w ∂(poissonLevyMeasure κ).restrict (poissonMarkShell ε),
      cdf (P : Measure ℝ) b-cdf (P : Measure ℝ) (b-w) = L*w) :
    (r:ℝ)* (∫ w, w*((P : Measure ℝ).real (Iic (b-w))-(P : Measure ℝ).real (Iic b))
        ∂(Q : Measure ℝ)) = -L*κ.real (poissonMarkShell ε) := by
  let S := poissonMarkShell ε
  let ν := (poissonLevyMeasure κ).restrict S
  have hS : MeasurableSet S := measurableSet_le measurable_const continuous_abs.measurable
  have h₀ : 0 ∉ S := by
    change ¬ ε ≤ |(0:ℝ)|
    simpa only [abs_zero] using hε.not_ge
  letI : IsFiniteMeasure ν := poisson_levy_shell_finite κ hε
  have hν : ν (Icc (-1:ℝ) 1)ᶜ = 0 := by
    rw [show ν = (r:ℝ≥0∞) • (Q : Measure ℝ) from he,Measure.smul_apply,hQ,smul_zero]
  have hi : Integrable (fun w : ℝ => w^2) ν := by
    apply (integrable_const (1:ℝ)).mono' (by fun_prop)
    filter_upwards [mem_ae_iff.mpr hν] with w hw
    rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr hw)
  have hmass : (∫ w, w^2 ∂ν) = κ.real S := by
    have hw := poisson_weight_levy_restrict κ S hS h₀
    have hh := congrArg (fun μ : Measure ℝ => μ univ) hw
    change ν.withDensity (fun w => ENNReal.ofReal (w^2)) univ = κ.restrict S univ at hh
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,Measure.restrict_apply_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun w => sq_nonneg w)] at hh
    rw [measureReal_def,← hh,ENNReal.toReal_ofReal (integral_nonneg fun w => sq_nonneg w)]
  rw [show (r:ℝ) = ((r:ℝ≥0∞).toReal) by simp, ← smul_eq_mul,
    ← integral_smul_measure,← he]
  calc
    _ = ∫ w, -L*(w^2) ∂ν := by
      apply integral_congr_ae
      filter_upwards [hL] with w hw
      rw [cdf_eq_real,cdf_eq_real] at hw
      have ht : (P : Measure ℝ).real (Iic (b-w))-(P : Measure ℝ).real (Iic b) = -L*w := by
        linarith only [hw]
      rw [ht]
      ring
    _ = _ := by rw [integral_const_mul,hmass]

end Diffuse
