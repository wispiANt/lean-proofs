module

public import Joined.PoissonSmallJumps

@[expose] public section

/-! The normalized gain of each nonzero jump at a closed cutoff. -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section

namespace Diffuse

def poissonGainRatio (P : ProbabilityMeasure ℝ) (b w : ℝ) : ℝ :=
  ((P : Measure ℝ).real (Iic (b-w))-(P : Measure ℝ).real (Iic b))/w

theorem poisson_gainRatio_measurable (P : ProbabilityMeasure ℝ) (b : ℝ) :
    Measurable (poissonGainRatio P b) := by
  have he (w : ℝ) : poissonGainRatio P b w =
      (cdf (P : Measure ℝ) (b-w)-cdf (P : Measure ℝ) b)/w := by
    rw [poissonGainRatio,cdf_eq_real,cdf_eq_real]
  have hfun := funext he
  rw [hfun]
  exact (((cdf (P : Measure ℝ)).mono.measurable.comp
    (by fun_prop : Measurable (fun w : ℝ => b-w))).sub measurable_const).div measurable_id

theorem poisson_shell_gainRatio (κ : Measure ℝ) [IsFiniteMeasure κ]
    {ε : ℝ} (hε : 0 < ε) (P Q : ProbabilityMeasure ℝ) (b : ℝ) (r : ℝ≥0)
    (he : (poissonLevyMeasure κ).restrict (poissonMarkShell ε) = (r:ℝ≥0∞) • (Q : Measure ℝ)) :
    (r:ℝ)* (∫ w, w*((P : Measure ℝ).real (Iic (b-w))-(P : Measure ℝ).real (Iic b)) ∂(Q : Measure ℝ)) =
      ∫ w in poissonMarkShell ε, poissonGainRatio P b w ∂κ := by
  let S := poissonMarkShell ε
  let ν := (poissonLevyMeasure κ).restrict S
  have hS : MeasurableSet S := measurableSet_le measurable_const continuous_abs.measurable
  have h₀ : 0 ∉ S := by
    change ¬ ε ≤ |(0:ℝ)|
    simpa only [abs_zero] using hε.not_ge
  have hw := poisson_weight_levy_restrict κ S hS h₀
  change ν.withDensity (fun w => ENNReal.ofReal (w^2)) = κ.restrict S at hw
  rw [show (r:ℝ) = ((r:ℝ≥0∞).toReal) by simp, ← smul_eq_mul,
    ← integral_smul_measure,← he]
  change (∫ w, w*((P : Measure ℝ).real (Iic (b-w))-(P : Measure ℝ).real (Iic b)) ∂ν) =
    ∫ w, poissonGainRatio P b w ∂κ.restrict S
  rw [← hw,integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact ae_of_all _ fun w => by
    change w*((P : Measure ℝ).real (Iic (b-w))-(P : Measure ℝ).real (Iic b)) =
      (ENNReal.ofReal (w^2)).toReal • poissonGainRatio P b w
    rw [ENNReal.toReal_ofReal (sq_nonneg _),smul_eq_mul]
    unfold poissonGainRatio
    by_cases h : w = 0
    · simp [h]
    · field_simp

end Diffuse
