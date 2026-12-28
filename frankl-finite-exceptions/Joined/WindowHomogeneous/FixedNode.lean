module

public import Joined.WindowHomogeneous.FixedCapSeq

@[expose] public section

/-! One merge at constant size: the capped test is again a state of the induction, and its mean is
the mean of the split with the gains and errors. -/

open MeasureTheory WindowMerge Set Filter Topology ProbabilityTheory
open scoped BigOperators
set_option synthInstance.maxSize 256
namespace WindowHomogeneous
noncomputable section
attribute [local instance] startLettersMeasurable startLettersSingleton
attribute [local instance 10000] IsStrictOrderedRing.toCharZero

/-- The mean of a clipped cutoff from its tail. -/
theorem mean_layer {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {T : Ω → ℝ} (hT : Measurable T) {x : ℝ} (hx : 0 ≤ x) (hc : ∀ ω, T ω ∈ Icc (-x) x)
    {p : ℝ → ℝ} (hd : ∀ z ∈ Ioc (-x) x, measuredCutoffTail μ T z = p z) :
    ∫ ω, T ω ∂μ = -x+∫ z in (-x)..x, p z := by
  have hl := measured_cutoff_layer μ T hT (-x) x (by linarith) (ae_of_all _ hc) (fun z => z)
    (fun _ => 1) intervalIntegrable_const (fun z _ => by simp)
  rw [hl]
  congr 1
  refine intervalIntegral.integral_congr_ae (ae_of_all _ fun z hz => ?_)
  rw [uIoc_of_le (by linarith)] at hz
  rw [one_mul,hd z hz]

theorem power_shift {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {T : Ω → ℝ} (hT : Measurable T) {x p t B C : ℝ} (hx : 0 ≤ x) (hc : ∀ ω, T ω ∈ Icc (-x) x)
    (hp : 2 ≤ p) (ht : |t| ≤ B) (hC : 0 ≤ C) (h : (∫ ω, |T ω-t|^p ∂μ)^(2/p) ≤ C) :
    ∫ ω, |T ω|^p ∂μ ≤ 2^p*(C^(p/2)+B^p) := by
  have hp₀ : 0 < p := by linarith
  have hI : Integrable (fun ω => |T ω-t|^p) μ := by
    refine Integrable.of_bound ((continuous_abs.measurable.comp
      (hT.sub_const t)).pow_const p).aestronglyMeasurable ((x+|t|)^p) (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    refine Real.rpow_le_rpow (abs_nonneg _) ?_ hp₀.le
    exact (abs_sub _ _).trans (by linarith [abs_le.mpr (hc ω)])
  have h₀ : 0 ≤ ∫ ω, |T ω-t|^p ∂μ := integral_nonneg fun ω => Real.rpow_nonneg (abs_nonneg _) _
  have h₁ : ∫ ω, |T ω-t|^p ∂μ ≤ C^(p/2) := by
    have h₂ := Real.rpow_le_rpow (Real.rpow_nonneg h₀ _) h (by positivity : 0 ≤ p/2)
    rwa [← Real.rpow_mul h₀,show 2/p*(p/2) = 1 by field_simp,Real.rpow_one] at h₂
  have h₂ (ω) : |T ω|^p ≤ 2^p*(|T ω-t|^p+B^p) := by
    have h₃ : |T ω| ≤ |T ω-t|+B := by
      calc |T ω| = |(T ω-t)+t| := by ring_nf
        _ ≤ _ := (abs_add_le _ _).trans (by linarith)
    have hB : 0 ≤ B := (abs_nonneg t).trans ht
    have h₄ : |T ω| ≤ 2*max |T ω-t| B := by
      linarith [le_max_left |T ω-t| B,le_max_right |T ω-t| B]
    calc |T ω|^p ≤ (2*max |T ω-t| B)^p := Real.rpow_le_rpow (abs_nonneg _) h₄ hp₀.le
      _ = 2^p*(max |T ω-t| B)^p := Real.mul_rpow (by norm_num) (hB.trans (le_max_right _ _))
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rcases max_cases |T ω-t| B with k | k <;> rw [k.1]
        · linarith [Real.rpow_nonneg hB p]
        · linarith [Real.rpow_nonneg (abs_nonneg (T ω-t)) p]
  calc _ ≤ ∫ ω, 2^p*(|T ω-t|^p+B^p) ∂μ :=
        integral_mono_of_nonneg (ae_of_all _ fun ω => Real.rpow_nonneg (abs_nonneg _) _)
          ((hI.add (integrable_const _)).const_mul _) (ae_of_all _ h₂)
    _ = 2^p*((∫ ω, |T ω-t|^p ∂μ)+B^p) := by
        rw [integral_const_mul,integral_add hI (integrable_const _)]; simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end
end WindowHomogeneous
