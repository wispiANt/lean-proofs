module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Joined.PairDefinitions

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Window.Pairs

noncomputable section

/-- The cut-off primitive has the derivative prescribed in §32.3, including
at the endpoints of the support of the continuous cutoff. -/
theorem contrast_primitive_derivative (A η : ℝ → ℝ) (hη : Continuous η) (t w : ℝ) :
    HasDerivAt (contrastPrimitive A η t) (η w * (Real.exp (A t * w) - 1)) w := by
  have h : Continuous (fun s => η s * (Real.exp (A t * s) - 1)) := by fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

/-- The centering and vanishing properties in §32.3. The integrability
conditions isolate this identity from the subsequent uniform derivative bounds. -/
theorem compensated_weight_normalization (μ : Measure ℝ)
    (H l b A η : ℝ → ℝ) (κ : ℝ)
    (hH : Integrable H μ) (hb : Integrable b μ)
    (hHmass : ∫ t, H t ∂μ = 1 - κ) (hbmass : (∫ t, b t ∂μ) ≠ 0)
    (hκ : κ ≠ 1)
    (hraw : ∀ w : ℝ,
      Integrable (fun t => l t * H t * contrastPrimitive A η t w) μ) :
    (∀ t : ℝ, compensatedWeight μ H l b A η κ t 0 = 0) ∧
    (∀ w : ℝ, ∫ t, compensatedWeight μ H l b A η κ t w ∂μ = w) := by
  constructor
  · intro t
    simp [compensatedWeight, contrastPrimitive]
  · intro w
    let raw (x : ℝ) := l x * H x * contrastPrimitive A η x w
    let g (x : ℝ) := b x / (∫ y, b y ∂μ)
    have hg : Integrable g μ := hb.div_const _
    have hg₁ : (∫ x, g x ∂μ) = 1 := by
      simp only [g, integral_div]
      exact div_self hbmass
    have hi : Integrable raw μ := hraw w
    have h : 1 - κ ≠ 0 := sub_ne_zero.mpr (Ne.symm hκ)
    change (∫ t, (H t * w + (raw t - g t * ∫ x, raw x ∂μ)) / (1 - κ) ∂μ) = w
    let M := ∫ x, raw x ∂μ
    have hgM : Integrable (fun t => g t * M) μ := hg.mul_const M
    have hcorr : Integrable (fun t => raw t - g t * M) μ := hi.sub hgM
    change (∫ t, (H t * w + (raw t - g t * M)) / (1 - κ) ∂μ) = w
    rw [integral_div, integral_add (hH.mul_const w) hcorr, integral_sub hi hgM,
      integral_mul_const, integral_mul_const, hg₁, hHmass, one_mul]
    change ((1 - κ) * w + (M - M)) / (1 - κ) = w
    rw [sub_self, add_zero, mul_comm, mul_div_cancel_right₀ _ h]

end
end Window.Pairs
