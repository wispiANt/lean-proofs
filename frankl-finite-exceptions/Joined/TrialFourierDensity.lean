module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Tactic

@[expose] public section

open MeasureTheory
open scoped FourierTransform RealInnerProductSpace

namespace Window.Pairs

/-- Choose an integrable representative without changing inverse
transforms. The norm estimate by itself does not imply measurability. -/
theorem trial_fourier_density {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    (f : V → ℂ) (hf : Integrable (fun ξ => (1+‖ξ‖^2)*‖f ξ‖)) :
    ∃ g : V → ℂ, Integrable g ∧ (∫ ξ, ‖g ξ‖) ≤ (∫ ξ, (1+‖ξ‖^2)*‖f ξ‖) ∧
      ∀ x, 𝓕⁻ f x = 𝓕⁻ g x := by
  by_cases h : Integrable f
  · refine ⟨f, h, integral_mono h.norm hf ?_, fun _ => rfl⟩
    intro ξ
    exact le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right (sq_nonneg _))
  · refine ⟨fun _ => 0, integrable_zero _ _ _, ?_, ?_⟩
    · simp only [norm_zero, integral_zero]
      exact integral_nonneg fun _ => by positivity
    intro x
    rw [Real.fourierInv_eq_fourier_neg, Real.fourier_eq,
      integral_undef (mt (Real.fourierIntegral_convergent_iff (-x)).mp h)]
    simp [Real.fourierInv_eq]

end Window.Pairs
