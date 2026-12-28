module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Tactic

@[expose] public section

open Finset MeasureTheory
open scoped BigOperators

namespace Window.Pairs

/-- The Fourier phase in contrast and sum coordinates separates into
a unit phase for each score and a unit phase depending only on the rank. -/
theorem trial_fourier_phase_factor (a b x y z : ℝ) :
    Complex.exp (Complex.I * ((a * (x - y) + b * (z - x - y) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (((a - b) * x : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (((-a - b) * y : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((b * z : ℝ) : ℂ)) := by
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

section

attribute [local instance 1001] NormedField.toNormedCommRing

/-- A uniform bound for each Fourier product mode controls a finite
signed comparison with a weight represented by a Fourier integral.
The frequency measure can be the line or plane measure. -/
theorem trial_fourier_integrate_comparison {Ω Λ : Type*} [MeasurableSpace Λ]
    (S : Finset Ω) (μ : Measure Λ) (w G : Ω → ℂ) (ρ : Λ → ℂ)
    (phase : Ω → Λ → ℂ) (D : ℝ) (hρ : Integrable ρ μ)
    (hphase : ∀ j ∈ S, AEStronglyMeasurable (phase j) μ)
    (hnorm : ∀ j ∈ S, ∀ ξ, ‖phase j ξ‖ ≤ 1)
    (hrep : ∀ j ∈ S, G j = ∫ ξ, ρ ξ * phase j ξ ∂μ)
    (hmode : ∀ ξ, ‖∑ j ∈ S, w j * phase j ξ‖ ≤ D) :
    ‖∑ j ∈ S, w j * G j‖ ≤ D * (∫ ξ, ‖ρ ξ‖ ∂μ) := by
  have hi (j : Ω) (hj : j ∈ S) :
      Integrable (fun ξ => w j * (ρ ξ * phase j ξ)) μ := by
    exact (hρ.mul_bdd (hphase j hj) (ae_of_all _ (hnorm j hj))).const_mul _
  have he : (∑ j ∈ S, w j * G j) =
      ∫ ξ, ρ ξ * (∑ j ∈ S, w j * phase j ξ) ∂μ := by
    rw [show (∑ j ∈ S, w j * G j) = ∑ j ∈ S, ∫ ξ, w j * (ρ ξ * phase j ξ) ∂μ by
      exact sum_congr rfl fun j hj => by rw [hrep j hj, integral_const_mul],
      ← integral_finsetSum _ hi]
    apply integral_congr_ae
    filter_upwards with ξ
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  rw [he, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hρ.norm.const_mul D) ?_
  exact ae_of_all _ fun ξ => by
    rw [norm_mul, mul_comm D]
    exact mul_le_mul_of_nonneg_left (hmode ξ) (norm_nonneg _)

end

end Window.Pairs
