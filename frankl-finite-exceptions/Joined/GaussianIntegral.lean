module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Window.Pairs

noncomputable section

/-- The normalizing mass of a Gaussian under multiplication by a centered
quadratic exponential. -/
theorem quadratic_test_integral (m : ℝ) (v : ℝ≥0) (q : ℝ) (hq : 0 ≤ q)
    (f : ℝ → ℝ) (hf : Measurable f) :
    (∫ x, Real.exp (-(q * x ^ 2) / 2) * f x ∂gaussianReal m v) =
      (Real.sqrt (1 + q * (v : ℝ)))⁻¹ *
        Real.exp (-(q * m ^ 2) / (2 * (1 + q * (v : ℝ)))) *
          ∫ x, f x ∂gaussianReal (m / (1 + q * (v : ℝ)))
            ((v : ℝ) / (1 + q * (v : ℝ))).toNNReal := by
  by_cases hv : v = 0
  · subst v
    simp [gaussianReal_zero_var, hf.stronglyMeasurable, show StronglyMeasurable (fun x => Real.exp (-(q * x ^ 2) / 2) * f x) by fun_prop]
  have hv' : 0 < (v : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hv)
  let A : ℝ := 1 + q * (v : ℝ)
  have hA : 0 < A := by dsimp [A]; positivity
  let v' : ℝ≥0 := ((v : ℝ) / A).toNNReal
  have hcoe : (v' : ℝ) = (v : ℝ) / A := Real.coe_toNNReal _ (by positivity)
  have hv'₀ : v' ≠ 0 := by
    intro h
    have : (v : ℝ) / A = 0 := by simpa [hcoe] using congrArg (fun x : ℝ≥0 => (x : ℝ)) h
    exact (div_pos hv' hA).ne' this
  rw [integral_gaussianReal_eq_integral_smul hv, integral_gaussianReal_eq_integral_smul hv'₀]
  let c : ℝ := (Real.sqrt A)⁻¹ * Real.exp (-(q * m ^ 2) / (2 * A))
  calc
    _ = ∫ x : ℝ, c * (gaussianPDFReal (m / A) v' x • f x) := by
      apply integral_congr_ae
      filter_upwards with x
      simp only [smul_eq_mul, ← mul_assoc]
      congr 1
      simp only [gaussianPDFReal, hcoe, c]
      have hnorm : (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ =
          (Real.sqrt A)⁻¹ * (Real.sqrt (2 * Real.pi * ((v : ℝ) / A)))⁻¹ := by
        rw [← mul_inv, ← Real.sqrt_mul hA.le]
        congr 2
        field_simp
      rw [hnorm]
      calc
        _ = (Real.sqrt A)⁻¹ * (Real.sqrt (2 * Real.pi * ((v : ℝ) / A)))⁻¹ *
            Real.exp (-(x - m) ^ 2 / (2 * (v : ℝ)) + -(q * x ^ 2) / 2) := by
          rw [Real.exp_add]
          ring
        _ = _ := by
          have hexp :
              -(x - m) ^ 2 / (2 * (v : ℝ)) + -(q * x ^ 2) / 2 =
              -(q * m ^ 2) / (2 * A) + -(x - m / A) ^ 2 / (2 * ((v : ℝ) / A)) := by
            field_simp [hA.ne', hv'.ne']
            simp only [A]
            ring
          rw [hexp, Real.exp_add]
          ring
    _ = _ := by rw [integral_const_mul]

theorem quadratic_integral (m : ℝ) (v : ℝ≥0) (q : ℝ) (hq : 0 ≤ q) :
    (∫ x, Real.exp (-(q * x ^ 2) / 2) ∂gaussianReal m v) =
      (Real.sqrt (1 + q * (v : ℝ)))⁻¹ *
        Real.exp (-(q * m ^ 2) / (2 * (1 + q * (v : ℝ)))) := by
  simpa using quadratic_test_integral m v q hq (fun _ => 1) measurable_const

end
end Window.Pairs
