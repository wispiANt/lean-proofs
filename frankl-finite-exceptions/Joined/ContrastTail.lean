module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Tactic

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Window.Pairs
noncomputable section

theorem contrast_exp_abs_integrable (v : ℝ≥0) (a : ℝ) :
    Integrable (fun x : ℝ => Real.exp (a * |x|)) (gaussianReal 0 v) := by
  have hi := (integrable_exp_mul_gaussianReal (μ := 0) (v := v) a).add
    (integrable_exp_mul_gaussianReal (μ := 0) (v := v) (-a))
  apply hi.mono' (by fun_prop)
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  change _ ≤ Real.exp (a * x) + Real.exp (-a * x)
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [abs_of_neg (lt_of_not_ge hx), mul_neg, ← neg_mul]
    exact le_add_of_nonneg_left (Real.exp_pos _).le

theorem gaussian_exp_abs_mean (v : ℝ≥0) (a : ℝ) :
    (∫ x : ℝ, Real.exp (a * |x|) ∂gaussianReal 0 v) ≤
      2 * Real.exp ((v : ℝ) * a ^ 2 / 2) := by
  have h₁ := integrable_exp_mul_gaussianReal (μ := 0) (v := v) a
  have h₂ := integrable_exp_mul_gaussianReal (μ := 0) (v := v) (-a)
  have hf (t : ℝ) : (∫ x : ℝ, Real.exp (t * x) ∂gaussianReal 0 v) =
      Real.exp ((v : ℝ) * t ^ 2 / 2) := by
    have h := mgf_gaussianReal (μ := 0) (v := v)
      (p := gaussianReal 0 v) (X := id) (by simp) t
    simpa only [mgf, id_eq, zero_mul, zero_add] using h
  calc
    _ ≤ ∫ x : ℝ, (Real.exp (a * x) + Real.exp (-a * x)) ∂gaussianReal 0 v :=
      integral_mono (contrast_exp_abs_integrable v a) (h₁.add h₂) fun x => by
        by_cases hx : 0 ≤ x
        · rw [abs_of_nonneg hx]
          exact le_add_of_nonneg_right (Real.exp_pos _).le
        · rw [abs_of_neg (lt_of_not_ge hx), mul_neg, ← neg_mul]
          exact le_add_of_nonneg_left (Real.exp_pos _).le
    _ = _ := by rw [integral_add h₁ h₂, hf, hf, neg_sq, two_mul]

/-- Exponentially weighted Gaussian tails for the §32.3 compensator.
An auxiliary Laplace parameter can be fixed before decreasing the
variance. The bound also holds for the zero-variance law. -/
theorem contrast_gaussian_tail (v : ℝ≥0) (a aTail δ : ℝ) (haTail : 0 ≤ aTail) :
    (∫ x : ℝ, Set.indicator {x | δ ≤ |x|} (fun x => Real.exp (a * |x|)) x
        ∂gaussianReal 0 v) ≤
      2 * Real.exp (-aTail * δ + (v : ℝ) * (a + aTail) ^ 2 / 2) := by
  have hS : MeasurableSet {x : ℝ | δ ≤ |x|} := measurableSet_le measurable_const (by fun_prop)
  have h₁ := (contrast_exp_abs_integrable v a).indicator hS
  have h₂ := (contrast_exp_abs_integrable v (a + aTail)).const_mul (Real.exp (-aTail * δ))
  calc
    _ ≤ ∫ x : ℝ, Real.exp (-aTail * δ) * Real.exp ((a + aTail) * |x|) ∂gaussianReal 0 v := by
      apply integral_mono h₁ h₂
      intro x
      by_cases hx : δ ≤ |x|
      · rw [Set.indicator_of_mem hx]
        change _ ≤ Real.exp (-aTail * δ) * Real.exp ((a + aTail) * |x|)
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        nlinarith [mul_le_mul_of_nonneg_left hx haTail]
      · rw [Set.indicator_of_notMem hx]
        positivity
    _ ≤ _ := by
      rw [integral_const_mul]
      refine (mul_le_mul_of_nonneg_left (gaussian_exp_abs_mean v (a + aTail)) (Real.exp_pos _).le).trans_eq ?_
      rw [Real.exp_add]; ring

end
end Window.Pairs
