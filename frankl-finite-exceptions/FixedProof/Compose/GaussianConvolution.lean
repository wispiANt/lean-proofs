module

public import Mathlib.Probability.Distributions.Gaussian.Real

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Last.Comp

/-- A Gaussian test stays Gaussian after averaging over a normal displacement. -/
theorem gaussian_convolution {k : ℝ} (hk : 0 ≤ k) (μ σ : ℝ) :
    (∫ z, Real.exp (-k * (μ + σ * z) ^ 2) ∂gaussianReal 0 1) =
      (√(1 + 2 * k * σ ^ 2))⁻¹ * Real.exp (-(k / (1 + 2 * k * σ ^ 2)) * μ ^ 2) := by
  let A := 1 / 2 + k * σ ^ 2
  let B := k * μ * σ / A
  let C := -(k / (1 + 2 * k * σ ^ 2)) * μ ^ 2
  have A0 : 0 < A := by dsimp [A]; positivity
  have dA : 2 * A = 1 + 2 * k * σ ^ 2 := by dsimp [A]; ring
  have exp_eq (x : ℝ) : -(x ^ 2) / 2 + (-k * (μ + σ * x) ^ 2) =
      C + (-A * (x + B) ^ 2) := by
    dsimp [B, C]
    rw [← dA]
    field_simp
    dsimp [A]
    ring
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)]
  have eq : (fun z => gaussianPDFReal 0 1 z • Real.exp (-k * (μ + σ * z) ^ 2)) =
    fun z => ((√(2 * Real.pi))⁻¹ * Real.exp C) * Real.exp (-A * (z + B) ^ 2) := by
    funext z
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
    rw [mul_assoc, ← Real.exp_add, exp_eq, Real.exp_add, mul_assoc]
  rw [eq, integral_const_mul]
  rw [integral_add_right_eq_self (fun z : ℝ => Real.exp (-A * z ^ 2)) B, integral_gaussian]
  have pi0 : 0 < Real.pi := Real.pi_pos
  have he : √(Real.pi / A) * √(2 * A) = √(2 * Real.pi) := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
    <;> ring
  rw [← dA, show -(k / (2 * A)) * μ ^ 2 = C by rw [dA]]
  change ((√(2 * Real.pi))⁻¹ * Real.exp C) * √(Real.pi / A) =
    (√(2 * A))⁻¹ * Real.exp C
  have H : √(Real.pi / A) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [← he, mul_inv]
  field_simp
  <;> ring


/-- A bounded test supported on `[-2, 2]` is bounded above by a constant
times any fixed scalar Gaussian. -/
theorem compact_le_gaussian (g : ℝ → ℝ) {A k : ℝ} (hA : 0 ≤ A) (hk : 0 ≤ k)
    (hcap : ∀ x, g x ≤ A) (hsupp : ∀ x, 2 < |x| → g x = 0) (x : ℝ) :
    g x ≤ A * Real.exp (4 * k) * Real.exp (-k * x ^ 2) := by
  rcases le_or_gt |x| 2 with h | h
  · have h2 := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at h2
    calc
      g x ≤ A := hcap x
      _ ≤ A * Real.exp (4 * k + -k * x ^ 2) := by
        have he : 0 ≤ 4 * k + -k * x ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left h2 hk]
        exact le_mul_of_one_le_right hA (Real.one_le_exp_iff.mpr he)
      _ = _ := by rw [Real.exp_add, mul_assoc]
  · rw [hsupp x h]
    positivity

end Last.Comp
