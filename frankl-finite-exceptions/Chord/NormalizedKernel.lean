module

public import Chord.AnalyticKernel
public import Chord.IntegralBounds

@[expose] public section

open MeasureTheory
open scoped Interval

namespace Chord.AnalyticKernel

noncomputable def kernelMoment (j : ℕ) (m a : ℝ) : ℝ :=
  ∫ r in 0..a, r ^ j * Real.exp (-m * (a - r)) * (1 - Real.exp (-r))

private theorem negative_kernel (j : ℕ) (μ a : ℝ) :
    Real.exp (-μ * a) * (∫ r in 0..(-a), r ^ j * integrand μ r) =
      (-1) ^ j * kernelMoment j μ a := by
  have hs := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := a)
    (f := fun r => r ^ j * integrand μ r)
  rw [neg_zero, intervalIntegral.integral_symm (a := 0) (b := -a)] at hs
  have hs' : (∫ r in 0..(-a), r ^ j * integrand μ r) =
      -(∫ r in 0..a, (-r) ^ j * integrand μ (-r)) := by rw [hs, neg_neg]
  rw [hs', ← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul,
    kernelMoment, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro r _
  have hp : (-r) ^ j = (-1 : ℝ)^j * r^j := by
    rw [← mul_pow]
    congr 1
    ring
  change Real.exp (-μ*a) * (-((-r)^j * integrand μ (-r))) = _
  rw [hp]
  simp only [integrand]
  rw [show -μ * -r = μ * r by ring]
  have h : Real.exp (-μ * a) * Real.exp (μ * r) = Real.exp (-μ * (a-r)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [← h]
  ring

private theorem positive_kernel (j : ℕ) (μ a : ℝ) :
    Real.exp (-(1 - μ) * a) * (∫ r in 0..a, r ^ j * integrand μ r) =
      kernelMoment j (1 - μ) a := by
  rw [← intervalIntegral.integral_const_mul, kernelMoment]
  apply intervalIntegral.integral_congr
  intro r _
  have h := Real.exp_ne_zero r
  simp only [integrand]
  rw [show -(1 - μ) * (a - r) = -(1 - μ) * a + -μ * r + r by ring,
    Real.exp_add, Real.exp_add, Real.exp_neg]
  field_simp

theorem kernelMoment_zero_neg (μ a : ℝ) :
    Real.exp (-μ * a) * g μ (-a) = kernelMoment 0 μ a := by
  simpa [g] using negative_kernel 0 μ a

theorem kernelMoment_one_neg (μ a : ℝ) :
    -(Real.exp (-μ * a) * g₁ μ (-a)) = kernelMoment 1 μ a := by
  have h := negative_kernel 1 μ a
  rw [show kernelMoment 1 μ a = -((-1 : ℝ)^1 * kernelMoment 1 μ a) by ring, ← h]
  simp [g₁]

theorem kernelMoment_zero_pos (μ a : ℝ) :
    Real.exp (-(1 - μ) * a) * g μ a = kernelMoment 0 (1 - μ) a := by
  simpa [g] using positive_kernel 0 μ a

theorem kernelMoment_one_pos (μ a : ℝ) :
    Real.exp (-(1 - μ) * a) * g₁ μ a = kernelMoment 1 (1 - μ) a := by
  simpa [g₁] using positive_kernel 1 μ a

theorem one_sub_exp_neg_eq_mul_psi (x : ℝ) : 1 - Real.exp (-x) = x * psi 1 x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [psi, show (fun r : ℝ => Real.exp (-x * r)) = (fun r => Real.exp ((-x) * r)) by rfl,
      exp_integral (neg_ne_zero.mpr hx)]
    simp only [mul_one]
    field_simp
    ring

noncomputable def normalizedMoment (j : ℕ) (m a : ℝ) : ℝ :=
  ∫ r in 0..1, r ^ (j + 1) * Real.exp (-m * a * (1 - r)) * psi 1 (a * r)

theorem kernelMoment_eq_scaled (j : ℕ) (m a : ℝ) :
    kernelMoment j m a = a ^ (j + 2) * normalizedMoment j m a := by
  unfold kernelMoment normalizedMoment
  rw [← intervalIntegral.integral_const_mul]
  have hscale := (intervalIntegral.smul_integral_comp_mul_left
    (fun r : ℝ => r ^ j * Real.exp (-m * (a - r)) * (1 - Real.exp (-r)))
    (a := (0 : ℝ)) (b := (1 : ℝ)) a).symm
  simp only [mul_zero, mul_one, smul_eq_mul] at hscale
  rw [hscale, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro r _
  dsimp only
  rw [one_sub_exp_neg_eq_mul_psi, show -m * (a - a*r) = -m * a * (1 - r) by ring]
  simp only [mul_pow, pow_succ]
  ring

/-- The exponential quotient used on rectangles that meet a=0. -/
theorem normalized_Y_error (n : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    |psi 1 a - ∑ j ∈ Finset.range (n + 1), (-a)^j / (j + 1).factorial| ≤
      a ^ (n + 1) / (n + 2).factorial := by
  have h := psi_taylor_error n (a := 1) (μ := a) zero_le_one ha
  simp only [one_pow] at h
  have heq (j : ℕ) : (-a)^j / j.factorial * (1 / (↑(j+1) : ℝ)) =
      (-a)^j / (↑(j+1) * j.factorial : ℝ) := by
    field_simp
  simp_rw [heq] at h
  rw [show (a ^ (n + 1) / (n + 2).factorial : ℝ) =
      (a ^ (n + 1) / (n + 1).factorial) * (1 / (↑(n+2) : ℝ)) from by
    rw [show (n+2).factorial = (n+2) * (n+1).factorial from Nat.factorial_succ (n+1)]
    push_cast
    field_simp]
  have heq' (j : ℕ) : (↑((j+1).factorial) : ℝ) = ↑(j+1) * j.factorial := by
    rw [Nat.factorial_succ]
    push_cast
    rfl
  simpa only [heq'] using h

end Chord.AnalyticKernel
