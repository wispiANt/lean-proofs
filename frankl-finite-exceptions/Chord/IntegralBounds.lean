module

public import Chord.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic.FieldSimp

@[expose] public section

open MeasureTheory Set

namespace Chord

noncomputable def psi (a μ : ℝ) : ℝ := ∫ r in 0..a, Real.exp (-μ * r)

noncomputable def psi₂ (a μ : ℝ) : ℝ := ∫ r in 0..a, (a - r) * Real.exp (-μ * r)

private theorem continuous_expTaylor (n : ℕ) (μ : ℝ) :
    Continuous (fun r : ℝ => expTaylor n (-μ * r)) := by
  unfold expTaylor
  exact continuous_finsetSum _ fun _ _ => ((continuous_const.mul continuous_id).pow _).div_const _

private theorem weighted_taylor_error (n : ℕ) {a μ : ℝ} (ha : 0 ≤ a) (hμ : 0 ≤ μ)
    {w : ℝ → ℝ} (hw : Continuous w) (hw₀ : ∀ r ∈ Icc 0 a, 0 ≤ w r) :
    |(∫ r in 0..a, w r * Real.exp (-μ * r)) -
      (∫ r in 0..a, w r * expTaylor n (-μ * r))| ≤
      ∫ r in 0..a, w r * ((μ * r) ^ (n + 1) / (n + 1).factorial) := by
  have hcont₁ : Continuous (fun r : ℝ => w r * Real.exp (-μ * r)) := by fun_prop
  have hcont₂ : Continuous (fun r : ℝ => w r * expTaylor n (-μ * r)) :=
    hw.mul (continuous_expTaylor n μ)
  have hcont₃ : Continuous (fun r : ℝ => w r * ((μ * r) ^ (n + 1) / (n + 1).factorial)) := by
    fun_prop
  rw [← intervalIntegral.integral_sub (hcont₁.intervalIntegrable _ _) (hcont₂.intervalIntegrable _ _)]
  rw [← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_integral_norm ha).trans <|
    intervalIntegral.integral_mono_on ha ((hcont₁.sub hcont₂).norm.intervalIntegrable _ _)
      (hcont₃.intervalIntegrable _ _) ?_
  intro r hr
  have h := exp_neg_taylor_error n (mul_nonneg hμ hr.1)
  rw [← neg_mul] at h
  rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw₀ r hr)]
  exact mul_le_mul_of_nonneg_left h (hw₀ r hr)

private theorem integrated_expTaylor (n : ℕ) (a μ : ℝ) (w : ℝ → ℝ)
    (hw : Continuous w) :
    (∫ r in 0..a, w r * expTaylor n (-μ * r)) =
      ∑ j ∈ Finset.range (n + 1),
        ((-μ) ^ j / j.factorial) * (∫ r in 0..a, w r * r ^ j) := by
  simp only [expTaylor, Finset.mul_sum, mul_pow]
  rw [intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro j _
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro r _
    ring
  · intro j _
    exact (hw.mul ((continuous_const.mul (continuous_id.pow _)).div_const _)).intervalIntegrable _ _

private theorem integral_power (a : ℝ) (j : ℕ) :
    (∫ r in 0..a, r ^ j) = a ^ (j + 1) / (j + 1 : ℕ) := by
  simp [integral_pow, Nat.cast_add]

theorem psi_taylor_error (n : ℕ) {a μ : ℝ} (ha : 0 ≤ a) (hμ : 0 ≤ μ) :
    |psi a μ - ∑ j ∈ Finset.range (n + 1),
      ((-μ) ^ j / j.factorial) * (a ^ (j + 1) / (j + 1 : ℕ))| ≤
      (μ ^ (n + 1) / (n + 1).factorial) * (a ^ (n + 2) / (n + 2 : ℕ)) := by
  have h := weighted_taylor_error n ha hμ (w := fun _ => 1) continuous_const
    (fun _ _ => zero_le_one)
  rw [integrated_expTaylor n a μ _ continuous_const] at h
  have hbound : (∫ r in 0..a, (μ * r) ^ (n + 1) / (n + 1).factorial) =
      (μ ^ (n + 1) / (n + 1).factorial) * (a ^ (n + 2) / (n + 2 : ℕ)) := by
    rw [← integral_power, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro r _
    simp only [mul_pow]
    ring
  simpa only [one_mul, integral_power, hbound, psi] using h

end Chord
