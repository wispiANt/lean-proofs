module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

universe u v w

namespace WindowSlices

/-- The additive upper-tail rate dominates the square-root rate. -/
theorem sqrt_upper_rate {μ x : ℝ} (hμ : 0 ≤ μ) (hx : 0 ≤ x) :
    x ^ 2 / 2 ≤ (2 * x * Real.sqrt μ + x ^ 2) ^ 2 /
      (2 * μ + 2 * (2 * x * Real.sqrt μ + x ^ 2) / 3) := by
  have hs := Real.sqrt_nonneg μ
  have hs2 := Real.sq_sqrt hμ
  let y := 2 * x * Real.sqrt μ + x ^ 2
  have hy : 0 ≤ y := by dsimp [y]; positivity
  by_cases h : 0 < 2 * μ + 2 * y / 3
  · change _ ≤ y ^ 2 / (2 * μ + 2 * y / 3)
    apply (le_div_iff₀ h).2
    have h₁ : 2 * μ + 2 * y / 3 ≤ 2 * (Real.sqrt μ + x) ^ 2 := by
      dsimp [y]
      nlinarith [mul_nonneg hx hs, sq_nonneg x]
    have h₂ : x * (Real.sqrt μ + x) ≤ y := by
      dsimp [y]
      nlinarith [mul_nonneg hx hs]
    have h₃ : 0 ≤ x * (Real.sqrt μ + x) := by positivity
    calc
      x ^ 2 / 2 * (2 * μ + 2 * y / 3) ≤
          x ^ 2 / 2 * (2 * (Real.sqrt μ + x) ^ 2) :=
        mul_le_mul_of_nonneg_left h₁ (by positivity)
      _ = (x * (Real.sqrt μ + x)) ^ 2 := by ring
      _ ≤ y ^ 2 := pow_le_pow_left₀ h₃ h₂ 2
  · have hx0 : x = 0 := by
      dsimp [y] at h
      nlinarith [mul_nonneg hx hs, sq_nonneg x]
    simp [hx0]

/-- The additive lower-tail rate dominates the square-root rate up to the endpoint. -/
theorem sqrt_lower_rate {μ x : ℝ} (hx : 0 ≤ x) (hxμ : x ≤ Real.sqrt μ) :
    x ^ 2 / 2 ≤ (2 * x * Real.sqrt μ - x ^ 2) ^ 2 / (2 * μ) := by
  by_cases hp : 0 < μ
  swap
  · have hx0 : x = 0 := le_antisymm
      (hxμ.trans_eq (Real.sqrt_eq_zero_of_nonpos (le_of_not_gt hp))) hx
    simp [hx0]
  have hμ := hp.le
  apply (le_div_iff₀ (show 0 < 2 * μ by positivity)).2
  have h₁ : x * Real.sqrt μ ≤ 2 * x * Real.sqrt μ - x ^ 2 := by
    nlinarith [mul_nonneg hx (sub_nonneg.mpr hxμ)]
  have h₂ : 0 ≤ x * Real.sqrt μ := by positivity
  calc
    x ^ 2 / 2 * (2 * μ) = (x * Real.sqrt μ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hμ]
      ring
    _ ≤ _ := pow_le_pow_left₀ h₂ h₁ 2

end WindowSlices
