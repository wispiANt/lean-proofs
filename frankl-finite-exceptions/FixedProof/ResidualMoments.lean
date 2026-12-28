module

public import Mathlib.Tactic

@[expose] public section

open Finset

namespace Nonlinear

/-- An even moment of the difference of two row observables is controlled by
the corresponding moments of the two observables. -/
theorem residual_pow_le (x z : ℝ) (k : ℕ) :
    |z - x| ^ k ≤ 2 ^ k * (|z| ^ k + |x| ^ k) := by
  let a := max |z| |x|
  have a0 : 0 ≤ a := (abs_nonneg z).trans (le_max_left _ _)
  have h : |z - x| ≤ 2 * a := calc
    _ ≤ |z| + |x| := abs_sub _ _
    _ ≤ _ := by linarith [le_max_left |z| |x|, le_max_right |z| |x|]
  calc
    _ ≤ (2 * a) ^ k := pow_le_pow_left₀ (abs_nonneg _) h _
    _ = 2 ^ k * a ^ k := mul_pow _ _ _
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      dsimp [a]
      rcases le_total |z| |x| with hz |hx
      · rw [max_eq_right hz]
        exact le_add_of_nonneg_left (by positivity)
      · rw [max_eq_left hx]
        exact le_add_of_nonneg_right (by positivity)

/-- The squared exceptional Taylor bound uses only the sixth moments of
the central score and of the cutoff. -/
theorem exceptional_square_le {lam : ℝ} (hlam : 0 ≤ lam) (y z : ℝ) :
    (lam / 2 * (2 * |y| + |z - y|) * (z - y) ^ 2) ^ 2 ≤
      64 * lam ^ 2 * (|z| ^ 6 + |y| ^ 6) := by
  let a := max |z| |y|
  have a0 : 0 ≤ a := (abs_nonneg z).trans (le_max_left _ _)
  have h₁ : |z - y| ≤ 2 * a := (abs_sub _ _).trans (by
    linarith [le_max_left |z| |y|, le_max_right |z| |y|])
  have h₂ : 2 * |y| + |z - y| ≤ 4 * a := by
    linarith [le_max_right |z| |y|]
  have h₃ : (z - y) ^ 2 ≤ (2 * a) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h₁ _
  have h₄ : lam / 2 * (2 * |y| + |z - y|) * (z - y) ^ 2 ≤ 8 * lam * a ^ 3 := by
    calc
      _ ≤ lam / 2 * (4 * a) * (2 * a) ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left h₂ (by positivity)) h₃
          (sq_nonneg _) (by positivity)
      _ = _ := by ring
  calc
    _ ≤ (8 * lam * a ^ 3) ^ 2 := pow_le_pow_left₀ (by positivity) h₄ _
    _ = 64 * lam ^ 2 * a ^ 6 := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      dsimp [a]
      rcases le_total |z| |y| with hz |hy
      · rw [max_eq_right hz]
        exact le_add_of_nonneg_left (by positivity)
      · rw [max_eq_left hy]
        exact le_add_of_nonneg_right (by positivity)

end Nonlinear
