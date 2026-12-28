module

public import FixedProof.Compose.TiltMean

@[expose] public section

open Finset
open scoped BigOperators Pointwise

namespace Last

variable {n m : ℕ}

/-- The residual in the tilt comparison is controlled by the unweighted score residual
and by the quadratic change of the even test from its value at zero. -/
theorem test_residual (T Z : Equiv.Perm (Fin n) → ℝ) (p : ℝ → ℝ)
    {P C U V E : ℝ}
    (hp : ∀ x, |p x - p 0| ≤ C * x ^ 2)
    (hT : avg n m (fun σ => T σ ^ 4) ≤ U)
    (hZ : avg n m (fun σ => (Z σ / P) ^ 8) ≤ V)
    (hE : avg n m (fun σ => (T σ - Z σ) ^ 2) ≤ E) :
    avg n m (fun σ => (T σ * p (Z σ / P) - p 0 * Z σ) ^ 2) ≤
      2 * (p 0) ^ 2 * E + 2 * C ^ 2 * (√U * √V) := by
  have mixed : avg n m (fun σ => T σ ^ 2 * (Z σ / P) ^ 4) ≤ √U * √V := by
    refine (le_abs_self _).trans ((avg_square_cs (fun σ => T σ ^ 2)
      (fun σ => (Z σ / P) ^ 4)).trans ?_)
    simp only [← pow_mul]
    exact mul_le_mul (Real.sqrt_le_sqrt hT) (Real.sqrt_le_sqrt hZ)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  calc
    _ ≤ avg n m (fun σ => (2 * (p 0) ^ 2) * (T σ - Z σ) ^ 2 +
        (2 * C ^ 2) * (T σ ^ 2 * (Z σ / P) ^ 4)) := by
      apply avg_mono
      intro σ _
      let a := p 0 * (T σ - Z σ)
      let b := T σ * (p (Z σ / P) - p 0)
      have e : T σ * p (Z σ / P) - p 0 * Z σ = a + b := by dsimp [a,b]; ring
      have hb : (p (Z σ / P) - p 0) ^ 2 ≤ C ^ 2 * (Z σ / P) ^ 4 := by
        have h := pow_le_pow_left₀ (abs_nonneg _) (hp (Z σ / P)) 2
        rwa [sq_abs, mul_pow, ← pow_mul] at h
      rw [e]
      calc
        _ ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg (a - b)]
        _ ≤ 2 * (p 0) ^ 2 * (T σ - Z σ) ^ 2 + 2 * C ^ 2 * (T σ ^ 2 * (Z σ / P) ^ 4) := by
          dsimp [a, b]
          rw [mul_pow, mul_pow]
          nlinarith [mul_le_mul_of_nonneg_left hb (sq_nonneg (T σ))]
    _ = 2 * (p 0) ^ 2 * avg n m (fun σ => (T σ - Z σ) ^ 2) +
        2 * C ^ 2 * avg n m (fun σ => T σ ^ 2 * (Z σ / P) ^ 4) := by
      rw [avg_add, avg_mul, avg_mul]
    _ ≤ _ := by gcongr

end Last
