module

public import FixedProof.ResidualMoments
public import Joined.Last.Avg

@[expose] public section

namespace Nonlinear

open Last

variable {n m : ℕ}

/-- The scaled row residual has the same moment scale as the cutoff and
the score. This supplies the fourth-moment input to the likelihood transfer. -/
theorem row_residual_moment (T Z : Equiv.Perm (Fin n) → ℝ) (k : ℕ)
    {P S M₁ M₂ : ℝ} (hP : 0 < P)
    (hT : avg n m (fun σ => |T σ| ^ k) ≤ M₁ * S ^ k)
    (hZ : avg n m (fun σ => |Z σ| ^ k) ≤ M₂ * S ^ k) :
    avg n m (fun σ => |T σ / P - Z σ / P| ^ k) ≤
      2 ^ k * (M₁ + M₂) * (S / P) ^ k := by
  calc
    _ ≤ avg n m (fun σ => (2 ^ k / P ^ k) * (|T σ| ^ k + |Z σ| ^ k)) := by
      apply avg_mono
      intro σ _
      rw [← sub_div, abs_div, abs_of_pos hP, div_pow, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (residual_pow_le (Z σ) (T σ) k) (by positivity)
    _ ≤ (2 ^ k / P ^ k) * (M₁ * S ^ k + M₂ * S ^ k) := by
      rw [avg_mul, avg_add]
      exact mul_le_mul_of_nonneg_left (add_le_add hT hZ) (by positivity)
    _ = _ := by rw [div_pow]; ring

/-- The uniform-chain sixth-moment budget for the exceptional Taylor tail. -/
theorem row_exceptional_sixth (T Z : Equiv.Perm (Fin n) → ℝ)
    {lam P S M₁ M₂ : ℝ} (hlam : 0 ≤ lam) (hP : 0 < P)
    (hT : avg n m (fun σ => |T σ| ^ 6) ≤ M₁ * S ^ 6)
    (hZ : avg n m (fun σ => |Z σ| ^ 6) ≤ M₂ * S ^ 6) :
    avg n m (fun σ =>
      (lam / 2 * (2 * |Z σ / P| + |T σ / P - Z σ / P|) * (T σ / P - Z σ / P) ^ 2) ^ 2) ≤
      64 * lam ^ 2 * (M₁ + M₂) * (S / P) ^ 6 := by
  calc
    _ ≤ avg n m (fun σ => (64 * lam ^ 2 / P ^ 6) * (|T σ| ^ 6 + |Z σ| ^ 6)) := by
      apply avg_mono
      intro σ _
      have e := exceptional_square_le hlam (Z σ / P) (T σ / P)
      rw [abs_div, abs_div, abs_of_pos hP, div_pow, div_pow] at e
      rw [abs_div, abs_of_pos hP]
      exact e.trans_eq (by ring)
    _ ≤ (64 * lam ^ 2 / P ^ 6) * (M₁ * S ^ 6 + M₂ * S ^ 6) := by
      rw [avg_mul, avg_add]
      exact mul_le_mul_of_nonneg_left (add_le_add hT hZ) (by positivity)
    _ = _ := by rw [div_pow]; ring

/-- R62 with exponent six gives a Taylor error of order one over
the width, even with the scaled atom weights. -/
theorem scaled_exceptional_budget {P A M prob N : ℝ} (hP : 0 < P)
    (hA : 0 ≤ A) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hprob : prob ≤ P * (A / P ^ 6)) (hsixth : N ≤ P * M) :
    prob * N ≤ (√(A * M) / P ^ 2) ^ 2 := by
  calc
    _ ≤ (P * (A / P ^ 6)) * (P * M) :=
      mul_le_mul hprob hsixth hN (by positivity)
    _ = (√(A * M) / P ^ 2) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (mul_nonneg hA hM)]
      field_simp

end Nonlinear
