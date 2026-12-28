module

public import Joined.Last.Avg

@[expose] public section

open Finset
open scoped BigOperators

namespace Last

/-- The cost of replacing the layer atom by the central atom and the
layer score by the central score, in the covariance identity of Lemma 61. -/
theorem layer_pairing_replacement {ι : Type*} {n m : ℕ} (s : Finset ι)
    (W : ι → ℝ) (p z : ι → Equiv.Perm (Fin n) → ℝ)
    (z₀ : Equiv.Perm (Fin n) → ℝ) :
    |(∑ j ∈ s, W j * avg n m (fun σ => p j σ * z j σ)) -
        ∑ j ∈ s, avg n m (fun σ => p j σ * z₀ σ)| ≤
      ∑ j ∈ s,
        (|W j - 1| * √(avg n m (fun σ => (p j σ) ^ 2) * avg n m (fun σ => (z j σ) ^ 2)) +
        √(avg n m (fun σ => (p j σ) ^ 2) * avg n m (fun σ => (z j σ - z₀ σ) ^ 2))) := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  have eq : W j * avg n m (fun σ => p j σ * z j σ) -
        avg n m (fun σ => p j σ * z₀ σ) =
      (W j - 1) * avg n m (fun σ => p j σ * z j σ) +
        avg n m (fun σ => p j σ * (z j σ - z₀ σ)) := by
    simp only [mul_sub, avg_sub]
    ring
  have A := Real.sqrt_le_sqrt (avg_mul_sq_le (m := m) (p j) (z j))
  have B := Real.sqrt_le_sqrt (avg_mul_sq_le (m := m) (p j) fun σ => z j σ - z₀ σ)
  rw [Real.sqrt_sq_eq_abs] at A B
  rw [eq]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left A (abs_nonneg _)) B

end Last
