module

public import FixedProof.Last.Cutoff

@[expose] public section

open Finset
open scoped BigOperators

namespace Last

/-- A polynomial tail bound for a bounded integer cutoff gives the moment
bound used for the modified test in Lemma 62(b). -/
theorem modified_moment_of_tail {n m M : ℕ} (T : Equiv.Perm (Fin n) → ℤ)
    (hM : ∀ σ, (T σ).natAbs ≤ M) {S C : ℝ} (hS : 1 ≤ S) (hC : 0 ≤ C)
    (k : ℕ)
    (tail : ∀ y < M, avg n m (fun σ => if y < (T σ).natAbs then 1 else 0) *
      (1 + y / S) ^ (k + 2) ≤ C) :
    avg n m (fun σ => |(T σ : ℝ)| ^ (k + 1)) ≤ 2 * (k + 1) * C * S ^ (k + 1) := by
  let p := fun y => avg n m (fun σ => if y < (T σ).natAbs then 1 else 0)
  have layers (σ : Equiv.Perm (Fin n)) :
      |(T σ : ℝ)| ^ (k + 1) = ∑ y ∈ range M,
        (((y : ℝ) + 1) ^ (k + 1) - (y : ℝ) ^ (k + 1)) *
          (if y < (T σ).natAbs then 1 else 0) := by
    rw [← pow_layers (by omega) _ _ (hM σ), Nat.cast_natAbs, Int.cast_abs]
  rw [avg_congr fun σ _ => layers σ, avg_sum]
  simp only [avg_mul]
  exact Cut.sum_tail hS hC k M p tail

end Last
