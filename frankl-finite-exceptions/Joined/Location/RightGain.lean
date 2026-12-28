module

public import Joined.Location.ClipGain

@[expose] public section

namespace Location

open Finset

/-- The excess mass on surplus ranks pays at least the missing product
of the two means. This converts the exact feasible-rank comparison into
the covariance gain for a right-end operation. -/
theorem right_end_covariance_of_surplus (S : Finset ℕ) (p W R : ℕ → ℝ)
    (G : ℝ) (B : ℕ) (hp : ∀ j ∈ S, 0 ≤ p j) (hmass : ∑ j ∈ S, p j = 1)
    (hW : ∀ j ∈ S, W j ≤ W B)
    (hsurplus : 0 ≤ 1-∑ j ∈ S, p j*R j)
    (hgain : (∑ j ∈ S, p j*(W j*R j))+(1-∑ j ∈ S, p j*R j)*W B ≤ G) :
    (∑ j ∈ S, p j*(W j*R j))-
      (∑ j ∈ S, p j*W j)*(∑ j ∈ S, p j*R j) ≤ G-∑ j ∈ S, p j*W j := by
  have hMean : (∑ j ∈ S, p j*W j) ≤ W B := by
    calc
      _ ≤ ∑ j ∈ S, p j*W B := sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hW j hj) (hp j hj)
      _ = _ := by rw [← sum_mul,hmass,one_mul]
  nlinarith only [hgain,mul_le_mul_of_nonneg_left hMean hsurplus]

end Location
