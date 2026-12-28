module

public import Joined.HiddenLevelDecomposition

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowRanks

/-- Uniform per-rank errors add in product L² with one factor for
the number of ranks. -/
theorem bounded_rank_sum_l2 {α β ι : Type*} (A : Finset α) (B : Finset β)
    (J : Finset ι) (f : ι → α → β → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ j ∈ J, (𝔼 x ∈ A, 𝔼 y ∈ B, (f j x y)^2) ≤ C^2) :
    Real.sqrt (𝔼 x ∈ A, 𝔼 y ∈ B, (∑ j ∈ J, f j x y)^2) ≤ J.card*C := by
  rw [← expect_product A B (fun p => (∑ j ∈ J, f j p.1 p.2)^2)]
  refine (sqrt_expect_square_sum (A ×ˢ B) J (fun j p => f j p.1 p.2)).trans ?_
  rw [show (J.card : ℝ)*C = ∑ _ ∈ J, C by simp]
  apply sum_le_sum
  intro j hj
  rw [expect_product]
  exact (Real.sqrt_le_iff.mpr ⟨hC,h j hj⟩)

end WindowRanks
