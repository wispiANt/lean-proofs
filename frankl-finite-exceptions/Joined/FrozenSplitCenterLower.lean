module

public import Joined.FrozenSplitCenteredOrthogonality

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- Subtracting any statistic of the aggregate costs at least the
variance of the sum of the two rows given the aggregate. -/
theorem frozen_split_centered_variance_lower {n m k l : ℕ} (A : Row n) (B : Row m)
    (hA : A.card = k+k) (hB : B.card = l+l) (G : Row n → Row m → ℝ) (c : ℝ) :
    (𝔼 U ∈ A.powersetCard k, 𝔼 V ∈ B.powersetCard l,
      (frozenSplitCentered k l G A B U V)^2) ≤
    𝔼 U ∈ A.powersetCard k, 𝔼 V ∈ B.powersetCard l,
      (G U V+G (A \ U) (B \ V)-c)^2 := by
  let M := 2*(𝔼 U ∈ A.powersetCard k, 𝔼 V ∈ B.powersetCard l, G U V)
  let H := frozenSplitCentered k l G A B
  have hNA : (A.powersetCard k).Nonempty := by rw [powersetCard_nonempty,hA]; omega
  have hNB : (B.powersetCard l).Nonempty := by rw [powersetCard_nonempty,hB]; omega
  have hMean : (𝔼 U ∈ A.powersetCard k, 𝔼 V ∈ B.powersetCard l, H U V) = 0 := by
    simp only [H,frozenSplitCentered,expect_add_distrib,expect_sub_distrib,
      expect_const hNA,expect_const hNB,split_product_complement_mean A B hA hB]
    ring
  have hSq (U : Row n) (V : Row m) :
      (G U V+G (A \ U) (B \ V)-c)^2 =
      (H U V)^2+2*(M-c)*H U V+(M-c)^2 := by
    change (G U V+G (A \ U) (B \ V)-c)^2 =
      (G U V+G (A \ U) (B \ V)-M)^2+2*(M-c)*(G U V+G (A \ U) (B \ V)-M)+(M-c)^2
    ring
  simp only [hSq,expect_add_distrib,← mul_expect,expect_const hNA,expect_const hNB,hMean,
    mul_zero,add_zero]
  exact le_add_of_nonneg_right (sq_nonneg _)

end WindowRanks
