module

public import Joined.ColourSlices
public import Joined.Tree.PoolFailure

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_double_rejection :
    ∃ M : ℕ, ∀ {m n k l b : ℕ}, M ≤ m → M ≤ n → 5*k ≤ m → 5*l ≤ n →
      b*k ≤ m → b*l ≤ n → ∀ A : Finset (RowPair m n),
      let d := density (productSlice m n k l) (· ∈ A)
      (𝔼 U ∈ productSlice m n (b*k) (b*l),
        𝔼 X ∈ poolPartitions b k U.1 ×ˢ poolPartitions b l U.2,
          if 2 ≤ (univ.filter fun i => packedRow X i ∈ A).card then (1:ℝ) else 0) ≤
        (b:ℝ)^2*(2*d^(5/4:ℝ)) := by
  obtain ⟨M,h⟩ := WindowCompare.exclusive_colours
  refine ⟨M,?_⟩
  intro m n k l b hu hv hk hl hm hn A d
  have hd : 0 ≤ d := by unfold d density; positivity
  rw [product_pool_partition_average hm hn]
  apply twoRejected_expect_le _ b _ (2*d^(5/4:ℝ)) (by positivity)
  intro i j hij
  change (𝔼 π, if permutedRows (rowBlock hm) (rowBlock hn) π i ∈ A ∧
    permutedRows (rowBlock hm) (rowBlock hn) π j ∈ A then (1:ℝ) else 0) ≤ _
  rw [permutedPair_product (rowBlock_mem hm) (rowBlock_mem hn) hij
    (fun XY => if XY.1 ∈ A ∧ XY.2 ∈ A then (1:ℝ) else 0)]
  have he := expect_indicator_eq (disjointRowPairs m n k l k l)
    (fun XY => XY.1 ∈ A ∧ XY.2 ∈ A)
  apply he.trans_le
  refine (h m n k l k l hk hk hl hl (Or.inl hu) (Or.inl hv) A A).trans_eq ?_
  rw [mul_assoc,← Real.rpow_add_of_nonneg hd (by norm_num) (by norm_num)]
  norm_num [d]

end Window.Pairs
