module

public import Joined.Tree.BadPools
public import Joined.Tree.PoolConditioning
public import Joined.Tree.PoolNegativeAssociation

@[expose] public section

open Finset Window
open scoped BigOperators Pointwise

namespace WindowTree

def packedRow {m n b : ℕ} (X : (Fin b → Row m) × (Fin b → Row n)) (i : Fin b) :
    RowPair m n := (X.1 i, X.2 i)

def rowRepairCost {m n : ℕ} (X Y : RowPair m n) : ℕ :=
  (X.1 \ Y.1).card + (X.2 \ Y.2).card

def interiorRejected {m n : ℕ} (k l J : ℕ) (A : Finset (RowPair m n)) (X : RowPair m n) : Prop :=
  ∀ Y ∈ productSlice m n k l, rowRepairCost X Y ≤ J → Y ∉ A

def poolRepairable {m n : ℕ} (b k l budget : ℕ) (A : Finset (RowPair m n)) (U : RowPair m n) : Prop :=
  ∃ X ∈ poolPartitions b k U.1 ×ˢ poolPartitions b l U.2,
    ∃ Y : Fin b → RowPair m n, (∀ i, Y i ∈ productSlice m n k l ∧ Y i ∈ A) ∧
      (∑ i, rowRepairCost (packedRow X i) (Y i)) ≤ budget

/-- With at most one rejection, failure of the repair test certifies that
one rejected row has its whole radius-J exchange ball rejected. -/
theorem failedPartition_has_interior {m n b k l J budget : ℕ}
    (hJ : J ≤ budget) (A : Finset (RowPair m n)) (U : RowPair m n)
    (X : (Fin b → Row m) × (Fin b → Row n))
    (hX : X ∈ poolPartitions b k U.1 ×ˢ poolPartitions b l U.2)
    (hfail : ¬ poolRepairable b k l budget A U)
    (hone : (univ.filter fun i => packedRow X i ∉ A).card ≤ 1) :
    ∃ i, interiorRejected k l J A (packedRow X i) := by
  classical
  obtain ⟨hX1, hX2⟩ := mem_product.mp hX
  have hs (i : Fin b) : packedRow X i ∈ productSlice m n k l :=
    mem_product.mpr ⟨(mem_filter.mp (mem_filter.mp hX1).1).2.1 i,
      (mem_filter.mp (mem_filter.mp hX2).1).2.1 i⟩
  have hzero (i : Fin b) : rowRepairCost (packedRow X i) (packedRow X i) = 0 := by
    simp [rowRepairCost]
  have hbad : ∃ i, packedRow X i ∉ A := by
    by_contra! ha
    exact hfail ⟨X, hX, packedRow X, fun i => ⟨hs i, ha i⟩, by simp [hzero]⟩
  obtain ⟨i, hi⟩ := hbad
  refine ⟨i, ?_⟩
  intro W hW hcost hgood
  apply hfail
  let Y (j : Fin b) := if j = i then W else packedRow X j
  refine ⟨X, hX, Y, ?_, ?_⟩
  · intro j
    by_cases hj : j = i
    · simp [Y, hj, hW, hgood]
    · simp only [Y, ite_eq_right hj]
      refine ⟨hs j, ?_⟩
      by_contra hbadj
      exact hj (card_le_one_iff.mp hone (mem_filter.mpr ⟨mem_univ _, hbadj⟩)
        (mem_filter.mpr ⟨mem_univ _, hi⟩))
  · calc
      _ = rowRepairCost (packedRow X i) W := by
        rw [sum_eq_single i]
        · simp [Y]
        · intro j _ hj
          simp [Y, hj, hzero]
        · simp
      _ ≤ budget := hcost.trans hJ

/-- Expected conditional probability of two rejected rows under the
two-stage pool experiment in §25.1. -/
theorem pool_twoRejected_bound {m n b k l : ℕ} (hm : b * k ≤ m) (hn : b * l ≤ n)
    (A : Finset (RowPair m n))
    (hshift : PartIncreasing k l (fun X => -(if X ∉ A then (1 : ℝ) else 0))) :
    (𝔼 U ∈ productSlice m n (b * k) (b * l),
      𝔼 X ∈ poolPartitions b k U.1 ×ˢ poolPartitions b l U.2,
        if 2 ≤ (univ.filter fun i => packedRow X i ∉ A).card then (1 : ℝ) else 0) ≤
      (b : ℝ)^2 * (density (productSlice m n k l) (· ∉ A))^2 := by
  classical
  let δ := density (productSlice m n k l) (· ∉ A)
  let z : RowPair m n → ℝ := fun X => if X ∉ A then 1 else 0
  rw [product_pool_partition_average hm hn]
  apply twoRejected_expect_le _ b _ (δ^2) (sq_nonneg δ)
  intro i j hij
  change (𝔼 π, if permutedRows (rowBlock hm) (rowBlock hn) π i ∉ A ∧
    permutedRows (rowBlock hm) (rowBlock hn) π j ∉ A then (1 : ℝ) else 0) ≤ δ^2
  rw [permutedPair_product (rowBlock_mem hm) (rowBlock_mem hn) hij
    (fun XY => if XY.1 ∉ A ∧ XY.2 ∉ A then (1 : ℝ) else 0)]
  have hh : 2 ≤ b := by
    by_contra! hb
    apply hij
    apply Fin.ext
    have := i.isLt
    have := j.isLt
    omega
  have hmk : k + k ≤ m := by
    exact (by simpa [two_mul] using Nat.mul_le_mul_right k hh : k + k ≤ b * k).trans hm
  have hnl : l + l ≤ n := by
    exact (by simpa [two_mul] using Nat.mul_le_mul_right l hh : l + l ≤ b * l).trans hn
  have hcov := disjoint_product_correlation_same hmk hnl (fun X => -z X) (fun X => -z X) hshift hshift
  have hprod (a c : RowPair m n) : (-z a) * (-z c) =
      (if a ∉ A ∧ c ∉ A then (1 : ℝ) else 0) := by
    by_cases ha : a ∈ A <;> by_cases hc : c ∈ A <;> simp [z, ha, hc]
  simp_rw [expectation, hprod, ← expect_eq_sum_div_card] at hcov
  have hmean : (𝔼 X ∈ productSlice m n k l, -z X) = -δ := by
    simp only [expect_eq_sum_div_card, sum_neg_distrib, neg_div, z, δ, density, sum_boole]
  simpa only [hmean, neg_mul_neg, pow_two] using hcov

end WindowTree
