module

public import Joined.Tree.ClippedNesting
public import Joined.Tree.ClippedSingleRow
public import Joined.Tree.DeletedLeafRanks

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowTree

attribute [local instance] Classical.propDecidable

set_option maxHeartbeats 600000 in
/-- The clipped leaf mean for any two ordered parts is determined
by the embedded product-slice rejection at its active ranks. -/
theorem embedded_clipped_leaf_mean {m N n : ℕ} (A : CompletedOrderData m N n)
    (hF : Shifted A.family) (hsizeF : ∀ X ∈ A.family, X.card = A.K+A.g)
    (hd : Disjoint (univ.map A.inside) (univ.map A.outside))
    (hsep : ∀ x ∈ univ.map A.inside, ∀ y ∈ univ.map A.outside, x < y)
    (hMK : A.M ≤ A.K) (hLg : A.L ≤ A.g)
    (hsize : ∀ z ∈ Icc (-(A.M : ℤ)) (A.L : ℤ), 0 ≤ (A.K : ℤ)+z ∧
      (A.K : ℤ)+z ≤ m ∧ 0 ≤ (A.g : ℤ)-z ∧ (A.g : ℤ)-z ≤ N) :
    let δ (z : ℤ) := density (productSlice m N ((A.K : ℤ)+z).toNat ((A.g : ℤ)-z).toNat)
      (· ∉ acceptedProductSlice A.inside A.outside A.family ((A.K : ℤ)+z).toNat ((A.g : ℤ)-z).toNat)
    (𝔼 π, (A.clippedCutoff 1 π : ℝ)) =
      -(A.M : ℝ)+∑ z ∈ Ioc (-(A.M : ℤ)) (A.L : ℤ), (1-δ z) := by
  intro δ
  let Z := Ioc (-(A.M : ℤ)) (A.L : ℤ)
  let test (π : OrderPair m N) (z : ℤ) :=
    clippedPartition A.family (univ.map A.inside) 1 (A.K+A.g) (A.K-A.M) (A.K+A.L) (A.pool 1 π z)
  have hn (π : OrderPair m N) :
      ∀ z t, -(A.M : ℤ) < z → z ≤ t → t ≤ (A.L : ℤ) → test π t → test π z := by
    let σ := π.1.toEmbedding.trans A.inside
    let τ := π.2.toEmbedding.trans A.outside
    have hs : univ.map σ = univ.map A.inside := permuted_order_labels A.inside π.1
    have ht : univ.map τ = univ.map A.outside := permuted_order_labels A.outside π.2
    have hd' : Disjoint (univ.map σ) (univ.map τ) := by rwa [hs,ht]
    have hsep' : ∀ x ∈ univ.map σ, ∀ y ∈ univ.map τ, x < y := by rwa [hs,ht]
    have hh := clipped_chainBlock_nesting (b := 1) (K := A.K) (g := A.g) (M := A.M)
      (L := A.L) σ τ hd' hsep' hF hMK 0 0
    dsimp only at hh
    simp only [Nat.cast_one,one_mul,neg_one_mul,Nat.cast_zero,zero_add,chainBlock_zero,hs] at hh
    intro z t hzt hz ht' hp
    simp only [test, CompletedOrderData.pool, one_mul] at hp ⊢
    exact hh hsize z t hzt.le hz ht' hp
  have htest (π : OrderPair m N) (z : ℤ) (hz : z ∈ Z) :
      test π z ↔ A.pool 1 π z ∈ A.family := by
    let σ := π.1.toEmbedding.trans A.inside
    let τ := π.2.toEmbedding.trans A.outside
    have hs : univ.map σ = univ.map A.inside := permuted_order_labels A.inside π.1
    have ht : univ.map τ = univ.map A.outside := permuted_order_labels A.outside π.2
    have hd' : Disjoint (univ.map σ) (univ.map τ) := by rwa [hs,ht]
    have hf := hsize z (mem_Icc.mpr ⟨(mem_Ioc.mp hz).1.le,(mem_Ioc.mp hz).2⟩)
    have he := clipped_single_prefix_above_bottom A.family hsizeF σ τ hd' hMK z hz hf.2.1 hf.2.2.2 hLg
    simp only [test, CompletedOrderData.pool, one_mul]
    rwa [hs] at he
  have hmean (π : OrderPair m N) :
      (A.clippedCutoff 1 π : ℝ) = -(A.M : ℝ)+∑ z ∈ Z, if A.pool 1 π z ∈ A.family then (1 : ℝ) else 0 := by
    simp only [CompletedOrderData.clippedCutoff, CompletedOrderData.lo, CompletedOrderData.hi,
      Nat.cast_one, neg_one_mul, one_mul]
    change ((lastPassing (-(A.M : ℤ)) (A.L : ℤ) (test π) : ℤ) : ℝ) = _
    rw [lastPassing_rank_sum (by omega) (test π) (hn π)]
    simp only [Int.cast_add,Int.cast_natCast,Int.cast_neg,Int.cast_sum,Int.cast_ite,Int.cast_one,Int.cast_zero]
    congr 1
    exact sum_congr rfl fun z hz => by simp only [htest π z hz]
  have hdensity (z : ℤ) (hz : z ∈ Z) :
      (𝔼 π, if A.pool 1 π z ∈ A.family then (1 : ℝ) else 0) = 1-δ z := by
    have hf := hsize z (mem_Icc.mpr ⟨(mem_Ioc.mp hz).1.le,(mem_Ioc.mp hz).2⟩)
    have hi : ((A.K : ℤ)+z).toNat ≤ m := by omega
    have ho : ((A.g : ℤ)-z).toNat ≤ N := by omega
    have h := embedded_order_rank_rejection A.inside A.outside A.family hi ho
    have hr (π : OrderPair m N) : A.pool 1 π z =
        orderPrefix (π.1.toEmbedding.trans A.inside) ((A.K : ℤ)+z).toNat ∪
          orderPrefix (π.2.toEmbedding.trans A.outside) ((A.g : ℤ)-z).toNat := by
      simp only [CompletedOrderData.pool,one_mul,chainPool]
    simp_rw [hr]
    dsimp only [δ]
    have hone : (𝔼 _ : OrderPair m N, (1 : ℝ)) = 1 := Fintype.expect_const _
    rw [← h, ← hone, ← expect_sub_distrib]
    refine expect_congr rfl fun π _ => ?_
    split_ifs <;> norm_num
  simp only [hmean,expect_add_distrib,Fintype.expect_const,expect_sum_comm]
  congr 1
  exact sum_congr rfl hdensity

end WindowTree
