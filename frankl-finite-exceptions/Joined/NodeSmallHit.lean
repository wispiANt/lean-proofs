module

public import Joined.NodeSmallInterior
public import Joined.Tree.PoolEstimate

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_small_hit {m N n k l b : ℕ}
    (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n) (I : Row n)
    (hin : univ.map σ ⊆ I) (hout : Disjoint (univ.map τ) I)
    (c : Fin n → ℝ) (K g L M q J : ℕ) (h₀ δ ε P C : ℝ) (D : Family n)
    (hsize : k+l = K+g) (hkl : k ≤ K+L) (hq : 0 < q) (hq' : q ≤ b)
    (hC : 0 ≤ C) (hc : ∀ x, |c x| ≤ C)
    (lo hi u v : ℝ) (hlo : lo+2*C*J ≤ u) (hhi : v+2*C*J ≤ hi) (hu : -ε*P ≤ u)
    (U : RowPair m N) (hU : U ∈ productSlice m N (b*k) (b*l))
    (hfail : ¬ nodePass I c K g L M q J h₀ δ ε P D b (embedParts σ τ U)) :
    let H := nodeStrip σ τ I c K k l h₀ lo hi D
    let A := nodeAtypical σ τ I c K k l h₀ u v
    (b:ℝ)*density (U.1.powersetCard k ×ˢ U.2.powersetCard l) (· ∈ A) ≤ 1/4 →
    (𝔼 X ∈ poolPartitions b k U.1 ×ˢ poolPartitions b l U.2,
      if 2 ≤ (univ.filter fun i => packedRow X i ∈ H).card then (1:ℝ) else 0) ≤ 1/4 →
      1/(2*(b:ℝ)) ≤ poolInteriorMass k l J Hᶜ U := by
  classical
  intro H A ha hd
  let S := poolPartitions b k U.1 ×ˢ poolPartitions b l U.2
  let T := U.1.powersetCard k ×ˢ U.2.powersetCard l
  let Dbl (X : (Fin b → Row m) × (Fin b → Row N)) :=
    if 2 ≤ (univ.filter fun i => packedRow X i ∈ H).card then (1:ℝ) else 0
  let f (Y : RowPair m N) := (if Y ∈ A then (1:ℝ) else 0) +
    (if interiorRejected k l J Hᶜ Y then (1:ℝ) else 0)
  have hS : S.Nonempty := nonempty_product.mpr ⟨poolPartitions_nonempty (mem_product.mp hU).1,
    poolPartitions_nonempty (mem_product.mp hU).2⟩
  have ht : 1 ≤ 𝔼 X ∈ S, (Dbl X + ∑ i, f (packedRow X i)) := by
    rw [← expect_const hS (1:ℝ)]
    apply expect_le_expect
    intro X hX
    have hn (j : Fin b) (_ : j ∈ univ) : 0 ≤ f (packedRow X j) := by
      unfold f; split_ifs <;> norm_num
    unfold Dbl
    split
    · exact le_add_of_nonneg_right (sum_nonneg hn)
    · next h =>
        rw [zero_add]
        have hw : ∃ i, packedRow X i ∈ A ∨ interiorRejected k l J Hᶜ (packedRow X i) := by
          by_cases hh : ∀ i, packedRow X i ∉ A
          · obtain ⟨i,hi⟩ := node_small_interior σ τ I hin hout c K g L M q J h₀ δ ε P C D
              hsize hkl hq hq' hC hc lo hi u v hlo hhi hu U X hX hfail hh (Nat.le_of_lt_succ (lt_of_not_ge h))
            exact ⟨i,Or.inr hi⟩
          · push Not at hh
            obtain ⟨i,hi⟩ := hh
            exact ⟨i,Or.inl hi⟩
        obtain ⟨i,hi⟩ := hw
        apply le_trans _ (single_le_sum hn (mem_univ i))
        unfold f
        rcases hi with hi|hi <;> simp [hi] <;> split <;> norm_num
  rw [expect_add_distrib,expect_sum_comm] at ht
  have hm (i : Fin b) : (𝔼 X ∈ S, f (packedRow X i)) =
      density T (· ∈ A) + poolInteriorMass k l J Hᶜ U := by
    refine (pool_partition_product_row hU i f).trans ?_
    unfold f
    rw [expect_add_distrib,expect_indicator_eq]
    rfl
  simp_rw [hm,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
  have hb : (0:ℝ) < b := by exact_mod_cast (hq.trans_le hq')
  rw [div_le_iff₀ (by positivity)]
  change (b:ℝ)*density T (· ∈ A) ≤ 1/4 at ha
  change (𝔼 X ∈ S, Dbl X) ≤ 1/4 at hd
  linarith only [ha,hd,ht]

end Window.Pairs
