module

public import Joined.Tree.CompletedBlockLaw
public import Joined.Tree.DesignatedCapStatistics
public import Joined.Tree.DesignatedSlotDisintegration

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowTree

attribute [local instance] Classical.propDecidable

/-- The rank cutoff of a repair only sees inside labels present in
the pool. Adding back prescribed holes to the inside domain has
no effect on the test. -/
theorem repair_inside_agrees_on_pool {n b d upper budget : ℕ} (D : Family n)
    (I J P : Row n) (he : P∩I = P∩J) :
    upperRankRepair D I b d upper budget P ↔ upperRankRepair D J b d upper budget P := by
  have h (I J : Row n) (he : P∩I = P∩J) :
      upperRankRepair D I b d upper budget P → upperRankRepair D J b d upper budget P := by
    rintro ⟨targets,repairs,hP,hdis,hrank,hmem,hcost⟩
    refine ⟨targets,repairs,hP,hdis,fun i => ⟨(hrank i).1,?_⟩,hmem,hcost⟩
    have ht : targets i ⊆ P := by
      intro x hx
      rw [← hP]
      exact mem_biUnion.mpr ⟨i,mem_univ _,hx⟩
    have hX : targets i ∩ I = targets i ∩ J := by
      calc
        _ = targets i∩(P∩I) := by rw [← inter_assoc,inter_eq_left.mpr ht]
        _ = targets i∩(P∩J) := by rw [he]
        _ = _ := by rw [← inter_assoc,inter_eq_left.mpr ht]
    rw [← hX]
    exact (hrank i).2
  exact ⟨h I J he,h J I he.symm⟩

private theorem embed_slice_average {m n k : ℕ} (σ : Fin m ↪ Fin n) (f : Row n → ℝ) :
    (𝔼 X ∈ slice m k, f (X.map σ)) = 𝔼 X ∈ (univ.map σ).powersetCard k, f X := by
  rw [powersetCard_map,expect_eq_sum_div_card,expect_eq_sum_div_card,card_map,sum_map]
  rfl

/-- The failure probability of a designated completed group is
exactly the average over the free part sizes plus its fixed repeats.
The test can be taken on the original inside domain, which is
the domain of the marked-slot likelihood estimate. -/
theorem designated_failure_free_slice {m N n : ℕ}
    (A : CompletedOrderData m N n) (I R : Row n) (b : ℕ)
    (hI : univ.map A.inside ⊆ I) (hII : Disjoint I (univ.map A.outside))
    (hIR : Disjoint I R) (hRK : A.L ≤ A.K) (hRg : R.card ≤ b*A.g)
    (hroomI : b*(A.K-A.L) ≤ m) (hroomO : b*(A.g+A.L)-R.card ≤ N) :
    designatedFailure A R b =
      𝔼 X ∈ (univ.map A.inside).powersetCard (b*(A.K-A.L)),
        𝔼 Y ∈ (univ.map A.outside).powersetCard (b*(A.g+A.L)-R.card),
          if ¬ upperRankRepair A.family I b (A.K+A.g) (A.K+A.L) (A.J*b/A.q) ((X∪Y)∪R)
          then (1 : ℝ) else 0 := by
  let k := b*(A.K-A.L)
  let l := b*(A.g+A.L)-R.card
  let H (X Y : Row n) := if ¬ upperRankRepair A.family I b (A.K+A.g) (A.K+A.L) (A.J*b/A.q) ((X∪Y)∪R)
    then (1 : ℝ) else 0
  have hcalcI : (((b*A.K : ℕ) : ℤ)-(b : ℤ)*A.L).toNat = k := by
    have hLe : b*A.L ≤ b*A.K := Nat.mul_le_mul_left b hRK
    rw [← Int.natCast_mul,← Int.natCast_sub hLe,Int.toNat_natCast]
    exact (Nat.mul_sub_left_distrib ..).symm
  have hcalcO : (((b*A.g-R.card : ℕ) : ℤ)+(b : ℤ)*A.L).toNat = l := by
    rw [← Int.natCast_mul,← Int.natCast_add,Int.toNat_natCast]
    dsimp only [l]
    rw [Nat.mul_add]
    omega
  have hbefore (X Y : Row n) (hx : X ⊆ univ.map A.inside) (hy : Y ⊆ univ.map A.outside) :
      upperRankRepair A.family (univ.map A.inside) b (A.K+A.g) (A.K+A.L) (A.J*b/A.q) ((X∪Y)∪R) ↔
        upperRankRepair A.family I b (A.K+A.g) (A.K+A.L) (A.J*b/A.q) ((X∪Y)∪R) := by
    apply repair_inside_agrees_on_pool
    ext x
    simp only [mem_inter,mem_union]
    have h₁ : x ∈ Y → x ∉ I := fun y hxi => disjoint_left.mp hII hxi (hy y)
    have h₂ : x ∈ R → x ∉ I := fun y hxi => disjoint_left.mp hIR hxi y
    have h₃ : x ∈ univ.map A.inside → x ∈ I := fun y => hI y
    have h₄ : x ∈ X → x ∈ univ.map A.inside := fun y => hx y
    tauto
  have hF (π : OrderPair m N) :
      (if ¬A.test b (designatedCompletedPool A R b π (A.mid b)) then (1 : ℝ) else 0) =
        H (orderPrefix π.1.toEmbedding k |>.map A.inside)
          (orderPrefix π.2.toEmbedding l |>.map A.outside) := by
    have hb := hbefore (orderPrefix π.1.toEmbedding k |>.map A.inside)
      (orderPrefix π.2.toEmbedding l |>.map A.outside)
      (map_subset_map.mpr (subset_univ _)) (map_subset_map.mpr (subset_univ _))
    simp only [CompletedOrderData.test,CompletedOrderData.mid,designatedCompletedPool,chainPool,neg_mul,← sub_eq_add_neg,hcalcI,
      sub_neg_eq_add,hcalcO,orderPrefix,← map_map,H]
    exact if_congr (not_congr hb) rfl rfl
  letI : CharZero ℝ := poolExpectCharZero
  have hEq : designatedFailure A R b =
      𝔼 π : OrderPair m N, H ((orderPrefix π.1.toEmbedding k).map A.inside)
        ((orderPrefix π.2.toEmbedding l).map A.outside) := by
    unfold designatedFailure
    rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card]
    exact congrArg (· / _) (sum_congr rfl fun π _ => by
      rw [← hF π]
      by_cases h : ¬A.test b (designatedCompletedPool A R b π (A.mid b)) <;> simp only [h,ite_true,ite_false])
  rw [hEq,← univ_product_univ,expect_product]
  change (𝔼 π : Equiv.Perm (Fin m), 𝔼 ρ : Equiv.Perm (Fin N),
    H ((orderPrefix π.toEmbedding k).map A.inside) ((orderPrefix ρ.toEmbedding l).map A.outside)) = _
  calc
    _ = 𝔼 π : Equiv.Perm (Fin m), 𝔼 Y ∈ slice N l,
        H ((orderPrefix π.toEmbedding k).map A.inside) (Y.map A.outside) :=
      expect_congr rfl fun π _ => ordered_prefix_expect_slice hroomO
        (fun Y => H ((orderPrefix π.toEmbedding k).map A.inside) (Y.map A.outside))
    _ = 𝔼 X ∈ slice m k, 𝔼 Y ∈ slice N l, H (X.map A.inside) (Y.map A.outside) :=
      ordered_prefix_expect_slice hroomI (fun X => 𝔼 Y ∈ slice N l, H (X.map A.inside) (Y.map A.outside))
    _ = 𝔼 X ∈ (univ.map A.inside).powersetCard k, 𝔼 Y ∈ slice N l, H X (Y.map A.outside) :=
      embed_slice_average A.inside (fun X => 𝔼 Y ∈ slice N l, H X (Y.map A.outside))
    _ = _ := expect_congr rfl fun X _ => embed_slice_average A.outside (H X)

end WindowTree
