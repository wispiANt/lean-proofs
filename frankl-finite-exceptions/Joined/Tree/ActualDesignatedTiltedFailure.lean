module

public import Joined.Tree.DesignatedAveragedVarying
public import Joined.Tree.DesignatedFailureSlotLaw

@[expose] public section

open Finset Window
open scoped BigOperators Pointwise

namespace WindowTree

attribute [local instance] Classical.propDecidable

/-- Read the free labels of a realized design in the natural ambient
order before imposing the independent random order of a node. -/
def realizedFreeEmbedding {m n : ℕ} (A : Row m) (π : Equiv.Perm (Fin m)) (σ : Fin m ↪ Fin n) :
    Fin (m-A.card) ↪ Fin n :=
  (((π • Aᶜ).orderEmbOfFin (by
    rw [Finset.card_smul_finset,card_compl,Fintype.card_fin])).toEmbedding).trans σ

theorem realized_free_embedding_image {m n : ℕ} (A : Row m) (π : Equiv.Perm (Fin m))
    (σ : Fin m ↪ Fin n) :
    univ.map (realizedFreeEmbedding A π σ) = (π • Aᶜ).map σ := by
  rw [realizedFreeEmbedding,← map_map,map_orderEmbOfFin_univ]

private theorem powerset_map_expect {m n k : ℕ} (S : Row m) (σ : Fin m ↪ Fin n)
    (f : Row n → ℝ) :
    (𝔼 X ∈ S.powersetCard k, f (X.map σ)) = 𝔼 X ∈ (S.map σ).powersetCard k, f X := by
  rw [powersetCard_map,expect_eq_sum_div_card,expect_eq_sum_div_card,card_map,sum_map]
  rfl

set_option maxHeartbeats 950000 in
/-- The actual designated repair failure, averaged over the weights
of a fixed marked allocation, equals the fixed-positional pool
probability used by the marked likelihood estimate. -/
theorem actual_designated_tilted_failure {m N n : ℕ} (A M P : Row m) (B T Q R : Row N)
    (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n)
    (hd : Disjoint (univ.map σ) (univ.map τ))
    (E : CompletedOrderData (m-A.card) (N-B.card) n) (b : ℕ)
    (hM : M ⊆ A) (hT : T ⊆ B) (hR : R ⊆ B)
    (hK : E.L ≤ E.K) (hRsize : R.card ≤ b*E.g)
    (hP : P ∈ Aᶜ.powersetCard (b*(E.K-E.L)))
    (hQ : Q ∈ Bᶜ.powersetCard (b*(E.g+E.L)-R.card))
    (w : Fin m → ℝ) (u : Fin N → ℝ) :
    let W (π : Equiv.Perm (Fin m)) := ∏ x ∈ π • M,w x
    let Z (ρ : Equiv.Perm (Fin N)) := ∏ x ∈ ρ • T,u x
    (𝔼 π : Equiv.Perm (Fin m), 𝔼 ρ : Equiv.Perm (Fin N),
      W π*Z ρ*designatedFailure
        (E.withOrders (realizedFreeEmbedding A π σ) (realizedFreeEmbedding B ρ τ)) ((ρ • R).map τ) b) =
      𝔼 π : Equiv.Perm (Fin m), 𝔼 ρ : Equiv.Perm (Fin N),
        W π*Z ρ*(if ¬ upperRankRepair E.family (univ.map σ) b (E.K+E.g) (E.K+E.L) (E.J*b/E.q)
          (((π • P).map σ)∪((ρ • (Q∪R)).map τ)) then (1 : ℝ) else 0) := by
  intro W Z
  let F (X : Row m) (Y : Row N) :=
    if ¬ upperRankRepair E.family (univ.map σ) b (E.K+E.g) (E.K+E.L) (E.J*b/E.q)
      (X.map σ ∪ Y.map τ) then (1 : ℝ) else 0
  have hI : b*(E.K-E.L) ≤ m-A.card := by
    have h := (mem_powersetCard.mp hP).2.symm.le.trans (card_le_card (mem_powersetCard.mp hP).1)
    simpa only [card_compl,Fintype.card_fin] using h
  have hO : b*(E.g+E.L)-R.card ≤ N-B.card := by
    have h := (mem_powersetCard.mp hQ).2.symm.le.trans (card_le_card (mem_powersetCard.mp hQ).1)
    simpa only [card_compl,Fintype.card_fin] using h
  have he (π : Equiv.Perm (Fin m)) (ρ : Equiv.Perm (Fin N)) :
      designatedFailure (E.withOrders (realizedFreeEmbedding A π σ) (realizedFreeEmbedding B ρ τ)) ((ρ • R).map τ) b =
        𝔼 X ∈ (π • Aᶜ).powersetCard (b*(E.K-E.L)),
          𝔼 Y ∈ (ρ • Bᶜ).powersetCard (b*(E.g+E.L)-R.card), F (X∪π • (∅ : Row m)) (Y∪ρ • R) := by
    let C := E.withOrders (realizedFreeEmbedding A π σ) (realizedFreeEmbedding B ρ τ)
    have hC₁ : univ.map C.inside = (π • Aᶜ).map σ := realized_free_embedding_image A π σ
    have hC₂ : univ.map C.outside = (ρ • Bᶜ).map τ := realized_free_embedding_image B ρ τ
    have hr : ((ρ • R).map τ).card = R.card := by rw [card_map,Finset.card_smul_finset]
    have h := designated_failure_free_slice C (univ.map σ) ((ρ • R).map τ) b
      (hC₁ ▸ map_subset_map.mpr (subset_univ _))
      (hC₂ ▸ hd.mono_right (map_subset_map.mpr (subset_univ _)))
      (hd.mono_right (map_subset_map.mpr (subset_univ _))) hK
      (by change ((ρ • R).map τ).card ≤ b*E.g; rwa [hr]) hI
      (by change b*(E.g+E.L)-((ρ • R).map τ).card ≤ _; rwa [hr])
    rw [h,hC₁,hC₂,hr]
    simp only [C,CompletedOrderData.withOrders]
    rw [← powerset_map_expect]
    refine expect_congr rfl fun X _ => ?_
    rw [← powerset_map_expect]
    refine expect_congr rfl fun Y _ => ?_
    simp only [F,smul_finset_empty,union_empty,map_union,union_assoc]
  have hslot := designated_product_slot_disintegration A M ∅ P B T R Q hM (empty_subset _) hP hT hR hQ w u F
  change (𝔼 π, 𝔼 ρ, W π*Z ρ*
    designatedFailure (E.withOrders (realizedFreeEmbedding A π σ) (realizedFreeEmbedding B ρ τ)) ((ρ • R).map τ) b) = _
  simp_rw [he]
  simpa only [F,W,Z,union_empty] using hslot.symm

end WindowTree
