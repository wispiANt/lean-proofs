module

public import Joined.TrialRowOrderLaw

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

private theorem sub_image {α : Type*} [Fintype α] (A : Finset α) (π : Equiv.Perm α)
    (o : Equiv.Perm ↥A) (n : ℕ) :
    ((trialPrefix _ n).map o.toEmbedding).map
      ((Function.Embedding.subtype _).trans π.toEmbedding) ⊆ A.map π.toEmbedding := by
  exact (map_subset_map.mpr (subset_univ _)).trans (trial_block_map A π).le

private theorem grow_card {α : Type*} [Fintype α] [DecidableEq α] (A : Finset α)
    (π : Equiv.Perm α) (o : TrialBlockOrders A) (n : ℕ) (hn : n ≤ (univ \ A).card) :
    (trialBlock A π o true n).card = A.card+n := by
  have h := sub_image (univ \ A) π o.2 n
  rw [Finset.map_sdiff,univ_map_equiv_to_embedding] at h
  simp only [trialBlock,↓reduceIte]
  rw [card_union_of_disjoint (disjoint_left.mpr (fun _ hx hy => (mem_sdiff.mp (h hy)).2 hx)),
    card_map,card_map,card_map,trialPrefix_card _ _ (by rw [Fintype.card_coe]; exact hn)]

private theorem shrink_card {α : Type*} [Fintype α] [DecidableEq α] (A : Finset α)
    (π : Equiv.Perm α) (o : TrialBlockOrders A) (n : ℕ) (hn : n ≤ A.card) :
    (trialBlock A π o false n).card = A.card-n := by
  simp only [trialBlock,Bool.false_eq_true,↓reduceIte]
  rw [card_sdiff_of_subset (sub_image A π o.1 n),card_map,card_map,card_map,
    trialPrefix_card _ _ (by rw [Fintype.card_coe]; exact hn)]

theorem trial_private_row_sizes {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A : Finset α) (B : Finset β)
    (π : Equiv.Perm α) (τ : Equiv.Perm β) (o : TrialRowOrders A B)
    (i : ℤ) (hi : TrialFits A B i) :
    ((trialRowAt A B π τ o i).1.card : ℤ) = A.card + i ∧
    ((trialRowAt A B π τ o i).2.card : ℤ) = B.card - i := by
  by_cases h : 0 ≤ i
  · simp only [TrialFits,trialRowAt,h,decide_true,Bool.not_true,↓reduceIte] at hi ⊢
    rw [grow_card A π o.1 _ hi.1,shrink_card B τ o.2 _ hi.2]
    omega
  · simp only [TrialFits,trialRowAt,h,decide_false,Bool.not_false,↓reduceIte] at hi ⊢
    rw [shrink_card A π o.1 _ hi.1,grow_card B τ o.2 _ hi.2]
    omega

end Window.Pairs
