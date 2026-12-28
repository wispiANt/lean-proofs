module

public import Joined.TrialBlockLaw
public import Joined.TrialUniformOrder

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem trial_within_block {α : Type*} [Fintype α] [DecidableEq α]
    (S A : Finset α) (ha : A ⊆ S) (p : Equiv.Perm α) (f : Finset α → ℝ) :
    (𝔼 σ : Equiv.Perm ↥S, f (A.map (p * Equiv.Perm.ofSubtype σ).toEmbedding)) =
      𝔼 X ∈ powersetCard A.card (S.map p.toEmbedding), f X := by
  let T := A.subtype (· ∈ S)
  let e : ↥S ↪ α := (Function.Embedding.subtype _).trans p.toEmbedding
  have hT : T.map (Function.Embedding.subtype _) = A := subtype_map_of_mem fun _ hx => ha hx
  have ht : T.card = A.card := by simpa using congrArg card hT
  have he (σ : Equiv.Perm ↥S) :
      A.map (p * Equiv.Perm.ofSubtype σ).toEmbedding = (T.map σ.toEmbedding).map e := by
    rw [← hT,map_map,map_map,map_eq_image,map_eq_image]
    refine image_congr fun x _ => ?_
    change p (Equiv.Perm.ofSubtype σ x) = p (σ x)
    rw [Equiv.Perm.ofSubtype_apply_of_mem σ x.property]
  simp_rw [he]
  refine (trial_permutation_slice T (fun X => f (X.map e))).trans ?_
  rw [ht,← show univ.map e = S.map p.toEmbedding from trial_block_map S p,
    powersetCard_map,expect_eq_sum_div_card,expect_eq_sum_div_card,card_map,sum_map]
  rfl

end Window.Pairs
