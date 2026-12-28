module

public import Joined.NodeOrder

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_partition_sums {n b : ℕ} (I : Row n) (c : Fin n → ℝ) (K : ℕ)
    (h₀ : ℝ) (X : Row n) (R : Fin b → Row n) (hu : univ.biUnion R = X)
    (hd : Pairwise (fun i j => Disjoint (R i) (R j))) :
    (∑ i, nodeResidual I c K 1 h₀ (R i)) = nodeResidual I c K b h₀ X ∧
    (∑ i, (((R i ∩ I).card : ℝ) - K)) = ((X ∩ I).card : ℝ) - b*K := by
  have hs : ∑ i, ∑ x ∈ R i, c x = ∑ x ∈ X, c x := by
    rw [← hu, sum_biUnion (fun i _ j _ hij => hd hij)]
  have he : univ.biUnion (fun i => R i ∩ I) = X ∩ I := by
    rw [← hu]
    ext x
    simp [exists_and_right]
  have ht : ∑ i, ((R i ∩ I).card : ℝ) = (X ∩ I).card := by
    rw [← he, card_biUnion (fun i _ j _ hij => (hd hij).mono inter_subset_left inter_subset_left)]
    push_cast
    rfl
  simp [nodeResidual, sum_add_distrib, sum_sub_distrib, hs, ht]
  ring

end Window.Pairs
