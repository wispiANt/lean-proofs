module

public import Joined.Tree.EmbeddedBadPool

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_embedded_sum {m N n : ℕ} (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n)
    (I : Row n) (hin : univ.map σ ⊆ I) (hout : Disjoint (univ.map τ) I)
    (c : Fin n → ℝ) (X : RowPair m N) :
    (∑ i ∈ embedParts σ τ X, c i) = (∑ x ∈ X.1, c (σ x)) + ∑ y ∈ X.2, c (τ y) := by
  have hd : Disjoint (X.1.map σ) (X.2.map τ) := (hout.symm.mono_left hin).mono
    (map_subset_map.mpr (subset_univ _)) (map_subset_map.mpr (subset_univ _))
  rw [embedParts,sum_union hd,sum_map,sum_map]

end Window.Pairs
