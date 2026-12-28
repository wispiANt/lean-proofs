module

public import Joined.Tree.EmbeddedBadPool

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_embedded_counts {m N n k l : ℕ} (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n)
    (I : Row n) (hin : univ.map σ ⊆ I) (hout : Disjoint (univ.map τ) I)
    (X : RowPair m N) (hX : X ∈ productSlice m N k l) :
    (embedParts σ τ X).card = k+l ∧ (embedParts σ τ X ∩ I).card = k := by
  have hi : X.1.map σ ⊆ I := Subset.trans (map_subset_map.mpr (subset_univ _)) hin
  have ho : Disjoint (X.2.map τ) I := hout.mono_left (map_subset_map.mpr (subset_univ _))
  obtain ⟨ha,hb⟩ := mem_product.mp hX
  rw [embedParts,card_union_of_disjoint (ho.symm.mono_left hi),union_inter_distrib_right,
    inter_eq_left.mpr hi,disjoint_iff_inter_eq_empty.mp ho,union_empty,card_map,card_map,
    (mem_powersetCard.mp ha).2,(mem_powersetCard.mp hb).2]
  exact ⟨rfl,rfl⟩

end Window.Pairs
