module

public import Joined.NodeOrder

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_row_counts {m N n : ℕ} (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n)
    (I F : Row n) (hin : univ.map σ ⊆ I) (hout : Disjoint (univ.map τ ∪ F) I)
    (hf : Disjoint (univ.map τ) F) (X : Row m) (Y : Row N) :
    let U := (X.map σ ∪ Y.map τ) ∪ F
    U.card = X.card+Y.card+F.card ∧ (U ∩ I).card = X.card := by
  intro U
  have hx : X.map σ ⊆ I := Subset.trans (map_subset_map.mpr (subset_univ _)) hin
  have hy : Y.map τ ⊆ univ.map τ := map_subset_map.mpr (subset_univ _)
  have h := hout.mono_left (union_subset_union hy (Subset.refl F))
  unfold U
  rw [union_assoc,card_union_of_disjoint (h.symm.mono_left hx),
    card_union_of_disjoint (hf.mono_left hy),union_inter_distrib_right,inter_eq_left.mpr hx,
    disjoint_iff_inter_eq_empty.mp h,union_empty,card_map,card_map,add_assoc]
  exact ⟨rfl,rfl⟩

end Window.Pairs
