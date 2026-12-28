module

public import Joined.NodeClippedPass

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_block_counts {m N n : ℕ} (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n)
    (I F : Row n) (hin : univ.map σ ⊆ I) (hout : Disjoint (univ.map τ ∪ F) I)
    (hfree : Disjoint (univ.map τ) F) (b K g s u : ℕ) (z : ℤ)
    (hf : F.card ≤ b*g)
    (h : 0 ≤ ((b*K:ℕ):ℤ)+z ∧ (s:ℤ)+((b*K:ℕ):ℤ)+z ≤ m ∧
      0 ≤ ((b*g-F.card:ℕ):ℤ)-z ∧ (u:ℤ)+((b*g-F.card:ℕ):ℤ)-z ≤ N) :
    let X := chainBlock σ τ s u (b*K) (b*g-F.card) z ∪ F
    X.card = b*(K+g) ∧ ((X ∩ I).card:ℤ) = ((b*K:ℕ):ℤ)+z := by
  intro X
  let U := orderInterval σ s (((b*K:ℕ):ℤ)+z).toNat
  let V := orderInterval τ u (((b*g-F.card:ℕ):ℤ)-z).toNat
  have hi : U ⊆ I := Subset.trans (map_subset_map.mpr (subset_univ _)) hin
  have hv : V ⊆ univ.map τ := map_subset_map.mpr (subset_univ _)
  have ho : Disjoint (V ∪ F) I := hout.mono_left (union_subset_union hv Subset.rfl)
  have hu : U.card = (((b*K:ℕ):ℤ)+z).toNat := orderInterval_card _ (by omega)
  have hw : V.card = (((b*g-F.card:ℕ):ℤ)-z).toNat := orderInterval_card _ (by omega)
  have he : X = U ∪ (V ∪ F) := union_assoc _ _ _
  rw [he,card_union_of_disjoint (ho.symm.mono_left hi),card_union_of_disjoint (hfree.mono_left hv),
    union_inter_distrib_right,inter_eq_left.mpr hi,disjoint_iff_inter_eq_empty.mp ho,union_empty,
    hu,hw,Nat.mul_add]
  omega

end Window.Pairs
