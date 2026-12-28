module

public import Joined.NodeAllocation

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

open scoped Pointwise in
theorem node_slot_image {N n : ℕ} (ψ : Fin N ↪ Fin n) (ρ : Equiv.Perm (Fin N))
    (A B : Row N) :
    let R (Q : Row N) := (ρ • Q).map ψ
    (R A).card = A.card ∧ R (A ∪ B) = R A ∪ R B ∧
      (Disjoint A B → Disjoint (R A) (R B)) ∧ R A ⊆ univ.map ψ := by
  intro R
  refine ⟨by unfold R;rw [card_map,card_smul_finset],?_,?_,map_subset_map.mpr (subset_univ _)⟩
  · simp only [R,← image_smul,image_union,map_union]
  · intro hd
    simp only [R,disjoint_map,← image_smul]
    refine disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,hij⟩ := mem_image.mp hy
    exact disjoint_left.mp hd hi (ρ.injective hij ▸ hj)

end Window.Pairs
