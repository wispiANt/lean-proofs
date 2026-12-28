module

public import Joined.NodeOrder

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_shift_many {n : ℕ} (D : Family n) (hD : Shifted D) (X Y : Row n)
    (hc : X.card = Y.card) (h : ∀ x ∈ X \ Y, ∀ y ∈ Y \ X, x < y)
    (hx : X ∈ D) : Y ∈ D := by
  by_cases hs : X ⊆ Y
  · rwa [← eq_of_subset_of_card_le hs hc.ge]
  obtain ⟨x,hx'⟩ := sdiff_nonempty.mpr hs
  have hn : ¬ Y ⊆ X := fun h => hs (eq_of_subset_of_card_le h hc.le).symm.subset
  obtain ⟨y,hy⟩ := sdiff_nonempty.mpr hn
  have hu := (mem_sdiff.mp hx').1
  have hv := (mem_sdiff.mp hy).2
  have hnew := hD X x y hx hu hv (h x hx' y hy)
  apply node_shift_many D hD (rightShift X x y) Y _ _ hnew
  · rw [rightShift,card_insert_of_notMem (fun h => hv (mem_erase.mp h).2),card_erase_of_mem hu]
    have := card_pos.mpr ⟨x,hu⟩
    omega
  · intro a ha b hb
    exact h a (by grind [rightShift]) b (by grind [rightShift])
termination_by (X \ Y).card
decreasing_by
  apply card_lt_card
  rw [ssubset_iff_of_subset (by grind [rightShift])]
  exact ⟨x,hx',by grind [rightShift]⟩

end Window.Pairs
