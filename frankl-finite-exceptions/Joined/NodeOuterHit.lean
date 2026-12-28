module

public import Joined.NodeSmallHit

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_outer_hit {m N k l J : ℕ} (H : Finset (RowPair m N)) (U : RowPair m N) :
    poolInteriorMass k l J Hᶜ U ≤
      density (U.1.powersetCard k ×ˢ U.2.powersetCard l) (· ∈ H) := by
  unfold density
  rw [← expect_indicator_eq]
  unfold poolInteriorMass
  apply expect_le_expect
  intro X hx
  obtain ⟨hx,hy⟩ := mem_product.mp hx
  have hX : X ∈ productSlice m N k l := mem_product.mpr
    ⟨mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp hx).2⟩,
     mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp hy).2⟩⟩
  split
  · next h =>
      have hh := h X hX (by simp [rowRepairCost])
      simp at hh
      simp [hh]
  · split <;> norm_num

end Window.Pairs
