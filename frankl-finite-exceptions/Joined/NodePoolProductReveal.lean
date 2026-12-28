module

public import Joined.NodePoolReveal
public import Joined.Tree.PoolConditioning

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_pool_product_reveal {m N k l a b : ℕ} (hk : k ≤ a) (hl : l ≤ b)
    (hm : a ≤ m) (hn : b ≤ N) (f : RowPair m N → RowPair m N → ℝ) :
    (𝔼 U ∈ productSlice m N a b, 𝔼 X ∈ U.1.powersetCard k ×ˢ U.2.powersetCard l, f U X) =
      𝔼 X ∈ productSlice m N k l, 𝔼 Y ∈ (univ \ X.1).powersetCard (a-k) ×ˢ
        (univ \ X.2).powersetCard (b-l), f (X.1 ∪ Y.1,X.2 ∪ Y.2) X := by
  simp only [productSlice,slice,expect_product]
  have h₁ := node_pool_reveal (univ : Row m) k a hk (by simpa using hm)
  have h₂ := node_pool_reveal (univ : Row N) l b hl (by simpa using hn)
  calc
    _ = 𝔼 U ∈ (univ : Row m).powersetCard a, 𝔼 X ∈ U.powersetCard k,
          𝔼 V ∈ (univ : Row N).powersetCard b, 𝔼 Z ∈ V.powersetCard l, f (U,V) (X,Z) :=
      expect_congr rfl fun U _ => expect_comm ..
    _ = _ := by
      rw [h₁ (fun U X => 𝔼 V ∈ (univ : Row N).powersetCard b, 𝔼 Z ∈ V.powersetCard l, f (U,V) (X,Z))]
      refine expect_congr rfl fun X _ => ?_
      rw [expect_comm (s := (univ : Row N).powersetCard l)]
      exact expect_congr rfl fun Y _ => h₂ (fun V Z => f (X ∪ Y,V) (X,Z))

end Window.Pairs
