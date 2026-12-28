module

public import Joined.NodeOrder

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_root_residual {n a b K z : ℕ} (I F H X Y : Row n) (c : Fin n → ℝ)
    (h₀ : ℝ) (hzero : ∑ i, c i = 0)
    (hd : Disjoint X Y) (hmiss : univ \ (X ∪ Y ∪ F) = H)
    (hcount : ((X ∪ F) ∩ I).card + ((Y ∪ F) ∩ I).card = (a+b)*K+z) :
    nodeResidual I c K a h₀ (X ∪ F) + nodeResidual I c K b h₀ (Y ∪ F) =
      (∑ x ∈ F, c x) - (∑ x ∈ H, c x) - z + ((a+b:ℕ):ℝ)*h₀ := by
  have hu : X ∪ F ∪ (Y ∪ F) = X ∪ Y ∪ F := by ext;simp
  have hi : (X ∪ F) ∩ (Y ∪ F) = F := by
    ext x
    simp only [mem_inter,mem_union]
    have h : x ∈ X → x ∈ Y → False := fun hx hy => disjoint_left.mp hd hx hy
    tauto
  have hs : (∑ x ∈ X ∪ F ∪ (Y ∪ F), c x) + (∑ x ∈ (X ∪ F) ∩ (Y ∪ F), c x) =
      (∑ x ∈ X ∪ F, c x) + (∑ x ∈ Y ∪ F, c x) := sum_union_inter
  rw [hu,hi] at hs
  have hz : ∑ x ∈ H, c x = 0 - ∑ x ∈ X ∪ Y ∪ F, c x := by
    rw [← hmiss,sum_sdiff_eq_sub (subset_univ _),hzero]
  have hc : (((X ∪ F) ∩ I).card:ℝ) + ((Y ∪ F) ∩ I).card = ((a+b:ℕ):ℝ)*K+z := by
    exact_mod_cast hcount
  unfold nodeResidual
  push_cast at hc ⊢
  linarith

end Window.Pairs
