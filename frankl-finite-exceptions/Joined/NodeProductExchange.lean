module

public import Joined.NodeEmbeddedCost
public import Joined.NodeEmbeddedCounts
public import Joined.NodeExchangeBound

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_product_exchange {m N n k l : ℕ}
    (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n) (I : Row n)
    (hin : univ.map σ ⊆ I) (hout : Disjoint (univ.map τ) I)
    (c : Fin n → ℝ) (K : ℕ) (h₀ C : ℝ) (hC : 0 ≤ C) (hc : ∀ x, |c x| ≤ C)
    (X Y : RowPair m N) (hx : X ∈ productSlice m N k l) (hy : Y ∈ productSlice m N k l) :
    |nodeResidual I c K 1 h₀ (embedParts σ τ X) - nodeResidual I c K 1 h₀ (embedParts σ τ Y)| ≤
      2*C*rowRepairCost X Y := by
  have h := node_embedded_counts σ τ I hin hout X hx
  have h' := node_embedded_counts σ τ I hin hout Y hy
  refine (node_exchange_bound I _ _ c K 1 h₀ C hc (h.1.trans h'.1.symm)
    (h.2.trans h'.2.symm)).trans ?_
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (node_embedded_cost σ τ X Y)) (by positivity)

end Window.Pairs
