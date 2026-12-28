module

public import Joined.Tree.EmbeddedBadPool

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_embedded_cost {m N n : ℕ} (σ : Fin m ↪ Fin n) (τ : Fin N ↪ Fin n)
    (X Y : RowPair m N) :
    (embedParts σ τ X \ embedParts σ τ Y).card ≤ rowRepairCost X Y := by
  have h : (X.1.map σ ∪ X.2.map τ) \ (Y.1.map σ ∪ Y.2.map τ) ⊆
      (X.1 \ Y.1).map σ ∪ (X.2 \ Y.2).map τ := by
    rw [Finset.map_sdiff,Finset.map_sdiff]
    grind
  refine (card_le_card h).trans ((card_union_le _ _).trans_eq ?_)
  rw [card_map,card_map]
  rfl

end Window.Pairs
