module

public import Joined.NodeLeafPools

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_prefix {s N a : ℕ} (label : Fin s ↪ Fin N) (ha : a ≤ s) :
    ∃ T : Row N, T ⊆ univ.map label ∧ T.card = a ∧
      T = (univ.filter fun j : Fin s => j.val < T.card).map label := by
  let e := Fin.castLEEmb ha
  have he : univ.map e = (univ.filter fun j : Fin s => j.val < a) := by
    ext i
    simp only [mem_map,mem_univ,true_and,mem_filter]
    constructor
    · rintro ⟨j,rfl⟩; exact j.isLt
    · intro hi; exact ⟨⟨i.val,hi⟩,Fin.ext rfl⟩
  refine ⟨(univ.map e).map label,map_subset_map.mpr (subset_univ _),by simp,?_⟩
  simp only [card_map,card_univ,Fintype.card_fin,← he]

end Window.Pairs
