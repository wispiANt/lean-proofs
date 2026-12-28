module

public import Joined.NodeDesignRanks

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_order_unique {m n : ℕ} (σ τ : Fin m ↪ Fin n) (hs : StrictMono σ)
    (ht : StrictMono τ) (he : univ.map σ = univ.map τ) : σ = τ := by
  have h : (univ.map σ).card = m := by simp
  have hs' := orderEmbOfFin_unique h (fun x => mem_map.mpr ⟨x,mem_univ _,rfl⟩) hs
  have ht' := orderEmbOfFin_unique h (fun x => by rw [he]; exact mem_map.mpr ⟨x,mem_univ _,rfl⟩) ht
  apply Function.Embedding.ext
  intro x
  exact congrFun (hs'.trans ht'.symm) x

end Window.Pairs
