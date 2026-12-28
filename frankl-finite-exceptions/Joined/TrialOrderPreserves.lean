module

public import Joined.TrialFrontBack

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

abbrev TrialOrders (α β : Type*) := Equiv.Perm α × Equiv.Perm β

noncomputable def trialOrdersAt (α β : Type*) [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (s t : ℤ) : Finset (TrialOrders α β) :=
  univ.filter fun p => (trialFront α s).map p.1.toEmbedding = trialFront α s ∧
    (trialFront β t).map p.2.toEmbedding = trialFront β t

theorem trial_order_preserves {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (s t : ℤ) :
    (trialOrdersAt α β s t).Nonempty ∧ ∀ (p : TrialOrders α β) (o : TrialOrders α β),
    o ∈ trialOrdersAt α β s t →
      (trialFront α s).map (p.1 * o.1).toEmbedding = (trialFront α s).map p.1.toEmbedding ∧
      (trialFront β t).map (p.2 * o.2).toEmbedding = (trialFront β t).map p.2.toEmbedding := by
  constructor
  · refine ⟨(1,1),mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    constructor <;> ext x <;> simp <;> rfl
  · intro p o ho
    obtain ⟨h₁,h₂⟩ := (mem_filter.mp ho).2
    change ((trialFront α s).map (o.1.toEmbedding.trans p.1.toEmbedding) = _) ∧
      ((trialFront β t).map (o.2.toEmbedding.trans p.2.toEmbedding) = _)
    rw [← map_map,← map_map,h₁,h₂]
    exact ⟨rfl,rfl⟩

end Window.Pairs
