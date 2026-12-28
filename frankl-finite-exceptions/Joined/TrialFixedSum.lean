module

public import Joined.TrialAggregatePair

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

noncomputable def trialFixedContrast {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A C : Finset α) (B D : Finset β)
    (c : α → ℝ) (d : β → ℝ) (P : ℝ) (z : ℤ) (p o : TrialOrders α β) : ℝ :=
  let s := (A.card : ℤ)+C.card+z
  let t := (B.card : ℤ)+D.card-z
  let X := trialRead A B true s t (p*o) 0
  let Y := trialRead C D false s t (p*o) z
  trialPartScore c d P X.1 X.2 - trialPartScore c d P Y.1 Y.2

noncomputable def trialAggregateScore {α β : Type*} [Fintype α] [Fintype β]
    (c : α → ℝ) (d : β → ℝ) (P : ℝ) (s t : ℤ) (p : TrialOrders α β) : ℝ :=
  trialPartScore c d P ((trialFront α s).map p.1.toEmbedding)
    ((trialFront β t).map p.2.toEmbedding)

theorem trial_fixed_sum {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A C : Finset α) (B D : Finset β)
    (c : α → ℝ) (d : β → ℝ) (P : ℝ) (z : ℤ) (p o : TrialOrders α β) :
    let s := (A.card : ℤ)+C.card+z
    let t := (B.card : ℤ)+D.card-z
    let X := trialRead A B true s t (p*o) 0
    let Y := trialRead C D false s t (p*o) z
    TrialReadFits A B 0 0 s t → o ∈ trialOrdersAt α β s t →
      trialPartScore c d P X.1 X.2 + trialPartScore c d P Y.1 Y.2 =
        trialAggregateScore c d P s t p := by
  intro s t X Y hfit ho
  obtain ⟨_,ha,hs,_,hb,ht⟩ := hfit
  obtain ⟨hp,hq⟩ := (trial_order_preserves s t).2 p o ho
  have h₁ : (A.card : ℤ)+(C.card+z) = s := by unfold s; ring
  have h₂ : (B.card : ℤ)+(D.card-z) = t := by unfold t; ring
  obtain ⟨_,_,hxy,hac⟩ := trial_front_back α s A.card (C.card+z)
    (by omega) (by omega) (by omega) (by omega) hs
  obtain ⟨_,_,huv,hbd⟩ := trial_front_back β t B.card (D.card-z)
    (by omega) (by omega) (by omega) (by omega) ht
  change (trialFront α s).map (p*o).1.toEmbedding = _ at hp
  change (trialFront β t).map (p*o).2.toEmbedding = _ at hq
  nth_rw 1 [← hac h₁] at hp
  rw [map_union] at hp
  nth_rw 1 [← hbd h₂] at hq
  rw [map_union] at hq
  simp only [X,Y,trialRead,trialSegment,↓reduceIte,Bool.false_eq_true,
    add_zero,sub_zero,trialAggregateScore,trialPartScore]
  rw [← hp,← hq,sum_union ((disjoint_map _).mpr (hxy h₁.le)),
    sum_union ((disjoint_map _).mpr (huv h₂.le))]
  ring

end Window.Pairs
