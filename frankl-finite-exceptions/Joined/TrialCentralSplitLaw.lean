module

public import Joined.TrialFixedSum
public import Joined.TrialReorderAggregate
public import Joined.TrialSignedEndpoint

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem trial_central_split_law {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A C : Finset α) (B D : Finset β)
    (hac : Disjoint A C) (hbd : Disjoint B D)
    (W : Finset α → Finset α → Finset β → Finset β → ℝ) :
    let s := (A.card : ℤ)+C.card
    let t := (B.card : ℤ)+D.card
    (𝔼 o, trialCentralWeight A C B D W o) =
      (𝔼 p : TrialOrders α β, 𝔼 o ∈ trialOrdersAt α β s t,
        let X := trialRead A B true s t (p*o) 0
        let Y := trialRead C D false s t (p*o) 0
        W X.1 Y.1 X.2 Y.2) := by
  intro s t
  have hs : s ≤ Fintype.card α := by
    have h := card_le_univ (A ∪ C)
    rw [card_union_of_disjoint hac] at h
    unfold s
    omega
  have ht : t ≤ Fintype.card β := by
    have h := card_le_univ (B ∪ D)
    rw [card_union_of_disjoint hbd] at h
    unfold t
    omega
  obtain ⟨ha,hc,hxy,_⟩ := trial_front_back α s A.card C.card (by omega)
    (by unfold s; omega) (by omega) (by unfold s; omega) hs
  obtain ⟨hb,hd,huv,_⟩ := trial_front_back β t B.card D.card (by omega)
    (by unfold t; omega) (by omega) (by unfold t; omega) ht
  let X := trialFront α A.card
  let Y := trialBack α s C.card
  let U := trialFront β B.card
  let V := trialBack β t D.card
  have hr := trial_reorder_aggregate _ (trial_order_preserves (α := α) (β := β) s t).1
    Prod.fst Prod.snd (fun π τ => W (X.map π.toEmbedding) (Y.map π.toEmbedding)
      (U.map τ.toEmbedding) (V.map τ.toEmbedding))
  rw [trial_disjoint_product_order X Y U V (hxy le_rfl) (huv le_rfl) W,
    show X.card = A.card by dsimp [X,Y,U,V]; omega,show Y.card = C.card by dsimp [X,Y,U,V]; omega,
    show U.card = B.card by dsimp [X,Y,U,V]; omega,show V.card = D.card by dsimp [X,Y,U,V]; omega,
    ← trial_disjoint_product_order A C B D hac hbd W] at hr
  refine Eq.trans ?_ (hr.symm.trans ?_)
  · rw [← univ_product_univ,expect_product]
    refine expect_congr rfl fun π _ => ?_
    rw [← univ_product_univ,expect_product]
    simp only [trialCentralWeight,expect_const univ_nonempty]
  · simp only [trialRead,trialSegment,add_zero,sub_zero,Bool.false_eq_true,↓reduceIte]
    rfl

end Window.Pairs
