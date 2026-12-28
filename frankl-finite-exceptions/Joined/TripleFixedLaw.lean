module

public import Joined.TrialFilteredBlocks
public import Joined.TrialFixedSum
public import Joined.TripleProductLine
public import Joined.TripleSignedExchange

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem triple_fixed_law {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A C : Finset α) (B D : Finset β)
    (c : α → ℝ) (d : β → ℝ) (P : ℝ) (z : ℤ) (p : TrialOrders α β) (q : ℝ≥0) (H a : ℝ) :
    let s := (A.card : ℤ)+C.card+z
    let t := (B.card : ℤ)+D.card-z
    let R := (trialFront α s).map p.1.toEmbedding
    let T := (trialFront β t).map p.2.toEmbedding
    TrialReadFits A B 0 0 s t →
    (𝔼 o ∈ trialOrdersAt α β s t, tripleSplitWeight A C B D c d P (tripleProductWeight q 0 H (a-1,0) (-1,0)) z p o 0) =
      (𝔼 X ∈ R.powersetCard A.card, 𝔼 U ∈ T.powersetCard B.card,
        tripleProductWeight q 0 H (1,0) (-1,0) (a * trialPartScore c d P X U) (trialPartScore c d P R T)) := by
  intro s t R T hfit
  have ha : (A.card : ℤ) ≤ s := by simpa using hfit.2.1
  have hb : (B.card : ℤ) ≤ t := by simpa using hfit.2.2.2.2.1
  have h := trial_filtered_blocks s t p (trialFront α A.card) (trialFront β B.card)
    (trialFront_mono ha) (trialFront_mono hb)
    (fun X U => tripleProductWeight q 0 H (1,0) (-1,0) (a * trialPartScore c d P X U) (trialPartScore c d P R T))
  have hA : (trialFront α A.card).card = A.card := by
    have := trialFront_size α (show (0:ℤ) ≤ A.card by omega) (ha.trans hfit.2.2.1)
    omega
  have hB : (trialFront β B.card).card = B.card := by
    have := trialFront_size β (show (0:ℤ) ≤ B.card by omega) (hb.trans hfit.2.2.2.2.2)
    omega
  rw [hA,hB] at h
  refine Eq.trans ?_ h
  refine expect_congr rfl fun o ho => ?_
  have he := trial_fixed_sum A C B D c d P z p o hfit ho
  change _ + _ = trialPartScore c d P R T at he
  rw [← he]
  simp only [tripleSplitWeight,tripleProductWeight,trialRead,trialSegment,↓reduceIte,Bool.false_eq_true,
    add_zero,sub_zero,s,t]
  congr 2
  ring

end Window.Pairs
