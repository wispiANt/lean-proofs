module

public import Joined.TripleProductLine
public import Joined.TripleSignedExchange
public import Joined.TripleSplitSum

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem triple_group_factor (p₁ p₂ : ℝ≥0) (a N H : ℝ)
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A C : Finset α) (B D : Finset β)
    (c : α → ℝ) (d : β → ℝ) (P : ℝ) (z i : ℤ) (p o : TrialOrders α β) :
    let s := (A.card : ℤ)+C.card+z
    let t := (B.card : ℤ)+D.card-z
    let x := trialAggregateScore c d P s t p
    TrialReadFits A B i i s t → o ∈ trialOrdersAt α β s t →
    tripleSplitWeight A C B D c d P (tripleProductWeight p₁ p₂ (N*H) (a-1,1) (-1,1)) z p o i =
      H * Real.exp (-((p₂:ℝ)*x^2)/2) *
      tripleSplitWeight A C B D c d P (tripleProductWeight p₁ 0 N (a-1,0) (-1,0)) z p o i := by
  intro s t x hfit ho
  have he := triple_split_sum A C B D c d P z i p o hfit ho
  unfold x
  rw [← he]
  simp only [tripleSplitWeight,tripleProductWeight,Nat.cast_ofNat,NNReal.coe_zero,zero_mul,
    add_zero,mul_one]
  rw [neg_add,add_div,Real.exp_add]
  ring

end Window.Pairs
