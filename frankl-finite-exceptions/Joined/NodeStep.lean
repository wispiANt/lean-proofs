module

public import Joined.NodeTrialTest

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

def nodeStep (k : ℕ) (i : ℤ) : ℝ :=
  |(i.natAbs:ℝ)^k - ((i-1).natAbs:ℝ)^k|

theorem node_step (i : ℤ) :
    nodeStep 16 i ^ 2 ≤ nodeStep 32 i ∧
    (i.natAbs:ℝ)^16 - ((i-1).natAbs:ℝ)^16 =
      if i ≤ 0 then -nodeStep 16 i else nodeStep 16 i := by
  unfold nodeStep
  constructor
  · rw [sq_abs,show 32 = 16*2 by rfl,pow_mul,pow_mul]
    let a := (i.natAbs:ℝ)^16
    let b := ((i-1).natAbs:ℝ)^16
    change (a-b)^2 ≤ |a^2-b^2|
    have ha : 0 ≤ a := by unfold a; positivity
    have hb : 0 ≤ b := by unfold b; positivity
    rcases le_total a b with h|h
    · exact le_trans (by nlinarith : (a-b)^2 ≤ -(a^2-b^2)) (neg_le_abs _)
    · exact le_trans (by nlinarith : (a-b)^2 ≤ a^2-b^2) (le_abs_self _)
  · split
    · rw [abs_of_nonpos (sub_nonpos.mpr (by gcongr; omega)),neg_neg]
    · rw [abs_of_nonneg (sub_nonneg.mpr (by gcongr; omega))]

end Window.Pairs
