module

public import Joined.TrialRankWeight

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

noncomputable def trialPotential {α β : Type*} (c : α → ℝ) (d : β → ℝ)
    (P : ℝ) (F : ℝ → ℝ → ℝ) (z : ℤ) (X Y : Finset α) (U V : Finset β) : ℝ :=
  let x := trialPartScore c d P X U
  let y := trialPartScore c d P Y V
  P * F (x-y) (z/P-x-y)

theorem trial_rank_difference {α β : Type*} (c : α → ℝ) (d : β → ℝ)
    (P : ℝ) (F : ℝ → ℝ → ℝ) (z : ℤ) (X Y : Finset α) (U V : Finset β) :
    trialPotential c d P F z X Y U V - trialPotential c d P F (z-1) X Y U V =
      trialRankWeight c d P F z X Y U V := by
  simp only [trialPotential,trialRankWeight,Int.cast_sub,Int.cast_one,mul_sub]
  congr 3
  ring

end Window.Pairs
