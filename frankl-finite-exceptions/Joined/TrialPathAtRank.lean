module

public import Joined.TrialPathCost

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem trial_path_weight_at_rank {α β : Type*} (c : α → ℝ) (d : β → ℝ)
    (P : ℝ) (weight : ℝ → ℝ → ℝ) (z : ℤ) (mixed : Bool) (X Y : Finset α) (U V : Finset β) :
    trialPathWeight c d P weight (0,z/P) (1,-1) (-1,-1) mixed X Y U V =
      if mixed then trialRankWeight c d P weight z X Y U V -
        trialRankWeight c d P weight (z-1) X Y U V
      else trialRankWeight c d P weight z X Y U V := by
  let x := trialPartScore c d P X U
  let y := trialPartScore c d P Y V
  have h : x • ((1,-1) : ℝ × ℝ) + (y • ((-1,-1) : ℝ × ℝ) + (0,z/P)) =
      (x-y,(z : ℝ)/P-x-y) := by
    ext <;> simp [smul_eq_mul] <;> ring
  have he : ((z-1 : ℤ) : ℝ)/P-x-y = (z : ℝ)/P-x-y-1/P := by
    push_cast
    ring
  unfold trialPathWeight trialRankWeight
  dsimp only
  rw [h,he]
  simp only [Prod.fst_sub,Prod.snd_sub,sub_zero]
  rfl

end Window.Pairs
