module

public import Joined.TrialPairSymmetry
public import Joined.TrialPathCost

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem trial_parts_exchange {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (a b k m : ℕ) (c : α → ℝ) (d : β → ℝ)
    (P : ℝ) (weight : ℝ → ℝ → ℝ) (base u w : ℝ × ℝ) (mixed : Bool)
    (f g : Finset α → Finset β → ℝ) :
    trialSized a b k m f g (trialPathWeight c d P weight base u w mixed) =
      trialSized k m a b (fun V Y => f Y V) (fun V Y => g Y V)
        (trialPathWeight d c P weight base u w mixed) := by
  refine (trial_pair_order_symmetry a b k m (fun X Y U V =>
    f X U * g Y V * trialPathWeight c d P weight base u w mixed X Y U V)).2.trans ?_
  unfold trialSized LastTools.smean
  refine expect_congr rfl fun U _ => expect_congr rfl fun V _ =>
    expect_congr rfl fun X _ => expect_congr rfl fun Y _ => ?_
  unfold trialPathWeight trialPartScore
  rw [add_comm (∑ x ∈ X, c x), add_comm (∑ y ∈ Y, c y)]

theorem trial_continue_exchange {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (i : ℤ) (f : Finset α → Finset β → ℝ) :
    (fun V Y => trialContinue i f Y V) = trialContinue (-i) (fun V Y => f Y V) := by
  funext V Y
  rcases lt_trichotomy i 0 with hi|hi|hi
  · simp only [trialContinue,not_le.mpr hi,neg_nonneg.mpr hi.le,Int.natAbs_neg,↓reduceIte]
  · subst i
    simp [trialContinue,trialPrivateRowTest]
  · simp only [trialContinue,hi.le,not_le.mpr (neg_neg_of_pos hi),Int.natAbs_neg,↓reduceIte]

end Window.Pairs
