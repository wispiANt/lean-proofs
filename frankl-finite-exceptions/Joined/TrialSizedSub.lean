module

public import Joined.TrialSplitDisjoint

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem trial_sized_sub {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (a b k m : ℕ)
    (f g : Finset α → Finset β → ℝ)
    (W V : Finset α → Finset α → Finset β → Finset β → ℝ) :
    trialSized a b k m f g W - trialSized a b k m f g V =
      trialSized a b k m f g (fun x y u v => W x y u v - V x y u v) := by
  simp only [trialSized,LastTools.smean,mul_sub,expect_sub_distrib]

theorem trial_continue_unit {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] :
    trialContinue 0 (fun (_ : Finset α) (_ : Finset β) => 1) = fun _ _ => 1 := by
  funext X U
  simp [trialContinue,trialPrivateRowTest]

end Window.Pairs
