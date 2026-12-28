module

public import Joined.TrialPairSymmetry
public import Joined.TrialSplitDisjoint
public import Joined.TripleProductLine

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem triple_sized_swap (p₁ p₂ : ℝ≥0) (N : ℝ) (u v : ℝ × ℝ)
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (a b k m : ℕ) (f g : Finset α → Finset β → ℝ)
    (c : α → ℝ) (d : β → ℝ) (P : ℝ) :
    let W := fun u v X Y U V => tripleProductWeight p₁ p₂ N u v (trialPartScore c d P X U) (trialPartScore c d P Y V)
    trialSized a b k m f g (W u v) = trialSized b a m k g f (W v u) := by
  intro W
  unfold trialSized LastTools.smean
  refine (trial_pair_order_symmetry a b k m (fun X Y U V => f X U * g Y V * W u v X Y U V)).1.trans ?_
  refine expect_congr rfl fun Y _ => expect_congr rfl fun X _ =>
    expect_congr rfl fun V _ => expect_congr rfl fun U _ => ?_
  simp only [W,tripleProductWeight,add_comm,mul_comm,mul_left_comm,mul_assoc]

end Window.Pairs
