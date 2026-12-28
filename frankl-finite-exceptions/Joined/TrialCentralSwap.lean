module

public import Joined.TrialSignedEndpoint

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem trial_central_swap {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A C : Finset α) (B D : Finset β)
    (hac : Disjoint A C) (hbd : Disjoint B D)
    (f g : Finset α → Finset β → ℝ) (W : Finset α → Finset α → Finset β → Finset β → ℝ) :
    trialCentral A C B D f g W = trialCentral C A D B g f (fun Y X V U => W X Y U V) ∧
    (𝔼 o, trialCentralWeight A C B D (fun X Y U V => f X U * g Y V * W X Y U V) o) =
      trialCentral A C B D f g W := by
  have e := trial_disjoint_product_order A C B D hac hbd
    (fun X Y U V => f X U * g Y V * W X Y U V)
  unfold trialCentral LastTools.smean
  rw [← e]
  constructor
  · rw [← trial_disjoint_product_order C A D B hac.symm hbd.symm
      (fun Y X V U => g Y V * f X U * W X Y U V)]
    exact expect_congr rfl fun π _ => expect_congr rfl fun τ _ => by ring
  · rw [← univ_product_univ,expect_product]
    refine expect_congr rfl fun π _ => ?_
    rw [← univ_product_univ,expect_product]
    simp only [trialCentralWeight,expect_const univ_nonempty]

end Window.Pairs
