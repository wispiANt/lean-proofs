module

public import Joined.TrialConditionalCutoff
public import Joined.TrialPriorMarginal
public import Joined.TrialReadLaw

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem trial_conditional_average {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (l h : ℤ)
    (A : Finset α) (B : Finset β) (f : ℤ → Finset α → Finset β → Bool)
    (hfit : ∀ i ∈ Icc l h, TrialFits A B i) (ψ : ℤ → ℝ) :
    (𝔼 X ∈ (univ : Finset α).powersetCard A.card,
      𝔼 U ∈ (univ : Finset β).powersetCard B.card, trialConditionalCutoff l h f ψ X U) =
      trialCutoffAverage A B l h f ψ := by
  have hA := powersetCard_nonempty.mpr (card_le_card (subset_univ A))
  have hB := powersetCard_nonempty.mpr (card_le_card (subset_univ B))
  simp only [trialConditionalCutoff,trialCutoffAverage,expect_add_distrib,
    expect_const hA,expect_const hB,expect_sum_comm,← expect_mul]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ∈ Icc l h := mem_Icc.mpr ⟨(mem_Ioc.mp hi).1.le,(mem_Ioc.mp hi).2⟩
  unfold trialPrior
  rw [trial_prior_marginal A B i (hfit i hi')]

end Window.Pairs
