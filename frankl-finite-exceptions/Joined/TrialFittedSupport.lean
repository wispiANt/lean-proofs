module

public import Joined.TrialSplitLaws

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem trial_fitted_support {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A : Finset α) (B : Finset β)
    (l h s t : ℤ) (hfit : TrialReadFits A B l h s t) (i : ℤ) (hi : i ∈ Icc l h) :
    TrialFits A B i := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hfit
  rw [mem_Icc] at hi
  unfold TrialFits
  split_ifs <;> simp only [card_sdiff_of_subset (subset_univ _),card_univ] <;> omega

theorem trial_cutoff_nonneg {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A : Finset α) (B : Finset β)
    (l h s t : ℤ) (hl : l ≤ 0) (hh : 0 ≤ h) (hfit : TrialReadFits A B l h s t)
    (f : ℤ → Finset α → Finset β → Bool) (hf : TrialRankTest l h A B f) :
    0 ≤ trialCutoffAverage A B l h f (fun x => (x.natAbs : ℝ)^16) := by
  have hc (p : TrialOrders α β) :=
    trial_read_cutoff A B true l h s t (hl.trans hh) hfit f hf p
  choose X hx hp using hc
  rw [← trial_read_law A B true l h s t hl hh hfit f X hx _ hp]
  exact expect_nonneg fun _ _ => by positivity

end Window.Pairs
