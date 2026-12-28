module

public import Joined.TrialRankSupport

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

noncomputable def trialObserved (active : Bool) (i : ℤ) (pass : Bool) : ℝ :=
  if active then (if pass then 1 else 0) - baseline i else 1

def trialMarked (active : Bool) (i : ℤ) (pass : Bool) : Bool :=
  if active then pass != decide (i ≤ 0) else true

theorem trial_observed_support {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A : Finset α) (B : Finset β)
    (front : Bool) (l h s t : ℤ) (hl : l ≤ 0) (hh : 0 ≤ h) (hfit : TrialReadFits A B l h s t)
    (f : ℤ → Finset α → Finset β → Bool) (X : TrialOrders α β → ℤ)
    (hX : TrialReads A B front l h s t f X)
    (S R : ℝ) (hS : 1 ≤ S) (hR : 1 ≤ R)
    (hm : trialCutoffAverage A B l h f (fun x => (x.natAbs : ℝ)^16) ≤ R^4*S^16)
    (i : ℤ) (hi : i ∈ Icc l h) (active : Bool) (hactive : active = false → i = 0) :
    let q := if i = 0 then 1 else min 1 (R*S^4/(i.natAbs : ℝ)^4)
    (∀ x y, |trialObserved active i (f i x y)| =
      if trialMarked active i (f i x y) then (1 : ℝ) else 0) ∧
    trialAtRank A B i (fun x y => if trialMarked active i (f i x y) then (1 : ℝ) else 0) ≤ q^4 := by
  intro q
  have he (x y) : |trialObserved active i (f i x y)| =
      if trialMarked active i (f i x y) then (1 : ℝ) else 0 := by
    cases active <;> cases f i x y <;> by_cases h : i ≤ 0 <;>
      norm_num [trialObserved,trialMarked,baseline,h]
  refine ⟨he,?_⟩
  simp_rw [← he]
  cases active
  · rw [← trial_read_marginal A B front l h s t hfit i hi]
    apply expect_le univ_nonempty
    intro p _
    simp [trialObserved,q,hactive rfl]
  · exact (trial_rank_support A B front l h s t hl hh hfit f X hX S R hS hR hm i hi).1

end Window.Pairs
