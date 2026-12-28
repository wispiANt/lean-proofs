module

public import Joined.TrialRankDifference
public import Joined.TrialSignedEndpoint

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem trial_private_targets {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (l h : ℤ) (hl : l ≤ 0) (hh : 0 ≤ h)
    (A C : Finset α) (B D : Finset β) (hac : Disjoint A C) (hbd : Disjoint B D)
    (f g : ℤ → Finset α → Finset β → Bool)
    (hfit : ∀ i ∈ Icc l h, TrialFits A B i) (hfit' : ∀ j ∈ Icc l h, TrialFits C D j)
    (hf : TrialRankTest l h A B f) (hg : TrialRankTest l h C D g) :
    ∃ T U : TrialPairOrders A C B D → ℤ,
      (∀ o, T o ∈ Icc l h) ∧ (∀ o, U o ∈ Icc l h) ∧
      ∀ (c : α → ℝ) (d : β → ℝ) (P : ℝ) (F : ℝ → ℝ → ℝ),
      let φ (o : TrialPairOrders A C B D) (z : ℤ) :=
        trialCentralWeight A C B D (trialPotential c d P F z) o
      let step (o) (i : ℤ) := φ o i - φ o (i-1)
      let W := trialRankWeight c d P F
      (∀ i ∈ Icc l h, (𝔼 o, cutoffDifference (T o) i * step o i) =
        trialCentral A C B D (trialPrior f i) (fun _ _ => 1) (W i)) ∧
      (∀ j ∈ Icc l h, (𝔼 o, cutoffDifference (U o) j * step o j) =
        trialCentral A C B D (fun _ _ => 1) (trialPrior g j) (W j)) ∧
      (∀ i ∈ Icc l h, ∀ j ∈ Icc l h,
        (𝔼 o, cutoffDifference (T o) i * cutoffDifference (U o) j *
          (step o (i+j) - step o (i+j-1))) =
          trialCentral A C B D (trialPrior f i) (trialPrior g j)
            (fun x y u v => W (i+j) x y u v - W (i+j-1) x y u v)) := by
  obtain ⟨T,U,ht,hu,hpair⟩ :=
    trial_private_signed_endpoint l h hl hh A C B D hac hbd f g hfit hfit' hf hg
  refine ⟨T,U,ht,hu,?_⟩
  intro c d P F φ step W
  have he (o) (i) : step o i = trialCentralWeight A C B D (W i) o :=
    trial_rank_difference c d P F i _ _ _ _
  simp_rw [he]
  refine ⟨fun i hi => (hpair (W i)).1 i hi,fun j hj => (hpair (W j)).2.1 j hj,?_⟩
  intro i hi j hj
  exact (hpair (fun x y u v => W (i+j) x y u v - W (i+j-1) x y u v)).2.2 i hi j hj

end Window.Pairs
