module

public import Joined.TrialCentralSwap
public import Joined.TrialClippedPartition
public import Joined.TrialPrivateTargets
public import Joined.TrialSignedEndpoint

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

noncomputable def trialCentralPrimitive {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A C : Finset α) (B D : Finset β)
    (l h : ℤ) (f g : ℤ → Finset α → Finset β → Bool)
    (c : α → ℝ) (d : β → ℝ) (P : ℝ) (F : ℝ → ℝ → ℝ) :=
  let W := trialRankWeight c d P F
  trialCentral A C B D (fun _ _ => 1) (fun _ _ => 1) (trialPotential c d P F 0) +
    ((∑ i ∈ Ioc l h, trialCentral A C B D (trialPrior f i) (fun _ _ => 1) (W i)) +
     (∑ j ∈ Ioc l h, trialCentral A C B D (fun _ _ => 1) (trialPrior g j) (W j)) +
     (∑ i ∈ Ioc l h, ∑ j ∈ Ioc l h, trialCentral A C B D (trialPrior f i) (trialPrior g j)
       (fun x y u v => W (i+j) x y u v - W (i+j-1) x y u v)))

theorem trial_central_primitive {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A C : Finset α) (B D : Finset β)
    (hac : Disjoint A C) (hbd : Disjoint B D)
    (l h : ℤ) (hl : l ≤ 0) (hh : 0 ≤ h) (f g : ℤ → Finset α → Finset β → Bool)
    (T U : TrialPairOrders A C B D → ℤ) (ht : ∀ o, T o ∈ Icc l h) (hu : ∀ o, U o ∈ Icc l h)
    (c : α → ℝ) (d : β → ℝ) (P : ℝ) (F : ℝ → ℝ → ℝ) :
      let φ (o : TrialPairOrders A C B D) (z : ℤ) :=
        trialCentralWeight A C B D (trialPotential c d P F z) o
      let step (o) (i : ℤ) := φ o i - φ o (i-1)
      let W := trialRankWeight c d P F
      (∀ i ∈ Icc l h, (𝔼 o, cutoffDifference (T o) i * step o i) =
        trialCentral A C B D (trialPrior f i) (fun _ _ => 1) (W i)) →
      (∀ j ∈ Icc l h, (𝔼 o, cutoffDifference (U o) j * step o j) =
        trialCentral A C B D (fun _ _ => 1) (trialPrior g j) (W j)) →
      (∀ i ∈ Icc l h, ∀ j ∈ Icc l h,
        (𝔼 o, cutoffDifference (T o) i * cutoffDifference (U o) j *
          (step o (i+j) - step o (i+j-1))) =
          trialCentral A C B D (trialPrior f i) (trialPrior g j)
            (fun x y u v => W (i+j) x y u v - W (i+j-1) x y u v)) →
      trialCentralPrimitive A C B D l h f g c d P F = 𝔼 o, φ o (T o + U o) := by
  intro φ step W hx hy hxy
  have e := (trial_central_swap A C B D hac hbd (fun _ _ => 1) (fun _ _ => 1)
    (trialPotential c d P F 0)).2
  simp only [one_mul] at e
  unfold trialCentralPrimitive
  dsimp only
  rw [← e,add_comm,← eq_sub_iff_add_eq,← expect_sub_distrib]
  refine Eq.trans ?_ (trial_terminal_private_sum univ (Ioc l h) (Ioc l h) T U φ
    (fun o _ => clipped_support hl hh (ht o)) (fun o _ => clipped_support hl hh (hu o)))
  have hc (i) (hi : i ∈ Ioc l h) : i ∈ Icc l h :=
    mem_Icc.mpr ⟨(mem_Ioc.mp hi).1.le,(mem_Ioc.mp hi).2⟩
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · exact sum_congr rfl fun i hi => (hx i (hc i hi)).symm
  · exact sum_congr rfl fun j hj => (hy j (hc j hj)).symm
  · exact sum_congr rfl fun i hi => sum_congr rfl fun j hj =>
      (hxy i (hc i hi) j (hc j hj)).symm

end Window.Pairs
