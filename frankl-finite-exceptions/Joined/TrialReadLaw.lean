module

public import Joined.TrialReadMarginal

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

noncomputable def trialCutoffAverage {α β : Type*} [Fintype α] [Fintype β]
    (A : Finset α) (B : Finset β) (l h : ℤ) (f : ℤ → Finset α → Finset β → Bool)
    (ψ : ℤ → ℝ) : ℝ :=
  ψ 0 + ∑ i ∈ Ioc l h,
    trialAtRank A B i (fun x y => (if f i x y then (1 : ℝ) else 0) - baseline i) *
      (ψ i - ψ (i-1))

theorem trial_read_law {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A : Finset α) (B : Finset β)
    (front : Bool) (l h s t : ℤ) (hl : l ≤ 0) (hh : 0 ≤ h) (hfit : TrialReadFits A B l h s t)
    (f : ℤ → Finset α → Finset β → Bool) (X : Equiv.Perm α × Equiv.Perm β → ℤ)
    (hx : ∀ p, X p ∈ Icc l h) (ψ : ℤ → ℝ) :
    let R := trialRead A B front s t
    (∀ p, ∀ i ∈ Icc l h, f i (R p i).1 (R p i).2 = true ↔ i ≤ X p) →
    (𝔼 p, ψ (X p)) = trialCutoffAverage A B l h f ψ := by
  intro R he
  unfold trialCutoffAverage
  rw [add_comm,← sub_eq_iff_eq_add]
  have heq : (𝔼 p, ψ (X p)) - ψ 0 =
      𝔼 p, ∑ i ∈ Ioc l h, cutoffDifference (X p) i * (ψ i-ψ (i-1)) := by
    calc
      _ = 𝔼 p, (ψ (X p) - ψ 0) := by rw [expect_sub_distrib,expect_const univ_nonempty]
      _ = _ := expect_congr rfl fun p _ =>
        trial_window_weight_telescope l h _ hl hh (mem_Icc.mp (hx p)).1 (mem_Icc.mp (hx p)).2 ψ
  rw [heq,expect_sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i ∈ Icc l h := mem_Icc.mpr ⟨(mem_Ioc.mp hi).1.le,(mem_Ioc.mp hi).2⟩
  rw [← expect_mul,← trial_read_marginal A B front l h s t hfit i hi']
  refine congrArg (· * (ψ i - ψ (i-1))) (expect_congr rfl fun p _ => ?_)
  simp only [cutoffDifference,← he p i hi',R]

end Window.Pairs
