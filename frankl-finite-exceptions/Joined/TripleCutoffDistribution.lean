module

public import Joined.TrialOrderPreserves
public import Joined.TrialReadLaw

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem triple_cutoff_distribution {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A : Finset α) (B : Finset β)
    (l h s t : ℤ) (hl : l ≤ 0) (hh : 0 ≤ h) (hfit : TrialReadFits A B l h s t)
    (f : ℤ → Finset α → Finset β → Bool) (hf : TrialRankTest l h A B f) :
    ∃ μ : ℤ → ℝ, (∀ i, 0 ≤ μ i) ∧ (∑ i ∈ Icc l h, μ i) = 1 ∧
      (∀ i ∈ Icc l h, (∑ j ∈ Icc l h, μ j * (if i ≤ j then 1 else 0)) =
        trialAtRank A B i (fun X U => if f i X U then 1 else 0)) ∧
      ∀ ψ : ℤ → ℝ, (∑ i ∈ Icc l h, μ i * ψ i) = trialCutoffAverage A B l h f ψ := by
  choose X hx hr using trial_read_cutoff A B true l h s t (hl.trans hh) hfit f hf
  let μ (i : ℤ) := 𝔼 o : TrialOrders α β, if X o = i then (1:ℝ) else 0
  have he (ψ : ℤ → ℝ) : (∑ i ∈ Icc l h, μ i * ψ i) = 𝔼 o, ψ (X o) := by
    simp only [μ,expect_mul,← expect_sum_comm]
    apply expect_congr rfl
    intro o _
    simp [ite_mul,hx o]
  refine ⟨μ,fun i => expect_nonneg fun o _ => by split <;> norm_num,?_,?_,?_⟩
  · simpa only [mul_one,expect_const univ_nonempty] using he (fun _ => 1)
  · intro i hi
    refine (he (fun j => if i ≤ j then 1 else 0)).trans ?_
    rw [← trial_read_marginal A B true l h s t hfit i hi]
    simp only [fun o => hr o i hi]
  · intro ψ
    exact (he ψ).trans (trial_read_law A B true l h s t hl hh hfit f X hx ψ hr)

end Window.Pairs
