module

public import Joined.TrialOrderLaw
public import Joined.TrialSignedEndpoint

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

noncomputable def trialConditionalCutoff {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (l h : ℤ) (f : ℤ → Finset α → Finset β → Bool)
    (ψ : ℤ → ℝ) (X : Finset α) (U : Finset β) :=
  ψ 0 + ∑ i ∈ Ioc l h, trialPrior f i X U * (ψ i - ψ (i-1))

theorem trial_conditional_cutoff {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (l h : ℤ) (hl : l ≤ 0) (hh : 0 ≤ h)
    (A : Finset α) (B : Finset β) (f : ℤ → Finset α → Finset β → Bool)
    (hfit : ∀ i ∈ Icc l h, TrialFits A B i) (hf : TrialRankTest l h A B f)
    (X : Finset α) (U : Finset β) (hX : X.card = A.card) (hU : U.card = B.card) :
    ∃ (π : Equiv.Perm α) (τ : Equiv.Perm β) (T : TrialRowOrders A B → ℤ),
      A.map π.toEmbedding = X ∧ B.map τ.toEmbedding = U ∧
      (∀ o, T o ∈ Icc l h) ∧
      (∀ o, ∀ i ∈ Icc l h, let R := trialRowAt A B π τ o i
        f i R.1 R.2 = true ↔ i ≤ T o) ∧
      ∀ ψ : ℤ → ℝ, trialConditionalCutoff l h f ψ X U = 𝔼 o, ψ (T o) := by
  obtain ⟨π,rfl⟩ := exists_block_permutation A X hX.symm
  obtain ⟨τ,rfl⟩ := exists_block_permutation B U hU.symm
  choose T ht hpass using trial_private_cutoff l h (hl.trans hh) A B f hfit hf π τ
  refine ⟨π,τ,T,rfl,rfl,ht,hpass,?_⟩
  intro ψ
  have he (i : ℤ) (hi : i ∈ Ioc l h) :
      trialPrior f i (A.map π.toEmbedding) (B.map τ.toEmbedding) =
        𝔼 o, cutoffDifference (T o) i := by
    have hi' : i ∈ Icc l h := mem_Icc.mpr ⟨(mem_Ioc.mp hi).1.le,(mem_Ioc.mp hi).2⟩
    unfold trialPrior
    rw [← trial_row_order_law A B π τ i (hfit i hi')]
    refine expect_congr rfl fun o _ => ?_
    simp only [cutoffDifference,hpass o i hi']
  unfold trialConditionalCutoff
  rw [add_comm,← eq_sub_iff_add_eq]
  conv_rhs => rhs; rw [← expect_const (univ_nonempty : (univ : Finset (TrialRowOrders A B)).Nonempty) (ψ 0)]
  rw [← expect_sub_distrib]
  calc
    _ = ∑ i ∈ Ioc l h, 𝔼 o, cutoffDifference (T o) i * (ψ i-ψ (i-1)) := by
      refine sum_congr rfl fun i hi => ?_
      rw [he i hi,expect_mul]
    _ = _ := by
      rw [← expect_sum_comm]
      exact expect_congr rfl fun o _ => (trial_window_weight_telescope l h (T o) hl hh
        (mem_Icc.mp (ht o)).1 (mem_Icc.mp (ht o)).2 ψ).symm

end Window.Pairs
