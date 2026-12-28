module

public import Joined.TrialPairEndpoint
public import Joined.TrialPrivateCutoff

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem trial_private_pair_cutoffs {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (l h : ℤ) (hlh : l ≤ h)
    (A C : Finset α) (B D : Finset β) (hac : Disjoint A C) (hbd : Disjoint B D)
    (f g : ℤ → Finset α → Finset β → Bool)
    (hfit : ∀ i ∈ Icc l h, TrialFits A B i) (hfit' : ∀ j ∈ Icc l h, TrialFits C D j)
    (hf : TrialRankTest l h A B f) (hg : TrialRankTest l h C D g) :
    ∃ T U : TrialPairOrders A C B D → ℤ,
      (∀ o, T o ∈ Icc l h) ∧ (∀ o, U o ∈ Icc l h) ∧
      ∀ i ∈ Icc l h, ∀ j ∈ Icc l h, ∀ (F G : Bool → ℝ)
        (W : Finset α → Finset α → Finset β → Finset β → ℝ),
      (𝔼 o : TrialPairOrders A C B D,
        F (decide (i ≤ T o)) * G (decide (j ≤ U o)) *
          W (A.map o.1.toEmbedding) (C.map o.1.toEmbedding)
            (B.map o.2.1.toEmbedding) (D.map o.2.1.toEmbedding)) =
      𝔼 X ∈ powersetCard A.card (univ : Finset α), 𝔼 Y ∈ powersetCard C.card (univ \ X),
        𝔼 V ∈ powersetCard B.card (univ : Finset β), 𝔼 Z ∈ powersetCard D.card (univ \ V),
          trialContinue i (fun x y => F (f i x y)) X V *
            trialContinue j (fun x y => G (g j x y)) Y Z * W X Y V Z := by
  have h₁ (o : TrialPairOrders A C B D) :=
    trial_private_cutoff l h hlh A B f hfit hf o.1 o.2.1 o.2.2.1
  have h₂ (o : TrialPairOrders A C B D) :=
    trial_private_cutoff l h hlh C D g hfit' hg o.1 o.2.1 o.2.2.2
  choose T ht hT using h₁
  choose U hu hU using h₂
  refine ⟨T,U,ht,hu,?_⟩
  intro i hi j hj F G W
  refine Eq.trans ?_ (trial_pair_endpoint A C B D hac hbd i j (hfit i hi) (hfit' j hj)
    (fun x y => F (f i x y)) (fun x y => G (g j x y)) W)
  refine expect_congr rfl fun o _ => ?_
  rw [← Bool.eq_iff_iff.mpr ((hT o i hi).trans (decide_eq_true_iff.symm)),
    ← Bool.eq_iff_iff.mpr ((hU o j hj).trans (decide_eq_true_iff.symm))]

end Window.Pairs
