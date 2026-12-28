module

public import Joined.TrialOrderPreserves
public import Joined.TrialPrivateSizes
public import Joined.TrialReadMarginal

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

private theorem block_eq {γ : Type*} [Fintype γ] [DecidableEq γ] (A : Finset γ)
    (π : Equiv.Perm γ) (o : TrialBlockOrders A) (b : Bool) (n : ℕ) :
    trialBlock A π o b n = (trialBlock A 1 o b n).map π.toEmbedding := by
  have he : A.map (1 : Equiv.Perm γ).toEmbedding = A := by ext; simp; rfl
  cases b <;> simp only [trialBlock,↓reduceIte,Bool.false_eq_true,he,
    Finset.map_sdiff,map_union,map_map] <;> rfl

theorem trial_prior_marginal {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A : Finset α) (B : Finset β)
    (i : ℤ) (hi : TrialFits A B i) (f : Finset α → Finset β → ℝ) :
    (𝔼 X ∈ (univ : Finset α).powersetCard A.card,
      𝔼 U ∈ (univ : Finset β).powersetCard B.card, trialContinue i f X U) =
      trialAtRank A B i f := by
  let R := trialRowAt A B
  let F (p : TrialOrders α β) (o : TrialRowOrders A B) :=
    f (R p.1 p.2 o i).1 (R p.1 p.2 o i).2
  have h (X : Finset α) (U : Finset β) (g : Finset α → Finset β → ℝ) :
      (𝔼 p : TrialOrders α β, g (X.map p.1.toEmbedding) (U.map p.2.toEmbedding)) =
        𝔼 Y ∈ (univ : Finset α).powersetCard X.card,
        𝔼 V ∈ (univ : Finset β).powersetCard U.card, g Y V := by
    rw [← univ_product_univ,expect_product]
    simp_rw [trial_permutation_slice U]
    exact trial_permutation_slice X (fun Y => 𝔼 V ∈ (univ : Finset β).powersetCard U.card, g Y V)
  rw [← h A B]
  calc
    _ = 𝔼 p, 𝔼 o, F p o := expect_congr rfl fun p _ =>
      (trial_row_order_law A B p.1 p.2 i hi f).symm
    _ = _ := by
      rw [expect_comm]
      refine Eq.trans (expect_congr rfl fun o _ => ?_) (expect_const univ_nonempty _)
      obtain ⟨hx,hu⟩ := trial_private_row_sizes A B 1 1 o i hi
      have ht := h (R 1 1 o i).1 (R 1 1 o i).2 f
      rw [show (R 1 1 o i).1.card = ((A.card:ℤ)+i).toNat by unfold R; omega,
        show (R 1 1 o i).2.card = ((B.card:ℤ)-i).toNat by unfold R; omega] at ht
      refine Eq.trans ?_ ht
      refine expect_congr rfl fun p _ => ?_
      unfold F R trialRowAt
      rw [block_eq A p.1,block_eq B p.2]

end Window.Pairs
