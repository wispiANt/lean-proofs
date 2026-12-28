module

public import Joined.TrialBlockLaw

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

abbrev TrialRowOrders {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A : Finset α) (B : Finset β) := TrialBlockOrders A × TrialBlockOrders B

noncomputable def trialRowAt {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (A : Finset α) (B : Finset β) (π : Equiv.Perm α) (τ : Equiv.Perm β)
    (o : TrialRowOrders A B) (i : ℤ) : Finset α × Finset β :=
  (trialBlock A π o.1 (decide (0 ≤ i)) i.natAbs,
   trialBlock B τ o.2 (!(decide (0 ≤ i))) i.natAbs)

def TrialFits {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A : Finset α) (B : Finset β) (i : ℤ) : Prop :=
  i.natAbs ≤ (if 0 ≤ i then univ \ A else A).card ∧
  i.natAbs ≤ (if 0 ≤ i then B else univ \ B).card

noncomputable def trialContinue {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (i : ℤ) (f : Finset α → Finset β → ℝ)
    (X : Finset α) (U : Finset β) : ℝ :=
  if 0 ≤ i then trialPrivateRowTest univ (List.replicate i.natAbs true)
    (fun S => trialPrivateRowTest univ (List.replicate i.natAbs false) (f S) U) X
  else trialPrivateRowTest univ (List.replicate i.natAbs true)
    (fun T => trialPrivateRowTest univ (List.replicate i.natAbs false) (fun S => f S T) X) U

theorem trial_row_order_law {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A : Finset α) (B : Finset β)
    (π : Equiv.Perm α) (τ : Equiv.Perm β) (i : ℤ) (hi : TrialFits A B i)
    (f : Finset α → Finset β → ℝ) :
    (𝔼 o : TrialRowOrders A B, f (trialRowAt A B π τ o i).1 (trialRowAt A B π τ o i).2) =
      trialContinue i f (A.map π.toEmbedding) (B.map τ.toEmbedding) := by
  rw [← univ_product_univ,expect_product]
  by_cases h : 0 ≤ i
  · simp only [TrialFits,trialRowAt,trialContinue,h,decide_true,Bool.not_true,↓reduceIte] at hi ⊢
    rw [← trial_block_law A π true i.natAbs hi.1]
    exact expect_congr rfl fun o _ => trial_block_law B τ false i.natAbs hi.2
      (f (trialBlock A π o true i.natAbs))
  · simp only [TrialFits,trialRowAt,trialContinue,h,decide_false,Bool.not_false,↓reduceIte] at hi ⊢
    rw [expect_comm,← trial_block_law B τ true i.natAbs hi.2]
    exact expect_congr rfl fun o _ => trial_block_law A π false i.natAbs hi.1
      (fun S => f S (trialBlock B τ o true i.natAbs))

end Window.Pairs
