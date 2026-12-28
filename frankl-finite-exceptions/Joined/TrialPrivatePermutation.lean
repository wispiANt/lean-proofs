module

public import Joined.TrialPrivateRowMarginal
public import Joined.TrialUnusedOrder

@[expose] public section

open Finset
open scoped BigOperators
namespace Window.Pairs

private theorem last_step {α : Type*} [Fintype α] [DecidableEq α] (b : Bool) (n : ℕ)
    (f : Finset α → ℝ) (X : Finset α) :
    trialPrivateRowTest univ (List.replicate (n+1) b) f X =
      trialPrivateRowTest univ (List.replicate n b) (trialPrivateRowTest univ [b] f) X := by
  induction n generalizing X with
  | zero => simp [trialPrivateRowTest]
  | succ n ih =>
    cases b <;> simp only [List.replicate_succ,trialPrivateRowTest] at ih ⊢
    all_goals exact expect_congr rfl fun x _ => ih _

private theorem last_image {α γ : Type*} [Fintype α] [Fintype γ]
    [DecidableEq α] [DecidableEq γ] (grow : Bool) (X : Finset α) (e : γ ↪ α)
    (he : univ.map e = if grow then univ \ X else X) (S : Finset γ) (f : Finset α → ℝ) :
    (𝔼 p ∈ univ \ S, f (if grow then X ∪ (insert p S).map e
      else X \ (insert p S).map e)) =
      trialPrivateRowTest univ [grow] f (if grow then X ∪ S.map e else X \ S.map e) := by
  have hu : (univ \ S).map e =
      if grow then univ \ (X ∪ S.map e) else X \ S.map e := by
    rw [Finset.map_sdiff, he]
    cases grow
    · rfl
    · ext y
      simp
  cases grow
  · simp only [Bool.false_eq_true, ↓reduceIte,trialPrivateRowTest] at hu ⊢
    rw [← hu, expect_eq_sum_div_card,expect_eq_sum_div_card,card_map,sum_map]
    congr 1
    apply sum_congr rfl
    intro p _
    congr 1
    rw [hu]
    ext y
    simp [and_left_comm]
  · simp only [↓reduceIte,trialPrivateRowTest] at hu ⊢
    rw [← hu, expect_eq_sum_div_card,expect_eq_sum_div_card,card_map,sum_map]
    congr 1
    apply sum_congr rfl
    intro p _
    congr 1
    ext y
    simp [or_left_comm]

theorem trial_private_permutation {α γ : Type*} [Fintype α] [Fintype γ]
    [DecidableEq α] [DecidableEq γ] (grow : Bool) (X : Finset α) (e : γ ↪ α)
    (he : univ.map e = if grow then univ \ X else X) (S : Finset γ) (f : Finset α → ℝ) :
    (𝔼 π : Equiv.Perm γ, f (if grow then X ∪ (S.map π.toEmbedding).map e
      else X \ (S.map π.toEmbedding).map e)) =
      trialPrivateRowTest univ (List.replicate S.card grow) f X := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp [trialPrivateRowTest]
  | @insert p S hp ih =>
    rw [card_insert_of_notMem hp,last_step,← ih]
    let F (D : Finset γ) (_ : Finset γ) (q : γ) :=
      f (if grow then X ∪ (insert q D).map e else X \ (insert q D).map e)
    have hu := trial_unused_order_label S ∅ p (by simpa using hp) F
    simp only [map_insert,Equiv.toEmbedding_apply]
    simp only [map_empty,union_empty,F,map_insert] at hu
    refine hu.trans (expect_congr rfl fun π _ => ?_)
    simpa only [map_insert] using last_image grow X e he (S.map π.toEmbedding) f

end Window.Pairs
