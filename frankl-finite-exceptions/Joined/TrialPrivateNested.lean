module

public import Joined.TrialRowOrderLaw

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

private theorem prefix_sub {γ : Type*} [Fintype γ] {n m : ℕ} (h : n ≤ m) :
    trialPrefix γ n ⊆ trialPrefix γ m := by
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hx).2 h⟩

private theorem grow_sub {α : Type*} [Fintype α] [DecidableEq α]
    (A : Finset α) (π : Equiv.Perm α) (o : TrialBlockOrders A) {n m : ℕ} (h : n ≤ m) :
    trialBlock A π o true n ⊆ trialBlock A π o true m := by
  simp only [trialBlock,↓reduceIte]
  exact union_subset_union (Subset.refl _) (map_subset_map.mpr (map_subset_map.mpr (prefix_sub h)))

private theorem shrink_sub {α : Type*} [Fintype α] [DecidableEq α]
    (A : Finset α) (π : Equiv.Perm α) (o : TrialBlockOrders A) {n m : ℕ} (h : n ≤ m) :
    trialBlock A π o false m ⊆ trialBlock A π o false n := by
  simp only [trialBlock,Bool.false_eq_true,↓reduceIte]
  intro x hx
  exact mem_sdiff.mpr ⟨(mem_sdiff.mp hx).1,fun h' => (mem_sdiff.mp hx).2
    (map_subset_map.mpr (map_subset_map.mpr (prefix_sub h)) h')⟩

private theorem across_sub {α : Type*} [Fintype α] [DecidableEq α]
    (A : Finset α) (π : Equiv.Perm α) (o : TrialBlockOrders A) (n m : ℕ) :
    trialBlock A π o false n ⊆ trialBlock A π o true m := by
  simp only [trialBlock,Bool.false_eq_true,↓reduceIte]
  exact fun x hx => mem_union_left _ (mem_sdiff.mp hx).1

theorem trial_private_row_nested {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A : Finset α) (B : Finset β)
    (π : Equiv.Perm α) (τ : Equiv.Perm β) (o : TrialRowOrders A B)
    (i j : ℤ) (hij : i ≤ j) :
    (trialRowAt A B π τ o i).1 ⊆ (trialRowAt A B π τ o j).1 ∧
    (trialRowAt A B π τ o j).2 ⊆ (trialRowAt A B π τ o i).2 := by
  by_cases hi : 0 ≤ i
  · have hj := hi.trans hij
    simp only [trialRowAt,hi,hj,decide_true,Bool.not_true]
    exact ⟨grow_sub _ _ _ (by omega),shrink_sub _ _ _ (by omega)⟩
  by_cases hj : 0 ≤ j
  · simp only [trialRowAt,hi,hj,decide_true,decide_false,Bool.not_true,Bool.not_false]
    exact ⟨across_sub _ _ _ _ _,across_sub _ _ _ _ _⟩
  · simp only [trialRowAt,hi,hj,decide_false,Bool.not_false]
    exact ⟨shrink_sub _ _ _ (by omega),grow_sub _ _ _ (by omega)⟩

end Window.Pairs
