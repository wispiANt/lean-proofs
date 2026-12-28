module

public import Joined.TrialBoundaryMarks
public import Joined.TrialPrivateCutoff

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

noncomputable def trialSegment (γ : Type*) [Fintype γ] [DecidableEq γ]
    (front : Bool) (t k : ℤ) : Finset γ :=
  if front then trialFront γ k else trialBack γ t k

noncomputable def trialRead {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A : Finset α) (B : Finset β)
    (front : Bool) (s t : ℤ) (p : Equiv.Perm α × Equiv.Perm β) (i : ℤ) :=
  ((trialSegment α front s (A.card+i)).map p.1.toEmbedding,
   (trialSegment β front t (B.card-i)).map p.2.toEmbedding)

def TrialReadFits {α β : Type*} [Fintype α] [Fintype β]
    (A : Finset α) (B : Finset β) (l h s t : ℤ) : Prop :=
  0 ≤ (A.card : ℤ)+l ∧ (A.card : ℤ)+h ≤ s ∧ s ≤ Fintype.card α ∧
  0 ≤ (B.card : ℤ)-h ∧ (B.card : ℤ)-l ≤ t ∧ t ≤ Fintype.card β

theorem trialSegment_mono {γ : Type*} [Fintype γ] [DecidableEq γ]
    {front : Bool} {s i j : ℤ} (hij : i ≤ j) :
    trialSegment γ front s i ⊆ trialSegment γ front s j := by
  cases front
  · exact trialBack_mono hij
  · exact trialFront_mono hij

theorem trialSegment_size (γ : Type*) [Fintype γ] [DecidableEq γ]
    (front : Bool) (s k : ℤ) (h : 0 ≤ k) (hs : k ≤ s) (ht : s ≤ Fintype.card γ) :
    ((trialSegment γ front s k).card : ℤ) = k := by
  have h' := trial_front_back γ s k k h hs h hs ht
  cases front
  · exact h'.2.1
  · exact h'.1

theorem trial_read_cutoff {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A : Finset α) (B : Finset β)
    (front : Bool) (l h s t : ℤ) (hlh : l ≤ h) (hfit : TrialReadFits A B l h s t)
    (f : ℤ → Finset α → Finset β → Bool) (hf : TrialRankTest l h A B f)
    (p : Equiv.Perm α × Equiv.Perm β) :
    let R := trialRead A B front s t p
    ∃ X ∈ Icc l h, ∀ i ∈ Icc l h, f i (R i).1 (R i).2 = true ↔ i ≤ X := by
  intro R
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hfit
  have hs (i) (hi : i ∈ Icc l h) :
      ((R i).1.card : ℤ) = A.card+i ∧ ((R i).2.card : ℤ) = B.card-i := by
    simp only [mem_Icc] at hi
    simp only [R,trialRead,card_map]
    exact ⟨trialSegment_size _ front s _ (by omega) (by omega) h₃,
      trialSegment_size _ front t _ (by omega) (by omega) h₆⟩
  refine trial_nested_order_cutoff l h hlh (fun i => f i (R i).1 (R i).2) ?_ ?_
  · have he := hs l (mem_Icc.mpr ⟨le_rfl,hlh⟩)
    exact hf.1 _ _ he.1 he.2
  · intro i hi j hj hij
    refine hf.2 i hi j hj hij _ _ _ _ ?_ ?_ (hs i hi).1 (hs j hj).1 (hs i hi).2 (hs j hj).2
    · exact map_subset_map.mpr (trialSegment_mono (by omega))
    · exact map_subset_map.mpr (trialSegment_mono (by omega))

end Window.Pairs
