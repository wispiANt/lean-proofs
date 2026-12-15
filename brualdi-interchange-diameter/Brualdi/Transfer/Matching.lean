module

public import Mathlib

@[expose] public section

namespace BipartiteFeedback

open Finset Matrix

variable {R C : Type*}

/-- The incidence matrix of a partial matching between two sets.
Rows and columns may be unused. -/
def IsPartialMatching (B : Matrix R C ℝ) : Prop :=
  (∀ i j, B i j = 0 ∨ B i j = 1) ∧
  (∀ i j k, B i j = 1 → B i k = 1 → j = k) ∧
  (∀ i k j, B i j = 1 → B k j = 1 → i = k)

section Permutations

variable [DecidableEq R] [DecidableEq C]

/-- Restrict a permutation of the disjoint union to edges from R to C. -/
noncomputable def matchingBlock (σ : Equiv.Perm (R ⊕ C)) : Matrix R C ℝ :=
  Matrix.of fun i j => if σ (.inl i) = .inr j then 1 else 0

theorem matchingBlock_valid (σ : Equiv.Perm (R ⊕ C)) :
    IsPartialMatching (matchingBlock σ) := by
  have hon (i : R) (j : C) : matchingBlock σ i j = 1 ↔ σ (.inl i) = .inr j := by
    simp [matchingBlock]
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    by_cases h : σ (.inl i) = .inr j <;> simp [matchingBlock, h]
  · intro i j k hj hk
    exact Sum.inr.inj (((hon i j).mp hj).symm.trans ((hon i k).mp hk))
  · intro i k j hi hk
    exact Sum.inl.inj (σ.injective (((hon i j).mp hi).trans ((hon k j).mp hk).symm))

variable [Fintype R] [Fintype C]

/-- Put the row and column deficits on the diagonal and the original matrix
and its transpose off the diagonal, using the same index order on both axes. -/
noncomputable def matchingExtension (A : Matrix R C ℝ) : Matrix (R ⊕ C) (R ⊕ C) ℝ :=
  fromBlocks (diagonal fun i => 1 - ∑ j, A i j) A Aᵀ
    (diagonal fun j => 1 - ∑ i, A i j)

theorem matchingExtension_stochastic (A : Matrix R C ℝ)
    (ha : ∀ i j, 0 ≤ A i j)
    (hr : ∀ i, (∑ j, A i j) ≤ 1) (hc : ∀ j, (∑ i, A i j) ≤ 1) :
    matchingExtension A ∈ doublyStochastic ℝ (R ⊕ C) := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨?_, ?_, ?_⟩
  · rintro (i | j) (k | l)
    · simp only [matchingExtension, fromBlocks_apply₁₁, diagonal_apply]
      split
      · exact sub_nonneg.mpr (hr i)
      · exact le_rfl
    · exact ha i l
    · exact ha k j
    · simp only [matchingExtension, fromBlocks_apply₂₂, diagonal_apply]
      split
      · exact sub_nonneg.mpr (hc j)
      · exact le_rfl
  · rintro (i | j) <;>
      simp [Fintype.sum_sum_type, matchingExtension, diagonal_apply]
  · rintro (i | j) <;>
      simp [Fintype.sum_sum_type, matchingExtension, diagonal_apply]

/-- A probability law on permutations whose row-to-column block has mean A. -/
theorem matching_permutation_distribution (A : Matrix R C ℝ)
    (ha : ∀ i j, 0 ≤ A i j)
    (hr : ∀ i, (∑ j, A i j) ≤ 1) (hc : ∀ j, (∑ i, A i j) ≤ 1) :
    ∃ w : Equiv.Perm (R ⊕ C) → ℝ, (∀ σ, 0 ≤ w σ) ∧ (∑ σ, w σ) = 1 ∧
      ∀ i j, (∑ σ, w σ * matchingBlock σ i j) = A i j := by
  obtain ⟨w, hw, hw1, hM⟩ := exists_eq_sum_perm_of_mem_doublyStochastic
    (matchingExtension_stochastic A ha hr hc)
  refine ⟨w, hw, hw1, fun i j => ?_⟩
  have h := congrArg (fun M : Matrix (R ⊕ C) (R ⊕ C) ℝ => M (.inl i) (.inr j)) hM
  simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq, matchingBlock,
    Matrix.of_apply, matchingExtension, fromBlocks_apply₁₂] using h

end Permutations

/-- A rectangular nonnegative matrix with line sums at most one is the mean
of a finite distribution on partial matching matrices. Every outcome has
positive probability and uses only positive entries of A. Empty index types
are allowed. -/
theorem partial_matching_distribution [Fintype R] [Fintype C] (A : Matrix R C ℝ)
    (ha : ∀ i j, 0 ≤ A i j)
    (hr : ∀ i, (∑ j, A i j) ≤ 1) (hc : ∀ j, (∑ i, A i j) ≤ 1) :
    ∃ (S : Finset (Matrix R C ℝ)) (p : Matrix R C ℝ → ℝ),
      (∀ B ∈ S, 0 < p B) ∧ (∑ B ∈ S, p B) = 1 ∧
      (∀ B ∈ S, IsPartialMatching B) ∧
      (∀ i j, (∑ B ∈ S, p B * B i j) = A i j) ∧
      (∀ B ∈ S, ∀ i j, B i j = 1 → 0 < A i j) := by
  classical
  obtain ⟨w, hw, hw1, hmean⟩ := matching_permutation_distribution A ha hr hc
  let T : Finset (Matrix R C ℝ) := univ.image matchingBlock
  let p (B : Matrix R C ℝ) := ∑ σ, if matchingBlock σ = B then w σ else 0
  let S := T.filter (fun B => 0 < p B)
  have hp (B : Matrix R C ℝ) : 0 ≤ p B :=
    sum_nonneg fun σ _ => ite_nonneg (hw σ) le_rfl
  have hpos (B) (hB : B ∈ S) : 0 < p B := (mem_filter.mp hB).2
  have hvalid (B) (hB : B ∈ S) : IsPartialMatching B := by
    obtain ⟨σ, _, rfl⟩ := mem_image.mp (mem_filter.mp hB).1
    exact matchingBlock_valid σ
  -- Combine permutations with the same restriction and drop zero weights.
  have push (f : Matrix R C ℝ → ℝ) :
      (∑ B ∈ S, p B * f B) = ∑ σ, w σ * f (matchingBlock σ) := by
    calc
      _ = ∑ B ∈ T, p B * f B := by
        refine sum_subset (filter_subset _ _) fun B hB h => ?_
        have hz := le_antisymm (le_of_not_gt fun h' => h (mem_filter.mpr ⟨hB, h'⟩)) (hp B)
        rw [hz, zero_mul]
      _ = _ := by
        simp only [p, sum_mul, ite_mul, zero_mul]
        rw [sum_comm]
        refine sum_congr rfl fun σ _ => ?_
        rw [sum_ite_eq]
        exact ite_eq_left (mem_image_of_mem _ (mem_univ σ))
  have havg (i : R) (j : C) : (∑ B ∈ S, p B * B i j) = A i j :=
    (push (fun B => B i j)).trans (hmean i j)
  refine ⟨S, p, hpos, ?_, hvalid, havg, ?_⟩
  · simpa [hw1] using push (fun _ => 1)
  · intro B hB i j hij
    rw [← havg]
    refine sum_pos' (fun D hD => mul_nonneg (hpos D hD).le ?_) ⟨B, hB, ?_⟩
    · rcases (hvalid D hD).1 i j with h | h <;> simp [h]
    · simpa [hij] using hpos B hB

/-- For one supply coordinate the centered second moment is the Bernoulli
variance. No independence of entries within a matching is needed. -/
theorem partial_matching_entry_variance {Ω : Type*} [Fintype Ω]
    (p : Ω → ℝ) (hp : ∑ o, p o = 1)
    (B : Ω → Matrix R C ℝ) (hb : ∀ o, IsPartialMatching (B o))
    (i : R) (j : C) (a : ℝ) (ha : (∑ o, p o * B o i j) = a) :
    (∑ o, p o * (a - B o i j)^2) = a * (1 - a) := by
  calc
    _ = ∑ o, (p o * a^2 + (1 - 2*a) * (p o * B o i j)) := by
      refine sum_congr rfl fun o _ => ?_
      rcases (hb o).1 i j with h | h <;> rw [h] <;> ring
    _ = _ := by
      rw [sum_add_distrib, ← sum_mul, hp, ← mul_sum, ha]
      ring

end BipartiteFeedback
