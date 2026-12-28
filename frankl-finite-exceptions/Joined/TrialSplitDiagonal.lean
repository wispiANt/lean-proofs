module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Tactic

@[expose] public section

open Finset
open scoped BigOperators

namespace Window.Pairs

/-- The finite reindexing of the mixed term by z = i + j. This is the
same for the preceding split after shifting its total rank by one. -/
theorem trial_split_diagonal_sum (I J Z : Finset ℤ)
    (shift : ℤ) (cover : ∀ i ∈ I, ∀ j ∈ J, i + j + shift ∈ Z)
    (F : ℤ → ℤ → ℝ) :
    (∑ z ∈ Z, ∑ i ∈ I.filter (fun i => z - i - shift ∈ J), F i (z - i - shift)) =
      ∑ i ∈ I, ∑ j ∈ J, F i j := by
  have hmaps (x : ℤ × ℤ) (hx : x ∈ I ×ˢ J) : x.1 + x.2 + shift ∈ Z :=
    cover _ (mem_product.mp hx).1 _ (mem_product.mp hx).2
  rw [← sum_product' I J F, ← sum_fiberwise_of_maps_to hmaps]
  apply sum_congr rfl
  intro z _
  refine sum_bij' (fun i _ => (i, z-i-shift)) (fun x _ => x.1) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    obtain ⟨hI, hJ⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hI, hJ⟩, by omega⟩
  · intro x hx
    obtain ⟨hIJ, hZ⟩ := mem_filter.mp hx
    obtain ⟨hI, hJ⟩ := mem_product.mp hIJ
    refine mem_filter.mpr ⟨hI, ?_⟩
    rw [show z - x.1 - shift = x.2 by omega]
    exact hJ
  · intro i _
    rfl
  · intro x hx
    exact Prod.ext rfl (by have h := (mem_filter.mp hx).2; dsimp at h ⊢; omega)
  · intro i _
    rfl

/-- Reindexing the two adjacent mixed terms leaves the mixed difference
of the weights at ranks i+j and i+j−1, plus the sum of the one-step
errors. In the first triple merger the difference vanishes for a
rank-independent weight. -/
theorem trial_split_mixed_comparison (I J Z : Finset ℤ)
    (hZ : ∀ i ∈ I, ∀ j ∈ J, i + j ∈ Z)
    (hZ' : ∀ i ∈ I, ∀ j ∈ J, i + j - 1 ∈ Z)
    (W : ℤ → ℤ → ℤ → ℝ) (earlier ε : ℤ → ℤ → ℝ)
    (hε : ∀ i ∈ I, ∀ j ∈ J, |earlier i j - W (i+j-1) i j| ≤ ε i j) :
    |(∑ z ∈ Z, ∑ i ∈ I.filter (fun i => z-i ∈ J), W z i (z-i)) -
      (∑ z ∈ Z, ∑ i ∈ I.filter (fun i => z-i+1 ∈ J), earlier i (z-i+1)) -
      (∑ i ∈ I, ∑ j ∈ J, (W (i+j) i j - W (i+j-1) i j))| ≤
      ∑ i ∈ I, ∑ j ∈ J, ε i j := by
  have hA := trial_split_diagonal_sum I J Z 0
    (fun i hi j hj => by simpa using hZ i hi j hj) (fun i j => W (i+j) i j)
  simp only [sub_zero, add_sub_cancel] at hA
  have hA' : (∑ z ∈ Z, ∑ i ∈ I.filter (fun i => z-i ∈ J), W z i (z-i)) =
      ∑ i ∈ I, ∑ j ∈ J, W (i+j) i j := by
    convert hA using 2
  have hB := trial_split_diagonal_sum I J Z (-1)
    (fun i hi j hj => by simpa only [← sub_eq_add_neg] using hZ' i hi j hj) earlier
  rw [hA', show (∑ z ∈ Z, ∑ i ∈ I.filter (fun i => z-i+1 ∈ J), earlier i (z-i+1)) =
      (∑ i ∈ I, ∑ j ∈ J, earlier i j) by simpa only [sub_neg_eq_add] using hB]
  simp only [sum_sub_distrib]
  have he : (∑ i ∈ I, ∑ j ∈ J, W (i+j) i j) - (∑ i ∈ I, ∑ j ∈ J, earlier i j) -
      ((∑ i ∈ I, ∑ j ∈ J, W (i+j) i j) - (∑ i ∈ I, ∑ j ∈ J, W (i+j-1) i j)) =
      ∑ i ∈ I, ∑ j ∈ J, (W (i+j-1) i j - earlier i j) := by
    simp only [sum_sub_distrib]
    ring
  rw [he]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => by rw [abs_sub_comm]; exact hε i hi j hj)

end Window.Pairs
