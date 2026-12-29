module

public import Myers.Diagonal

@[expose] public section

namespace Myers.Three
open Finset
theorem box (q x y : ℕ) :
    q.choose 3 ≤ (q-x).choose 3 + (q-y).choose 3 +
      ∑ i ∈ range x, ∑ j ∈ range y, (q-2-i-j) := by
  have h (i : ℕ) : (∑ j ∈ range y, (q-2-i-j)) + (q-y-1-i).choose 2 = (q-1-i).choose 2 := by
    convert stair2 (q-1-i) y using 2
    · exact sum_congr rfl fun j _ => by omega
    · congr 1; omega
  have ha := staircase q x 2 (by decide)
  have hb := staircase (q-y) x 2 (by decide)
  rw [← sum_congr (s₂ := range x) rfl (fun i _ => h i), sum_add_distrib] at ha
  norm_num at ha hb
  omega

theorem trim (f : ℕ → ℕ) (l m : ℕ) (hf : ∀ i, m ≤ i → f i = 0) :
    ∑ i ∈ range m, (if i < l then f i else 0) = ∑ i ∈ range l, f i := by
  rw [← sum_filter]
  apply sum_subset (fun i hi => mem_range.mpr (mem_filter.mp hi).2)
  intro i hi hn
  exact hf i (le_of_not_gt fun h => hn (mem_filter.mpr ⟨mem_range.mpr h, mem_range.mp hi⟩))

theorem box_bound (q x y : ℕ) :
    q.choose 3 ≤ (q-x).choose 3 + (q-y).choose 3 +
      ∑ i ∈ range q, ∑ j ∈ range (q-i), if i < x ∧ j < y then q-2-i-j else 0 := by
  apply (box q x y).trans
  apply le_of_eq
  congr 1
  symm
  rw [← trim (fun i => ∑ j ∈ range y, (q-2-i-j)) x q
    (fun i hi => sum_eq_zero (fun _ _ => by omega))]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : i < x
  · simp only [h,true_and,ite_true]
    exact trim _ _ _ (by intros; omega)
  · simp [h]
end Myers.Three
