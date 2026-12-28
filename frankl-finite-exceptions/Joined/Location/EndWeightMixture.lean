module

public import Mathlib.Tactic

@[expose] public section

namespace Location

open Finset

/-- A decreasing probability weight on a mesh is a mixture of uniform prefix
weights. The coefficient of each nonempty prefix is the drop at its right
boundary times its length. A flat extreme cell therefore creates no short
prefix in the mixture. -/
theorem prefix_weight_mixture (N : ℕ) (w : ℕ → ℝ) (hw : Antitone w)
    (hzero : w N = 0) (hmass : ∑ i ∈ range N, w i = 1) :
    let mass (k : ℕ) := ((k : ℝ) + 1) * (w k - w (k + 1))
    (∀ k ∈ range N, 0 ≤ mass k) ∧
      (∑ k ∈ range N, mass k) = 1 ∧
      ∀ i ∈ range N,
        w i = ∑ k ∈ range N, if i ≤ k then mass k / ((k : ℝ) + 1) else 0 := by
  let mass (k : ℕ) := ((k : ℝ) + 1) * (w k - w (k + 1))
  have hfrac (k : ℕ) : mass k / ((k : ℝ) + 1) = w k - w (k + 1) := by
    exact mul_div_cancel_left₀ (w k - w (k + 1)) (by positivity)
  have htel (j i : ℕ) (hi : i ≤ j) :
      (∑ k ∈ range j, if i ≤ k then w k - w (k + 1) else 0) = w i - w j := by
    induction j with
    | zero =>
      have : i = 0 := by omega
      subst i
      simp
    | succ j ih =>
      rw [sum_range_succ]
      by_cases hj : i ≤ j
      · rw [ite_eq_left hj, ih hj]
        ring
      · rw [ite_eq_right hj]
        have he : i = j + 1 := by omega
        rw [he, sub_self, add_zero]
        apply sum_eq_zero
        intro k hk
        have hk' := mem_range.mp hk
        rw [ite_eq_right (show ¬ j + 1 ≤ k by omega)]
  have hpoint (i : ℕ) (hi : i ∈ range N) :
      w i = ∑ k ∈ range N, if i ≤ k then mass k / ((k : ℝ) + 1) else 0 := by
    simp only [hfrac, htel N i (Nat.le_of_lt (mem_range.mp hi)), hzero, sub_zero]
  refine ⟨fun k _ => mul_nonneg (by positivity) (sub_nonneg.mpr (hw (Nat.le_succ k))), ?_, hpoint⟩
  calc
    _ = ∑ k ∈ range N, ∑ i ∈ range N, if i ≤ k then mass k / ((k : ℝ) + 1) else 0 := by
      apply sum_congr rfl
      intro k hk
      rw [← sum_filter]
      have hset : (range N).filter (fun i => i ≤ k) = range (k + 1) := by
        ext i
        simp only [mem_filter, mem_range]
        have hk' := mem_range.mp hk
        omega
      rw [hset, sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      field_simp [show ((k : ℝ) + 1) ≠ 0 by positivity]
      rfl
    _ = ∑ i ∈ range N, w i := by
      rw [sum_comm]
      exact sum_congr rfl fun i hi => (hpoint i hi).symm
    _ = 1 := hmass

end Location
