module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section

open scoped BigOperators

namespace WindowMerge

/-- Integration by parts for a path with finitely many jumps, sampled immediately
before the cutoff. A jump at the cutoff does not enter the jump sum. -/
theorem cutoff_jump_sum (w f : ℕ → ℝ) (x : ℕ) :
    w x * f (x-1) = w 0 * f 0 +
      (∑ j ∈ Finset.range x, (w (j+1) - w j) * f j) +
      (∑ j ∈ Finset.range (x-1), w (j+1) * (f (j+1)-f j)) := by
  induction x with
  | zero => simp
  | succ x ih =>
    cases x with
    | zero => simp; ring
    | succ x =>
      simp only [Nat.add_sub_cancel, Finset.sum_range_succ] at ih ⊢
      linear_combination ih

private theorem sum_range_indicator (f : ℕ → ℝ) {x n : ℕ} (h : x ≤ n) :
    (∑ j ∈ Finset.range x, f j) = ∑ j ∈ Finset.range n, if j < x then f j else 0 := by
  rw [← Finset.sum_subset (Finset.range_subset_range.mpr h)]
  · apply Finset.sum_congr rfl
    intro j hj
    simp [Finset.mem_range.mp hj]
  · intro j _ hj
    simp only [Finset.mem_range] at hj
    simp [hj]

/-- Finite law version of the cutoff integration by parts identity.
The first sum uses survival up to each interval and the second uses survival
strictly past the corresponding jump time. -/
theorem cutoff_jump_expectation {Ω : Type*} [Fintype Ω] (weight : Ω → ℝ)
    (cutoff : Ω → ℕ) (n : ℕ) (hclip : ∀ ω, cutoff ω ≤ n)
    (w f : Ω → ℕ → ℝ) :
    (∑ ω, weight ω * (w ω (cutoff ω) * f ω (cutoff ω-1))) =
      (∑ ω, weight ω * (w ω 0 * f ω 0)) +
      (∑ j ∈ Finset.range n, ∑ ω,
        if j < cutoff ω then weight ω * ((w ω (j+1) - w ω j) * f ω j) else 0) +
      (∑ j ∈ Finset.range n, ∑ ω,
        if j+1 < cutoff ω then weight ω * (w ω (j+1) * (f ω (j+1)-f ω j)) else 0) := by
  have h (ω : Ω) := cutoff_jump_sum (w ω) (f ω) (cutoff ω)
  simp_rw [h, sum_range_indicator _ (hclip _),
    sum_range_indicator _ ((Nat.sub_le _ _).trans (hclip _)),
    mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_comm (s := Finset.univ) (t := Finset.range n)]
  congr 1
  · congr 1
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro ω _
    split <;> simp_all
  · apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro ω _
    have hlt : j < cutoff ω - 1 ↔ j+1 < cutoff ω := by omega
    by_cases hj : j+1 < cutoff ω <;> simp [hlt, hj]

end WindowMerge
