module

public import Mathlib.Tactic

@[expose] public section

namespace Location

open Finset

/-- Finite layer representation of the change of a monotone mesh function.
The levels are indexed by the gaps after the cells. -/
theorem abs_mesh_increment (N : ℕ) (φ : ℕ → ℝ) (hφ : Monotone φ)
    {i j : ℕ} (hi : i ≤ N) (hj : j ≤ N) :
    |φ i - φ j| = ∑ k ∈ range N,
      if (k < i ∧ j ≤ k) ∨ (k < j ∧ i ≤ k) then φ (k + 1) - φ k else 0 := by
  have hprefix (l : ℕ) (hl : l ≤ N) :
      (∑ k ∈ range N, if k < l then φ (k + 1) - φ k else 0) = φ l - φ 0 := by
    rw [← sum_filter]
    have hset : (range N).filter (fun k => k < l) = range l := by
      ext k
      simp only [mem_filter, mem_range]
      omega
    rw [hset, sum_range_sub]
  have hforward (u v : ℕ) (huv : u ≤ v) (hu : u ≤ N) (hv : v ≤ N) :
      φ v - φ u = ∑ k ∈ range N,
        if (k < u ∧ v ≤ k) ∨ (k < v ∧ u ≤ k) then φ (k + 1) - φ k else 0 := by
    calc
      _ = (∑ k ∈ range N, if k < v then φ (k + 1) - φ k else 0) -
          (∑ k ∈ range N, if k < u then φ (k + 1) - φ k else 0) := by
        rw [hprefix v hv, hprefix u hu]
        ring
      _ = _ := by
        rw [← sum_sub_distrib]
        apply sum_congr rfl
        intro k _
        by_cases hvk : k < v <;> by_cases huk : k < u
        · simp [hvk, huk, show ¬ v ≤ k by omega, show ¬ u ≤ k by omega]
        · simp [hvk, huk, show u ≤ k by omega]
        · omega
        · simp [hvk, huk]
  rcases le_total i j with h | h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hφ h))]
    exact hforward i j h hi hj
  · rw [abs_of_nonneg (sub_nonneg.mpr (hφ h))]
    simpa only [or_comm] using hforward j i h hj hi

/-- The crossing bound is summed before estimating the size of the mesh jump.
This avoids using a bound on an individual mesh value in §19.5. -/
theorem mesh_increment_of_crossing {Ω : Type*} (S : Finset Ω)
    (N : ℕ) (x y : Ω → ℕ) (p : Ω → ℝ) (φ : ℕ → ℝ) (B : ℕ → ℝ)
    (hφ : Monotone φ) (hxy : ∀ a ∈ S, x a ≤ N ∧ y a ≤ N)
    (hprob : ∀ k ∈ range N,
      (∑ a ∈ S, if (k < x a ∧ y a ≤ k) ∨ (k < y a ∧ x a ≤ k) then p a else 0) ≤ B k) :
    (∑ a ∈ S, p a * |φ (x a) - φ (y a)|) ≤
      ∑ k ∈ range N, B k * (φ (k + 1) - φ k) := by
  calc
    _ = ∑ a ∈ S, ∑ k ∈ range N,
        (if (k < x a ∧ y a ≤ k) ∨ (k < y a ∧ x a ≤ k) then p a else 0) *
          (φ (k + 1) - φ k) := by
      apply sum_congr rfl
      intro a ha
      rw [abs_mesh_increment N φ hφ (hxy a ha).1 (hxy a ha).2, mul_sum]
      apply sum_congr rfl
      intro k _
      split <;> simp
    _ = ∑ k ∈ range N,
        (∑ a ∈ S, if (k < x a ∧ y a ≤ k) ∨ (k < y a ∧ x a ≤ k) then p a else 0) *
          (φ (k + 1) - φ k) := by rw [sum_comm]; simp only [sum_mul]
    _ ≤ _ := sum_le_sum fun k hk =>
      mul_le_mul_of_nonneg_right (hprob k hk) (sub_nonneg.mpr (hφ (Nat.le_succ k)))

end Location
