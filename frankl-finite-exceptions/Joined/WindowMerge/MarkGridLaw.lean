module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Fintype.BigOperators
public import Joined.WindowMerge.OneMarkGrid

@[expose] public section

open scoped BigOperators

namespace WindowMerge

noncomputable section

/-- Extend the grid CDF past the last time to include the no-mark outcome. -/
def gridMarkCDF {n : ℕ} (t : Fin (n+1) → ℝ) (κ : ℝ) : ℕ → ℝ
  | 0 => 0
  | k+1 => if hk : k < n+1 then κ*t ⟨k,hk⟩ else 1

/-- Marks between consecutive grid times receive the difference of the CDF. -/
def gridMarkMass {n : ℕ} (t : Fin (n+1) → ℝ) (κ : ℝ) (b : Fin (n+2)) : ℝ :=
  gridMarkCDF t κ (b.val+1) - gridMarkCDF t κ b.val

private theorem gridMarkCDF_mono {n : ℕ} (t : Fin (n+1) → ℝ) (κ : ℝ)
    (hκ : 0 ≤ κ) (ht : Monotone t) (ht0 : ∀ j, 0 ≤ t j) (ht1 : ∀ j, κ*t j ≤ 1) :
    Monotone (gridMarkCDF t κ) := by
  intro i j hij
  cases i with
  | zero =>
    cases j with
    | zero => exact le_rfl
    | succ j =>
      simp only [gridMarkCDF]
      split
      · exact mul_nonneg hκ (ht0 _)
      · norm_num
  | succ i =>
    cases j with
    | zero => omega
    | succ j =>
      simp only [gridMarkCDF]
      split <;> split
      · exact mul_le_mul_of_nonneg_left (ht (Nat.le_of_succ_le_succ hij)) hκ
      · exact ht1 _
      · omega
      · rfl

theorem grid_mark_mass_nonneg {n : ℕ} (t : Fin (n+1) → ℝ) (κ : ℝ)
    (hκ : 0 ≤ κ) (ht : Monotone t) (ht0 : ∀ j, 0 ≤ t j) (ht1 : ∀ j, κ*t j ≤ 1)
    (b : Fin (n+2)) : 0 ≤ gridMarkMass t κ b :=
  sub_nonneg.mpr (gridMarkCDF_mono t κ hκ ht ht0 ht1 (Nat.le_succ _))

theorem grid_mark_mass_total {n : ℕ} (t : Fin (n+1) → ℝ) (κ : ℝ) :
    (∑ b, gridMarkMass t κ b) = 1 := by
  rw [show (∑ b, gridMarkMass t κ b) =
      ∑ k ∈ Finset.range (n+2), (gridMarkCDF t κ (k+1)-gridMarkCDF t κ k) from
        Fin.sum_univ_eq_sum_range (fun k => gridMarkCDF t κ (k+1)-gridMarkCDF t κ k) (n+2)]
  rw [Finset.sum_range_sub]
  simp [gridMarkCDF, Nat.add_comm n]

theorem grid_mark_mass_cdf {n : ℕ} (t : Fin (n+1) → ℝ) (κ : ℝ) (j : Fin (n+1)) :
    (∑ b, if b.val ≤ j.val then gridMarkMass t κ b else 0) = κ*t j := by
  rw [show (∑ b : Fin (n+2), if b.val ≤ j.val then gridMarkMass t κ b else 0) =
      ∑ k ∈ Finset.range (n+2),
        if k ≤ j.val then gridMarkCDF t κ (k+1)-gridMarkCDF t κ k else 0 from
        Fin.sum_univ_eq_sum_range (fun k => if k ≤ j.val then
          gridMarkCDF t κ (k+1)-gridMarkCDF t κ k else 0) (n+2)]
  rw [← Finset.sum_filter, show (Finset.range (n+2)).filter (fun k => k ≤ j.val) =
    Finset.range (j.val+1) by ext k; simp; omega, Finset.sum_range_sub]
  simp [gridMarkCDF, j.isLt]

end
end WindowMerge
