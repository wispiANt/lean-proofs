module

public import Joined.FirstStopSampleMoment
public import Joined.MatchingPhaseMoment

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- In a sparse slice, a matched pair straddles with probability
at least the one-label sampling fraction. -/
theorem matching_slice_single_active_lower {n k : ℕ} (hk : 2 ≤ k) (hn : k ≤ n)
    (hSparse : (k : ℝ)/n ≤ 1/2) (x y : Fin n) (hxy : x ≠ y) :
    (k : ℝ)/n ≤
      𝔼 X ∈ slice n k, (if (x ∈ X ∧ y ∉ X) ∨ (x ∉ X ∧ y ∈ X) then (1 : ℝ) else 0) := by
  have h (X : Row n) :
      (if (x ∈ X ∧ y ∉ X) ∨ (x ∉ X ∧ y ∈ X) then (1 : ℝ) else 0) =
        (if x ∈ X then 1 else 0) + (if y ∈ X then 1 else 0) -
          2*(if x ∈ X ∧ y ∈ X then 1 else 0) := by
    by_cases hx : x ∈ X <;> by_cases hy : y ∈ X <;> norm_num [hx,hy]
  simp_rw [h,expect_sub_distrib,expect_add_distrib,← mul_expect,slice_one_hit_fraction hk hn]
  rw [slice_two_hit_exact hk hn x y hxy]
  have hFrac : 0 ≤ (k : ℝ)/n := by positivity
  have hn₁ : 0 < (n : ℝ)-1 := by
    have h : (2 : ℝ) ≤ n := by exact_mod_cast (hk.trans hn)
    linarith
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hkn : (k : ℝ) ≤ n := by exact_mod_cast hn
  have hRatio : ((k : ℝ)-1)/((n : ℝ)-1) ≤ (k : ℝ)/n := by
    apply (div_le_div_iff₀ hn₁ hn₀).mpr
    nlinarith only [hkn]
  nlinarith only [mul_nonneg hFrac (sub_nonneg.mpr (hRatio.trans hSparse))]

end WindowRanks
