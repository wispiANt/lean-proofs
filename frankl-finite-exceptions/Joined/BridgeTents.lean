module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Finite logarithmic bound for a chain of split tent weights (§3.2). -/

open Finset

namespace Diffuse

theorem tent_weight_log {a q : ℝ} (ha : 0 ≤ a) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) :
    ((1 - q) / 2) * min 1 a ≤ Real.log (1 + a) - Real.log (1 + q * a) := by
  have h₁ : 0 < 1 + a := by linarith
  have h₂ : 0 < 1 + q * a := by positivity
  have hmin : min 1 a ≤ 2 * a / (1 + a) := by
    apply (le_div_iff₀ h₁).mpr
    by_cases h : a ≤ 1
    · rw [min_eq_right h]
      nlinarith [mul_nonneg ha (sub_nonneg.mpr h)]
    · rw [min_eq_left (le_of_not_ge h)]
      linarith
  rw [← Real.log_div h₁.ne' h₂.ne']
  have hlog := Real.one_sub_inv_le_log_of_pos (div_pos h₁ h₂)
  rw [inv_div] at hlog
  refine le_trans (mul_le_mul_of_nonneg_left hmin (by positivity)) ?_
  exact le_trans (by field_simp; ring_nf; exact le_rfl) hlog

/-- A geometric chain of tents has total weight bounded logarithmically,
uniformly in the number of levels. -/
theorem bridge_tent_chain (n : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    (∑ i ∈ range n, min 1 (a * (2 / 3 : ℝ) ^ i)) ≤ 6 * Real.log (1 + a) := by
  have hw (k : ℕ) : ((1 - (2 / 3 : ℝ)) / 2) * min 1 (a * (2 / 3 : ℝ) ^ k) ≤
      Real.log (1 + a * (2 / 3 : ℝ) ^ k) - Real.log (1 + a * (2 / 3 : ℝ) ^ (k + 1)) := by
    rw [show a * (2 / 3 : ℝ) ^ (k + 1) = (2 / 3) * (a * (2 / 3 : ℝ) ^ k) by
      rw [pow_succ]
      ring]
    exact tent_weight_log (by positivity) (by norm_num) (by norm_num)
  have ht : ((1 - (2 / 3 : ℝ)) / 2) * (∑ i ∈ range n, min 1 (a * (2 / 3 : ℝ) ^ i)) ≤
      Real.log (1 + a) - Real.log (1 + a * (2 / 3 : ℝ) ^ n) := by
    rw [mul_sum]
    calc
      _ ≤ ∑ i ∈ range n,
          (Real.log (1 + a * (2 / 3 : ℝ) ^ i) -
            Real.log (1 + a * (2 / 3 : ℝ) ^ (i + 1))) := sum_le_sum fun i _ => hw i
      _ = _ := by
        rw [sum_range_sub']
        simp
  have hz : 0 ≤ Real.log (1 + a * (2 / 3 : ℝ) ^ n) :=
    Real.log_nonneg (by linarith [mul_nonneg ha (by positivity : 0 ≤ (2 / 3 : ℝ) ^ n)])
  linarith

end Diffuse
