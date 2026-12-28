module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic

@[expose] public section

namespace WindowCompare


noncomputable def coupledPoolThreshold (a b u p : ℝ) : ℝ :=
  max 0 (min u (b + p - a))

theorem coupled_pool_threshold_bounds {a b u p : ℝ} (hu : 0 ≤ u) :
    0 ≤ coupledPoolThreshold a b u p ∧ coupledPoolThreshold a b u p ≤ u :=
  ⟨le_max_left _ _, max_le hu (min_le_left _ _)⟩

theorem coupled_pool_threshold_paper {a b u p : ℝ}
    (hb : 0 ≤ b) (hbu : b ≤ u) :
    coupledPoolThreshold a b u p =
    if a ≤ p then min u (b + p - a) else max 0 (b + p - a) := by
  unfold coupledPoolThreshold
  split_ifs with h
  · rw [max_eq_right (le_min (hb.trans hbu) (by linarith))]
  · rw [min_eq_right (by linarith)]

theorem coupled_pool_threshold_equal_counts {a u p : ℝ} (hp : 0 ≤ p) :
    coupledPoolThreshold a a u p ≤ p :=
  max_le hp ((min_le_right _ _).trans (by linarith))

/-- A miss before switching requires the probability of inclusion in the
original row to exceed the probability of inclusion in the pool. -/
theorem coupled_pool_threshold_miss {a b u p : ℝ} (hab : a ≤ b) (hu : 0 ≤ u)
    (hmiss : coupledPoolThreshold a b u p < p) :
    coupledPoolThreshold a b u p = u ∧ u < p := by
  have h : p ≤ b + p - a := by linarith
  by_cases hp : p ≤ u
  · exact (not_lt_of_ge ((le_min hp h).trans (le_max_right _ _)) hmiss).elim
  · have hpu : u < p := lt_of_not_ge hp
    exact ⟨by unfold coupledPoolThreshold; rw [min_eq_left (hpu.le.trans h), max_eq_right hu], hpu⟩

/-- The one-sided divergence used to charge a missed label. -/
noncomputable def poolDivergence (p a : ℝ) : ℝ :=
  p * Real.log (p / a) - p + a

theorem coupled_pool_miss_cost {a b u p R : ℝ} (ha : 0 < a) (hab : a ≤ b) (hu : 0 ≤ u)
    (hR : 0 < R) (hcut : a ≤ u / Real.sqrt R)
    (hmiss : coupledPoolThreshold a b u p < p) :
    p * (Real.log R / 2 - 1) ≤ poolDivergence p a := by
  have hp := (coupled_pool_threshold_miss hab hu hmiss).2
  have hp₀ : 0 < p := hu.trans_lt hp
  have hs : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR
  have hratio : Real.sqrt R ≤ p / a := by
    have hh := (le_div_iff₀ hs).mp hcut
    exact (le_div_iff₀ ha).mpr (by linarith)
  have hlog := Real.log_le_log hs hratio
  rw [Real.log_sqrt hR.le] at hlog
  unfold poolDivergence
  nlinarith [mul_nonneg hp₀.le (sub_nonneg.mpr hlog)]

end WindowCompare
