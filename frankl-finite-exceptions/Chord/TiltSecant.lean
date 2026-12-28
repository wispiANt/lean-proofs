module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Chord

theorem exp_deficit_over_distance {s Δ : ℝ} (hΔ : 0 < Δ) (hΔ₁ : Δ ≤ 1) :
    1 - Real.exp (-s) ≤ (1 - Real.exp (-s*Δ))/Δ := by
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-s))
    (show 0 ≤ 1-Δ by linarith) hΔ.le (show 1-Δ+Δ = 1 by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
  apply (le_div_iff₀ hΔ).mpr
  rw [show Δ*(-s) = -s*Δ by ring] at h
  nlinarith only [h]

theorem exp_deficit_over_distance_strict {s Δ : ℝ} (hs : s ≠ 0) (hΔ : 0 < Δ) (hΔ₁ : Δ < 1) :
    1 - Real.exp (-s) < (1 - Real.exp (-s*Δ))/Δ := by
  have h := strictConvexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-s))
    (show 0 ≠ -s by exact (neg_ne_zero.mpr hs).symm)
    (sub_pos.mpr hΔ₁) hΔ (show 1-Δ+Δ = 1 by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
  apply (lt_div_iff₀ hΔ).mpr
  rw [show Δ*(-s) = -s*Δ by ring] at h
  nlinarith only [h]

theorem tilt_signed_exp_mono {s U M : ℝ} (hU : U ≤ M) :
    (1-Real.exp (-s))*Real.exp (s*U) ≤ (1-Real.exp (-s))*Real.exp (s*M) := by
  by_cases hs : 0 ≤ s
  · have h : 0 ≤ 1-Real.exp (-s) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs))
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hU hs)) h
  · have hs' : s ≤ 0 := (lt_of_not_ge hs).le
    have h : 1-Real.exp (-s) ≤ 0 := sub_nonpos.mpr (Real.one_le_exp_iff.mpr (neg_nonneg.mpr hs'))
    exact mul_le_mul_of_nonpos_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hU hs')) h

private theorem exp_difference_factor (s M N : ℝ) :
    (Real.exp (s*M)-Real.exp (s*N))/(M-N) =
      ((1-Real.exp (-s*(M-N)))/(M-N))*Real.exp (s*M) := by
  rw [div_mul_eq_mul_div, sub_mul, one_mul, ← Real.exp_add]
  rw [show -s*(M-N)+s*M = s*N by ring]

theorem tilted_secant_bound {s M N U : ℝ} (hNM : N < M) (hΔ₁ : M-N ≤ 1) (hU : U ≤ M) :
    (1-Real.exp (-s))*Real.exp (s*U) ≤ (Real.exp (s*M)-Real.exp (s*N))/(M-N) := by
  rw [exp_difference_factor]
  exact (tilt_signed_exp_mono hU).trans (mul_le_mul_of_nonneg_right
    (exp_deficit_over_distance (sub_pos.mpr hNM) hΔ₁) (Real.exp_pos _).le)

theorem tilted_secant_bound_strict {s M N U : ℝ} (hs : s ≠ 0)
    (hNM : N < M) (hΔ₁ : M-N < 1) (hU : U ≤ M) :
    (1-Real.exp (-s))*Real.exp (s*U) < (Real.exp (s*M)-Real.exp (s*N))/(M-N) := by
  rw [exp_difference_factor]
  exact (tilt_signed_exp_mono hU).trans_lt (mul_lt_mul_of_pos_right
    (exp_deficit_over_distance_strict hs (sub_pos.mpr hNM) hΔ₁) (Real.exp_pos _))

end Chord
