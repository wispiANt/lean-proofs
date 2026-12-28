module

public import FixedProof.Exchange.NoiseWindow
public import FixedProof.Scores.LatA
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-! Transfer a cutoff displacement that is nearly integral to a bound on
the cosine deficit. The scalar cosine estimate is from `Scores/ExF.lean`. -/

open Finset
open scoped BigOperators Classical
open Last.Sc

namespace Exchange

theorem one_sub_cos_le (x : ℝ) : 1 - Real.cos x ≤ |x| := by
  have h := Real.one_sub_sq_div_two_le_cos (x := x)
  have h2 := Real.neg_one_le_cos x
  rcases le_total |x| 2 with h3 | h3
  · have : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
    nlinarith [abs_nonneg x]
  · linarith

/-- an integer `k` near `z`, with an error proportional to `|k|` -/
theorem cos_near (k : ℤ) {z E W ρ : ℝ} (hE : 0 ≤ E) (hW : 0 ≤ W) (hρ : 0 < ρ) (h : |(k : ℝ) - z| ≤ E + |(k : ℝ)| * W) :
    1 - Real.cos (2 * Real.pi * z) ≤ 14 * E + 14 * (ρ + 1) * W + 2 * (z ^ 2 / ρ ^ 2) := by
  have c2 : 1 - Real.cos (2 * Real.pi * z) ≤ 2 := by linarith [Real.neg_one_le_cos (2 * Real.pi * z)]
  have z0 : 0 ≤ z ^ 2 / ρ ^ 2 := by positivity
  have pW : 0 ≤ ρ * W := by positivity
  rcases le_total (1 / 2) W with h1 | h1
  · nlinarith
  rcases le_total |z| ρ with h2 | h2
  · have k1 : |(k : ℝ)| ≤ |(k : ℝ) - z| + |z| := by have := abs_add_le ((k : ℝ) - z) z; rwa [sub_add_cancel] at this
    have k2 : |(k : ℝ)| ≤ 2 * |z| + 2 * E := by nlinarith [abs_nonneg (k : ℝ)]
    have k3 : |(k : ℝ) - z| ≤ 2 * E + 2 * (ρ * W) := by
      have := mul_le_mul_of_nonneg_right k2 hW
      have := mul_le_mul_of_nonneg_right h2 hW
      nlinarith
    have e : Real.cos (2 * Real.pi * z) = Real.cos (2 * Real.pi * (z - k)) := by
      rw [← Real.cos_sub_int_mul_two_pi _ k]; congr 1; ring
    have b := one_sub_cos_le (2 * Real.pi * (z - k))
    rw [← e, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi), abs_sub_comm] at b
    have p := Real.pi_lt_d2
    have : 2 * Real.pi * |(k : ℝ) - z| ≤ 7 * |(k : ℝ) - z| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    nlinarith
  · have : 1 ≤ z ^ 2 / ρ ^ 2 := by
      rw [le_div_iff₀ (by positivity), one_mul, ← sq_abs z]; exact pow_le_pow_left₀ hρ.le h2 2
    nlinarith


theorem cosine_transfer {k : ℤ} {z e₁ e₂ v q θ ρ : ℝ}
    (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂) (hq : 0 ≤ q) (hθ : 0 ≤ θ) (hρ : 0 < ρ)
    (h : |(k : ℝ) - z| ≤ e₁ + e₂ + v + q) :
    1 - Real.cos (2 * Real.pi * z) ≤
      14 * (min e₁ 1 + min e₂ 1 + q) + 14 * (ρ + 2) * θ + 2 * (z ^ 2 / ρ ^ 2) +
        2 * (if θ * (1 + |(k : ℝ)|) < v then 1 else 0) := by
  have triv : 1 - Real.cos (2 * Real.pi * z) ≤ 2 := by linarith [Real.neg_one_le_cos (2 * Real.pi * z)]
  have q₁ : 0 ≤ min e₁ 1 := le_min he₁ zero_le_one
  have q₂ : 0 ≤ min e₂ 1 := le_min he₂ zero_le_one
  have z0 : 0 ≤ z ^ 2 / ρ ^ 2 := by positivity
  by_cases bad : θ * (1 + |(k : ℝ)|) < v
  · rw [if_pos bad]
    nlinarith [mul_nonneg hθ (show 0 ≤ ρ + 2 by linarith)]
  rw [if_neg bad, mul_zero, add_zero]
  by_cases hn₁ : e₁ ≤ 1
  · rw [min_eq_left hn₁]
    by_cases hn₂ : e₂ ≤ 1
    · rw [min_eq_left hn₂]
      have ec : |(k : ℝ) - z| ≤ (e₁ + e₂ + q + θ) + |(k : ℝ)| * θ := by
        linarith [le_of_not_gt bad]
      have result := cos_near k (by positivity : 0 ≤ e₁ + e₂ + q + θ) hθ hρ ec
      linarith
    · rw [min_eq_right (le_of_not_ge hn₂)]
      nlinarith [mul_nonneg hθ (show 0 ≤ ρ + 2 by linarith)]
  · rw [min_eq_right (le_of_not_ge hn₁)]
    nlinarith [mul_nonneg hθ (show 0 ≤ ρ + 2 by linarith)]

end Exchange
