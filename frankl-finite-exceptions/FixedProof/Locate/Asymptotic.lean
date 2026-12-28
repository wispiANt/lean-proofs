module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic

@[expose] public section

/-! Regime and width estimates shared by Lemma 50 and Theorem 56. -/

open Filter

namespace Locate

lemma pow64_of_log {ξ : ℝ} (hξ0 : 0 < ξ) : ∃ T : ℝ, 0 < T ∧ ∀ t w : ℝ, T ≤ t → 0 < w → t ^ ξ ≤ Real.log (2 * w) → t ^ (64 : ℕ) ≤ w := by
  have hlim := (tendsto_exp_div_rpow_atTop (64 / ξ)).eventually_ge_atTop 2
  obtain ⟨Y, hY⟩ := eventually_atTop.1 hlim
  refine ⟨(max Y 1) ^ ξ⁻¹, by positivity, fun t w ht hw hl => ?_⟩
  have t0 : 0 ≤ t := le_trans (by positivity) ht
  set y := t ^ ξ with hy
  have yY : max Y 1 ≤ y := by
    have := Real.rpow_le_rpow (by positivity) ht hξ0.le
    rwa [Real.rpow_inv_rpow (by positivity) hξ0.ne'] at this
  have y0 : 0 < y := lt_of_lt_of_le (by positivity) yY
  have h1 := hY y ((le_max_left _ _).trans yY)
  rw [le_div_iff₀ (by positivity)] at h1
  have e : y ^ (64 / ξ) = t ^ (64 : ℕ) := by
    rw [hy, ← Real.rpow_mul t0, mul_div_cancel₀ _ hξ0.ne']; norm_cast
  rw [e] at h1
  have h2 : Real.exp y ≤ 2 * w := by
    calc Real.exp y ≤ Real.exp (Real.log (2 * w)) := Real.exp_le_exp.2 hl
      _ = 2 * w := Real.exp_log (by positivity)
  linarith

lemma width_interior {n j : ℕ} {w δ : ℝ}
    (hw : 0 < w) (hwn : 2 * w ≤ n) (hδ : δ ≤ 1 / 8) (hj : |j / w - 1| ≤ δ) :
    0 < j ∧ j < n := by
  have hl := (abs_le.1 hj).1
  have hu := (abs_le.1 hj).2
  have h1 : (1 - δ) * w ≤ j := (le_div_iff₀ hw).1 (by linarith)
  have h2 : (j : ℝ) ≤ (1 + δ) * w := (div_le_iff₀ hw).1 (by linarith)
  have hd := mul_le_mul_of_nonneg_right hδ hw.le
  exact ⟨by exact_mod_cast (show (0 : ℝ) < j by nlinarith),
    by exact_mod_cast (show (j : ℝ) < n by nlinarith)⟩

end Locate
