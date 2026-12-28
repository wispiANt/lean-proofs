module

public import FixedProof.Compose.GaussianLift
public import FixedProof.Scores.Split43a

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators

namespace Last.Sc

/-- The coefficient and rate of the Gaussian partner in the slack estimate. -/
theorem gaussian_pop {r : ℕ} (hr : 3 ≤ r) {k : ℝ} (hk : 0 ≤ k) (Q y : ℝ) :
    Pop (-(1 / ((r : ℝ) - 1))) (sg r Q) (fun x => Real.exp (-k * x ^ 2)) y =
      (√(1 + 2 * k * (sg r Q) ^ 2))⁻¹ *
        Real.exp (-(k / (((r : ℝ) - 1) ^ 2 * (1 + 2 * k * (sg r Q) ^ 2))) * y ^ 2) := by
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hb : 0 < (r : ℝ) - 1 := by linarith
  have hd : 0 < 1 + 2 * k * (sg r Q) ^ 2 := by positivity
  unfold Pop LastTools.gau
  rw [Comp.gaussian_convolution hk]
  congr 1
  congr 1
  field_simp [hb.ne', hd.ne']
  <;> ring

/-- A narrower initial Gaussian and its normal average both have at least the
rate of the base Gaussian at small original energy. -/
theorem gaussian_partner_rate {r : ℕ} (hr : 3 ≤ r) {k Q : ℝ} (hk : 0 ≤ k)
    (hQ : 2 * (2 * k * ((r : ℝ) - 1) ^ 2) * (sg r Q) ^ 2 ≤ 1) :
    k ≤ 2 * k * ((r : ℝ) - 1) ^ 2 ∧
    k ≤ (2 * k * ((r : ℝ) - 1) ^ 2) /
      (((r : ℝ) - 1) ^ 2 * (1 + 2 * (2 * k * ((r : ℝ) - 1) ^ 2) * (sg r Q) ^ 2)) := by
  have r3 : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have b0 : (0 : ℝ) < r - 1 := by linarith
  have b1 : 1 ≤ ((r : ℝ) - 1) ^ 2 := by
    simpa using pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 by norm_num) (show 1 ≤ (r : ℝ) - 1 by linarith) 2
  constructor
  · nlinarith [mul_nonneg hk (show 0 ≤ ((r : ℝ) - 1) ^ 2 - 1 by linarith)]
  · rw [le_div_iff₀ (by positivity)]
    have b : 1 + 2 * (2 * k * ((r : ℝ) - 1) ^ 2) * (sg r Q) ^ 2 ≤ 2 := by linarith
    calc
      _ ≤ k * (((r : ℝ) - 1) ^ 2 * 2) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left b (sq_nonneg _)) hk
      _ = _ := by ring

end Last.Sc
