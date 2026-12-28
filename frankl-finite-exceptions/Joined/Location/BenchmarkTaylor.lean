module

public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Tactic

@[expose] public section

namespace Location

open Finset Filter
open scoped Topology

private theorem log_remainder_bound {u : ℝ} (hu : |u| ≤ 1 / 2) (k : ℕ) :
    |(∑ i ∈ range k, (-u) ^ (i + 1) / (i + 1)) + Real.log (1 + u)| ≤
      2 * |u| ^ (k + 1) := by
  have hsmall : |-u| < 1 := by rw [abs_neg]; linarith
  have h := Real.abs_log_sub_add_sum_range_le hsmall k
  rw [abs_neg, sub_neg_eq_add] at h
  apply h.trans
  have hd : 0 < 1 - |u| := by linarith
  apply (div_le_iff₀ hd).2
  nlinarith only [mul_nonneg (pow_nonneg (abs_nonneg u) (k + 1))
    (show 0 ≤ 1 - 2 * |u| by linarith)]

private theorem log_linear_remainder {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u) - u| ≤ 2 * |u|^2 := by
  simpa [sum_range_succ, sub_eq_add_neg, add_comm] using log_remainder_bound hu 1

private theorem log_cubic_remainder {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u) - (u - u^2 / 2 + u^3 / 3)| ≤ 2 * |u|^4 := by
  have h := log_remainder_bound hu 3
  convert h using 1
  congr 1
  norm_num [sum_range_succ]
  ring

/-- The entropy term for one cell of the benchmark. The cubic correction is
signed, while the fourth-order remainder is controlled by an absolute bound. -/
theorem benchmark_entropy_remainder {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |(1 + u) * Real.log (1 + u) - (u + u^2 / 2 - u^3 / 6)| ≤ 4 * |u|^4 := by
  have hu' := abs_le.mp hu
  have hp : 0 ≤ 1 + u := by linarith [hu'.1]
  have herror := log_cubic_remainder hu
  calc
    _ = |(1 + u) * (Real.log (1 + u) - (u - u^2 / 2 + u^3 / 3)) + u^4 / 3| := by
      congr 1
      ring
    _ ≤ |(1 + u) * (Real.log (1 + u) - (u - u^2 / 2 + u^3 / 3))| + |u^4 / 3| :=
      abs_add_le ..
    _ ≤ (1 + u) * (2 * |u|^4) + |u|^4 / 3 := by
      rw [abs_mul, abs_of_nonneg hp, abs_div, abs_pow, abs_of_nonneg (by norm_num : 0 ≤ (3 : ℝ))]
      exact add_le_add (mul_le_mul_of_nonneg_left herror hp) le_rfl
    _ ≤ _ := by
      have ht : 0 ≤ (1 / 2 - u) * |u|^4 := mul_nonneg (by linarith only [hu'.2])
        (pow_nonneg (abs_nonneg u) 4)
      nlinarith only [ht, pow_nonneg (abs_nonneg u) 4]

/-- The one-cell contribution after taking out the base value, the exact
linear term, and the quadratic, cubic and half-log corrections. The bound
is in terms of relative cell displacement u, so it is uniform in the mean. -/
theorem benchmark_stirling_cell_remainder {a u : ℝ} (ha : 0 ≤ a) (hu : |u| ≤ 1 / 2) :
    |(a * (1 + u) + 1 / 2) * Real.log (1 + u) -
        (a * (u + u^2 / 2 - u^3 / 6) + u / 2)| ≤
      4 * a * |u|^4 + |u|^2 := by
  calc
    _ = |a * ((1 + u) * Real.log (1 + u) - (u + u^2 / 2 - u^3 / 6)) +
        (1 / 2 : ℝ) * (Real.log (1 + u) - u)| := by
      congr 1
      ring
    _ ≤ |a * ((1 + u) * Real.log (1 + u) - (u + u^2 / 2 - u^3 / 6))| +
        |(1 / 2 : ℝ) * (Real.log (1 + u) - u)| := abs_add_le ..
    _ ≤ a * (4 * |u|^4) + (1 / 2 : ℝ) * (2 * |u|^2) := by
      simp only [abs_mul, abs_of_nonneg ha, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact add_le_add (mul_le_mul_of_nonneg_left (benchmark_entropy_remainder hu) ha)
        (mul_le_mul_of_nonneg_left (log_linear_remainder hu) (by norm_num))
    _ = _ := by ring

/-- The finite logarithmic Stirling remainder from the stepwise Robbins
bound in Mathlib. The positive error at n is bounded by 1/(12n). -/
theorem benchmark_log_factorial_remainder (n : ℕ) (hn : 0 < n) :
    |Real.log (n.factorial : ℝ) -
      (n * Real.log n - n + Real.log n / 2 + Real.log (2 * Real.pi) / 2)| ≤
        1 / (12 * n) := by
  let a (k : ℕ) := Real.log (Stirling.stirlingSeq k)
  let e (k : ℕ) := 1 / (12 * (k : ℝ))
  have htelescope (k : ℕ) : a n - a (n + k) ≤ e n - e (n + k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep := Stirling.log_stirlingSeq_sdiff_le (n + k)
      change a (n + k) - a (n + k + 1) ≤ _ at hstep
      have hk : (0 : ℝ) < (n + k : ℕ) := by exact_mod_cast (show 0 < n + k by omega)
      have he : (1 : ℝ) / (12 * ((n + k : ℕ) : ℝ) * (((n + k : ℕ) : ℝ) + 1)) =
          e (n + k) - e (n + k + 1) := by
        simp only [e, Nat.cast_add, Nat.cast_one] at *
        have hkn : (n : ℝ) + k + 1 ≠ 0 := by positivity
        field_simp [hk.ne', hkn]
        ring
      rw [he] at hstep
      simp only [← Nat.add_assoc]
      linarith only [ih, hstep]
  have hπ : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hlim : Tendsto (fun k : ℕ => a (n + k)) atTop (𝓝 (Real.log (Real.sqrt Real.pi))) := by
    have hk : Tendsto (fun k : ℕ => n + k) atTop atTop :=
      tendsto_atTop_mono (fun k => Nat.le_add_left k n) tendsto_id
    exact (Real.continuousAt_log hπ.ne').tendsto.comp (Stirling.tendsto_stirlingSeq_sqrt_pi.comp hk)
  have hupper : a n - e n ≤ Real.log (Real.sqrt Real.pi) := by
    apply ge_of_tendsto hlim
    exact Eventually.of_forall fun k => by
      linarith only [htelescope k, show 0 ≤ e (n + k) by dsimp [e]; positivity]
  have hlower : Real.log (Real.sqrt Real.pi) ≤ a n :=
    Real.log_le_log hπ (Stirling.sqrt_pi_le_stirlingSeq hn.ne')
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hrewrite : a n - Real.log (Real.sqrt Real.pi) =
      Real.log (n.factorial : ℝ) -
        (n * Real.log n - n + Real.log n / 2 + Real.log (2 * Real.pi) / 2) := by
    unfold a
    rw [Stirling.log_stirlingSeq_formula, Real.log_sqrt Real.pi_pos.le,
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hn'.ne',
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) Real.pi_pos.ne',
      Real.log_div hn'.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  rw [← hrewrite, abs_of_nonneg (sub_nonneg.mpr hlower)]
  linarith only [hupper, show e n = 1 / (12 * (n : ℝ)) from rfl]

/-- Stirling's formula at the integer count in a single cell, expanded around
its real expected count. This separates the finite Stirling error from the
Taylor errors needed for the simultaneous four-cell expansion. -/
theorem benchmark_log_factorial_cell (k : ℕ) (hk : 0 < k) (a u : ℝ)
    (ha : 0 < a) (hu : |u| ≤ 1 / 2) (hcount : (k : ℝ) = a * (1 + u)) :
    |Real.log (k.factorial : ℝ) -
      ((a + 1 / 2) * Real.log a - a + Real.log (2 * Real.pi) / 2 +
        a * u * Real.log a + a * (u^2 / 2 - u^3 / 6) + u / 2)| ≤
      1 / (12 * k) + 4 * a * |u|^4 + |u|^2 := by
  let main := (k : ℝ) * Real.log k - k + Real.log k / 2 + Real.log (2 * Real.pi) / 2
  let approx := (a + 1 / 2) * Real.log a - a + Real.log (2 * Real.pi) / 2 +
    a * u * Real.log a + a * (u^2 / 2 - u^3 / 6) + u / 2
  have hp : 0 < 1 + u := by linarith [(abs_le.mp hu).1]
  have he : main - approx =
      (a * (1 + u) + 1 / 2) * Real.log (1 + u) -
        (a * (u + u^2 / 2 - u^3 / 6) + u / 2) := by
    dsimp [main, approx]
    rw [hcount, Real.log_mul ha.ne' hp.ne']
    ring
  change |Real.log (k.factorial : ℝ) - approx| ≤ _
  calc
    _ = |(Real.log (k.factorial : ℝ) - main) + (main - approx)| := by
      congr 1
      ring
    _ ≤ |Real.log (k.factorial : ℝ) - main| + |main - approx| := abs_add_le ..
    _ ≤ 1 / (12 * k) + (4 * a * |u|^4 + |u|^2) := by
      rw [he]
      exact add_le_add (benchmark_log_factorial_remainder k hk)
        (benchmark_stirling_cell_remainder ha.le hu)
    _ = _ := by ring

end Location
