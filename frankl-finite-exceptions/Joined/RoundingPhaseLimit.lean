module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Joined.RoundingContraction

@[expose] public section

open Finset Filter
open scoped Topology

namespace WindowRanks

/-- A phase is close to one when its real argument is close to a
specified integer. The estimate is uniform in that integer. -/
theorem norm_phase_sub_one_le (x : ℝ) (z : ℤ) :
    ‖Complex.exp ((↑(2 * Real.pi * x) : ℂ) * Complex.I) - 1‖ ≤
      2 * Real.pi * |x - (z : ℝ)| := by
  have hperiod : Complex.exp ((↑(2 * Real.pi * (z : ℝ)) : ℂ) * Complex.I) = 1 := by
    push_cast
    rw [show (2 * (Real.pi : ℂ) * (z : ℂ)) * Complex.I =
      (z : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by ring, Complex.exp_int_mul]
    simp [Complex.exp_two_pi_mul_I]
  have he : (↑(2 * Real.pi * x) : ℂ) * Complex.I =
      (↑(2 * Real.pi * (x - (z : ℝ))) : ℂ) * Complex.I +
        (↑(2 * Real.pi * (z : ℝ)) : ℂ) * Complex.I := by push_cast; ring
  rw [he, Complex.exp_add, hperiod, mul_one, mul_comm _ Complex.I]
  rw [Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have H : |Real.sin (2 * Real.pi * (x - (z : ℝ)) / 2)| ≤ |2 * Real.pi * (x - (z : ℝ)) / 2| := Real.abs_sin_le_abs
  have H' := mul_le_mul_of_nonneg_left H (by norm_num : (0 : ℝ) ≤ 2)
  refine H'.trans_eq ?_
  rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  ring

/-- Convergence in finite probability to integer-valued variables
makes the expected phase converge to one. -/
theorem phase_limit_of_integer_approximation {Ω : ℕ → Type*} [∀ i, Fintype (Ω i)]
    (w x : (i : ℕ) → Ω i → ℝ) (z : (i : ℕ) → Ω i → ℤ)
    (hw : ∀ i a, 0 ≤ w i a) (hw₁ : ∀ i, ∑ a, w i a = 1)
    (hApprox : ∀ δ : ℝ, 0 < δ → Tendsto
      (fun i => ∑ a, if δ < |x i a - (z i a : ℝ)| then w i a else 0) atTop (𝓝 0)) :
    Tendsto (fun i => ‖(∑ a, (w i a : ℂ) *
      Complex.exp ((↑(2 * Real.pi * x i a) : ℂ) * Complex.I)) - 1‖) atTop (𝓝 0) := by
  let E i a := Complex.exp ((↑(2 * Real.pi * x i a) : ℂ) * Complex.I)
  have hNorm (i : ℕ) (a : Ω i) : ‖E i a‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hTotal (i : ℕ) : (∑ a, (w i a : ℂ)) = 1 := by exact_mod_cast hw₁ i
  apply tendsto_iff_norm_sub_tendsto_zero.mp
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε / (4 * Real.pi)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  filter_upwards [(tendsto_order.mp (hApprox δ hδ)).2 (ε / 4) (by positivity)] with i hi
  change dist (∑ a, (w i a : ℂ) * E i a) 1 < ε
  rw [dist_eq_norm, ← hTotal i, ← sum_sub_distrib]
  calc
    _ ≤ ∑ a, ‖(w i a : ℂ) * E i a - (w i a : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ a, ((2 * Real.pi * δ) * w i a +
        2 * (if δ < |x i a - (z i a : ℝ)| then w i a else 0)) := by
      apply sum_le_sum
      intro a _
      rw [← mul_sub_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw i a)]
      split_ifs with h
      · have H : ‖E i a - 1‖ ≤ 2 := by
          simpa [hNorm i a, one_add_one_eq_two] using (norm_sub_le (E i a) (1 : ℂ))
        calc
          _ ≤ w i a * 2 := mul_le_mul_of_nonneg_left H (hw i a)
          _ ≤ _ := by nlinarith only [mul_nonneg (show 0 ≤ 2 * Real.pi * δ by positivity) (hw i a)]
      · have H := (norm_phase_sub_one_le (x i a) (z i a)).trans
            (mul_le_mul_of_nonneg_left (le_of_not_gt h) (by positivity : 0 ≤ 2 * Real.pi))
        change ‖E i a - 1‖ ≤ 2 * Real.pi * δ at H
        rw [mul_zero, add_zero, mul_comm (2 * Real.pi * δ) (w i a)]
        exact mul_le_mul_of_nonneg_left H (hw i a)
    _ = ε / 2 + 2 * (∑ a, if δ < |x i a - (z i a : ℝ)| then w i a else 0) := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, hw₁, mul_one]
      congr 1
      dsimp [δ]
      field_simp [Real.pi_ne_zero]
      norm_num
    _ < ε := by linarith only [hi]

/-- If a mixture of conditional phase factors tends to one and each
factor contracts by the exponential of its active mass, uniform
second moments force the expected active mass to tend to zero. -/
theorem active_mass_of_phase_limit {Ω : ℕ → Type*} [∀ i, Fintype (Ω i)]
    (w f : (i : ℕ) → Ω i → ℝ) (phase : (i : ℕ) → Ω i → ℂ)
    (hw : ∀ i x, 0 ≤ w i x) (hw₁ : ∀ i, ∑ x, w i x = 1)
    (hf : ∀ i x, 0 ≤ f i x) (hPhase : ∀ i x, ‖phase i x‖ ≤ Real.exp (-f i x))
    (C : ℝ) (hC : 0 ≤ C)
    (hMoment : ∀ᶠ i in atTop, ∑ x, w i x * (f i x)^2 ≤ C)
    (hLimit : Tendsto (fun i => ‖(∑ x, (w i x : ℂ) * phase i x) - 1‖) atTop (𝓝 0)) :
    Tendsto (fun i => ∑ x, w i x * f i x) atTop (𝓝 0) := by
  apply contraction_mean_tends_zero w f hw hf C hC hMoment
  have hNorm (i : ℕ) : ‖∑ x, (w i x : ℂ) * phase i x‖ ≤ ∑ x, w i x * Real.exp (-f i x) := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw i x)]
    exact mul_le_mul_of_nonneg_left (hPhase i x) (hw i x)
  have hGap (i : ℕ) : 0 ≤ ∑ x, w i x * (1 - Real.exp (-f i x)) :=
    sum_nonneg fun x _ => mul_nonneg (hw i x)
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf i x))))
  have hGap' (i : ℕ) :
      ∑ x, w i x * (1 - Real.exp (-f i x)) ≤ 1 - ‖∑ x, (w i x : ℂ) * phase i x‖ := by
    simp only [mul_sub, mul_one, sum_sub_distrib, hw₁]
    exact sub_le_sub_left (hNorm i) 1
  have hUpper : Tendsto (fun i => 1 - ‖∑ x, (w i x : ℂ) * phase i x‖) atTop (𝓝 0) := by
    have hComplex := tendsto_iff_norm_sub_tendsto_zero.mpr hLimit
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hComplex.norm
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUpper hGap hGap'

end WindowRanks
