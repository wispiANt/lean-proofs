module

public import Mathlib.Probability.Moments.MGFAnalytic
public import Joined.ContrastPositive

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace Window.Pairs
noncomputable section

theorem contrast_weighted_exp_law (v : ℝ≥0) (H l A : ℝ → ℝ)
    (C BH : ℝ) (_hC : 0 ≤ C) (hBH : 0 ≤ BH)
    (hHmeas : Measurable H) (hlmeas : Measurable l) (hAmeas : Measurable A)
    (hH : ∀ t, 0 ≤ H t ∧ H t ≤ BH) (hl : ∀ t, 0 ≤ l t ∧ l t ≤ 1)
    (hA : ∀ t, |A t| ≤ C * (1 + |t|)) :
    let ν := (gaussianReal 0 v).withDensity (fun t => (Real.toNNReal (l t * H t) : ℝ≥0∞))
    integrableExpSet A ν = Set.univ ∧
      mgf A ν = (fun w => ∫ t, (l t * H t) * Real.exp (w * A t) ∂gaussianReal 0 v) := by
  let μ := gaussianReal 0 v
  let Q (t : ℝ) : ℝ≥0 := Real.toNNReal (l t * H t)
  let ν := μ.withDensity (fun t => (Q t : ℝ≥0∞))
  have hQ : Measurable Q := (hlmeas.mul hHmeas).real_toNNReal
  have hQ' (t : ℝ) : (Q t : ℝ) = l t * H t := Real.coe_toNNReal _ (mul_nonneg (hl t).1 (hH t).1)
  have hmass (w : ℝ) : Integrable (fun t => (Q t : ℝ) * Real.exp (w * A t)) μ := by
    have hw := (contrast_exp_abs_integrable v (|w| * C)).const_mul
      (BH * Real.exp (|w| * C))
    refine hw.mono' (by fun_prop) (ae_of_all _ fun t => ?_)
    change ‖(Q t : ℝ) * Real.exp (w * A t)‖ ≤ (BH * Real.exp (|w| * C)) * Real.exp (|w| * C * |t|)
    rw [hQ', Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (hl t).1 (hH t).1) (Real.exp_pos _).le)]
    have hcoeff := mul_le_mul (hl t).2 (hH t).2 (hH t).1 (by norm_num : (0:ℝ) ≤ 1)
    have hEx : Real.exp (w * A t) ≤ Real.exp (|w| * C * (1 + |t|)) := by
      apply Real.exp_le_exp.mpr
      exact (le_abs_self _).trans (by rw [abs_mul, mul_assoc]; gcongr; exact hA t)
    calc
      _ ≤ BH * Real.exp (|w| * C * (1 + |t|)) := mul_le_mul
        (by simpa only [one_mul] using hcoeff) hEx (Real.exp_pos _).le hBH
      _ = _ := by rw [mul_add, mul_one, Real.exp_add]; ring
  have hset : integrableExpSet A ν = Set.univ := by
    apply Set.eq_univ_of_forall
    intro w
    apply (integrable_withDensity_iff_integrable_smul hQ).mpr
    simpa only [NNReal.smul_def, smul_eq_mul] using hmass w
  have hEq : mgf A ν = fun w => ∫ t, (l t * H t) * Real.exp (w * A t) ∂μ := by
    funext w
    rw [mgf, show ν = μ.withDensity (fun t => (Q t : ℝ≥0∞)) by rfl,
      integral_withDensity_eq_integral_smul hQ]
    simp only [NNReal.smul_def, smul_eq_mul, hQ']
  exact ⟨hset, hEq⟩

private theorem contrast_weighted_exp_analytic (v : ℝ≥0) (H l A : ℝ → ℝ)
    (C BH : ℝ) (hC : 0 ≤ C) (hBH : 0 ≤ BH)
    (hHmeas : Measurable H) (hlmeas : Measurable l) (hAmeas : Measurable A)
    (hH : ∀ t, 0 ≤ H t ∧ H t ≤ BH) (hl : ∀ t, 0 ≤ l t ∧ l t ≤ 1)
    (hA : ∀ t, |A t| ≤ C * (1 + |t|)) :
    AnalyticOnNhd ℝ (fun w => ∫ t, (l t * H t) * Real.exp (w * A t) ∂gaussianReal 0 v) Set.univ := by
  obtain ⟨hset, hEq⟩ := contrast_weighted_exp_law v H l A C BH hC hBH hHmeas hlmeas hAmeas hH hl hA
  rw [← hEq]
  intro w _
  exact analyticAt_mgf (by simp [hset])

/-- For every fixed variance, the derivative of the Gaussian
contrast correction is smooth. This uses the analytic moment
generating function of the positively weighted contrast law. -/
theorem contrast_correction_smooth (v : ℝ≥0)
    (H l A η : ℝ → ℝ) (C BH : ℝ)
    (hC : 0 ≤ C) (hBH : 0 ≤ BH)
    (hHmeas : Measurable H) (hlmeas : Measurable l) (hAmeas : Measurable A)
    (hH : ∀ t, 0 ≤ H t ∧ H t ≤ BH) (hl : ∀ t, 0 ≤ l t ∧ l t ≤ 1)
    (hA : ∀ t, |A t| ≤ C * (1 + |t|)) (hη : ContDiff ℝ 8 η) :
    ContDiff ℝ 8 (fun w => ∫ t, l t * H t * (η w * (Real.exp (A t * w) - 1)) ∂gaussianReal 0 v) := by
  let μ := gaussianReal 0 v
  let G (w : ℝ) := ∫ t, (l t * H t) * Real.exp (w * A t) ∂μ
  have hG : ContDiff ℝ 8 G :=
    (contrast_weighted_exp_analytic v H l A C BH hC hBH hHmeas hlmeas hAmeas hH hl hA).contDiff
  have hI₀ : Integrable (fun t => l t * H t) μ := (integrable_const BH).mono'
    (hlmeas.mul hHmeas).aestronglyMeasurable
    (ae_of_all _ fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hl t).1 (hH t).1)]
      simpa only [one_mul] using mul_le_mul (hl t).2 (hH t).2 (hH t).1 (by norm_num : (0:ℝ) ≤ 1))
  have hI (w : ℝ) : Integrable (fun t => (l t * H t) * Real.exp (w * A t)) μ := by
    have hi := (contrast_exp_abs_integrable v (|w| * C)).const_mul (BH * Real.exp (|w| * C))
    refine hi.mono' (by fun_prop) (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (hl t).1 (hH t).1) (Real.exp_pos _).le)]
    change _ ≤ (BH * Real.exp (|w| * C)) * Real.exp (|w| * C * |t|)
    have h₁ : l t * H t ≤ BH := by
      simpa only [one_mul] using mul_le_mul (hl t).2 (hH t).2 (hH t).1 (by norm_num : (0:ℝ) ≤ 1)
    have h₂ : Real.exp (w * A t) ≤ Real.exp (|w| * C * (1 + |t|)) := by
      apply Real.exp_le_exp.mpr
      exact (le_abs_self _).trans (by rw [abs_mul, mul_assoc]; gcongr; exact hA t)
    calc
      _ ≤ BH * Real.exp (|w| * C * (1 + |t|)) :=
        mul_le_mul h₁ h₂ (Real.exp_pos _).le hBH
      _ = _ := by rw [mul_add, mul_one, Real.exp_add]; ring
  have hEq : (fun w => ∫ t, l t * H t * (η w * (Real.exp (A t * w) - 1)) ∂μ) =
      fun w => η w * (G w - ∫ t, l t * H t ∂μ) := by
    funext w
    change _ = η w * ((∫ t, (l t * H t) * Real.exp (w * A t) ∂μ) - ∫ t, l t * H t ∂μ)
    rw [← integral_sub (hI w) hI₀, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with t
    rw [mul_comm (A t) w]
    ring
  rw [hEq]
  exact hη.mul (hG.sub contDiff_const)

/-- The partial derivative defining an allowed Gaussian contrast
weight is jointly C⁸ in the two real coordinates. -/
theorem compensated_derivative_smooth (v : ℝ≥0)
    (H l b A η : ℝ → ℝ) (κ C BH : ℝ)
    (hC : 0 ≤ C) (hBH : 0 ≤ BH)
    (hHd : ContDiff ℝ 8 H) (hld : ContDiff ℝ 8 l) (hbd : ContDiff ℝ 8 b)
    (hAd : ContDiff ℝ 8 A) (hηd : ContDiff ℝ 8 η)
    (hH : ∀ t, 0 ≤ H t ∧ H t ≤ BH) (hl : ∀ t, 0 ≤ l t ∧ l t ≤ 1)
    (hA : ∀ t, |A t| ≤ C * (1 + |t|)) (hη : ∀ w, 0 ≤ η w ∧ η w ≤ 1)
    (hηsupp : ∀ w, 2 ≤ |w| → η w = 0) :
    ContDiff ℝ 8 (fun tw : ℝ × ℝ =>
      deriv (compensatedWeight (gaussianReal 0 v) H l b A η κ tw.1) tw.2) := by
  let μ := gaussianReal 0 v
  let B (t : ℝ) := (BH * Real.exp (2 * C)) * Real.exp (2 * C * |t|)
  let m (w : ℝ) := ∫ x, l x * H x * (η w * (Real.exp (A x * w) - 1)) ∂μ
  let bmass := ∫ x, b x ∂μ
  have hB : Integrable B μ := (contrast_exp_abs_integrable v (2 * C)).const_mul _
  have hH' (t : ℝ) : |H t| ≤ BH := by rw [abs_of_nonneg (hH t).1]; exact (hH t).2
  have hl' (t : ℝ) : |l t| ≤ 1 := by rw [abs_of_nonneg (hl t).1]; exact (hl t).2
  have hη' (w : ℝ) : |η w| ≤ 1 := by rw [abs_of_nonneg (hη w).1]; exact (hη w).2
  have hdom := contrast_envelope H l A η C BH hC hH' hl' hA hη'
    (fun w hw => hηsupp w hw.le)
  have hm : ContDiff ℝ 8 m :=
    contrast_correction_smooth v H l A η C BH hC hBH hHd.continuous.measurable
      hld.continuous.measurable hAd.continuous.measurable hH hl hA hηd
  have hEq : (fun tw : ℝ × ℝ => deriv (compensatedWeight μ H l b A η κ tw.1) tw.2) =
      (fun tw : ℝ × ℝ => (H tw.1 + (l tw.1 * H tw.1 *
        (η tw.2 * (Real.exp (A tw.1 * tw.2) - 1)) - (b tw.1 / bmass) * m tw.2)) / (1 - κ)) := by
    funext tw
    exact (compensated_weight_derivative μ H l b A η B κ hHd.continuous.measurable
      hld.continuous.measurable hAd.continuous.measurable hηd.continuous hB hdom tw.1 tw.2).deriv
  change ContDiff ℝ 8 (fun tw : ℝ × ℝ => deriv (compensatedWeight μ H l b A η κ tw.1) tw.2)
  rw [hEq]
  fun_prop


end
end Window.Pairs
