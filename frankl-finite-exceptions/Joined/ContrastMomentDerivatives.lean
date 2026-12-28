module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Probability.Moments.MGFAnalytic
public import Joined.ContrastSmooth

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace Window.Pairs
noncomputable section

/-- Uniform absolute bounds for the derivatives of the analytic
moment term in §32.3. The constants are explicit in a fixed
variance bound and the coefficient envelope. -/
theorem contrast_weighted_exp_derivatives (v : ℝ≥0) (H l A : ℝ → ℝ)
    (C BH : ℝ) (hC : 0 ≤ C) (hBH : 0 ≤ BH)
    (hHmeas : Measurable H) (hlmeas : Measurable l) (hAmeas : Measurable A)
    (hH : ∀ t, 0 ≤ H t ∧ H t ≤ BH) (hl : ∀ t, 0 ≤ l t ∧ l t ≤ 1)
    (hA : ∀ t, |A t| ≤ C * (1 + |t|)) :
    ∀ w : ℝ, |w| ≤ 2 → ∀ j : ℕ,
      |iteratedDeriv j (fun u => ∫ t, (l t * H t) * Real.exp (u * A t) ∂gaussianReal 0 v) w| ≤
        (BH * j.factorial * Real.exp (3*C)) * (2 * Real.exp ((v : ℝ) * (3*C)^2 / 2)) := by
  let μ := gaussianReal 0 v
  let Q (t : ℝ) : ℝ≥0 := Real.toNNReal (l t * H t)
  let ν := μ.withDensity (fun t => (Q t : ℝ≥0∞))
  have hQ : Measurable Q := (hlmeas.mul hHmeas).real_toNNReal
  have hQ' (t : ℝ) : (Q t : ℝ) = l t * H t := Real.coe_toNNReal _ (mul_nonneg (hl t).1 (hH t).1)
  obtain ⟨hset, hEq⟩ := contrast_weighted_exp_law v H l A C BH hC hBH hHmeas hlmeas hAmeas hH hl hA
  rw [← hEq]
  intro w hw j
  change integrableExpSet A ν = Set.univ at hset
  have hw' : w ∈ interior (integrableExpSet A ν) := by simp [hset]
  rw [iteratedDeriv_mgf hw' j,
    show ν = μ.withDensity (fun t => (Q t : ℝ≥0∞)) by rfl,
    integral_withDensity_eq_integral_smul hQ]
  simp only [NNReal.smul_def, smul_eq_mul, hQ']
  let K : ℝ := BH * j.factorial * Real.exp (3*C)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hEnvelope : Integrable (fun t : ℝ => K * Real.exp (3*C*|t|)) μ :=
    (contrast_exp_abs_integrable v (3*C)).const_mul K
  have hbound (t : ℝ) :
      |(l t * H t) * (A t ^ j * Real.exp (w * A t))| ≤ K * Real.exp (3*C*|t|) := by
    have hlH : 0 ≤ l t * H t := mul_nonneg (hl t).1 (hH t).1
    have hlBH : l t * H t ≤ BH := by
      simpa only [one_mul] using mul_le_mul (hl t).2 (hH t).2 (hH t).1 (by norm_num : (0:ℝ) ≤ 1)
    have hfact : 0 < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
    have hpow := (div_le_iff₀ hfact).mp (Real.pow_div_factorial_le_exp |A t| (abs_nonneg (A t)) j)
    have he : |A t| + w * A t ≤ 3*C*(1+|t|) := by
      have h := (le_abs_self (w * A t)).trans (by rw [abs_mul]; gcongr : |w * A t| ≤ 2 * |A t|)
      linarith only [h, hA t]
    simp only [abs_mul, abs_of_nonneg hlH, abs_pow, abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ BH * (Real.exp |A t| * j.factorial * Real.exp (w * A t)) := by gcongr
      _ = BH * j.factorial * Real.exp (|A t| + w*A t) := by rw [Real.exp_add]; ring
      _ ≤ BH * j.factorial * Real.exp (3*C*(1+|t|)) := by gcongr
      _ = _ := by dsimp [K]; rw [mul_add, mul_one, Real.exp_add]; ring
  have hf : Integrable (fun t => (l t * H t) * (A t ^ j * Real.exp (w * A t))) μ := by
    refine hEnvelope.mono' ?_ (ae_of_all _ fun t => by simpa only [Real.norm_eq_abs] using hbound t)
    have hm : Measurable (fun t => (l t * H t) * (A t ^ j * Real.exp (w * A t))) := by fun_prop
    exact hm.aestronglyMeasurable
  calc
    _ ≤ ∫ t, |(l t * H t) * (A t ^ j * Real.exp (w * A t))| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ t, K * Real.exp (3*C*|t|) ∂μ := integral_mono hf.abs hEnvelope hbound
    _ ≤ _ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (gaussian_exp_abs_mean v (3*C)) hK

end
end Window.Pairs
