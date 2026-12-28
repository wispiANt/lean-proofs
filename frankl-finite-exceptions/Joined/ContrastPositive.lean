module

public import Joined.ContrastDerivative
public import Joined.ContrastTail

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Window.Pairs
noncomputable section

theorem contrast_envelope (H l A η : ℝ → ℝ) (C BH : ℝ)
    (hC : 0 ≤ C) (hH : ∀ t, |H t| ≤ BH) (hl : ∀ t, |l t| ≤ 1)
    (hA : ∀ t, |A t| ≤ C * (1 + |t|)) (hη : ∀ w, |η w| ≤ 1)
    (hηsupp : ∀ w, 2 < |w| → η w = 0) (t w : ℝ) :
    |l t * H t * (η w * (Real.exp (A t * w) - 1))| ≤
      (BH * Real.exp (2 * C)) * Real.exp (2 * C * |t|) := by
  have hBH : 0 ≤ BH := (abs_nonneg (H t)).trans (hH t)
  by_cases hw : |w| ≤ 2
  · have ht : |A t * w| ≤ 2 * C * (1 + |t|) := by
      rw [abs_mul]
      have h := mul_le_mul (hA t) hw (abs_nonneg _) (by positivity)
      linarith only [show |A t| * |w| ≤ 2 * C * (1 + |t|) by convert h using 1; ring]
    have hexp (x : ℝ) : |Real.exp x - 1| ≤ Real.exp |x| := by
      by_cases hx : 0 ≤ x
      · rw [abs_of_nonneg hx, abs_of_nonneg (by simp [hx])]
        linarith
      · have h := Real.exp_le_exp.mpr (le_of_not_ge hx)
        rw [Real.exp_zero] at h
        rw [abs_of_nonpos (sub_nonpos.mpr h)]
        have h' : 1 ≤ Real.exp |x| := by simpa using Real.exp_le_exp.mpr (abs_nonneg x)
        linarith [Real.exp_pos x]
    simp only [abs_mul]
    calc
      _ ≤ (1 * BH) * (1 * Real.exp |A t * w|) := by
        gcongr
        · exact hl t
        · exact hH t
        · exact hη w
        · exact hexp _
      _ ≤ BH * Real.exp (2 * C * (1 + |t|)) := by simp only [one_mul]; gcongr
      _ = _ := by rw [show 2 * C * (1 + |t|) = 2 * C + 2 * C * |t| by ring, Real.exp_add]; ring
  · rw [hηsupp w (lt_of_not_ge hw)]
    simp only [zero_mul, mul_zero, abs_zero]
    positivity

/-- An explicit upper bound on the derivative of the contrast
compensator. The Laplace parameter is independent of the variance. -/
theorem contrast_correction_bound (v : ℝ≥0)
    (H l A η : ℝ → ℝ) (C BH δ aTail : ℝ)
    (hHmeas : Measurable H) (hlmeas : Measurable l)
    (hAmeas : Measurable A) (_hηmeas : Measurable η)
    (hC : 0 ≤ C) (hBH : 0 ≤ BH) (hH : ∀ t, |H t| ≤ BH)
    (hl : ∀ t, |l t| ≤ 1) (hA : ∀ t, |A t| ≤ C * (1 + |t|))
    (hη : ∀ w, |η w| ≤ 1) (hηsupp : ∀ w, 2 < |w| → η w = 0)
    (hlsupp : ∀ t, |t| < δ → l t = 0) (hTail : 0 ≤ aTail) (w : ℝ) :
    |∫ t, l t * H t * (η w * (Real.exp (A t * w) - 1)) ∂gaussianReal 0 v| ≤
      (BH * Real.exp (2 * C)) *
        (2 * Real.exp (-aTail * δ + (v : ℝ) * (2 * C + aTail) ^ 2 / 2)) := by
  let f (t : ℝ) := l t * H t * (η w * (Real.exp (A t * w) - 1))
  let S := {t : ℝ | δ ≤ |t|}
  let E (t : ℝ) := Real.exp (2 * C * |t|)
  let K := BH * Real.exp (2 * C)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hS : MeasurableSet S := measurableSet_le measurable_const (by fun_prop)
  have hInt : Integrable (fun t => K * S.indicator E t) (gaussianReal 0 v) :=
    ((contrast_exp_abs_integrable v (2 * C)).indicator hS).const_mul K
  have hfe (t : ℝ) : |f t| ≤ K * S.indicator E t := by
    by_cases ht : δ ≤ |t|
    · rw [Set.indicator_of_mem (show t ∈ S from ht)]
      exact contrast_envelope H l A η C BH hC hH hl hA hη hηsupp t w
    · rw [Set.indicator_of_notMem (show t ∉ S from ht)]
      simp [f, hlsupp t (lt_of_not_ge ht)]
  have hf : Integrable f (gaussianReal 0 v) := hInt.mono' (by
    have hm : Measurable f := by dsimp [f]; fun_prop
    exact hm.aestronglyMeasurable) (ae_of_all _ fun t => by simpa only [Real.norm_eq_abs] using hfe t)
  calc
    _ ≤ ∫ t, |f t| ∂gaussianReal 0 v := abs_integral_le_integral_abs
    _ ≤ ∫ t, K * S.indicator E t ∂gaussianReal 0 v := integral_mono hf.abs hInt hfe
    _ ≤ _ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (contrast_gaussian_tail v (2*C) aTail δ hTail) hK

/-- The bump normalizer in §32.3 is bounded below by one minus an
explicit Gaussian tail bound. -/
theorem contrast_bump_mean_lower (v : ℝ≥0) (b : ℝ → ℝ) (δ aTail : ℝ)
    (hbmeas : Measurable b) (hb : ∀ t, 0 ≤ b t ∧ b t ≤ 1)
    (hone : ∀ t, |t| ≤ δ / 2 → b t = 1) (hTail : 0 ≤ aTail) :
    1 - 2 * Real.exp (-aTail * (δ / 2) + (v : ℝ) * aTail ^ 2 / 2) ≤
      ∫ t, b t ∂gaussianReal 0 v := by
  let S := {t : ℝ | δ / 2 ≤ |t|}
  let g : ℝ → ℝ := S.indicator (fun _ => 1)
  have hS : MeasurableSet S := measurableSet_le measurable_const (by fun_prop)
  have hg : Integrable g (gaussianReal 0 v) := (integrable_const (1 : ℝ)).indicator hS
  have hbi : Integrable b (gaussianReal 0 v) :=
    (integrable_const (1 : ℝ)).mono' hbmeas.aestronglyMeasurable (ae_of_all _ fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hb t).1]
      exact (hb t).2)
  have h₁ : (∫ t : ℝ, (1 : ℝ) ∂gaussianReal 0 v) ≤ ∫ t, b t + g t ∂gaussianReal 0 v := by
    apply integral_mono (integrable_const _) (hbi.add hg)
    intro t
    change 1 ≤ b t + S.indicator (fun _ => 1) t
    by_cases ht : t ∈ S
    · rw [Set.indicator_of_mem ht]
      linarith [(hb t).1]
    · rw [Set.indicator_of_notMem ht, add_zero, hone t]
      exact (lt_of_not_ge ht).le
  have h₂ : (∫ t, g t ∂gaussianReal 0 v) ≤
      2 * Real.exp (-aTail * (δ / 2) + (v : ℝ) * aTail ^ 2 / 2) := by
    simpa [g, S] using contrast_gaussian_tail v 0 aTail (δ/2) hTail
  rw [integral_const, integral_add hbi hg] at h₁
  simp only [probReal_univ, one_smul] at h₁
  linarith only [h₁, h₂]

/-- The contrast weight in §32.3 is normalized, differentiable in
the sum variable, and has nonnegative derivative and common tails.
The finite numerical conditions are the bump and compensator
bounds before taking the small-variance limit. -/
theorem compensated_gaussian_positivity (v : ℝ≥0)
    (H l b A η : ℝ → ℝ) (κ C BH δ low aTail : ℝ)
    (hκ : κ < 1) (hC : 0 ≤ C) (hBH : 0 ≤ BH) (hTail : 0 ≤ aTail)
    (hHmeas : Measurable H) (hlmeas : Measurable l) (hbmeas : Measurable b)
    (hAmeas : Measurable A) (hηcont : Continuous η)
    (hH : ∀ t, 0 ≤ H t ∧ H t ≤ BH) (hl : ∀ t, 0 ≤ l t ∧ l t ≤ 1)
    (hb : ∀ t, 0 ≤ b t ∧ b t ≤ 1) (hη : ∀ w, 0 ≤ η w ∧ η w ≤ 1)
    (hA : ∀ t, |A t| ≤ C * (1 + |t|))
    (hlsupp : ∀ t, |t| ≤ δ → l t = 0) (hbsupp : ∀ t, δ < |t| → b t = 0)
    (hηsupp : ∀ w, 2 ≤ |w| → η w = 0) (hlow : ∀ t, |t| ≤ δ → low ≤ H t)
    (hHmass : ∫ t, H t ∂gaussianReal 0 v = 1 - κ)
    (hbmass : 1 / 2 ≤ ∫ t, b t ∂gaussianReal 0 v)
    (hsmall : 2 * ((BH * Real.exp (2 * C)) *
        (2 * Real.exp (-aTail * δ + (v : ℝ) * (2 * C + aTail) ^ 2 / 2))) ≤ low) :
    let F := compensatedWeight (gaussianReal 0 v) H l b A η κ
    (∀ t, F t 0 = 0 ∧ Differentiable ℝ (F t)) ∧
    (∀ t w, 0 ≤ deriv (F t) w) ∧
    (∀ w, ∫ t, F t w ∂gaussianReal 0 v = w) ∧
    (∀ t w, 2 ≤ |w| → deriv (F t) w = H t / (1 - κ)) := by
  let μ := gaussianReal 0 v
  let F := compensatedWeight μ H l b A η κ
  let g (t : ℝ) := b t / (∫ x, b x ∂μ)
  let m (w : ℝ) := ∫ t, l t * H t * (η w * (Real.exp (A t * w) - 1)) ∂μ
  let B (t : ℝ) := (BH * Real.exp (2 * C)) * Real.exp (2 * C * |t|)
  have hB : Integrable B μ := (contrast_exp_abs_integrable v (2 * C)).const_mul _
  have hH' (t : ℝ) : |H t| ≤ BH := by rw [abs_of_nonneg (hH t).1]; exact (hH t).2
  have hl' (t : ℝ) : |l t| ≤ 1 := by rw [abs_of_nonneg (hl t).1]; exact (hl t).2
  have hη' (w : ℝ) : |η w| ≤ 1 := by rw [abs_of_nonneg (hη w).1]; exact (hη w).2
  have hsupp' (w : ℝ) (hw : 2 < |w|) := hηsupp w hw.le
  have hdom := contrast_envelope H l A η C BH hC hH' hl' hA hη' hsupp'
  have hder (t w : ℝ) : HasDerivAt (F t)
      ((H t + (l t * H t * (η w * (Real.exp (A t * w) - 1)) - g t * m w)) /
        (1 - κ)) w :=
    compensated_weight_derivative μ H l b A η B κ hHmeas hlmeas hAmeas hηcont hB hdom t w
  have hbpos : 0 < ∫ t, b t ∂μ := lt_of_lt_of_le (by norm_num : 0 < (1 : ℝ)/2) hbmass
  have hg (t : ℝ) : 0 ≤ g t ∧ g t ≤ 2 := by
    refine ⟨div_nonneg (hb t).1 hbpos.le, (div_le_iff₀ hbpos).mpr ?_⟩
    linarith only [hbmass, (hb t).2]
  have hpos (t w : ℝ) : 0 ≤ deriv (F t) w := by
    rw [(hder t w).deriv]
    apply div_nonneg _ (sub_nonneg.mpr hκ.le)
    have hm : 2 * |m w| ≤ low := by
      refine (mul_le_mul_of_nonneg_left ?_ (by norm_num : 0 ≤ (2 : ℝ))).trans hsmall
      exact contrast_correction_bound v H l A η C BH δ aTail hHmeas hlmeas hAmeas
        hηcont.measurable hC hBH hH' hl' hA hη' hsupp' (fun t ht => hlsupp t ht.le) hTail w
    apply compensated_weight_derivative_nonneg _ _ _ _ _ _ low 2
      (hH t).1 (hl t).1 (hl t).2 (hη w).1 (hη w).2 (hg t).1 (hg t).2 (by norm_num) _ hm
    intro hgt
    have ht : |t| ≤ δ := by
      by_contra! h
      exact hgt (by simp [g, hbsupp t h])
    exact ⟨hlsupp t ht, hlow t ht⟩
  have hHi : Integrable H μ := (integrable_const BH).mono' hHmeas.aestronglyMeasurable
    (ae_of_all _ fun t => by simpa only [Real.norm_eq_abs] using hH' t)
  have hbi : Integrable b μ := (integrable_const (1 : ℝ)).mono' hbmeas.aestronglyMeasurable
    (ae_of_all _ fun t => by rw [Real.norm_eq_abs, abs_of_nonneg (hb t).1]; exact (hb t).2)
  obtain ⟨hzero, hmass⟩ := compensated_weight_normalization μ H l b A η κ hHi hbi
    hHmass hbpos.ne' hκ.ne
    (fun w => (compensated_moment_derivative μ H l A η B hHmeas hlmeas hAmeas hηcont hB hdom w).1)
  change (∀ t, F t 0 = 0 ∧ Differentiable ℝ (F t)) ∧ _
  refine ⟨fun t => ⟨hzero t, fun w => (hder t w).differentiableAt⟩, hpos, hmass, ?_⟩
  intro t w hw
  rw [(hder t w).deriv]
  simp [m, hηsupp w hw]


end
end Window.Pairs
