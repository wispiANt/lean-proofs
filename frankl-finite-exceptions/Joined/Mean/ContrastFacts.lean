module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Joined.Mean.PairPointwise
public import Joined.PairDefinitions

@[expose] public section

/-! The compensated primitive of the contrast weight in §33.2: it is nonnegative, equals the
exponential primitive for small `w`, and the mean of the correction is small. -/

open WindowLong Window.Pairs MeasureTheory ProbabilityTheory
open scoped NNReal

namespace WindowMean

/-- The function which is integrated in the compensation. -/
noncomputable def rawPart (l H η : ℝ → ℝ) (t w : ℝ) : ℝ :=
  l t*H t*contrastPrimitive contrastRate η t w

theorem contrastPrimitive_facts {η : ℝ → ℝ} (hη : ∀ s, 0 ≤ η s ∧ η s ≤ 1) (hηc : Continuous η)
    (h1 : ∀ s, |s| ≤ 1 → η s = 1) (h0 : ∀ s, 2 ≤ |s| → η s = 0) (t : ℝ) :
    (∀ w, 0 ≤ contrastPrimitive contrastRate η t w) ∧
    (∀ w, |w| ≤ 1 → contrastPrimitive contrastRate η t w = expPrim (contrastRate t) w) ∧
    ∀ w, contrastPrimitive contrastRate η t w ≤ 2*Real.exp (2*contrastRate t) := by
  have hA := (contrastRate_bounds t).1
  set A := contrastRate t with hAd
  let f : ℝ → ℝ := fun s => η s*(Real.exp (A*s)-1)
  have hf : Continuous f := by fun_prop
  have hc (w : ℝ) : contrastPrimitive contrastRate η t w = ∫ s in (0:ℝ)..w, f s := rfl
  have hp (s : ℝ) (hs : 0 ≤ s) : 0 ≤ f s :=
    mul_nonneg (hη s).1 (sub_nonneg.mpr (Real.one_le_exp (by positivity)))
  have hn (s : ℝ) (hs : s ≤ 0) : f s ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (hη s).1
      (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hA.le hs)))
  have hpos (w : ℝ) : 0 ≤ ∫ s in (0:ℝ)..w, f s := by
    rcases le_total 0 w with h | h
    · exact intervalIntegral.integral_nonneg h fun s hs => hp s hs.1
    · rw [intervalIntegral.integral_symm]
      have : ∫ s in w..0, f s ≤ 0 := by
        have := intervalIntegral.integral_nonneg (μ := volume) (f := fun s => -f s) h
          fun s hs => neg_nonneg.mpr (hn s hs.2)
        rw [intervalIntegral.integral_neg] at this; linarith
      linarith
  have hsmall (w : ℝ) (hw : |w| ≤ 2) : ∫ s in (0:ℝ)..w, f s ≤ 2*Real.exp (2*A) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := w)
      (C := Real.exp (2*A)) (f := f) (fun s hs => by
        have hs' : |s| ≤ 2 := by
          refine le_trans ?_ hw
          rcases le_total 0 w with h | h
          · rw [Set.uIoc_of_le h] at hs
            rw [abs_of_pos hs.1,abs_of_nonneg h]; exact hs.2
          · rw [Set.uIoc_of_ge h] at hs
            rw [abs_of_nonpos hs.2,abs_of_nonpos h]; linarith [hs.1]
        have h₁ : Real.exp (A*s) ≤ Real.exp (2*A) := Real.exp_le_exp.mpr (by
          nlinarith [(abs_le.mp hs').2])
        have h₂ := Real.exp_pos (A*s)
        have h₃ : 1 ≤ Real.exp (2*A) := Real.one_le_exp (by positivity)
        rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hη s).1]
        calc _ ≤ 1*Real.exp (2*A) := mul_le_mul (hη s).2
              (abs_le.mpr ⟨by linarith,by linarith⟩) (abs_nonneg _) zero_le_one
          _ = _ := one_mul _)
    rw [sub_zero] at h
    calc _ ≤ _ := (le_abs_self _).trans h
      _ ≤ Real.exp (2*A)*2 := by gcongr
      _ = _ := by ring
  have hend (p w : ℝ) (h : ∀ s ∈ Set.uIcc p w, f s = 0) :
      ∫ s in (0:ℝ)..w, f s = ∫ s in (0:ℝ)..p, f s := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 p)
      (hf.intervalIntegrable p w),intervalIntegral.integral_congr (g := fun _ => 0) h]
    simp
  refine ⟨fun w => by rw [hc]; exact hpos w,fun w hw => ?_,fun w => ?_⟩
  · rw [hc,expPrim_eq hA.ne']
    refine intervalIntegral.integral_congr fun s hs => ?_
    have : |s| ≤ 1 := by
      have h₁ := Set.uIcc_subset_uIcc (a₁ := (0:ℝ)) (b₁ := w) (a₂ := -1) (b₂ := 1)
        (by simp) (by rw [Set.uIcc_of_le (by norm_num)]; exact abs_le.mp hw) hs
      rw [Set.uIcc_of_le (by norm_num)] at h₁
      exact abs_le.mpr h₁
    simp only [f,h1 s this,one_mul]
  · rw [hc]
    by_cases hw : |w| ≤ 2
    · exact hsmall w hw
    rw [not_le] at hw
    rcases le_total 0 w with h | h
    · rw [abs_of_nonneg h] at hw
      rw [hend 2 w fun s hs => by
        rw [Set.uIcc_of_le hw.le] at hs
        simp only [f]; rw [h0 s (hs.1.trans (le_abs_self _)),zero_mul]]
      exact hsmall 2 (by norm_num)
    · rw [abs_of_nonpos h] at hw
      rw [hend (-2) w fun s hs => by
        rw [Set.uIcc_of_ge (by linarith)] at hs
        simp only [f]; rw [h0 s ((by linarith [hs.2] : 2 ≤ -s).trans (neg_le_abs s)),zero_mul]]
      exact hsmall (-2) (by norm_num)

/-- **The compensation.** The mean of the correction under the law of the contrast is bounded,
and at most `ε w²` for `|w| ≤ 1` once the variance is small. -/
theorem compensation {η l H : ℝ → ℝ} (hη : ∀ s, 0 ≤ η s ∧ η s ≤ 1) (hηc : Continuous η)
    (h1 : ∀ s, |s| ≤ 1 → η s = 1) (h0 : ∀ s, 2 ≤ |s| → η s = 0) {δ c K ε : ℝ} (hδ : 0 < δ)
    (hc : 1 ≤ c) (hK : 0 ≤ K) (hH : ∀ t, 0 ≤ H t ∧ H t ≤ K*Real.exp (-(c*t^2/5)))
    (hl : ∀ t, 0 ≤ l t ∧ l t ≤ 1) (hl₀ : ∀ t, |t| ≤ δ → l t = 0) (V : ℝ≥0)
    (hV : 2*K*Real.exp 6000/δ^2*(V:ℝ) ≤ ε) :
    (∀ w, |∫ t, rawPart l H η t w ∂gaussianReal 0 V| ≤ 2*K*Real.exp 6000) ∧
    ∀ w, |w| ≤ 1 → |∫ t, rawPart l H η t w ∂gaussianReal 0 V| ≤ ε*w^2 := by
  have hF (t : ℝ) := contrastPrimitive_facts hη hηc h1 h0 t
  have hraw (t w : ℝ) : 0 ≤ rawPart l H η t w :=
    mul_nonneg (mul_nonneg (hl t).1 (hH t).1) ((hF t).1 w)
  have hdec (t : ℝ) : H t*Real.exp (2*contrastRate t) ≤ K*Real.exp 6000 := by
    have h₁ : 1/5*t^2 ≤ c*(1/5*t^2) := le_mul_of_one_le_left (by positivity) hc
    have h₂ := quad_exp (p := 1/5) (by norm_num) 64 |t|
    rw [sq_abs] at h₂
    norm_num at h₂
    have h₃ := (contrastRate_bounds t).2.2
    calc _ ≤ K*Real.exp (-(c*t^2/5))*Real.exp (2*contrastRate t) := by gcongr; exact (hH t).2
      _ = K*Real.exp (-(c*t^2/5)+2*contrastRate t) := by rw [Real.exp_add]; ring
      _ ≤ _ := by gcongr; linarith
  have hup (t w : ℝ) : rawPart l H η t w ≤ 2*K*Real.exp 6000 := by
    calc _ ≤ 1*H t*(2*Real.exp (2*contrastRate t)) := by
          have := (hH t).1; have := (hF t).1 w
          unfold rawPart
          gcongr
          · exact (hl t).2
          · exact (hF t).2.2 w
      _ = 2*(H t*Real.exp (2*contrastRate t)) := by ring
      _ ≤ _ := by linarith [hdec t]
  have hsq : ∫ t, t^2 ∂gaussianReal 0 V = V := by
    have := variance_id_gaussianReal (μ := 0) (v := V)
    rw [variance_eq_sub (memLp_id_gaussianReal 2)] at this
    simpa using this
  have hsqi : Integrable (fun t : ℝ => t^2) (gaussianReal 0 V) := (memLp_id_gaussianReal 2).integrable_sq
  have habs (w : ℝ) : |∫ t, rawPart l H η t w ∂gaussianReal 0 V| =
      ∫ t, rawPart l H η t w ∂gaussianReal 0 V :=
    abs_of_nonneg (integral_nonneg fun t => hraw t w)
  refine ⟨fun w => ?_,fun w hw => ?_⟩
  · rw [habs]
    calc _ ≤ ∫ _, 2*K*Real.exp 6000 ∂gaussianReal 0 V :=
          integral_mono_of_nonneg (.of_forall fun t => hraw t w) (integrable_const _)
            (.of_forall fun t => hup t w)
      _ = _ := by simp
  · rw [habs]
    calc _ ≤ ∫ t, 2*K*Real.exp 6000/δ^2*w^2*t^2 ∂gaussianReal 0 V := by
          refine integral_mono_of_nonneg (.of_forall fun t => hraw t w) (hsqi.const_mul _)
            (.of_forall fun t => ?_)
          dsimp only
          by_cases ht : |t| ≤ δ
          · unfold rawPart; rw [hl₀ t ht]; simp only [zero_mul]; positivity
          · have h₁ : 1 ≤ t^2/δ^2 := by
              rw [one_le_div (by positivity),← sq_abs t]
              exact pow_le_pow_left₀ hδ.le (not_le.mp ht).le 2
            obtain ⟨hA,-,-⟩ := contrastRate_bounds t
            have h₂ : contrastPrimitive contrastRate η t w ≤ Real.exp (2*contrastRate t)*w^2 := by
              rw [(hF t).2.1 w hw]
              refine (expPrim_le hA hw).trans ?_
              gcongr
              rw [two_mul,Real.exp_add]
              gcongr
              linarith [Real.add_one_le_exp (contrastRate t)]
            calc _ ≤ 1*H t*(Real.exp (2*contrastRate t)*w^2) := by
                  have := (hH t).1; have := (hF t).1 w
                  unfold rawPart
                  gcongr
                  exact (hl t).2
              _ = (H t*Real.exp (2*contrastRate t))*w^2 := by ring
              _ ≤ (K*Real.exp 6000)*w^2*(t^2/δ^2) := by
                  refine (mul_le_mul_of_nonneg_right (hdec t) (sq_nonneg w)).trans ?_
                  exact le_mul_of_one_le_right (by positivity) h₁
              _ ≤ 2*((K*Real.exp 6000)*w^2*(t^2/δ^2)) := by
                  have : 0 ≤ (K*Real.exp 6000)*w^2*(t^2/δ^2) := by positivity
                  linarith
              _ = _ := by ring
      _ = 2*K*Real.exp 6000/δ^2*(V:ℝ)*w^2 := by rw [integral_const_mul,hsq]; ring
      _ ≤ _ := by gcongr

/-- The bump which carries the compensation has mass at least one half. -/
theorem bump_mass {b : ℝ → ℝ} (hb : ∀ t, 0 ≤ b t ∧ b t ≤ 1) (hbc : Continuous b) {δ : ℝ}
    (hδ : 0 < δ) (hb₁ : ∀ t, |t| ≤ δ/2 → b t = 1) (V : ℝ≥0) (hV : 8*(V:ℝ) ≤ δ^2) :
    1/2 ≤ ∫ t, b t ∂gaussianReal 0 V := by
  have hsq : ∫ t, t^2 ∂gaussianReal 0 V = V := by
    have := variance_id_gaussianReal (μ := 0) (v := V)
    rw [variance_eq_sub (memLp_id_gaussianReal 2)] at this
    simpa using this
  have hsqi : Integrable (fun t : ℝ => t^2) (gaussianReal 0 V) := (memLp_id_gaussianReal 2).integrable_sq
  have h : ∫ t, (1-4/δ^2*t^2) ∂gaussianReal 0 V ≤ ∫ t, b t ∂gaussianReal 0 V := by
    refine integral_mono ((integrable_const _).sub (hsqi.const_mul _))
      (Integrable.of_bound hbc.aestronglyMeasurable 1 (.of_forall fun t => by
        rw [Real.norm_eq_abs,abs_of_nonneg (hb t).1]; exact (hb t).2)) fun t => ?_
    dsimp only
    by_cases ht : |t| ≤ δ/2
    · rw [hb₁ t ht]
      have : 0 ≤ 4/δ^2*t^2 := by positivity
      linarith
    · have : 1 ≤ 4/δ^2*t^2 := by
        rw [div_mul_eq_mul_div,one_le_div (by positivity),← sq_abs t]
        nlinarith [pow_le_pow_left₀ (by positivity) (not_le.mp ht).le 2]
      linarith [(hb t).1]
  rw [integral_sub (integrable_const _) (hsqi.const_mul _),integral_const_mul,hsq] at h
  have h₂ : 4/δ^2*(V:ℝ) ≤ 1/2 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]; linarith
  simp only [integral_const,probReal_univ,smul_eq_mul,mul_one] at h
  linarith

end WindowMean
