module

public import Mathlib.MeasureTheory.Measure.Sub
public import Joined.PoissonAddedJump

@[expose] public section

/-! The finite-direction removal expansion, uniform at possible atoms. -/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

noncomputable section

namespace Diffuse

theorem poisson_compound_removed_error (r : ℝ≥0) (hr : (r:ℝ) ≤ 1) (Q : ProbabilityMeasure ℝ)
    (F G : ℝ → ℝ) (hG : Measurable G) (hF : Measurable F)
    (hBg : ∀ x, 0 ≤ G x ∧ G x ≤ 1)
    (hBf : ∀ x, 0 ≤ F x ∧ F x ≤ 1)
    (hconv : ∀ x, F x = ∫ z, G (x-z) ∂(poissonCompound r Q : Measure ℝ)) (b : ℝ) :
    |G b-F b+(r:ℝ)*((∫ w, F (b-w) ∂(Q : Measure ℝ))-F b)| ≤ 11*(r:ℝ)^2 := by
  let p : ℝ := r
  let ν : Measure ℝ := Q
  have hp : 0 ≤ p := by unfold p; positivity
  have hP : p ≤ 1 := hr
  have h₁ (x : ℝ) : |F x-G x-p*((∫ w, G (x-w) ∂ν)-G x)| ≤ 3*p^2 := by
    rw [hconv x]
    simpa only [sub_zero] using poisson_compound_first_variation r hr Q
      (fun w => G (x-w)) (hG.comp (by fun_prop)) (fun w => hBg _)
  have hGi (x : ℝ) : Integrable (fun w => G (x-w)) ν := by
    apply (integrable_const (1:ℝ)).mono' (hG.comp (by fun_prop)).aestronglyMeasurable
    exact ae_of_all _ fun w => by
      change ‖G (x-w)‖ ≤ 1
      rw [Real.norm_of_nonneg (hBg _).1]
      exact (hBg _).2
  have hFi (x : ℝ) : Integrable (fun w => F (x-w)) ν := by
    apply (integrable_const (1:ℝ)).mono' (hF.comp (by fun_prop)).aestronglyMeasurable
    exact ae_of_all _ fun w => by
      change ‖F (x-w)‖ ≤ 1
      rw [Real.norm_of_nonneg (hBf _).1]
      exact (hBf _).2
  have hnear (x : ℝ) : |F x-G x| ≤ 4*p := by
    have hG₁ : (∫ w, G (x-w) ∂ν) ≤ 1 := (integral_mono (hGi x) (integrable_const 1)
      (fun _ => (hBg _).2)).trans_eq (by simp [ν])
    have hG₀ : 0 ≤ (∫ w, G (x-w) ∂ν) := integral_nonneg fun _ => (hBg _).1
    have hG' : |(∫ w, G (x-w) ∂ν)-G x| ≤ 1 := abs_le.mpr
      ⟨by linarith only [hG₀,(hBg x).2],by linarith only [hG₁,(hBg x).1]⟩
    have hm : |p*((∫ w, G (x-w) ∂ν)-G x)| ≤ p := by
      rw [abs_mul,abs_of_nonneg hp]
      exact mul_le_of_le_one_right hp hG'
    have hsum := abs_add_le (F x-G x-p*((∫ w,G (x-w) ∂ν)-G x)) (p*((∫ w,G (x-w) ∂ν)-G x))
    rw [sub_add_cancel] at hsum
    nlinarith only [hsum,hm,h₁ x,mul_nonneg hp (sub_nonneg.mpr hP)]
  have hconvNear : |(∫ w, F (b-w) ∂ν)-(∫ w, G (b-w) ∂ν)| ≤ 4*p := by
    rw [← integral_sub (hFi b) (hGi b)]
    change ‖∫ w, (F (b-w)-G (b-w)) ∂ν‖ ≤ _
    have hi := norm_integral_le_of_norm_le_const (μ := ν) (f := fun w => F (b-w)-G (b-w))
      (ae_of_all _ fun w => hnear (b-w))
    simpa only [ν,measureReal_def,measure_univ,ENNReal.toReal_one,mul_one] using hi
  have hdiff : |((∫ w,F (b-w) ∂ν)-F b)-((∫ w,G (b-w) ∂ν)-G b)| ≤ 8*p := by
    rw [show ((∫ w,F (b-w) ∂ν)-F b)-((∫ w,G (b-w) ∂ν)-G b) =
        ((∫ w,F (b-w) ∂ν)-(∫ w,G (b-w) ∂ν))-(F b-G b) by ring]
    exact (abs_sub _ _).trans (by linarith only [hconvNear,hnear b])
  change |G b-F b+p*((∫ w,F (b-w) ∂ν)-F b)| ≤ 11*p^2
  rw [show G b-F b+p*((∫ w,F (b-w) ∂ν)-F b) =
    -(F b-G b-p*((∫ w,G (b-w) ∂ν)-G b))+
      p*(((∫ w,F (b-w) ∂ν)-F b)-((∫ w,G (b-w) ∂ν)-G b)) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg,abs_mul,abs_of_nonneg hp]
  nlinarith only [h₁ b,mul_le_mul_of_nonneg_left hdiff hp]

theorem poisson_removed_tail_first_variation (κ : Measure ℝ) [IsFiniteMeasure κ]
    (hκ : κ (Icc (-1:ℝ) 1)ᶜ = 0) (P : ProbabilityMeasure ℝ) (hP : IsJumpLaw κ P)
    (r : ℝ≥0) (hr : (r:ℝ) ≤ 1) (Q : ProbabilityMeasure ℝ) (hQ : (Q : Measure ℝ) (Icc (-1:ℝ) 1)ᶜ = 0)
    (hη : poissonAddedComponent r Q ≤ κ) (b : ℝ) :
    ∃ G : ProbabilityMeasure ℝ, IsJumpLaw (κ-poissonAddedComponent r Q) G ∧
      |(G : Measure ℝ).real (Iic (b+poissonAddedMean r Q))-(P : Measure ℝ).real (Iic b)+
        (r:ℝ)*((∫ w, (P : Measure ℝ).real (Iic (b-w)) ∂(Q : Measure ℝ))-
          (P : Measure ℝ).real (Iic b))| ≤ 11*(r:ℝ)^2 := by
  let η := poissonAddedComponent r Q
  let ν := κ-η
  have hνle : ν ≤ κ := Measure.sub_le
  letI : IsFiniteMeasure ν := ⟨(hνle _).trans_lt (measure_lt_top _ _)⟩
  have hν : ν (Icc (-1:ℝ) 1)ᶜ = 0 := le_antisymm ((hνle _).trans_eq hκ) bot_le
  obtain ⟨G,hG⟩ := poisson_jump_law_exists ν hν
  have hl := poisson_added_compensated_law ν hν G hG r Q hQ
  letI : IsFiniteMeasure η := poisson_added_component_finite r Q hQ
  have hsum : ν+η = κ := Measure.sub_add_cancel_of_le hη
  have he : P = poissonLawTranslate (poissonLawSum G (poissonCompound r Q)) (-poissonAddedMean r Q) :=
    poisson_jump_law_unique hP (hsum ▸ hl)
  let F (x : ℝ) := cdf (P : Measure ℝ) x
  let H (x : ℝ) := cdf (G : Measure ℝ) (x+poissonAddedMean r Q)
  have hconv (x : ℝ) : F x = ∫ z, H (x-z) ∂(poissonCompound r Q : Measure ℝ) := by
    have hh := poissonLawTranslate_tail (poissonLawSum G (poissonCompound r Q))
      (-poissonAddedMean r Q) (x+poissonAddedMean r Q)
    rw [add_neg_cancel_right,← he,poissonLawSum_closed_tail] at hh
    dsimp only [F,H]
    rw [cdf_eq_real,hh]
    apply integral_congr_ae
    exact ae_of_all _ fun z => by
      change (G : Measure ℝ).real (Iic (x+poissonAddedMean r Q-z)) = cdf (G : Measure ℝ) (x-z+poissonAddedMean r Q)
      rw [cdf_eq_real,add_sub_right_comm]
  have h := poisson_compound_removed_error r hr Q F H
    ((cdf (G : Measure ℝ)).mono.measurable.comp (by fun_prop))
    (cdf (P : Measure ℝ)).mono.measurable (fun _ => ⟨cdf_nonneg _ _,cdf_le_one _ _⟩)
    (fun _ => ⟨cdf_nonneg _ _,cdf_le_one _ _⟩) hconv b
  exact ⟨G,hG,by simpa only [F,H,cdf_eq_real] using h⟩

end Diffuse
