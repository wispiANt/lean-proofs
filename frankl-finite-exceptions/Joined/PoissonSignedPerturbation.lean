module

public import Joined.PoissonRemovedJump

@[expose] public section

/-! Combining addition and removal expansions without requiring
continuity at the cut. -/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

noncomputable section

namespace Diffuse

theorem poisson_signed_tail_first_variation (κ : Measure ℝ) [IsFiniteMeasure κ]
    (hκ : κ (Icc (-1:ℝ) 1)ᶜ = 0) (P : ProbabilityMeasure ℝ) (hP : IsJumpLaw κ P)
    (rp rm : ℝ≥0) (hrp : (rp:ℝ) ≤ 1) (hrm : (rm:ℝ) ≤ 1)
    (Qp Qm : ProbabilityMeasure ℝ)
    (hQp : (Qp : Measure ℝ) (Icc (-1:ℝ) 1)ᶜ = 0)
    (hQm : (Qm : Measure ℝ) (Icc (-1:ℝ) 1)ᶜ = 0)
    (hremove : poissonAddedComponent rm Qm ≤ κ) :
    let F := cdf (P : Measure ℝ)
    let ν := κ-poissonAddedComponent rm Qm+poissonAddedComponent rp Qp
    let m := poissonAddedMean rp Qp-poissonAddedMean rm Qm
    ∃ W : ProbabilityMeasure ℝ, IsJumpLaw ν W ∧ ∀ b : ℝ,
      |(W : Measure ℝ).real (Iic (b-m))-F b-
        ((rp:ℝ)*((∫ w, F (b-w) ∂(Qp : Measure ℝ))-F b)-
         (rm:ℝ)*((∫ w, F (b-w) ∂(Qm : Measure ℝ))-F b))| ≤
         3*(rp:ℝ)^2+11*(rm:ℝ)^2+24*(rp:ℝ)*(rm:ℝ) := by
  intro F ν m
  let ηm := poissonAddedComponent rm Qm
  let κm := κ-ηm
  let mp := poissonAddedMean rp Qp
  let mm := poissonAddedMean rm Qm
  letI : IsFiniteMeasure κm := ⟨(Measure.sub_le (μ := κ) (ν := ηm) _).trans_lt (measure_lt_top _ _)⟩
  have hκm : κm (Icc (-1:ℝ) 1)ᶜ = 0 :=
    le_antisymm ((Measure.sub_le (μ := κ) (ν := ηm) _).trans_eq hκ) bot_le
  obtain ⟨G,hG⟩ := poisson_jump_law_exists κm hκm
  let H (x : ℝ) := cdf (G : Measure ℝ) (x+mm)
  let W := poissonLawTranslate (poissonLawSum G (poissonCompound rp Qp)) (-mp)
  let p : ℝ := rp
  let q : ℝ := rm
  have hq : 0 ≤ q := by unfold q; positivity
  have hp : 0 ≤ p := by unfold p; positivity
  have hr (b : ℝ) : |H b-F b+q*((∫ w,F (b-w) ∂(Qm : Measure ℝ))-F b)| ≤ 11*q^2 := by
    obtain ⟨G',hG',hh⟩ := poisson_removed_tail_first_variation κ hκ P hP rm hrm Qm hQm hremove b
    have hEq : G'=G := poisson_jump_law_unique hG' hG
    simpa only [hEq,H,F,mm,q,cdf_eq_real] using hh
  have ha (b : ℝ) : |(W : Measure ℝ).real (Iic (b-m))-H b-
      p*((∫ w,H (b-w) ∂(Qp : Measure ℝ))-H b)| ≤ 3*p^2 := by
    have h := poisson_added_tail_first_variation G Qp rp hrp (b+mm)
    have he (z : ℝ) : b+mm-z = b-z+mm := by ring
    dsimp only at h
    simp_rw [he] at h
    have hCut : b-mp+mm = b-m := by unfold m mp mm; ring
    rwa [show poissonAddedMean rp Qp = mp from rfl,hCut] at h
  have hF (x : ℝ) : Measurable (fun w => F (x-w)) :=
    (cdf (P : Measure ℝ)).mono.measurable.comp (by fun_prop : Measurable (fun w : ℝ => x-w))
  have hH (x : ℝ) : Measurable (fun w => H (x-w)) :=
    (cdf (G : Measure ℝ)).mono.measurable.comp (by fun_prop : Measurable (fun w : ℝ => x-w+mm))
  have hFi (Q : ProbabilityMeasure ℝ) (x : ℝ) : Integrable (fun w => F (x-w)) (Q : Measure ℝ) := by
    apply (integrable_const (1:ℝ)).mono' (hF x).aestronglyMeasurable
    exact ae_of_all _ fun w => by
      change ‖F (x-w)‖ ≤ 1
      rw [Real.norm_of_nonneg (cdf_nonneg _ _)]
      exact cdf_le_one _ _
  have hHi (Q : ProbabilityMeasure ℝ) (x : ℝ) : Integrable (fun w => H (x-w)) (Q : Measure ℝ) := by
    apply (integrable_const (1:ℝ)).mono' (hH x).aestronglyMeasurable
    exact ae_of_all _ fun w => by
      change ‖H (x-w)‖ ≤ 1
      rw [Real.norm_of_nonneg (cdf_nonneg _ _)]
      exact cdf_le_one _ _
  have hNear (x : ℝ) : |H x-F x| ≤ 12*q := by
    have hlo : 0 ≤ (∫ w,F (x-w) ∂(Qm : Measure ℝ)) := integral_nonneg fun _ => cdf_nonneg _ _
    have hup : (∫ w,F (x-w) ∂(Qm : Measure ℝ)) ≤ 1 :=
      (integral_mono (hFi Qm x) (integrable_const 1) (fun _ => cdf_le_one _ _)).trans_eq (by simp)
    have hAbs : |(∫ w,F (x-w) ∂(Qm : Measure ℝ))-F x| ≤ 1 :=
      abs_le.mpr ⟨by linarith only [hlo,cdf_le_one (P : Measure ℝ) x],
        by linarith only [hup,cdf_nonneg (P : Measure ℝ) x]⟩
    have hm := mul_le_mul_of_nonneg_left hAbs hq
    have h := abs_sub_le (H x-F x+q*((∫ w,F (x-w) ∂(Qm : Measure ℝ))-F x)) 0
      (q*((∫ w,F (x-w) ∂(Qm : Measure ℝ))-F x))
    simp only [sub_zero,zero_sub,abs_neg,add_sub_cancel_right,abs_mul,abs_of_nonneg hq] at h
    nlinarith only [h,hm,hr x,mul_nonneg hq (sub_nonneg.mpr hrm)]
  refine ⟨W,poisson_added_compensated_law κm hκm G hG rp Qp hQp,fun b => ?_⟩
  have hN : |(∫ w,H (b-w) ∂(Qp : Measure ℝ))-(∫ w,F (b-w) ∂(Qp : Measure ℝ))| ≤ 12*q := by
    rw [← integral_sub (hHi Qp b) (hFi Qp b)]
    change ‖∫ w,(H (b-w)-F (b-w)) ∂(Qp : Measure ℝ)‖ ≤ _
    have hh := norm_integral_le_of_norm_le_const (μ := (Qp : Measure ℝ))
      (f := fun w => H (b-w)-F (b-w)) (ae_of_all _ fun w => hNear (b-w))
    simpa only [measureReal_def,measure_univ,ENNReal.toReal_one,mul_one] using hh
  let a := (W : Measure ℝ).real (Iic (b-m))-H b-p*((∫ w,H (b-w) ∂(Qp : Measure ℝ))-H b)
  let c := H b-F b+q*((∫ w,F (b-w) ∂(Qm : Measure ℝ))-F b)
  let e := p*(((∫ w,H (b-w) ∂(Qp : Measure ℝ))-(∫ w,F (b-w) ∂(Qp : Measure ℝ))-(H b-F b)))
  have he : |e| ≤ 24*p*q := by
    unfold e
    rw [abs_mul,abs_of_nonneg hp]
    have hh := abs_sub ((∫ w,H (b-w) ∂(Qp : Measure ℝ))-(∫ w,F (b-w) ∂(Qp : Measure ℝ))) (H b-F b)
    have h := hh.trans (show _ ≤ 24*q by linarith only [hN,hNear b])
    exact (mul_le_mul_of_nonneg_left h hp).trans_eq (by ring)
  have hEq : (W : Measure ℝ).real (Iic (b-m))-F b-
        (p*((∫ w, F (b-w) ∂(Qp : Measure ℝ))-F b)-
         q*((∫ w, F (b-w) ∂(Qm : Measure ℝ))-F b)) = a+c+e := by
    unfold a c e
    ring
  rw [hEq]
  exact ((abs_add_le (a+c) e).trans
    (add_le_add ((abs_add_le a c).trans (add_le_add (ha b) (hr b))) he))

end Diffuse
