module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Joined.PriceSpectralPeriods

@[expose] public section

/-! Uniform cosine deficit for bounded one-dimensional densities. -/

open Set Filter MeasureTheory
open scoped ENNReal
noncomputable section

namespace Diffuse

set_option maxHeartbeats 1200000 in
theorem price_cosine_gap (C : ℝ) (hC : 0 ≤ C) :
    ∃ c > 0, ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
      μ (Icc (-2:ℝ) 2)ᶜ = 0 →
      (∀ A : Set ℝ, MeasurableSet A → μ A ≤ ENNReal.ofReal C * volume A) →
      ∀ s ≥ 0, (∫ x, Real.cos (s*x) ∂μ) ≤ 1-c*min 1 s^2 := by
  let a := (32*(C+1))⁻¹
  have ha : 0 < a := by unfold a; positivity
  have ha₁ : a ≤ 1 := by
    dsimp [a]
    apply inv_le_one_of_one_le₀
    linarith only [hC]
  have hCa : 8*(C*a) ≤ 1/2 := by
    unfold a
    rw [← div_eq_mul_inv,← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [hC]
  let c := a^2/Real.pi^2
  refine ⟨c,by unfold c; positivity,?_⟩
  intro μ _ hSupp hμ s hs
  let I := Icc (-2:ℝ) 2
  have hI : MeasurableSet I := measurableSet_Icc
  have hmI : μ.real I = 1 := by
    have h := measureReal_compl (μ := μ) hI
    have hz : μ.real Iᶜ = 0 := by rw [measureReal_def,show μ Iᶜ = 0 from hSupp,ENNReal.toReal_zero]
    rw [hz,measureReal_def,measure_univ,ENNReal.toReal_one] at h
    linarith only [h]
  let f (x : ℝ) := 1-Real.cos (s*x)
  have hf₀ (x : ℝ) : 0 ≤ f x := sub_nonneg.mpr (Real.cos_le_one _)
  have hfB (x : ℝ) : |f x| ≤ 2 := by
    rw [abs_of_nonneg (hf₀ x)]
    have h := Real.neg_one_le_cos (s*x)
    unfold f
    linarith only [h]
  have hf : Integrable f μ := (integrable_const (2:ℝ)).mono' (by unfold f; fun_prop)
    (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hfB x)
  have hcos : Integrable (fun x : ℝ => Real.cos (s*x)) μ :=
    (integrable_const (1:ℝ)).mono' (by fun_prop)
      (ae_of_all _ fun _ => Real.abs_cos_le_one _)
  have hcalc {S : Set ℝ} (hS : MeasurableSet S) (hSI : S ⊆ I) (hmass : μ.real S ≤ 1/2)
      (hpoint : ∀ x ∈ I \ S, 2*c*min 1 s^2 ≤ f x) :
      c*min 1 s^2 ≤ ∫ x, f x ∂μ := by
    have hMc : (1/2:ℝ) ≤ μ.real (I \ S) := by
      rw [measureReal_sdiff hSI hS,hmI]
      linarith only [hmass]
    have h := setIntegral_ge_of_const_le_real (hI.diff hS) (measure_ne_top _ _)
      hpoint hf.integrableOn
    have hnon : 0 ≤ 2*c*min 1 s^2 := by unfold c; positivity
    have h₁ := (mul_le_mul_of_nonneg_left hMc hnon).trans h
    have h₂ := setIntegral_le_integral (s := I \ S) hf (ae_of_all _ hf₀)
    linarith only [h₁,h₂]
  have hGap : c*min 1 s^2 ≤ ∫ x, f x ∂μ := by
    by_cases hSmall : s ≤ 1
    · let S := I ∩ Icc (-a) a
      have hS : MeasurableSet S := hI.inter measurableSet_Icc
      have hVol : (volume : Measure ℝ) S ≤ ENNReal.ofReal (2*a) := by
        refine (measure_mono Set.inter_subset_right).trans_eq ?_
        rw [Real.volume_Icc]
        congr 1
        ring
      have hm := (hμ S hS).trans (mul_le_mul_right hVol _)
      rw [← ENNReal.ofReal_mul hC] at hm
      have hmass := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
      rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ C*(2*a))] at hmass
      have hmass' : μ.real S ≤ 1/2 := by
        exact hmass.trans (by nlinarith only [hCa,mul_nonneg hC ha.le])
      refine hcalc hS Set.inter_subset_left hmass' (fun x hx => ?_)
      have hxI : |x| ≤ 2 := abs_le.mpr hx.1
      have hxA : a ≤ |x| := by
        by_contra! hh
        exact hx.2 ⟨hx.1,abs_le.mp hh.le⟩
      have hπ : |s*x| ≤ Real.pi := by
        rw [abs_mul,abs_of_nonneg hs]
        have h := mul_le_mul hSmall hxI (abs_nonneg x) zero_le_one
        linarith only [h,Real.pi_gt_three]
      have h := Real.cos_le_one_sub_mul_cos_sq hπ
      have hA : a^2 ≤ x^2 := by
        rw [← sq_abs x]
        exact pow_le_pow_left₀ ha.le hxA 2
      have hB := mul_le_mul_of_nonneg_left hA (by positivity : 0 ≤ (2/Real.pi^2)*s^2)
      have hs₂ : s^2 ≤ 1 := pow_le_one₀ hs hSmall
      change _ ≤ 1-Real.cos (s*x)
      rw [min_eq_right hSmall]
      unfold c
      rw [show 2*(a^2/Real.pi^2)*s^2 = (2/Real.pi^2)*s^2*a^2 by ring]
      exact hB.trans (by rw [mul_assoc,← mul_pow]; linarith only [h])
    · have hLarge : 1 ≤ s := (lt_of_not_ge hSmall).le
      let S := {x | x ∈ I ∧ Real.cos a < Real.cos (s*x)}
      have hSm : Measurable (fun x : ℝ => Real.cos (s*x)) := by fun_prop
      have hS : MeasurableSet S := hI.inter (measurableSet_lt measurable_const hSm)
      have hVol : (volume : Measure ℝ) S ≤ ENNReal.ofReal (8*a) :=
        price_cosine_superlevel_volume s a hLarge ha ha₁
      have hm := (hμ S hS).trans (mul_le_mul_right hVol _)
      rw [← ENNReal.ofReal_mul hC] at hm
      have hmass := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
      rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ C*(8*a))] at hmass
      have hmass' : μ.real S ≤ 1/2 := hmass.trans (by linarith only [hCa,mul_left_comm C 8 a])
      refine hcalc hS (fun _ hx => hx.1) hmass' (fun x hx => ?_)
      have hle : Real.cos (s*x) ≤ Real.cos a := by
        by_contra! h
        exact hx.2 ⟨hx.1,h⟩
      have h := Real.cos_le_one_sub_mul_cos_sq
        (show |a| ≤ Real.pi by rw [abs_of_pos ha]; linarith only [ha₁,Real.pi_gt_three])
      have hs₂ : 1 ≤ s^2 := one_le_pow₀ hLarge
      change _ ≤ 1-Real.cos (s*x)
      rw [min_eq_left hLarge,one_pow,mul_one]
      unfold c
      rw [show 2*(a^2/Real.pi^2) = (2/Real.pi^2)*a^2 by ring]
      linarith only [h,hle]
  change c*min 1 s^2 ≤ ∫ x, 1-Real.cos (s*x) ∂μ at hGap
  rw [integral_sub (integrable_const 1) hcos] at hGap
  simp only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul] at hGap
  linarith only [hGap]

end Diffuse
