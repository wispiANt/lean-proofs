module

public import Joined.WindowMerge.MeasuredCapMoments
public import Joined.WindowMerge.MeasuredSplitMomentCombine
public import Joined.WindowMerge.MeasuredSplitVariance

@[expose] public section

open MeasureTheory Set
open scoped Interval

namespace WindowMerge

noncomputable section

/-- Mean pinning and the deterministic cap give a local recursion for
the variance and the h-norm of the capped aggregate. -/
theorem measured_capped_moment_recursion {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) (ν : Measure Ω') [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (J : Ω → ℝ) (S : Ω' → ℝ) (lo hi h : ℝ) (hlohi : lo ≤ hi) (hh : 2 ≤ h)
    (hJm : Measurable J) (hSm : Measurable S) (hJi : Integrable J μ)
    (hJ : ∀ᵐ x ∂μ, J x ∈ Icc lo hi) (hS : ∀ᵐ y ∂ν, S y ∈ Icc lo hi)
    (gain err : ℝ → ℝ) (hg : IntervalIntegrable gain volume lo hi)
    (he : IntervalIntegrable err volume lo hi)
    (hgain : ∀ z ∈ Icc lo hi, 0 ≤ gain z) (herr : ∀ z ∈ Icc lo hi, 0 ≤ err z)
    (hdiff : ∀ z ∈ Icc lo hi, 0 ≤ measuredCutoffTail ν S z+(gain z-err z) ∧
      measuredCutoffTail ν S z+(gain z-err z) ≤ measuredCutoffTail μ J z) :
    let m := ∫ y, S y ∂ν
    let δ := ∫ z in lo..hi, gain z-err z
    lo ≤ m+δ →
    ∃ c ∈ Icc lo hi, (∫ x, min (J x) c ∂μ) = m+δ ∧
      (∫ x, (min (J x) c-(m+δ))^2 ∂μ) ≤
        (∫ y, (S y-m)^2 ∂ν)+(∫ z in lo..hi, 2*|z-m| *(gain z+err z)) ∧
      (∫ x, |min (J x) c-(m+δ)|^h ∂μ)^(1/h) ≤
        ((∫ y, |S y-m|^h ∂ν)+(∫ z in lo..hi, h*|z-m|^(h-1)*(gain z+err z)))^(1/h)+|δ| := by
  intro m δ hmean
  obtain ⟨c, hci, hcm, hmom⟩ := measured_cap_power_moments μ ν J S lo hi hlohi hJm hSm hJi
    hJ hS gain err hg he hgain herr hdiff hmean
  let K (x : Ω) := min (J x) c
  have hKm : Measurable K := hJm.min measurable_const
  have hK : ∀ᵐ x ∂μ, K x ∈ Icc lo hi :=
    hJ.mono fun _ hx => ⟨le_min hx.1 hci.1, (min_le_right _ _).trans hci.2⟩
  have hbound : ∀ᵐ x ∂μ, |K x| ≤ max |lo| |hi| :=
    hK.mono fun _ hx => abs_le_max_abs_abs hx.1 hx.2
  have hKi : Integrable K μ := by
    exact (integrable_const (max |lo| |hi|)).mono' hKm.aestronglyMeasurable
      (by simpa only [Real.norm_eq_abs] using hbound)
  have hKi₂ : Integrable (fun x => (K x)^2) μ := by
    refine (integrable_const ((max |lo| |hi|)^2)).mono' (hKm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hbound] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (K x)]
    exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  refine ⟨c, hci, hcm, ?_, ?_⟩
  · have hr := measured_variance_le_raw μ K hKi hKi₂ m
    rw [hcm] at hr
    have htwo := hmom 2 (by norm_num)
    simp only [Real.rpow_two, sq_abs, show (2:ℝ)-1=1 by norm_num, Real.rpow_one] at htwo
    exact hr.trans htwo
  · have hm := hmom h (by linarith)
    have hn := measured_power_norm_recenter (μ := μ) K hKm h m (m+δ) (by linarith)
    have hnon : 0 ≤ ∫ x, |K x-m|^h ∂μ := integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
    rw [show m-(m+δ) = -δ by ring, abs_neg] at hn
    exact hn.trans (add_le_add (Real.rpow_le_rpow hnon hm (show 0 ≤ 1/h from div_nonneg zero_le_one (by linarith))) le_rfl)


private theorem bounded_first_second {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ) (hm : Measurable X)
    (B : ℝ) (h : ∀ᵐ x ∂μ, |X x| ≤ B) :
    Integrable X μ ∧ Integrable (fun x => (X x)^2) μ := by
  constructor
  · exact (integrable_const B).mono' hm.aestronglyMeasurable
      (by simpa only [Real.norm_eq_abs] using h)
  · refine (integrable_const (B^2)).mono' (hm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [h] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (X x)]
    exact pow_le_pow_left₀ (abs_nonneg _) hx 2

/-- Local tree inputs for one deterministic cap. X and Y are the centered
child laws, a is the sum of their original means. The additive mean error
survives even when both child moments vanish. -/
theorem measured_capped_split_bounds {Ω Ω' Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (ν₁ : Measure Ω₁) (ν₂ : Measure Ω₂) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (X : Ω₁ → ℝ) (Y : Ω₂ → ℝ)
    (hX : Measurable X) (hY : Measurable Y)
    (B C a α η L e : ℝ) (hα : 0 ≤ α) (hη : 0 ≤ η) (hL : 0 ≤ L) (he₀ : 0 ≤ e)
    (hB : ∀ x, |X x| ≤ B) (hC : ∀ x, |Y x| ≤ C)
    (hcX : (∫ x, X x ∂ν₁) = 0) (hcY : (∫ y, Y y ∂ν₂) = 0)
    (μ : Measure Ω) (ν : Measure Ω') [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (J : Ω → ℝ) (S : Ω' → ℝ) (lo hi h : ℝ) (hlohi : lo ≤ hi) (hh : 2 ≤ h) (hh₃ : h ≤ 3)
    (hJm : Measurable J) (hSm : Measurable S) (hJi : Integrable J μ)
    (hJ : ∀ᵐ x ∂μ, J x ∈ Icc lo hi) (hS : ∀ᵐ y ∂ν, S y ∈ Icc lo hi)
    (gain err : ℝ → ℝ) (hg : IntervalIntegrable gain volume lo hi)
    (he : IntervalIntegrable err volume lo hi)
    (hgain : ∀ z ∈ Icc lo hi, 0 ≤ gain z) (herr : ∀ z ∈ Icc lo hi, 0 ≤ err z)
    (hdiff : ∀ z ∈ Icc lo hi, 0 ≤ measuredCutoffTail ν S z+(gain z-err z) ∧
      measuredCutoffTail ν S z+(gain z-err z) ≤ measuredCutoffTail μ J z) :
    let m := ∫ y, S y ∂ν
    let δ := ∫ z in lo..hi, gain z-err z
    let A₁ := ∫ x, |X x|^h ∂ν₁
    let A₂ := ∫ y, |Y y|^h ∂ν₂
    let H := A₁^(2/h)+A₂^(2/h)
    let V := (∫ x, (X x)^2 ∂ν₁)+(∫ y, (Y y)^2 ∂ν₂)
    let D := ∫ z in lo..hi, h*|z-m|^(h-1)*(gain z+err z)
    lo ≤ m+δ →
    |m-a| ≤ η*Real.sqrt H+e →
    (∫ z, (S z-a)^2 ∂ν) ≤ (∫ w, (X w.1+Y w.2)^2 ∂ν₁.prod ν₂)+α*V+L →
    (∫ z, |S z-a|^h ∂ν) ≤ (∫ w, |X w.1+Y w.2|^h ∂ν₁.prod ν₂)+α*(A₁+A₂)+L →
    ∃ c ∈ Icc lo hi, (∫ x, min (J x) c ∂μ) = m+δ ∧
      (∫ x, (min (J x) c-(m+δ))^2 ∂μ) ≤
        (1+α)*V+L+(∫ z in lo..hi, 2*|z-m| *(gain z+err z)) ∧
      (∫ x, |min (J x) c-(m+δ)|^h ∂μ)^(2/h) ≤
        9/8*((1+e)*((1+η)*(1+α+η)*H+(1+η)*24^(2/h)*V+(1+η)*L^(2/h))
          +e+e^2+|D|^(2/h))+9*δ^2 := by
  intro m δ A₁ A₂ H V D hmean hshift htwo hraw
  obtain ⟨c, hci, hcm, hv, hp⟩ := measured_capped_moment_recursion μ ν J S lo hi h
    hlohi hh hJm hSm hJi hJ hS gain err hg he hgain herr hdiff hmean
  refine ⟨c, hci, hcm, hv.trans (add_le_add ?_ le_rfl), ?_⟩
  · obtain ⟨hiX, hiX₂⟩ := bounded_first_second ν₁ X hX B (Filter.Eventually.of_forall hB)
    obtain ⟨hiY, hiY₂⟩ := bounded_first_second ν₂ Y hY C (Filter.Eventually.of_forall hC)
    obtain ⟨hiS, hiS₂⟩ := bounded_first_second ν S hSm (max |lo| |hi|)
      (hS.mono fun _ hx => abs_le_max_abs_abs hx.1 hx.2)
    exact measured_split_variance_from_raw ν ν₁ ν₂ S X Y a α L hiS hiS₂ hiX hiY
      hiX₂ hiY₂ hcX hcY htwo
  · let R := ∫ y, |S y-m|^h ∂ν
    let T := ∫ x, |min (J x) c-(m+δ)|^h ∂μ
    have hR : 0 ≤ R := integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
    have hT : 0 ≤ T := integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
    have hpos : 0 < h := by linarith
    have hpow (x : ℝ) (hx : 0 ≤ x) : (x^(1/h))^2 = x^(2/h) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
      congr 1
      push_cast
      ring
    have hD : 0 ≤ D := by
      apply intervalIntegral.integral_nonneg hlohi
      intro z hz
      exact mul_nonneg (mul_nonneg hpos.le (Real.rpow_nonneg (abs_nonneg _) _))
        (add_nonneg (hgain z hz) (herr z hz))
    have hsq : T^(2/h) ≤ 9/8*(R+D)^(2/h)+9*δ^2 := by
      rw [← hpow T hT, ← hpow (R+D) (add_nonneg hR hD)]
      have ht : T^(1/h) ≤ (R+D)^(1/h)+|δ| := hp
      refine (pow_le_pow_left₀ (Real.rpow_nonneg hT _) ht 2).trans ?_
      nlinarith only [sq_nonneg ((R+D)^(1/h)-8*|δ|), sq_abs δ]
    have hr := measured_split_power_with_exception ν ν₁ ν₂ S X Y hSm hX hY B C h a α η L e
      hh hh₃ hα hη hL he₀ hB hC hraw hshift
    rw [abs_of_nonneg hD]
    exact hsq.trans (add_le_add (mul_le_mul_of_nonneg_left
      ((Real.rpow_add_le_add_rpow hR hD (by positivity : 0 ≤ 2/h) ((div_le_one hpos).2 hh)).trans
        (add_le_add hr le_rfl)) (by norm_num : (0:ℝ) ≤ 9/8)) le_rfl)

end
end WindowMerge
