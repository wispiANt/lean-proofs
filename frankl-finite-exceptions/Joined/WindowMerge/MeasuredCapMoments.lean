module

public import Joined.WindowMerge.MeasuredCapOrder
public import Joined.WindowMerge.MeasuredSplitRecenter

@[expose] public section

open MeasureTheory Set
open scoped Interval

namespace WindowMerge

noncomputable section

private theorem cap_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {J : Ω → ℝ} (hJm : Measurable J) (hJi : Integrable J μ) (c : ℝ) :
    Integrable (fun x => min (J x) c) μ := by
  refine (hJi.abs.add (integrable_const |c|)).mono' (hJm.min measurable_const).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, min_def]
    split
    · exact le_add_of_nonneg_right (abs_nonneg _)
    · exact le_add_of_nonneg_left (abs_nonneg _)

/-- Two caps having the same mean agree almost surely, so the one cap
chosen to pin the mean can be used for all the moment estimates. -/
theorem measured_caps_same_mean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (J : Ω → ℝ) (hJm : Measurable J) (hJi : Integrable J μ) (a b : ℝ)
    (h : (∫ x, min (J x) a ∂μ) = ∫ x, min (J x) b ∂μ) :
    (fun x => min (J x) a) =ᵐ[μ] (fun x => min (J x) b) := by
  have hi₁ := cap_integrable hJm hJi a
  have hi₂ := cap_integrable hJm hJi b
  rcases le_total a b with hab | hba
  · exact (integral_eq_iff_of_ae_le hi₁ hi₂
      (Filter.Eventually.of_forall fun _ => min_le_min_left _ hab)).mp h
  · exact ((integral_eq_iff_of_ae_le hi₂ hi₁
      (Filter.Eventually.of_forall fun _ => min_le_min_left _ hba)).mp h.symm).symm

private theorem interval_integrable_cap_weight
    (F : ℝ → ℝ) (lo hi m p : ℝ) (hlohi : lo ≤ hi) (hp : 1 ≤ p)
    (hF : IntervalIntegrable F volume lo hi) :
    IntervalIntegrable (fun z => capPowerSlope m p z*F z) volume lo hi ∧
      IntervalIntegrable (fun z => |capPowerSlope m p z| *F z) volume lo hi := by
  let C := max |capPowerSlope m p lo| |capPowerSlope m p hi|
  have hs := cap_power_slope_monotone m p hp
  simp only [intervalIntegrable_iff_integrableOn_Ioc_of_le hlohi] at hF ⊢
  have hb : ∀ᵐ z ∂volume.restrict (Ioc lo hi), |capPowerSlope m p z| ≤ C :=
    (ae_restrict_mem measurableSet_Ioc).mono fun z hz => abs_le_max_abs_abs (hs hz.1.le) (hs hz.2)
  have hnorm : Integrable (fun z => C*‖F z‖) (volume.restrict (Ioc lo hi)) := hF.norm.const_mul C
  constructor
  · refine hnorm.mono' (hs.measurable.aestronglyMeasurable.mul hF.aestronglyMeasurable) ?_
    filter_upwards [hb] with z hz
    rw [norm_mul, Real.norm_eq_abs (capPowerSlope m p z)]
    exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)
  · refine hnorm.mono' ((continuous_abs.measurable.comp hs.measurable).aestronglyMeasurable.mul hF.aestronglyMeasurable) ?_
    filter_upwards [hb] with z hz
    rw [norm_mul, Real.norm_eq_abs |capPowerSlope m p z|, abs_abs]
    exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)

/-- In the continuous merge one deterministic cap pins the mean and
gives every central moment estimate about the split mean. -/
theorem measured_cap_power_moments {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) (ν : Measure Ω') [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (J : Ω → ℝ) (S : Ω' → ℝ) (lo hi : ℝ) (hlohi : lo ≤ hi)
    (hJm : Measurable J) (hSm : Measurable S) (hJi : Integrable J μ)
    (hJ : ∀ᵐ x ∂μ, J x ∈ Icc lo hi) (hS : ∀ᵐ y ∂ν, S y ∈ Icc lo hi)
    (gain err : ℝ → ℝ) (hg : IntervalIntegrable gain volume lo hi)
    (he : IntervalIntegrable err volume lo hi)
    (hgain : ∀ z ∈ Icc lo hi, 0 ≤ gain z) (herr : ∀ z ∈ Icc lo hi, 0 ≤ err z)
    (hdiff : ∀ z ∈ Icc lo hi, 0 ≤ measuredCutoffTail ν S z+(gain z-err z) ∧
      measuredCutoffTail ν S z+(gain z-err z) ≤ measuredCutoffTail μ J z) :
    let m := ∫ y, S y ∂ν
    let m' := m + ∫ z in lo..hi, gain z-err z
    lo ≤ m' →
    ∃ c ∈ Icc lo hi, (∫ x, min (J x) c ∂μ) = m' ∧
      ∀ p : ℝ, 1 ≤ p →
        (∫ x, |min (J x) c-m|^p ∂μ) ≤
          (∫ y, |S y-m|^p ∂ν)+(∫ z in lo..hi, p*|z-m|^(p-1)*(gain z+err z)) := by
  intro m m' hmean
  have hc (p : ℝ) (hp : 1 ≤ p) :
      ∃ c ∈ Icc lo hi, (∫ x, min (J x) c ∂μ) = m' ∧
        (∫ x, |min (J x) c-m|^p ∂μ) ≤
          (∫ y, |S y-m|^p ∂ν)+(∫ z in lo..hi, p*|z-m|^(p-1)*(gain z+err z)) := by
    have hprim (z : ℝ) (hz : z ∈ Icc lo hi) :
        |z-m|^p = |lo-m|^p + ∫ s in lo..z, capPowerSlope m p s := by
      rw [cap_power_slope_integral m p lo z hp hz.1]
      ring
    simpa only [cap_power_slope_abs _ _ _ hp] using
      (measured_cap_convex_order μ ν J S lo hi hlohi hJm hSm hJi hJ hS gain err
        (fun z => |z-m|^p) (capPowerSlope m p) hgain herr hdiff
        (cap_power_slope_integrable m p lo hi hp) (cap_power_slope_monotone m p hp)
        hprim (hg.sub he) (interval_integrable_cap_weight _ lo hi m p hlohi hp (hg.sub he)).1
        (interval_integrable_cap_weight _ lo hi m p hlohi hp (hg.add he)).2 hmean)
  obtain ⟨c, hci, hcm, _⟩ := hc 2 (by norm_num)
  refine ⟨c, hci, hcm, fun p hp => ?_⟩
  obtain ⟨d, _, hdm, hdp⟩ := hc p hp
  have hae := measured_caps_same_mean J hJm hJi c d (hcm.trans hdm.symm)
  rw [integral_congr_ae (hae.mono fun _ hx => congrArg (fun t : ℝ => |t-m|^p) hx)]
  exact hdp

end
end WindowMerge
