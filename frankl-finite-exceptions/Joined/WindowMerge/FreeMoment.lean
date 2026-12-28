module

public import Joined.WindowMerge.FreeLayer

@[expose] public section

open MeasureTheory Set
namespace WindowMerge
attribute [local instance 10000] IsStrictOrderedRing.toCharZero
noncomputable section
theorem free_moment {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) (ν : Measure Ω') [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (J : Ω → ℝ) (S : Ω' → ℝ) (lo hi h : ℝ) (hlohi : lo ≤ hi) (hh : 2 ≤ h) (hu : h ≤ 13/5)
    (hJm : Measurable J) (hSm : Measurable S) (hJi : Integrable J μ)
    (hJ : ∀ᵐ x ∂μ, J x ∈ Icc lo hi) (hS : ∀ᵐ y ∂ν, S y ∈ Icc lo hi)
    (gain err : ℝ → ℝ) (hg : IntervalIntegrable gain volume lo hi)
    (he : IntervalIntegrable err volume lo hi)
    (hgain : ∀ z ∈ Icc lo hi, 0 ≤ gain z) (herr : ∀ z ∈ Icc lo hi, 0 ≤ err z)
    (hdiff : ∀ z ∈ Icc lo hi, 0 ≤ measuredCutoffTail ν S z+(gain z-err z) ∧
      measuredCutoffTail ν S z+(gain z-err z) ≤ measuredCutoffTail μ J z)
    (hcost : (∫ z in lo..hi, (1+|z|)^h*(gain z+err z)) ≤ 1)
    (c p : ℝ) (hc : c ∈ Icc lo hi) (hp : 2 ≤ p) (hph : p ≤ h) :
    let m := ∫ y, S y ∂ν
    let δ := ∫ z in lo..hi, gain z-err z
    (∫ x, min (J x) c ∂μ) = m+δ →
    (∫ x, |min (J x) c-m|^p ∂μ) ≤ (103/100)*(∫ y, |S y-m|^p ∂ν)+20000000 := by
  intro m δ hcap
  let K (x : Ω) := min (J x) c
  have hKm : Measurable K := hJm.min measurable_const
  have hK : ∀ᵐ x ∂μ, K x ∈ Icc lo hi := hJ.mono fun x h =>
    ⟨le_min h.1 hc.1,(min_le_right _ _).trans hc.2⟩
  have hδ : |δ| ≤ 1 := (cap_discrepancy_growth lo hi m (max 1 |m|) h hlohi
    (le_max_left _ _) (le_max_right _ _) hh hu gain err hg he hgain herr hcost).1
  have hc' : m-1 ≤ c := by
    have hKi : Integrable K μ := (integrable_const (max |lo| |hi|)).mono' hKm.aestronglyMeasurable
      (hK.mono fun _ hx => by rw [Real.norm_eq_abs]; exact abs_le_max_abs_abs hx.1 hx.2)
    have hx := integral_mono hKi (integrable_const c)
      (fun x => min_le_right (J x) c)
    simp only [integral_const,probReal_univ,one_smul] at hx
    change (∫ x, min (J x) c ∂μ) ≤ c at hx
    linarith only [hx,hcap,(abs_le.mp hδ).1]
  let d (z : ℝ) := gain z-err z
  let L (z : ℝ) := measuredCutoffTail μ K z-measuredCutoffTail ν S z-d z
  let a := capPowerSlope m p
  have hp₁ : 1 ≤ p := by linarith
  have hs : IntervalIntegrable a volume lo hi := cap_power_slope_integrable _ _ _ _ hp₁
  have hd : IntervalIntegrable d volume lo hi := hg.sub he
  have hiK : IntervalIntegrable (measuredCutoffTail μ K) volume lo hi :=
    by simpa only [one_mul] using measured_weighted_tail_integrable μ K lo hi _ (intervalIntegrable_const (c := (1:ℝ)))
  have hiS : IntervalIntegrable (measuredCutoffTail ν S) volume lo hi :=
    by simpa only [one_mul] using measured_weighted_tail_integrable ν S lo hi _ (intervalIntegrable_const (c := (1:ℝ)))
  have hL : IntervalIntegrable L volume lo hi := (hiK.sub hiS).sub hd
  have hzero : (∫ z in lo..hi, L z) = 0 := by
    simp only [L]
    rw [intervalIntegral.integral_sub (hiK.sub hiS) hd,intervalIntegral.integral_sub hiK hiS,
      measured_tail_mean μ K hKm lo hi hlohi hK,measured_tail_mean ν S hSm lo hi hlohi hS]
    change (∫ x, min (J x) c ∂μ)-lo-(m-lo)-δ = 0
    linarith only [hcap]
  have hIK := measured_weighted_tail_integrable μ K lo hi a hs
  have hIS := measured_weighted_tail_integrable ν S lo hi a hs
  let M := (∫ x, |K x-m|^p ∂μ)+(∫ y, |S y-m|^p ∂ν)
  have hM : 0 ≤ M := add_nonneg (integral_nonneg fun _ => by positivity)
    (integral_nonneg fun _ => by positivity)
  have hc₀ : Continuous (fun z : ℝ => (1+|z|)^h) :=
    (Real.continuous_rpow_const (by linarith : 0 ≤ h)).comp (continuous_const.add continuous_abs)
  have hc₁ : Continuous (fun z : ℝ => (1+|z|)^(-3/2:ℝ)) :=
    (continuous_const.add continuous_abs).rpow_const fun t => Or.inl (by exact ne_of_gt (show (0:ℝ) < 1+|t| by positivity))
  have hG : IntervalIntegrable (fun z => (1+|z|)^h*(gain z+err z)) volume lo hi :=
    (hg.add he).continuousOn_mul hc₀.continuousOn
  have hU := (hc₁.intervalIntegrable (μ := volume) lo hi).const_mul (3/1000*M)
  have hW := intervalIntegral.integral_mono_on hlohi ((hIK.sub hIS).sub (hL.const_mul (a c)))
    ((hG.const_mul 3000000).add hU) (fun t ht =>
      free_layer μ ν J S lo hi m c p h t (gain t+err t) (d t) hJm hSm hK hS hc' hp hph hu
        ((abs_sub _ _).trans_eq (by rw [abs_of_nonneg (hgain t ht),abs_of_nonneg (herr t ht)]))
        (hdiff t ht).1 (hdiff t ht).2)
  rw [intervalIntegral.integral_sub (hIK.sub hIS) (hL.const_mul (a c)),
    intervalIntegral.integral_sub hIK hIS,intervalIntegral.integral_const_mul,hzero,
    intervalIntegral.integral_add (hG.const_mul 3000000) hU,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at hW
  have hprim (z : ℝ) (hz : z ∈ Icc lo hi) :
      |z-m|^p = |lo-m|^p + ∫ s in lo..z, a s := by
    rw [cap_power_slope_integral m p lo z hp₁ hz.1]
    ring
  have h₁ := measured_cutoff_layer μ K hKm lo hi hlohi hK (fun x => |x-m|^p) a hs hprim
  have h₂ := measured_cutoff_layer ν S hSm lo hi hlohi hS (fun x => |x-m|^p) a hs hprim
  have h₃ := mul_le_mul_of_nonneg_left (envelope_mass lo hi hlohi) (by positivity : 0 ≤ 3/1000*M)
  have h₄ : 0 ≤ ∫ y, |S y-m|^p ∂ν := integral_nonneg fun _ => by positivity
  unfold M at h₃ hW
  change (∫ x, |K x-m|^p ∂μ) ≤ _
  linarith only [h₁,h₂,h₃,h₄,hW,hcost]
end
end WindowMerge
