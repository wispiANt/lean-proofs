module

public import Joined.WindowMerge.FreeMoment

@[expose] public section

open MeasureTheory Set
namespace WindowMerge
attribute [local instance 10000] IsStrictOrderedRing.toCharZero
noncomputable section
theorem free_weighted_cap_step {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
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
    (B V H α β η L M : ℝ) (hB : 0 ≤ B) (hV : 0 ≤ V) (hH : 0 ≤ H)
    (ha : α ≤ 1/16+B) (hb : β ≤ 1/16+B)
    (hη : η ∈ Icc (0:ℝ) (1/16)) (hL : L ≤ 1) (hM : M ∈ Icc (0:ℝ) 1) :
    let m := ∫ y, S y ∂ν
    let δ := ∫ z in lo..hi, gain z-err z
    lo ≤ m+δ →
    (∫ y, (S y-m)^2 ∂ν) ≤ (1+α)*V+L →
    (∫ y, |S y-m|^h ∂ν)^(2/h) ≤
      (1+η)*(1+β+η)*H+(1+η)*24^(2/h)*V+(1+η)*M^(2/h) →
    ∃ c ∈ Icc lo hi, (∫ x, min (J x) c ∂μ) = m+δ ∧
      (∫ x, (min (J x) c-(m+δ))^2 ∂μ)+(∫ x, |min (J x) c-(m+δ)|^h ∂μ)^(2/h)/100 ≤
        (3/2)*(1+B)*(V+H/100)+50000000 := by
  intro m δ hmean hv₀ hr
  have hδ : |δ| ≤ 1 := (cap_discrepancy_growth lo hi m (max 1 |m|) h hlohi
    (le_max_left _ _) (le_max_right _ _) hh hu gain err hg he hgain herr hcost).1
  obtain ⟨c,hci,hcm,_⟩ := measured_cap_power_moments μ ν J S lo hi hlohi hJm hSm hJi
    hJ hS gain err hg he hgain herr hdiff hmean
  have hmom (p : ℝ) (hp : 2 ≤ p) (hph : p ≤ h) := free_moment μ ν J S lo hi h
    hlohi hh hu hJm hSm hJi hJ hS gain err hg he hgain herr hdiff hcost c p hci hp hph hcm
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
  refine ⟨c,hci,hcm,?_⟩
  have hv := measured_variance_le_raw μ K hKi hKi₂ m
  rw [hcm] at hv
  have htwo := hmom 2 le_rfl hh
  simp only [Real.rpow_two,sq_abs] at htwo
  have hv' := hv.trans htwo
  let R := ∫ y, |S y-m|^h ∂ν
  let T := ∫ x, |K x-(m+δ)|^h ∂μ
  let D := 103/100*R+20000000
  have hR : 0 ≤ R := integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
  have hT : 0 ≤ T := integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
  have hD : 0 ≤ D := by unfold D; positivity
  have hpos : 0 < h := by linarith
  have hpow (x : ℝ) (hx : 0 ≤ x) : (x^(1/h))^2 = x^(2/h) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    congr 1
    push_cast
    ring
  have hsq : T^(2/h) ≤ 9/8*D^(2/h)+9 := by
    rw [← hpow T hT, ← hpow D hD]
    have hn := measured_power_norm_recenter (μ := μ) K hKm h m (m+δ) (by linarith)
    have hnon : 0 ≤ ∫ x, |K x-m|^h ∂μ := integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
    rw [show m-(m+δ) = -δ by ring, abs_neg] at hn
    have ht : T^(1/h) ≤ D^(1/h)+1 := hn.trans (add_le_add
      (Real.rpow_le_rpow hnon (hmom h hh le_rfl) (by positivity)) hδ)
    refine (pow_le_pow_left₀ (Real.rpow_nonneg hT _) ht 2).trans ?_
    nlinarith only [sq_nonneg (D^(1/h)-8)]
  have hq : 0 ≤ 2/h := by positivity
  have hq₁ := (div_le_one hpos).2 hh
  have low (x : ℝ) (hx : 1 ≤ x) : x^(2/h) ≤ x :=
    (Real.rpow_le_rpow_of_exponent_le hx hq₁).trans_eq (Real.rpow_one _)
  have hD' : D^(2/h) ≤ 103/100*R^(2/h)+20000000 := by
    refine (Real.rpow_add_le_add_rpow (by positivity : 0 ≤ 103/100*R)
      (by norm_num : (0:ℝ) ≤ 20000000) hq hq₁).trans ?_
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 103/100) hR]
    exact add_le_add (mul_le_mul_of_nonneg_right (low _ (by norm_num)) (by positivity))
      (low _ (by norm_num))
  have hη₀ := hη.1
  have hη₁ : 1+η ≤ 17/16 := by linarith only [hη.2]
  have hh₁ := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
    (show 1+β+η ≤ 9/8+B by linarith only [hb,hη.2]) (by positivity : 0 ≤ 1+η)).trans
    (mul_le_mul_of_nonneg_right hη₁ (by positivity))) hH
  have hh₂ := mul_le_mul_of_nonneg_right (mul_le_mul hη₁ (low 24 (by norm_num))
    (by positivity) (by norm_num)) hV
  have hh₃ := mul_le_mul hη₁ (Real.rpow_le_rpow hM.1 hM.2 hq)
    (Real.rpow_nonneg hM.1 _) (by norm_num)
  rw [Real.one_rpow] at hh₃
  have ht : R^(2/h) ≤ _ := hr.trans (add_le_add (add_le_add hh₁ hh₂) hh₃)
  have hv'' := hv₀.trans (add_le_add (mul_le_mul_of_nonneg_right (add_le_add le_rfl ha) hV) hL)
  change (∫ x, (K x-(m+δ))^2 ∂μ)+T^(2/h)/100 ≤ _
  change (∫ x, (K x-(m+δ))^2 ∂μ) ≤ _ at hv'
  linarith only [hv',hv'',hsq,hD',ht,hV,hH,mul_nonneg hB hV,mul_nonneg hB hH]
end
end WindowMerge
