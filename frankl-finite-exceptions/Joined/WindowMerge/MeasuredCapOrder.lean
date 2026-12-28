module

public import Joined.WindowMerge.CapPower
public import Joined.WindowMerge.MeasuredCapMean

@[expose] public section

open MeasureTheory Set
open scoped Interval

namespace WindowMerge

noncomputable section

theorem measured_weighted_tail_integrable {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (X : Ω → ℝ) (b u : ℝ) (f : ℝ → ℝ)
    (hf : IntervalIntegrable f volume b u) :
    IntervalIntegrable (fun z => f z*measuredCutoffTail ν X z) volume b u := by
  let T := measuredCutoffTail ν X
  have hm : Measurable T := Antitone.measurable (fun a b h => measureReal_mono (fun x hx => h.trans hx))
  have h₁ (z : ℝ) : T z ≤ 1 := by
    change ν.real {x | z ≤ X x} ≤ 1
    simpa only [measureReal_def,measure_univ,ENNReal.toReal_one] using
      (measureReal_mono (subset_univ {x | z ≤ X x}) : ν.real {x | z ≤ X x} ≤ ν.real univ)
  have h₀ (z : ℝ) : 0 ≤ T z := measureReal_nonneg
  rw [intervalIntegrable_iff]
  refine hf.def'.norm.mono' (hf.def'.aestronglyMeasurable.mul hm.aestronglyMeasurable) ?_
  refine Filter.Eventually.of_forall fun z => ?_
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (h₀ z),← Real.norm_eq_abs]
  exact mul_le_of_le_one_right (norm_nonneg (f z)) (h₁ z)

theorem measured_tail_mean {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (X : Ω → ℝ) (hX : Measurable X)
    (b u : ℝ) (hbu : b ≤ u) (hclip : ∀ᵐ x ∂ν, X x ∈ Icc b u) :
    (∫ z in b..u, measuredCutoffTail ν X z) = (∫ x, X x ∂ν)-b := by
  have he := measured_cutoff_layer ν X hX b u hbu hclip id (fun _ => 1)
    intervalIntegrable_const (fun z _ => by simp)
  simp only [id_eq,one_mul] at he
  linarith only [he]

/-- A common deterministic cap for general cutoff laws attains the
target mean and gives the signed comparison for any convex
observable specified by its integrable slope. -/
theorem measured_cap_convex_order {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) (ν : Measure Ω') [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (J : Ω → ℝ) (S : Ω' → ℝ) (lo hi : ℝ) (hlohi : lo ≤ hi)
    (hJm : Measurable J) (hSm : Measurable S) (hJi : Integrable J μ)
    (hJ : ∀ᵐ x ∂μ, J x ∈ Icc lo hi) (hS : ∀ᵐ y ∂ν, S y ∈ Icc lo hi)
    (gain err φ slope : ℝ → ℝ)
    (hgain : ∀ z ∈ Icc lo hi, 0 ≤ gain z) (herr : ∀ z ∈ Icc lo hi, 0 ≤ err z)
    (hdiff : ∀ z ∈ Icc lo hi, 0 ≤ measuredCutoffTail ν S z+(gain z-err z) ∧
      measuredCutoffTail ν S z+(gain z-err z) ≤ measuredCutoffTail μ J z)
    (hs : IntervalIntegrable slope volume lo hi) (hsmono : Monotone slope)
    (hprim : ∀ z ∈ Icc lo hi, φ z = φ lo+∫ s in lo..z, slope s)
    (hd : IntervalIntegrable (fun z => gain z-err z) volume lo hi)
    (hsd : IntervalIntegrable (fun z => slope z*(gain z-err z)) volume lo hi)
    (hsabs : IntervalIntegrable (fun z => |slope z| * (gain z+err z)) volume lo hi)
    (hmean : lo ≤ (∫ y, S y ∂ν)+(∫ z in lo..hi, gain z-err z)) :
    ∃ c ∈ Icc lo hi,
      (∫ x, min (J x) c ∂μ) = (∫ y, S y ∂ν)+(∫ z in lo..hi, gain z-err z) ∧
      (∫ x, φ (min (J x) c) ∂μ) ≤
        (∫ y, φ (S y) ∂ν)+(∫ z in lo..hi, |slope z| * (gain z+err z)) := by
  let δ (z : ℝ) := gain z-err z
  have hj (f : ℝ → ℝ) (h : IntervalIntegrable f volume lo hi) :
      IntervalIntegrable (fun z => f z*measuredCutoffTail μ J z) volume lo hi :=
    measured_weighted_tail_integrable μ J lo hi f h
  have hs₀ (f : ℝ → ℝ) (h : IntervalIntegrable f volume lo hi) :
      IntervalIntegrable (fun z => f z*measuredCutoffTail ν S z) volume lo hi :=
    measured_weighted_tail_integrable ν S lo hi f h
  have hiJ : IntervalIntegrable (measuredCutoffTail μ J) volume lo hi :=
    by simpa only [one_mul] using hj _ (intervalIntegrable_const (c := (1:ℝ)))
  have hiS : IntervalIntegrable (measuredCutoffTail ν S) volume lo hi :=
    by simpa only [one_mul] using hs₀ _ (intervalIntegrable_const (c := (1:ℝ)))
  have hmax : (∫ y, S y ∂ν)+(∫ z in lo..hi, δ z) ≤ ∫ x, J x ∂μ := by
    have h := intervalIntegral.integral_mono_on hlohi (hiS.add hd) hiJ (fun z hz => (hdiff z hz).2)
    rw [intervalIntegral.integral_add hiS hd,measured_tail_mean ν S hSm lo hi hlohi hS,
      measured_tail_mean μ J hJm lo hi hlohi hJ] at h
    linarith only [h]
  obtain ⟨c,hc,hcap⟩ := measured_cap_mean μ J hJi lo hi _ hlohi hJ hmean hmax
  let K (x : Ω) := min (J x) c
  have hKm : Measurable K := hJm.min measurable_const
  have hK : ∀ᵐ x ∂μ, K x ∈ Icc lo hi := hJ.mono fun x h =>
    ⟨le_min h.1 hc.1,(min_le_right _ _).trans hc.2⟩
  let L (z : ℝ) := measuredCutoffTail μ K z-measuredCutoffTail ν S z-δ z
  have hbelow (z : ℝ) (hz : z ∈ Icc lo hi) (hzc : z ≤ c) : 0 ≤ L z := by
    have he : measuredCutoffTail μ K z = measuredCutoffTail μ J z := by
      simp only [measuredCutoffTail,K,le_min_iff,hzc,and_true]
    dsimp [L]
    linarith only [(hdiff z hz).2,he]
  have habove (z : ℝ) (hz : z ∈ Icc lo hi) (hzc : c < z) : L z ≤ 0 := by
    have he : measuredCutoffTail μ K z = 0 := by
      simp [measuredCutoffTail,K,le_min_iff,not_le.mpr hzc,measureReal_def]
    dsimp [L,δ]
    linarith only [(hdiff z hz).1,he]
  have hiK : IntervalIntegrable (measuredCutoffTail μ K) volume lo hi :=
    by simpa only [one_mul] using measured_weighted_tail_integrable μ K lo hi _ (intervalIntegrable_const (c := (1:ℝ)))
  have hL : IntervalIntegrable L volume lo hi := (hiK.sub hiS).sub hd
  have hzero : (∫ z in lo..hi, L z) = 0 := by
    simp only [L]
    rw [intervalIntegral.integral_sub (hiK.sub hiS) hd,intervalIntegral.integral_sub hiK hiS,
      measured_tail_mean μ K hKm lo hi hlohi hK,measured_tail_mean ν S hSm lo hi hlohi hS]
    linarith only [hcap]
  have hIK := measured_weighted_tail_integrable μ K lo hi slope hs
  have hIS := hs₀ slope hs
  have hIL : IntervalIntegrable (fun z => slope z*L z) volume lo hi := by
    simp only [L,mul_sub]
    exact (hIK.sub hIS).sub hsd
  have hh := cap_signed_comparison lo hi c L slope hlohi hsmono hbelow habove hL hIL hzero
  simp only [L,mul_sub] at hh
  rw [intervalIntegral.integral_sub (hIK.sub hIS) hsd,intervalIntegral.integral_sub hIK hIS] at hh
  have hδ : (∫ z in lo..hi, slope z*δ z) ≤ ∫ z in lo..hi, |slope z| * (gain z+err z) := by
    apply intervalIntegral.integral_mono_on hlohi hsd hsabs
    intro z hz
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans_eq (by
      rw [abs_of_nonneg (hgain z hz),abs_of_nonneg (herr z hz)])) (abs_nonneg _)
  refine ⟨c,hc,hcap,?_⟩
  change (∫ x, φ (K x) ∂μ) ≤ _
  rw [measured_cutoff_layer μ K hKm lo hi hlohi hK φ slope hs hprim,
    measured_cutoff_layer ν S hSm lo hi hlohi hS φ slope hs hprim]
  linarith only [hh,hδ]

end
end WindowMerge
