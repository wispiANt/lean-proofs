module

public import Joined.WindowMerge.FreeEnvelope

@[expose] public section

open MeasureTheory Set
namespace WindowMerge
attribute [local instance 10000] IsStrictOrderedRing.toCharZero
noncomputable section
private theorem ray_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ) (hX : Measurable X)
    (m z p : ℝ) (hp : 0 ≤ p) (hI : Integrable (fun x => |X x-m|^p) μ) :
    |z-m|^p*(if m ≤ z then measuredCutoffTail μ X z else 1-measuredCutoffTail μ X z) ≤ ∫ x, |X x-m|^p ∂μ := by
  let E := {x | z ≤ X x}
  let q := |z-m|^p
  have hE : MeasurableSet E := measurableSet_le measurable_const hX
  have hq : 0 ≤ q := Real.rpow_nonneg (abs_nonneg _) _
  have h₀ : 0 ≤ μ.real E := measureReal_nonneg
  have h₁ : μ.real E ≤ 1 := by
    simpa only [measureReal_def,measure_univ,ENNReal.toReal_one] using
      (measureReal_mono (subset_univ E) : μ.real E ≤ μ.real univ)
  have hbound (S : Set Ω) (hS : MeasurableSet S) (h : ∀ x ∈ S, |z-m| ≤ |X x-m|) :
      q*μ.real S ≤ ∫ x, |X x-m|^p ∂μ := by
    have hh : ∀ x, S.indicator (fun _ => q) x ≤ |X x-m|^p := by
      intro x
      by_cases hs : x ∈ S
      · simpa only [indicator_of_mem hs,q] using Real.rpow_le_rpow (abs_nonneg _) (h x hs) hp
      · simp only [indicator_of_notMem hs]
        exact Real.rpow_nonneg (abs_nonneg _) _
    have hm := integral_mono ((integrable_const q).indicator hS) hI hh
    rw [integral_indicator hS,setIntegral_const,smul_eq_mul,mul_comm] at hm
    exact hm
  change q*(if m ≤ z then μ.real E else 1-μ.real E) ≤ _
  by_cases hz : m ≤ z
  · have h := hbound E hE (fun x hx => by
      change z ≤ X x at hx
      rw [abs_of_nonneg (sub_nonneg.mpr hz),abs_of_nonneg (sub_nonneg.mpr (hz.trans hx))]
      linarith only [hx])
    simpa only [if_pos hz] using h
  · have h := hbound Eᶜ hE.compl (fun x hx => by
      have hx' : X x < z := lt_of_not_ge (show ¬z ≤ X x from hx)
      rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hz)),
        abs_of_nonpos (sub_nonpos.mpr (hx'.le.trans (le_of_not_ge hz)))]
      linarith only [hx'])
    rw [measureReal_compl hE] at h
    have huniv : μ.real univ = 1 := by simp [measureReal_def]
    rw [huniv] at h
    simpa only [if_neg hz] using h

private theorem ray_integrable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ) (hX : Measurable X)
    (m p lo hi : ℝ) (hp : 0 ≤ p) (h : ∀ᵐ x ∂μ, X x ∈ Icc lo hi) :
    Integrable (fun x => |X x-m|^p) μ := by
  refine (integrable_const ((max |lo| |hi|+|m|)^p)).mono'
    ((Real.continuous_rpow_const hp).measurable.comp (continuous_abs.measurable.comp (hX.sub_const m))).aestronglyMeasurable ?_
  filter_upwards [h] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  exact Real.rpow_le_rpow (abs_nonneg _) ((abs_sub _ _).trans
    (add_le_add (abs_le_max_abs_abs hx.1 hx.2) le_rfl)) hp

theorem free_layer {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) (ν : Measure Ω') [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (J : Ω → ℝ) (S : Ω' → ℝ) (lo hi m c p h z b d : ℝ)
    (hJm : Measurable J) (hSm : Measurable S)
    (hK : ∀ᵐ x ∂μ, min (J x) c ∈ Icc lo hi) (hS : ∀ᵐ y ∂ν, S y ∈ Icc lo hi)
    (hc : m-1 ≤ c) (hp : 2 ≤ p) (hph : p ≤ h) (hh : h ≤ 13/5)
    (hd : |d| ≤ b) (hd₀ : 0 ≤ measuredCutoffTail ν S z+d)
    (hd₁ : measuredCutoffTail ν S z+d ≤ measuredCutoffTail μ J z) :
    let K x := min (J x) c
    let U := measuredCutoffTail μ K
    let T := measuredCutoffTail ν S
    let a := capPowerSlope m p
    let M := (∫ x, |K x-m|^p ∂μ)+(∫ y, |S y-m|^p ∂ν)
    a z*U z-a z*T z-a c*(U z-T z-d) ≤
      3000000*((1+|z|)^h*b)+(3/1000*M)*(1+|z|)^(-3/2:ℝ) := by
  intro K U T a M
  have hp₁ : 1 ≤ p := by linarith
  have hp₀ := zero_le_one.trans hp₁
  have hb := (abs_nonneg d).trans hd
  have hK₀ : 0 ≤ ∫ x, |K x-m|^p ∂μ := integral_nonneg fun _ => by positivity
  have hS₀ : 0 ≤ ∫ y, |S y-m|^p ∂ν := integral_nonneg fun _ => by positivity
  have hu : U z ≤ 1 := (measureReal_mono (subset_univ _)).trans_eq (by simp [measureReal_def])
  have ht : T z ≤ 1 := (measureReal_mono (subset_univ _)).trans_eq (by simp [measureReal_def])
  have ht₀ : 0 ≤ T z := measureReal_nonneg
  change 0 ≤ T z+d at hd₀
  change T z+d ≤ _ at hd₁
  have ha := cap_power_slope_monotone m p hp₁
  have hneg (x : ℝ) (hx : x < m) : a x ≤ 0 := by
    simp only [a,capPowerSlope,if_pos hx]
    exact neg_nonpos.mpr (mul_nonneg hp₀ (Real.rpow_nonneg (sub_nonneg.mpr hx.le) _))
  have hc' (hx : c < m) : a c*d ≤ p*b := by
    have H : |a c| ≤ p := by
      rw [cap_power_slope_abs _ _ _ hp₁]
      exact mul_le_of_le_one_right hp₀ (Real.rpow_le_one (abs_nonneg _)
        (abs_le.mpr ⟨by linarith,by linarith⟩) (by linarith))
    exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul H hd (abs_nonneg _) hp₀)
  let x := min z c
  let I := a z*U z-a z*T z-a c*(U z-T z-d)
  have hbelow (hz : z ≤ c) : d ≤ U z-T z := by
    have he : U z = measuredCutoffTail μ J z := by
      simp only [U,K,measuredCutoffTail,le_min_iff,hz,and_true]
    linarith only [hd₁,he]
  have habove (hz : c < z) : U z = 0 := by
    simp [U,K,measuredCutoffTail,le_min_iff,not_le.mpr hz,measureReal_def]
  have hI : I ≤ a x*d := by
    dsimp only [I,x]
    rcases le_or_gt z c with hz|hz
    · rw [min_eq_left hz]
      have H : a z ≤ a c := ha hz
      nlinarith only [mul_le_mul_of_nonneg_right H (sub_nonneg.mpr (hbelow hz))]
    · rw [min_eq_right hz.le,habove hz]
      have H : a c ≤ a z := ha hz.le
      nlinarith only [mul_le_mul_of_nonneg_right H ht₀]
  have h₁ : I ≤ p*|x-m|^(p-1)*b := by
    refine hI.trans ((le_abs_self _).trans ?_)
    rw [abs_mul,cap_power_slope_abs _ _ _ hp₁]
    exact mul_le_mul_of_nonneg_left hd (by positivity)
  have H := envelope_bound I |x-m| p h (1+|z|) b M
  by_cases hx : m ≤ x
  · refine H (U x) (abs_nonneg _) hp hph hh (by simp) hb (add_nonneg hK₀ hS₀) h₁ ?_ ?_
    · have hax : 0 ≤ a x := by
        simp only [a,capPowerSlope,if_neg (not_lt.mpr hx)]
        exact mul_nonneg hp₀ (Real.rpow_nonneg (sub_nonneg.mpr hx) _)
      have hdu : d ≤ U x := by
        have hsub : measuredCutoffTail μ J z ≤ U x :=
          measureReal_mono fun y hy => show min z c ≤ min (J y) c from min_le_min hy le_rfl
        linarith only [hd₁,ht₀,hsub]
      rw [← cap_power_slope_abs _ _ _ hp₁,abs_of_nonneg hax]
      exact (hI.trans (mul_le_mul_of_nonneg_left hdu hax)).trans
        (le_add_of_nonneg_left (mul_nonneg hp₀ hb))
    · have hm : Measurable K := hJm.min measurable_const
      have hr := ray_bound μ K hm m x p hp₀ (ray_integrable μ K hm m p lo hi hp₀ hK)
      rw [if_pos hx] at hr
      exact hr.trans (le_add_of_nonneg_right hS₀)
  · have hxm := lt_of_not_ge hx
    by_cases hz : z ≤ c
    · simp only [x,min_eq_left hz] at H h₁ hxm
      refine H (1-U z) (abs_nonneg _) hp hph hh (by simp) hb (add_nonneg hK₀ hS₀) h₁ ?_ ?_
      · rw [← cap_power_slope_abs _ _ _ hp₁,abs_of_nonpos (hneg z hxm)]
        dsimp only [I]
        by_cases hcm : c < m
        · have haz : a z ≤ a c := ha hz
          have H1 := mul_nonneg (sub_nonneg.mpr haz) (sub_nonneg.mpr ht)
          have H2 := mul_nonpos_of_nonpos_of_nonneg (hneg c hcm) (sub_nonneg.mpr hu)
          refine le_trans (le_of_eq ?_) ((sub_le_self _ H1).trans
            (add_le_add (hc' hcm) (add_le_of_nonpos_right H2)))
          ring
        · have hac : 0 ≤ a c := by
            simp only [a,capPowerSlope,if_neg hcm]
            exact mul_nonneg hp₀ (Real.rpow_nonneg (sub_nonneg.mpr (le_of_not_gt hcm)) _)
          have H1 := mul_nonneg hac (sub_nonneg.mpr (hbelow hz))
          have H2 := mul_nonpos_of_nonpos_of_nonneg (hneg z hxm) (sub_nonneg.mpr ht)
          refine le_trans (le_of_eq ?_) ((sub_le_self _ H1).trans
            (add_le_add (mul_nonneg hp₀ hb) (add_le_of_nonpos_right H2)))
          ring
      · have hkm : Measurable K := hJm.min measurable_const
        have hr := ray_bound μ K hkm m z p hp₀ (ray_integrable μ K hkm m p lo hi hp₀ hK)
        rw [if_neg (not_le.mpr hxm)] at hr
        exact hr.trans (le_add_of_nonneg_right hS₀)
    · refine H 0 (abs_nonneg _) hp hph hh (by simp) hb (add_nonneg hK₀ hS₀) h₁ ?_ ?_
      · have he : x = c := min_eq_right (le_of_not_ge hz)
        rw [he] at hI hxm
        simpa using hI.trans (hc' hxm)
      · rw [mul_zero]
        exact add_nonneg hK₀ hS₀
end
end WindowMerge
