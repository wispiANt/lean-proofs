module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Joined.PoissonTiltInterval

@[expose] public section

/-! The derivative of the tilted distribution function at a smooth cut. -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal
noncomputable section

namespace Diffuse

private theorem poisson_tilt_cdfDiff (κ μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : IsJumpLaw κ μ) (s : ℝ) {a c : ℝ} (h : a ≤ c) :
    cdf (μ.tilted (fun z => s*id z)) c - cdf (μ.tilted (fun z => s*id z)) a =
      ∫ z in Ioc a c, Real.exp (s*z-poissonExponent κ s) ∂μ := by
  letI : IsProbabilityMeasure (μ.tilted (fun z => s*id z)) :=
    isProbabilityMeasure_tilted (hμ s).1
  rw [← poisson_cdf_interval _ h,poisson_tilt_real_apply κ μ hμ]

set_option maxHeartbeats 1000000 in
theorem poisson_tilt_cdf_hasDerivAt (κ μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : IsJumpLaw κ μ) (s b f : ℝ) (hf : HasDerivAt (cdf μ) f b) :
    HasDerivAt (cdf (μ.tilted (fun z => s*id z)))
      (Real.exp (s*b-poissonExponent κ s)*f) b := by
  let P := cdf μ
  let T := cdf (μ.tilted (fun z => s*id z))
  let A (z : ℝ) := Real.exp (s*z-poissonExponent κ s)
  have hA : Continuous A := by fun_prop
  have hiA : Integrable A μ := by
    simpa only [A,Real.exp_sub] using (hμ s).1.div_const (Real.exp (poissonExponent κ s))
  have ht := hf.tendsto_slope
  change Tendsto (slope P b) (𝓝[≠] b) (𝓝 f) at ht
  have hBound (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ x in 𝓝[≠] b, (A b-ε)*slope P b x ≤ slope T b x ∧
        slope T b x ≤ (A b+ε)*slope P b x := by
    obtain ⟨δ,hδ,hc⟩ := Metric.continuousAt_iff.mp hA.continuousAt ε hε
    have hn : ∀ᶠ x in 𝓝[≠] b, dist x b < δ :=
      eventually_nhdsWithin_of_eventually_nhds (Metric.ball_mem_nhds b hδ)
    have hn' : ∀ᶠ x in 𝓝[≠] b, x ≠ b :=
      eventually_mem_nhdsWithin
    filter_upwards [hn,hn'] with x hx hne
    have hStep (a c : ℝ) (hac : a ≤ c) (hz : ∀ z ∈ Ioc a c, dist z b < δ) :
        (A b-ε)*(P c-P a) ≤ T c-T a ∧
          T c-T a ≤ (A b+ε)*(P c-P a) := by
      have hz' (z : ℝ) (hz₀ : z ∈ Ioc a c) : A b-ε ≤ A z ∧ A z ≤ A b+ε := by
        have h := hc (hz z hz₀)
        rw [Real.dist_eq] at h
        have := abs_lt.mp h
        constructor <;> linarith only [this.1,this.2]
      have h₁ := setIntegral_mono_on
        (integrableOn_const (C := A b-ε) (measure_ne_top _ _)) hiA.integrableOn
        (measurableSet_Ioc : MeasurableSet (Ioc a c)) (fun z hz => (hz' z hz).1)
      have h₂ := setIntegral_mono_on hiA.integrableOn
        (integrableOn_const (C := A b+ε) (measure_ne_top _ _))
        (measurableSet_Ioc : MeasurableSet (Ioc a c)) (fun z hz => (hz' z hz).2)
      rw [setIntegral_const,smul_eq_mul,poisson_cdf_interval μ hac] at h₁ h₂
      have hEq : T c - T a = ∫ z in Ioc a c, A z ∂μ := poisson_tilt_cdfDiff κ μ hμ s hac
      rw [hEq]
      change (A b-ε)*(cdf μ c-cdf μ a) ≤ _ ∧ _ ≤ (A b+ε)*(cdf μ c-cdf μ a)
      exact ⟨by simpa only [mul_comm] using h₁,by simpa only [mul_comm] using h₂⟩
    rw [Real.dist_eq] at hx
    by_cases hbx : b ≤ x
    · have hp : 0 ≤ x-b := sub_nonneg.mpr hbx
      have h := hStep b x hbx (fun z hz => by
        rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hz.1.le)]
        exact (sub_le_sub_right hz.2 b).trans_lt ((abs_of_nonneg hp) ▸ hx))
      simp only [slope_def_field,← mul_div_assoc]
      exact ⟨div_le_div_of_nonneg_right h.1 hp,div_le_div_of_nonneg_right h.2 hp⟩
    · have hxb := lt_of_not_ge hbx
      have hp : 0 ≤ b-x := sub_nonneg.mpr hxb.le
      have h := hStep x b hxb.le (fun z hz => by
        rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hz.2),neg_sub]
        rw [abs_of_nonpos (sub_nonpos.mpr hxb.le),neg_sub] at hx
        exact (sub_le_sub_left hz.1.le b).trans_lt hx)
      have he (u v : ℝ) : (u-v)/(x-b) = (v-u)/(b-x) := by
        rw [show x-b = -(b-x) by ring,div_neg,← neg_div,neg_sub]
      simp only [slope_def_field,he,← mul_div_assoc]
      exact ⟨div_le_div_of_nonneg_right h.1 hp,div_le_div_of_nonneg_right h.2 hp⟩
  apply hasDerivAt_iff_tendsto_slope.mpr
  change Tendsto (slope T b) (𝓝[≠] b) (𝓝 (A b*f))
  apply tendsto_order.2
  constructor
  · intro a ha
    let ε := (A b*f-a)/(2*(|f|+1))
    have hε : 0 < ε := div_pos (sub_pos.mpr ha) (by positivity)
    have he : a < (A b-ε)*f := by
      have hd : ε*(2*(|f|+1)) = A b*f-a := div_mul_cancel₀ _ (by positivity)
      have h := mul_le_mul_of_nonneg_left (le_abs_self f) hε.le
      nlinarith only [hd,h,hε,mul_nonneg hε.le (abs_nonneg f)]
    filter_upwards [(tendsto_order.1 (ht.const_mul (A b-ε))).1 a he,hBound ε hε] with x hx hb
    exact hx.trans_le hb.1
  · intro a ha
    let ε := (a-A b*f)/(2*(|f|+1))
    have hε : 0 < ε := div_pos (sub_pos.mpr ha) (by positivity)
    have he : (A b+ε)*f < a := by
      have hd : ε*(2*(|f|+1)) = a-A b*f := div_mul_cancel₀ _ (by positivity)
      have h := mul_le_mul_of_nonneg_left (le_abs_self f) hε.le
      nlinarith only [hd,h,hε,mul_nonneg hε.le (abs_nonneg f)]
    filter_upwards [(tendsto_order.1 (ht.const_mul (A b+ε))).2 a he,hBound ε hε] with x hx hb
    exact hb.2.trans_lt hx

end Diffuse
