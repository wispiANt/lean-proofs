module

public import Chord.TiltIntegralOrigin
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

/-! A strict gap between the primitives on a positive interval gives a
strict gap between their weighted integrals on the whole half-line. -/

open Filter MeasureTheory Set
open scoped Topology

namespace Chord

theorem weighted_integral_positive_of_primitive {a : ℝ} (ha : a ≤ 1)
    {G G' F : ℝ → ℝ} (hG : ∀ t, HasDerivAt G (G' t) t)
    (hcG' : Continuous G') (hG₀ : G 0 = 0) (hG'₀ : G' 0 = 0)
    (hpos : ∀ t > 0, 0 < G t)
    (hF : Continuous F) (hFi : IntegrableOn F (Ioi 0))
    (hEq : ∀ t > 0, F t = tiltWeight a t*G' t) :
    0 < ∫ t in Ioi 0, F t := by
  let w' (t : ℝ) := Real.exp (a*t)*(a*(Real.exp t-1)-Real.exp t)/(Real.exp t-1)^2
  let K (t : ℝ) := -(w' t)*G t
  have hcK {s b : ℝ} (hs : 0 < s) (hsb : s ≤ b) : ContinuousOn K (uIcc s b) := by
    have hnum : Continuous (fun t : ℝ => Real.exp (a*t)*(a*(Real.exp t-1)-Real.exp t)) := by
      fun_prop
    have hden : Continuous (fun t : ℝ => (Real.exp t-1)^2) := by fun_prop
    have hw' : ContinuousOn w' (uIcc s b) :=
      hnum.continuousOn.div hden.continuousOn (fun t ht => by
        rw [uIcc_of_le hsb] at ht
        exact pow_ne_zero _ (sub_pos.mpr (Real.one_lt_exp_iff.mpr (hs.trans_le ht.1))).ne')
    exact hw'.neg.mul (continuous_iff_continuousAt.mpr fun t => (hG t).continuousAt).continuousOn
  have hk (t : ℝ) (ht : 0 < t) : 0 < K t :=
    mul_pos (neg_pos.mpr (tiltWeight_derivative_neg ha ht)) (hpos t ht)
  let gap := ∫ t in (1 : ℝ)..2, K t
  have hgap : 0 < gap := by
    apply intervalIntegral.integral_pos (by norm_num)
    · simpa only [uIcc_of_le (show (1 : ℝ) ≤ 2 by norm_num)] using hcK (b := (2 : ℝ)) zero_lt_one (by norm_num)
    · exact fun t ht => (hk t (zero_lt_one.trans ht.1)).le
    · exact ⟨1,⟨le_rfl, by norm_num⟩,hk 1 zero_lt_one⟩
  have hfinite (b : ℝ) (hb : 2 ≤ b) : gap ≤ ∫ t in 0..b, F t := by
    let l : Filter ℝ := 𝓝[>] 0
    have hzero : Tendsto (fun t => tiltWeight a t*G t) l (𝓝 0) := by
      apply tendsto_weight_times_gap_zero (by simpa only [hG'₀] using hG 0) hG₀
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
      exact (hpos t ht).le
    have hlim : Tendsto (fun s => (∫ t in s..b, F t)+tiltWeight a s*G s) l
        (𝓝 (∫ t in 0..b, F t)) := by
      have h : Tendsto (fun s => ∫ t in s..b, F t) l (𝓝 (∫ t in 0..b, F t)) :=
        (intervalIntegral.integral_hasDerivAt_left (hF.intervalIntegrable 0 b)
        hF.aestronglyMeasurable.stronglyMeasurableAtFilter hF.continuousAt).continuousAt.continuousWithinAt
      simpa using h.add hzero
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    have hs₁ : ∀ᶠ s in l, s < 1 := (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)), hs₁] with s hs hs₁
    have hs₀ : 0 < s := hs
    have hsb : s ≤ b := hs₁.le.trans ((by norm_num : (1 : ℝ) ≤ 2).trans hb)
    have hc (f : ℝ → ℝ) (hf : ∀ t > 0, ContinuousAt f t) : ContinuousOn f (uIcc s b) := by
      intro t ht
      rw [uIcc_of_le hsb] at ht
      exact (hf t (hs₀.trans_le ht.1)).continuousWithinAt
    have hw := hc (tiltWeight a) (fun _ ht => (hasDerivAt_tiltWeight ht).continuousAt)
    have hw' : ContinuousOn w' (uIcc s b) := by
      apply hc
      intro t ht
      have hden : Real.exp t-1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)).ne'
      exact (by fun_prop : ContinuousAt (fun t : ℝ => Real.exp (a*t)*(a*(Real.exp t-1)-Real.exp t)) t).div
        (by fun_prop) (pow_ne_zero _ hden)
    have hGcont := hc G (fun t _ => (hG t).continuousAt)
    have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hw hGcont
      (u' := w') (v' := G')
      (fun t ht => hasDerivAt_tiltWeight (hs₀.trans (by simpa only [min_eq_left hsb] using ht.1)))
      (fun t _ => hG t) hw'.intervalIntegrable (hcG'.intervalIntegrable s b)
    have hform : (∫ t in s..b, tiltWeight a t*G' t) = ∫ t in s..b, F t := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le hsb] at ht
      exact (hEq t (hs₀.trans_le ht.1)).symm
    have hneg : (∫ t in s..b, w' t*G t) = -(∫ t in s..b, K t) := by
      rw [← intervalIntegral.integral_neg]
      simp only [K, neg_mul, neg_neg]
    have hmid : gap ≤ ∫ t in s..b, K t := by
      apply intervalIntegral.integral_mono_interval hs₁.le (by norm_num) hb
        _ ((hcK hs₀ hsb).intervalIntegrable)
      filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc s b) measurableSet_Ioc] with t ht
      exact (hk t (hs₀.trans ht.1)).le
    have hnonneg : 0 ≤ tiltWeight a b*G b :=
      mul_nonneg (tiltWeight_pos (hs₀.trans_le hsb)).le (hpos b (hs₀.trans_le hsb)).le
    change (∫ t in s..b, tiltWeight a t*G' t) =
      tiltWeight a b*G b-tiltWeight a s*G s-(∫ t in s..b, w' t*G t) at hparts
    rw [hform,hneg] at hparts
    linarith only [hparts,hmid,hnonneg]
  apply hgap.trans_le
  apply le_of_tendsto_of_tendsto tendsto_const_nhds (intervalIntegral_tendsto_integral_Ioi 0 hFi tendsto_id)
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with b hb
  exact hfinite b hb

end Chord
