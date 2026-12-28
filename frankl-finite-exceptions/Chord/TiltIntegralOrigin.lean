module

public import Chord.TiltIntegration
public import Chord.TiltWeight
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-! Remove the artificial positive lower endpoint in the weighted
integration-by-parts comparison. -/

open MeasureTheory Filter Set
open scoped Topology

namespace Chord

theorem tendsto_weight_times_gap_zero {a : ℝ} {G : ℝ → ℝ}
    (hG : HasDerivAt G 0 0) (hG₀ : G 0 = 0)
    (hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ G t) :
    Tendsto (fun t => tiltWeight a t * G t) (𝓝[>] 0) (𝓝 0) := by
  have hz : Tendsto (fun t => G t/t) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_add, hG₀, sub_zero, smul_eq_mul, div_eq_mul_inv, mul_comm] using
      hG.tendsto_slope_zero_right
  have hexp : Tendsto (fun t : ℝ => Real.exp (a*t)) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun t : ℝ => Real.exp (a*t)) := by fun_prop
    have h : Tendsto (fun t : ℝ => Real.exp (a*t)) (𝓝[>] (0 : ℝ))
        (𝓝 (Real.exp (a*0))) := hc.continuousAt.continuousWithinAt
    simpa using h
  have hhigh : Tendsto (fun t => Real.exp (a*t)*(G t/t)) (𝓝[>] 0) (𝓝 0) := by
    simpa using hexp.mul hz
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhigh
  · filter_upwards [self_mem_nhdsWithin, hpos] with t ht hg
    exact mul_nonneg (tiltWeight_pos ht).le hg
  · filter_upwards [self_mem_nhdsWithin, hpos] with t ht hg
    have hh := mul_le_mul_of_nonneg_right (tiltWeight_le_inv_mul_exp (a := a) ht) hg
    simpa only [div_eq_mul_inv, mul_left_comm, mul_assoc, mul_comm] using hh

theorem weighted_integral_derivative_le_from_zero {a b : ℝ} (ha : a ≤ 1) (hb : 0 < b)
    {K K' H H' F G : ℝ → ℝ}
    (hdK : ∀ t, HasDerivAt K (K' t) t) (hdH : ∀ t, HasDerivAt H (H' t) t)
    (hcK' : Continuous K') (hcH' : Continuous H')
    (hK₀ : K 0 = H 0) (hK'₀ : K' 0 = H' 0)
    (hle : ∀ t ≥ 0, K t ≤ H t)
    (hF : Continuous F) (hG : Continuous G)
    (hF' : ∀ t > 0, F t = tiltWeight a t*K' t)
    (hG' : ∀ t > 0, G t = tiltWeight a t*H' t) :
    (∫ t in 0..b, F t) ≤ ∫ t in 0..b, G t := by
  let l : Filter ℝ := 𝓝[>] 0
  have hbnd : Tendsto (fun t => tiltWeight a t*(H t-K t)) l (𝓝 0) := by
    have hd : HasDerivAt (fun t => H t-K t) 0 0 := by
      have h := (hdH 0).sub (hdK 0)
      rwa [hK'₀, sub_self] at h
    apply tendsto_weight_times_gap_zero hd (sub_eq_zero.mpr hK₀.symm)
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
    exact sub_nonneg.mpr (hle t (show 0 < t from ht).le)
  have hlim (Q : ℝ → ℝ) (hQ : Continuous Q) :
      Tendsto (fun t => ∫ x in t..b, Q x) l (𝓝 (∫ x in 0..b, Q x)) :=
    (intervalIntegral.integral_hasDerivAt_left (hQ.intervalIntegrable 0 b)
      hQ.aestronglyMeasurable.stronglyMeasurableAtFilter hQ.continuousAt).continuousAt.continuousWithinAt
  have hlower : Tendsto (fun t => ∫ x in t..b, F x) l (𝓝 (∫ x in 0..b, F x)) := hlim F hF
  have hupper : Tendsto (fun t => (∫ x in t..b, G x) + tiltWeight a t*(H t-K t)) l
      (𝓝 (∫ x in 0..b, G x)) := by simpa using (hlim G hG).add hbnd
  have hsmall : ∀ᶠ t in l, t < b :=
    (eventually_lt_nhds hb).filter_mono nhdsWithin_le_nhds
  apply le_of_tendsto_of_tendsto hlower hupper
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)), hsmall] with t ht htb
  have hwt : ContinuousOn (tiltWeight a) (uIcc t b) := by
    intro r hr
    rw [uIcc_of_le htb.le] at hr
    exact (hasDerivAt_tiltWeight (a := a) ((show 0 < t from ht).trans_le hr.1)).continuousAt.continuousWithinAt
  let w' (x : ℝ) := Real.exp (a*x)*(a*(Real.exp x-1)-Real.exp x)/(Real.exp x-1)^2
  have hw' : ContinuousOn w' (uIcc t b) := by
    have hn : Continuous (fun x : ℝ => Real.exp (a*x)*(a*(Real.exp x-1)-Real.exp x)) := by
      fun_prop
    have hd : Continuous (fun x : ℝ => (Real.exp x-1)^2) := by fun_prop
    apply hn.continuousOn.div hd.continuousOn
    intro r hr
    rw [uIcc_of_le htb.le] at hr
    exact pow_ne_zero _ (sub_pos.mpr (Real.one_lt_exp_iff.mpr
      ((show 0 < t from ht).trans_le hr.1))).ne'
  have hpos (x : ℝ) (hx : x ∈ Ioo t b) : 0 < x := (show 0 < t from ht).trans hx.1
  have hcmp := weighted_integral_derivative_le (w' := w') (K := K) (H := H)
    (K' := K') (H' := H') htb.le hwt
    (fun x _ => (hdK x).continuousAt.continuousWithinAt)
    (fun x _ => (hdH x).continuousAt.continuousWithinAt)
    (fun x hx => hasDerivAt_tiltWeight (hpos x hx))
    (fun x _ => hdK x) (fun x _ => hdH x) (hw'.intervalIntegrable)
    (hcK'.intervalIntegrable _ _) (hcH'.intervalIntegrable _ _)
    (fun x hx => (tiltWeight_derivative_neg ha (hpos x hx)).le)
    (fun x hx => hle x ((show 0 < t from ht).le.trans hx.1)) (tiltWeight_pos hb).le
  have hFI : (∫ x in t..b, F x) = ∫ x in t..b, tiltWeight a x*K' x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le htb.le] at hx
    exact hF' x ((show 0 < t from ht).trans_le hx.1)
  have hGI : (∫ x in t..b, G x) = ∫ x in t..b, tiltWeight a x*H' x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le htb.le] at hx
    exact hG' x ((show 0 < t from ht).trans_le hx.1)
  rwa [hFI, hGI]

end Chord
