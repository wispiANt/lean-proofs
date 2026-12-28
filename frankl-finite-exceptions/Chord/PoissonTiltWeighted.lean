module

public import Chord.PoissonTiltPrimitive
public import Chord.PoissonTiltJIntegrable
public import Chord.TiltIntegralOrigin

@[expose] public section

/-! Compare the weighted exponent primitives on either half-line. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped MeasureTheory

namespace Chord

noncomputable def poissonCrossingMGF (P ν : Measure ℝ) (b s : ℝ) : ℝ :=
  ∫ y, Real.exp (s*(y.2-b+y.1)) ∂poissonCrossing P ν b

theorem continuous_poissonCrossingMGF {P ν : Measure ℝ} [IsProbabilityMeasure P]
    (hν : Integrable (fun w : ℝ => w) ν) (hs : ∀ᵐ w ∂ν, w ∈ Ioc (0 : ℝ) 1) (b : ℝ) :
    Continuous (poissonCrossingMGF P ν b) := by
  let M := poissonCrossing P ν b
  let U (y : ℝ × ℝ) := y.2-b+y.1
  let := poissonCrossing_finite (P := P) hν (hs.mono fun _ h => h.1.le) b
  have hU : Measurable U := by dsimp [U]; fun_prop
  have hB : ∀ᵐ y ∂M, |U y| ≤ 1 := by
    filter_upwards [poissonCrossing_overshoot_bounds (P := P) hs b] with y hy
    exact (abs_of_pos hy.1).trans_le (hy.2.1.trans hy.2.2)
  exact continuous_iff_continuousAt.mpr fun s =>
    (hasDerivAt_mgf_of_ae_bounded hU.aemeasurable hB s).continuousAt

noncomputable def poissonAuxiliaryIntegrand (P ν : Measure ℝ) (b L δ s : ℝ) : ℝ :=
  Real.exp (-δ*s-poissonTiltPrimitive P ν b L s)*poissonCrossingMGF P ν b s/L

theorem continuous_poissonAuxiliaryIntegrand {P ν : Measure ℝ} [IsProbabilityMeasure P]
    (hν : Integrable (fun w : ℝ => w) ν) (hs : ∀ᵐ w ∂ν, w ∈ Ioc (0 : ℝ) 1) (b L δ : ℝ) :
    Continuous (poissonAuxiliaryIntegrand P ν b L δ) := by
  have hk : Continuous (poissonTiltPrimitive P ν b L) :=
    continuous_iff_continuousAt.mpr fun s => (hasDerivAt_poissonTiltPrimitive hν hs b L s).continuousAt
  unfold poissonAuxiliaryIntegrand
  exact ((Real.continuous_exp.comp ((continuous_const.mul continuous_id).sub hk)).mul
    (continuous_poissonCrossingMGF hν hs b)).div_const L

set_option maxHeartbeats 320000 in
theorem poissonAuxiliaryIntegrand_comparisons {P ν : Measure ℝ} [IsProbabilityMeasure P]
    (hν : Integrable (fun w : ℝ => w) ν) (hs : ∀ᵐ w ∂ν, w ∈ Ioc (0 : ℝ) 1) {b L δ : ℝ}
    (hL : 0 < L) (hcontact : ∀ᵐ w ∂ν, shiftedCutoff P b w = P.real (Iic b)-L*w)
    (hn : ¬ ∀ᵐ w ∂ν, w = 1) (hδ₀ : 0 ≤ δ) :
    let H := poissonAuxiliaryIntegrand P ν b L δ
    let G := poissonJIntegrand δ (∫ w, w^2 ∂ν)
    (∀ s > 0, (∫ t in 0..s, H t) ≤ ∫ t in 0..s, G t) ∧
    (δ ≤ 1 → ∀ s > 0, (∫ t in 0..s, G (-t)) ≤ ∫ t in 0..s, H (-t)) := by
  intro H G
  let K := poissonTiltPrimitive P ν b L
  let U := poissonBenchmarkExponent ν
  let C := poissonCrossingMGF P ν b
  let V := ∫ w, w^2 ∂ν
  let D (F : ℝ → ℝ) (t : ℝ) := 1-Real.exp (-F t)
  let k (t : ℝ) := poissonPrimitiveDeriv P ν b L t*Real.exp (-K t)
  let u (t : ℝ) := V*(Real.exp t-1)*Real.exp (-U t)
  have hK (t : ℝ) := hasDerivAt_poissonTiltPrimitive (P := P) hν hs b L t
  have hU (t : ℝ) := hasDerivAt_poissonBenchmarkExponent ν t
  have hk (t : ℝ) : HasDerivAt (D K) (k t) t := by
    have hd : HasDerivAt (fun s => Real.exp (-K s))
        (Real.exp (-K t) * (-poissonPrimitiveDeriv P ν b L t)) t := (hK t).neg.exp
    simpa only [D,k,mul_neg,neg_mul,neg_neg,mul_comm] using hd.const_sub 1
  have hu (t : ℝ) : HasDerivAt (D U) (u t) t := by
    have hd : HasDerivAt (fun s => Real.exp (-U s))
        (Real.exp (-U t) * (-(V*(Real.exp t-1)))) t := (hU t).neg.exp
    simpa only [D,u,mul_neg,neg_neg,mul_comm] using hd.const_sub 1
  have hkc : Continuous k := by
    exact (continuous_poissonPrimitiveDeriv hν hs b L).mul
      (Real.continuous_exp.comp (continuous_iff_continuousAt.mpr (fun t => (hK t).continuousAt)).neg)
  have huc : Continuous u := by
    exact (continuous_const.mul (Real.continuous_exp.sub continuous_const)).mul
      (Real.continuous_exp.comp (continuous_iff_continuousAt.mpr (fun t => (hU t).continuousAt)).neg)
  have hGc := continuous_poissonJIntegrand δ V
  have hHc := continuous_poissonAuxiliaryIntegrand (P := P) hν hs b L δ
  have hzero : D K 0 = D U 0 := by simp [D,K,U,poissonTiltPrimitive,poissonBenchmarkExponent]
  have hkzero : k 0 = 0 := by simp [k,poissonPrimitiveDeriv]
  have huzero : u 0 = 0 := by simp [u]
  have hcomp := poissonTiltPrimitive_compare hν hs hL hcontact hn
  have hresp {x y : ℝ} (h : x ≤ y) : 1-Real.exp (-x) ≤ 1-Real.exp (-y) :=
    sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg h)) 1
  have hDK (t : ℝ) (ht : 0 ≤ t) : D K t ≤ D U t := by
    rcases ht.eq_or_lt with rfl | ht'
    · exact hzero.le
    · exact hresp (hcomp.1 t ht').2
  have hDU (t : ℝ) (ht : 0 ≤ t) : D U (-t) ≤ D K (-t) := by
    rcases ht.eq_or_lt with rfl | ht'
    · simpa only [neg_zero] using hzero.ge
    · exact hresp (hcomp.2 (-t) (neg_lt_zero.mpr ht')).2
  have hkWeight (t : ℝ) (ht : 0 < t) : H t = tiltWeight (1-δ) t*k t := by
    rw [tiltWeight_positive_side ht]
    have hnon : 1-Real.exp (-t) ≠ 0 :=
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))).ne'
    change Real.exp (-δ*t-K t)*C t/L = Real.exp (-δ*t)/(1-Real.exp (-t)) *
      (((1-Real.exp (-t))*C t/L)*Real.exp (-K t))
    rw [show -δ*t-K t = -δ*t+(-K t) by ring, Real.exp_add]
    field_simp [hnon,hL.ne']
  have huWeight (t : ℝ) (ht : 0 < t) : G t = tiltWeight (1-δ) t*u t := by
    have hnon : Real.exp t-1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)).ne'
    change V*Real.exp ((1-δ)*t-U t) =
      Real.exp ((1-δ)*t)/(Real.exp t-1)*(V*(Real.exp t-1)*Real.exp (-U t))
    rw [show (1-δ)*t-U t = (1-δ)*t+(-U t) by ring, Real.exp_add]
    field_simp [hnon]
  constructor
  · intro s h
    exact weighted_integral_derivative_le_from_zero (by linarith only [hδ₀]) h hk hu hkc huc
      hzero (hkzero.trans huzero.symm) hDK hHc hGc hkWeight huWeight
  · intro hδ₁ s h
    have hk' (t : ℝ) : HasDerivAt (fun x => D K (-x)) (-k (-t)) t := by
      have hr := (hk (-t)).comp t (hasDerivAt_id t).neg
      simpa only [Function.comp_def,id_eq,mul_neg,mul_one] using hr
    have hu' (t : ℝ) : HasDerivAt (fun x => D U (-x)) (-u (-t)) t := by
      have hr := (hu (-t)).comp t (hasDerivAt_id t).neg
      simpa only [Function.comp_def,id_eq,mul_neg,mul_one] using hr
    have hkw (t : ℝ) (ht : 0 < t) : H (-t) = tiltWeight δ t*(-k (-t)) := by
      unfold tiltWeight
      have hnon : Real.exp t-1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)).ne'
      change Real.exp (-δ*(-t)-K (-t))*C (-t)/L =
        Real.exp (δ*t)/(Real.exp t-1)*(-(((1-Real.exp (-(-t)))*C (-t)/L)*Real.exp (-K (-t))))
      rw [show -δ*(-t)-K (-t) = δ*t+(-K (-t)) by ring, Real.exp_add, neg_neg]
      field_simp [hnon,hL.ne']
      ring
    have huw (t : ℝ) (ht : 0 < t) : G (-t) = tiltWeight δ t*(-u (-t)) := by
      have hnon : Real.exp t-1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr ht)).ne'
      change V*Real.exp ((1-δ)*(-t)-U (-t)) =
        Real.exp (δ*t)/(Real.exp t-1)*(-(V*(Real.exp (-t)-1)*Real.exp (-U (-t))))
      rw [show (1-δ)*(-t)-U (-t) = (δ*t-t)+(-U (-t)) by ring, Real.exp_add,
        Real.exp_sub (δ*t) t, Real.exp_neg t]
      field_simp [hnon,(Real.exp_pos t).ne']
      ring
    exact weighted_integral_derivative_le_from_zero hδ₁ h hu' hk'
      (huc.comp continuous_neg).neg (hkc.comp continuous_neg).neg
      (by simpa using hzero.symm) (by simp [hkzero,huzero]) hDU
      (hGc.comp continuous_neg) (hHc.comp continuous_neg) huw hkw

end Chord
