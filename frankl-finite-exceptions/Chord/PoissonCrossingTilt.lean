module

public import Chord.PoissonCrossing
public import Chord.PoissonTiltCutoff

@[expose] public section

/-! Factor the cutoff derivative into the exponential of the deficit
and the overshoot moment of the un-tilted crossing measure. -/

open MeasureTheory ProbabilityTheory Set
open scoped MeasureTheory ENNReal

namespace Chord

theorem hasDerivAt_poissonTiltCutoff_crossing {P ν : Measure ℝ} [IsProbabilityMeasure P]
    {c : ℝ} (hc : 0 ≤ c) (hν : Integrable (fun w : ℝ => w) ν)
    (hs : ∀ᵐ w ∂ν, w ∈ Ioc (0 : ℝ) 1) (hP : PoissonSum P c ν id) (b s : ℝ) :
    HasDerivAt (poissonTiltCutoff P b)
      (-(c*Real.exp (s*b-c*(∫ w, Real.exp (s*w)-1 ∂ν))*
        ∫ y, Real.exp (s*(y.2-b+y.1)) ∂poissonCrossing P ν b)) s := by
  let N := sizeWeighted ν
  let Q := P.tilted (fun x : ℝ => s*x)
  let Z := mgf id P s
  let A := poissonCrossingSet b
  let η := poissonTiltIntensity ν s
  let f (y : ℝ × ℝ) := Real.exp (s*(y.2-b+y.1))
  have hn := hs.mono fun _ h => h.1.le
  let := sizeWeighted_finite hn hν
  obtain ⟨hQ,_⟩ := poissonSum_tilted hc hν hs hP s
  let := hQ
  have hExp := poissonSum_exponential hc hν hs hP s
  have hZ : 0 < Z := mgf_pos hExp.1
  have hshift (w : ℝ) (hw : 0 ≤ w) :
      poissonTiltCutoff P b s-shiftedCutoff Q b w = (∫ x in Ioc (b-w) b, Real.exp (s*x) ∂P)/Z := by
    change Q.real (Iic b)-Q.real (Iic (b-w)) = _
    rw [← measureReal_sdiff (Iic_subset_Iic.mpr (sub_le_self b hw)) measurableSet_Iic,
      Iic_sdiff_Iic,measureReal_def,tilted_apply_eq_ofReal_integral' _ measurableSet_Ioc,integral_div]
    have hnn : 0 ≤ (∫ x in Ioc (b-w) b, Real.exp (s*x) ∂P)/Z :=
      div_nonneg (integral_nonneg (fun _ => (Real.exp_pos _).le)) hZ.le
    exact ENNReal.toReal_ofReal hnn
  have hI₁ : Integrable (fun w : ℝ => Real.exp (s*w)) N := by
    apply (integrable_const (Real.exp |s|)).mono_nonneg (by fun_prop)
      (ae_of_all _ fun _ => (Real.exp_pos _).le)
    have hsN : ∀ᵐ w ∂N, w ∈ Ioc (0 : ℝ) 1 :=
      (withDensity_absolutelyContinuous _ _).ae_le hs
    filter_upwards [hsN] with w hw
    apply Real.exp_le_exp.mpr
    exact (mul_le_mul_of_nonneg_right (le_abs_self s) hw.1.le).trans
      (by simpa using mul_le_mul_of_nonneg_left hw.2 (abs_nonneg s))
  have hI : Integrable (A.indicator f) (N.prod P) := by
    have he (y : ℝ × ℝ) : f y = Real.exp (-s*b)*(Real.exp (s*y.1)*Real.exp (s*y.2)) := by
      dsimp [f]
      rw [show s*(y.2-b+y.1) = -s*b+(s*y.1+s*y.2) by ring,Real.exp_add,Real.exp_add]
    have hi := (hI₁.mul_prod hExp.1).const_mul (Real.exp (-s*b))
    apply Integrable.indicator _ (measurableSet_poissonCrossingSet b)
    exact hi.congr (ae_of_all _ fun y => (he y).symm)
  have hF : (∫ y, f y ∂poissonCrossing P ν b) =
      Real.exp (-s*b)*(∫ w, Real.exp (s*w)*(∫ x in Ioc (b-w) b, Real.exp (s*x) ∂P) ∂N) := by
    rw [poissonCrossing,← integral_indicator (measurableSet_poissonCrossingSet b),integral_prod _ hI,
      ← integral_const_mul]
    apply integral_congr_ae
    refine ae_of_all _ fun w => ?_
    change (∫ x, A.indicator f (w,x) ∂P) = _
    have hEq : (fun x : ℝ => A.indicator f (w,x)) =
        (Ioc (b-w) b).indicator (fun x => Real.exp (-s*b)*Real.exp (s*w)*Real.exp (s*x)) := by
      funext x
      have hm : (w,x) ∈ A ↔ x ∈ Ioc (b-w) b := Iff.rfl
      by_cases hx : x ∈ Ioc (b-w) b
      · rw [indicator_of_mem (hm.mpr hx),indicator_of_mem hx]
        dsimp [f]
        rw [show s*(x-b+w) = (-s*b+s*w)+s*x by ring,Real.exp_add,Real.exp_add]
      · rw [indicator_of_notMem (fun h => hx (hm.mp h)),indicator_of_notMem hx]
    rw [hEq,integral_indicator measurableSet_Ioc,integral_const_mul,mul_assoc]
  have hR : (∫ w, w*(poissonTiltCutoff P b s-shiftedCutoff Q b w) ∂η) =
      Real.exp (s*b-c*(∫ w, Real.exp (s*w)-1 ∂ν))*
        ∫ y, f y ∂poissonCrossing P ν b := by
    rw [hF,poissonTiltIntensity_integral,sizeWeighted_integral ν hn,← mul_assoc,← Real.exp_add]
    have hZ' : Z = Real.exp (c*(∫ w, Real.exp (s*w)-1 ∂ν)) := hExp.2
    rw [show s*b-c*(∫ w, Real.exp (s*w)-1 ∂ν)+ -s*b =
      -(c*(∫ w, Real.exp (s*w)-1 ∂ν)) by ring,Real.exp_neg,← hZ',← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hn] with w hw
    rw [hshift w hw]
    ring
  have h := hasDerivAt_poissonTiltCutoff hc hν hs hP b s
  change HasDerivAt (poissonTiltCutoff P b)
    (-(c*∫ w, w*(poissonTiltCutoff P b s-shiftedCutoff Q b w) ∂η)) s at h
  rw [hR] at h
  simpa only [f,mul_assoc] using h

end Chord
