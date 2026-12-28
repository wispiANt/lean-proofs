module

public import Chord.PoissonExponential
public import Mathlib.MeasureTheory.Measure.Tilted

@[expose] public section

/-! Exponential tilting of a Poisson sum is realized by tilting the
intensity pointwise, even at an infinite intensity. -/

open MeasureTheory Set
open scoped ENNReal

namespace Chord

noncomputable def poissonTiltIntensity (ν : Measure ℝ) (s : ℝ) : Measure ℝ :=
  ν.withDensity (fun w => ENNReal.ofReal (Real.exp (s*w)))

theorem poissonTiltIntensity_integral (ν : Measure ℝ) (s : ℝ) (f : ℝ → ℝ) :
    (∫ w, f w ∂poissonTiltIntensity ν s) = ∫ w, Real.exp (s*w)*f w ∂ν := by
  rw [poissonTiltIntensity,integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le,smul_eq_mul]

theorem poissonTiltIntensity_integrable {ν : Measure ℝ} (hν : Integrable (fun w : ℝ => w) ν)
    (hS : ∀ᵐ w ∂ν, w ∈ Ioc (0 : ℝ) 1) (s : ℝ) :
    Integrable (fun w : ℝ => w) (poissonTiltIntensity ν s) := by
  rw [poissonTiltIntensity,integrable_withDensity_iff_integrable_smul₀' (by fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le,smul_eq_mul]
  apply (hν.const_mul (Real.exp |s|)).mono_nonneg (by fun_prop)
  · exact hS.mono fun _ h => mul_nonneg (Real.exp_pos _).le h.1.le
  · filter_upwards [hS] with w hw
    have h : s*w ≤ |s| :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) hw.1.le).trans
        (by simpa using mul_le_mul_of_nonneg_left hw.2 (abs_nonneg s))
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h) hw.1.le

theorem poissonSum_tilted {P ν : Measure ℝ} [IsProbabilityMeasure P] {c : ℝ}
    (hc : 0 ≤ c) (hν : Integrable (fun w : ℝ => w) ν)
    (hS : ∀ᵐ w ∂ν, w ∈ Ioc (0 : ℝ) 1) (hP : PoissonSum P c ν id) (s : ℝ) :
    IsProbabilityMeasure (P.tilted (fun x : ℝ => s*x)) ∧
      PoissonSum (P.tilted (fun x : ℝ => s*x)) c (poissonTiltIntensity ν s) id := by
  have hE := poissonSum_exponential hc hν hS hP s
  refine ⟨isProbabilityMeasure_tilted hE.1,measurable_id,
    (tilted_absolutelyContinuous P _).ae_le hP.2.1,fun t _ => ?_⟩
  change (∫ x, Real.exp (-t*x) ∂P.tilted (fun x : ℝ => s*x)) = _
  rw [integral_exp_tilted]
  have he : (fun x : ℝ => Real.exp (((fun y => s*y)+(fun y => -t*y)) x)) =
      fun x => Real.exp ((s-t)*x) := by funext x; congr 1; simp only [Pi.add_apply]; ring
  rw [he,(poissonSum_exponential hc hν hS hP (s-t)).2,hE.2,← Real.exp_sub]
  have hl := exp_linear_defect_integrable hν (hS.mono fun _ h => ⟨h.1.le,h.2⟩) (s-t)
  have hr := exp_linear_defect_integrable hν (hS.mono fun _ h => ⟨h.1.le,h.2⟩) s
  change Real.exp (c*(∫ w, Real.exp ((s-t)*w)-1 ∂ν)-c*(∫ w, Real.exp (s*w)-1 ∂ν)) =
    Real.exp (c*∫ w, Real.exp (-t*w)-1 ∂poissonTiltIntensity ν s)
  rw [poissonTiltIntensity_integral,← mul_sub,← integral_sub hl hr]
  congr 2
  apply integral_congr_ae
  apply ae_of_all
  intro w
  dsimp only
  rw [show (s-t)*w = s*w+(-t)*w by ring,Real.exp_add]
  ring

end Chord
