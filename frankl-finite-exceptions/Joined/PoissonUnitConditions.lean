module

public import Joined.PoissonTiltActual

@[expose] public section

/-! The integration by parts conditions for the reference law. -/

open Set MeasureTheory
open scoped ENNReal
noncomputable section

namespace Diffuse

private theorem poisson_unit_reference_exponent (V : ℝ) (hV : 0 ≤ V) (x : ℝ) :
    poissonExponent (ENNReal.ofReal V • Measure.dirac (1:ℝ)) x = positiveUnitExponent V x := by
  rw [poissonExponent,integral_smul_measure,ENNReal.toReal_ofReal hV,smul_eq_mul,integral_dirac]
  simp only [mul_one,positiveUnitExponent]
  rw [← mul_left_comm,exp_remainder_integral]

theorem poisson_tilt_unit_conditions (V d : ℝ) (hV : 0 ≤ V) (hd : 0 < d ∧ d < 1) :
    TiltIntegralConditions 1 d
      (fun y => 1-Real.exp (-positiveUnitExponent V y)) (positiveUnitTiltDeriv V) ∧
    TiltIntegralConditions (-1) d
      (fun y => 1-Real.exp (-negativeUnitExponent V y)) (negativeUnitTiltDeriv V) := by
  let κ : Measure ℝ := ENNReal.ofReal V • Measure.dirac 1
  have hκ : κ (Icc (-1:ℝ) 1)ᶜ = 0 := by
    rw [show κ = ENNReal.ofReal V • Measure.dirac 1 from rfl,smul_apply,
      Measure.dirac_apply' _ measurableSet_Icc.compl]
    norm_num
  letI : IsFiniteMeasure κ := ⟨by
    rw [show κ = ENNReal.ofReal V • Measure.dirac 1 from rfl,smul_apply,measure_univ,smul_eq_mul,mul_one]
    finiteness⟩
  have hPos : (fun y => poissonExponent κ (1*y)) = positiveUnitExponent V := by
    funext y
    rw [one_mul]
    exact poisson_unit_reference_exponent V hV y
  have hNeg : (fun y => poissonExponent κ (-1*y)) = negativeUnitExponent V := by
    funext y
    rw [neg_one_mul,poisson_unit_reference_exponent V hV]
    unfold positiveUnitExponent negativeUnitExponent
    ring
  have hPos' (y : ℝ) : deriv (positiveUnitExponent V) y = V*(Real.exp y-1) := by
    have h := (((hasDerivAt_id y).exp.sub_const 1).sub (hasDerivAt_id y)).const_mul V
    unfold positiveUnitExponent
    simpa only [id_eq,mul_one,Pi.sub_apply] using h.deriv
  have hNeg' (y : ℝ) : deriv (negativeUnitExponent V) y = V*(1-Real.exp (-y)) := by
    have h := (((hasDerivAt_id y).neg.exp.sub_const 1).add (hasDerivAt_id y)).const_mul V
    convert h.deriv using 1
    · rfl
    · simp only [id_eq,Pi.neg_apply,mul_neg,mul_one]
      ring
  have hp := poisson_tilt_actual_conditions κ hκ 1 d hd
  have hn := poisson_tilt_actual_conditions κ hκ (-1) d hd
  unfold tiltPrimitive at hp hn
  simp only [← Function.comp_def] at hp hn
  have hp' : (fun y => 1-Real.exp (-poissonExponent κ (1*y))) =
      (fun y => 1-Real.exp (-positiveUnitExponent V y)) := by
    funext y; exact congrArg (fun x => 1-Real.exp (-x)) (congrFun hPos y)
  have hn' : (fun y => 1-Real.exp (-poissonExponent κ ((-1)*y))) =
      (fun y => 1-Real.exp (-negativeUnitExponent V y)) := by
    funext y; exact congrArg (fun x => 1-Real.exp (-x)) (congrFun hNeg y)
  have hpD : (fun y => Real.exp (-poissonExponent κ (1*y)) *
      deriv (fun t => poissonExponent κ (1*t)) y) = positiveUnitTiltDeriv V := by
    funext y
    change Real.exp (-(fun t => poissonExponent κ (1*t)) y) *
      deriv (fun t => poissonExponent κ (1*t)) y = _
    rw [hPos,hPos',positiveUnitTiltDeriv,mul_comm]
  have hnD : (fun y => Real.exp (-poissonExponent κ ((-1)*y)) *
      deriv (fun t => poissonExponent κ ((-1)*t)) y) = negativeUnitTiltDeriv V := by
    funext y
    change Real.exp (-(fun t => poissonExponent κ ((-1)*t)) y) *
      deriv (fun t => poissonExponent κ ((-1)*t)) y = _
    rw [hNeg,hNeg',negativeUnitTiltDeriv,mul_comm]
  exact ⟨hp'.symm ▸ hpD.symm ▸ hp,hn'.symm ▸ hnD.symm ▸ hn⟩

end Diffuse
