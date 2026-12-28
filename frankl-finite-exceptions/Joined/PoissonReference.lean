module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Joined.PoissonGamma

@[expose] public section

/-! The unit-jump substitutions used in Step 5 of the Poisson comparison. -/

open Set MeasureTheory Function

noncomputable section

namespace Diffuse

def positiveTiltWeight (d y : ℝ) : ℝ := Real.exp (-d * y) / (1 - Real.exp (-y))

def negativeTiltWeight (d y : ℝ) : ℝ := Real.exp (d * y) / (Real.exp y - 1)

def positiveUnitExponent (V y : ℝ) : ℝ := V * (Real.exp y - 1 - y)

def negativeUnitExponent (V y : ℝ) : ℝ := V * (Real.exp (-y) - 1 + y)

def positiveUnitTiltDeriv (V y : ℝ) : ℝ :=
  V * (Real.exp y - 1) * Real.exp (-positiveUnitExponent V y)

def negativeUnitTiltDeriv (V y : ℝ) : ℝ :=
  V * (1 - Real.exp (-y)) * Real.exp (-negativeUnitExponent V y)

private theorem positiveUnitChange_range {V : ℝ} (hV : 0 < V) :
    (fun y : ℝ => V * (Real.exp y - 1)) '' Ioi 0 = Ioi 0 := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact mul_pos hV (sub_pos.mpr (Real.one_lt_exp_iff.mpr hy))
  · intro hx
    have hx₀ : 0 < x := hx
    have h₁ : 1 < 1 + x / V := by linarith [div_pos hx₀ hV]
    refine ⟨Real.log (1 + x / V), Real.log_pos h₁, ?_⟩
    dsimp only
    rw [Real.exp_log (by positivity)]
    field_simp
    ring

private theorem negativeUnitChange_range {V : ℝ} (hV : 0 < V) :
    (fun y : ℝ => V * (1 - Real.exp (-y))) '' Ioi 0 = Ioo 0 V := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hy₀ : 0 < y := hy
    exact ⟨mul_pos hV (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hy₀))),
      mul_lt_of_lt_one_right hV (by linarith [Real.exp_pos (-y)])⟩
  · intro hx
    have h₂ : 0 < 1 - x / V := sub_pos.mpr ((div_lt_one hV).mpr hx.2)
    have h₃ : 1 - x / V < 1 := by linarith [div_pos hx.1 hV]
    refine ⟨-Real.log (1 - x / V), neg_pos.mpr (Real.log_neg h₂ h₃), ?_⟩
    dsimp only
    rw [neg_neg, Real.exp_log h₂]
    field_simp
    ring

/-- Substitution (z=V(e^y-1)) in the upper comparison integral. -/
theorem poisson_unit_tilt_upper (V d : ℝ) (hV : 0 < V) :
    (∫ y in Ioi (0 : ℝ), positiveTiltWeight d y * positiveUnitTiltDeriv V y) =
      ∫ z in Ioi (0 : ℝ), (1 + z / V) ^ (V - d) * Real.exp (-z) := by
  let F (y : ℝ) := V * (Real.exp y - 1)
  let f (z : ℝ) := (1 + z / V) ^ (V - d) * Real.exp (-z)
  have hD (y : ℝ) : HasDerivAt F (V * Real.exp y) y :=
    ((Real.hasDerivAt_exp y).sub_const 1).const_mul V
  have hI : Injective F := by
    intro x y h
    apply Real.exp_injective
    have he : Real.exp x - 1 = Real.exp y - 1 := mul_left_cancel₀ hV.ne' h
    linarith
  have h := integral_image_eq_integral_abs_deriv_smul (s := Ioi (0 : ℝ))
    (f := F) measurableSet_Ioi (fun y _ => (hD y).hasDerivWithinAt) hI.injOn f
  rw [positiveUnitChange_range hV] at h
  change _ = ∫ z in Ioi (0 : ℝ), f z
  rw [h]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  have hy₀ : (0 : ℝ) < y := hy
  have he : 0 < Real.exp y := Real.exp_pos _
  have hdiff : 0 < Real.exp y - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hy₀)
  rw [abs_of_pos (mul_pos hV he), smul_eq_mul]
  have hbase : 1 + F y / V = Real.exp y := by dsimp [F]; field_simp; ring
  simp only [f, hbase, Real.rpow_def_of_pos he, Real.log_exp, positiveTiltWeight,
    positiveUnitTiltDeriv, positiveUnitExponent]
  have hf : 1 - Real.exp (-y) = (Real.exp y - 1) / Real.exp y := by
    rw [Real.exp_neg]; field_simp
  rw [hf]
  rw [show Real.exp (-d * y) / ((Real.exp y - 1) / Real.exp y) *
       (V * (Real.exp y - 1) * Real.exp (-(V * (Real.exp y - 1 - y)))) =
       V * Real.exp y * (Real.exp (-d * y) * Real.exp (-(V * (Real.exp y - 1 - y)))) by
       field_simp [hdiff.ne']]
  rw [← Real.exp_add, ← Real.exp_add]
  congr 2
  dsimp [F]
  ring

/-- Substitution (z=V(1-e^{-y})) in the lower comparison integral. -/
theorem poisson_unit_tilt_lower (V d : ℝ) (hV : 0 < V) :
    (∫ y in Ioi (0 : ℝ), negativeTiltWeight d y * negativeUnitTiltDeriv V y) =
      ∫ z in Ioo (0 : ℝ) V, (1 - z / V) ^ (V - d) * Real.exp z := by
  let F (y : ℝ) := V * (1 - Real.exp (-y))
  let f (z : ℝ) := (1 - z / V) ^ (V - d) * Real.exp z
  have hD (y : ℝ) : HasDerivAt F (V * Real.exp (-y)) y := by
    simpa only [F, id_eq, Pi.neg_apply, mul_one, mul_neg, neg_neg] using
      (((hasDerivAt_id y).neg.exp).const_sub 1).const_mul V
  have hI : Injective F := by
    intro x y h
    apply neg_injective
    have he : 1 - Real.exp (-x) = 1 - Real.exp (-y) := mul_left_cancel₀ hV.ne' h
    exact Real.exp_injective (by linarith)
  have h := integral_image_eq_integral_abs_deriv_smul (s := Ioi (0 : ℝ))
    (f := F) measurableSet_Ioi (fun y _ => (hD y).hasDerivWithinAt) hI.injOn f
  rw [negativeUnitChange_range hV] at h
  change _ = ∫ z in Ioo (0 : ℝ) V, f z
  rw [h]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  have hy₀ : (0 : ℝ) < y := hy
  have he : 0 < Real.exp (-y) := Real.exp_pos _
  have hdiff : 0 < Real.exp y - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hy₀)
  rw [abs_of_pos (mul_pos hV he), smul_eq_mul]
  have hbase : 1 - F y / V = Real.exp (-y) := by dsimp [F]; field_simp; ring
  simp only [f, hbase, Real.rpow_def_of_pos he, Real.log_exp, negativeTiltWeight,
    negativeUnitTiltDeriv, negativeUnitExponent]
  have hf : 1 - Real.exp (-y) = (Real.exp y - 1) / Real.exp y := by
    rw [Real.exp_neg]; field_simp
  rw [show Real.exp (d * y) / (Real.exp y - 1) *
       (V * (1 - Real.exp (-y)) * Real.exp (-(V * (Real.exp (-y) - 1 + y)))) =
       V * Real.exp (-y) * (Real.exp (d * y) * Real.exp (-(V * (Real.exp (-y) - 1 + y)))) by
       rw [hf, Real.exp_neg, Real.exp_neg]; field_simp [hdiff.ne']]
  rw [← Real.exp_add, ← Real.exp_add]
  congr 2
  dsimp [F]
  ring

end Diffuse
