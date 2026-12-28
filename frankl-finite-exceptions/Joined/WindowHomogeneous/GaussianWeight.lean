module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Tactic

@[expose] public section

/-! The Gaussian identities of 16.3 for `B_s = exp(-(sV+s²/2)/σ²)` and
`W = √(2π)σ exp(V²/(2σ²))`. -/

namespace WindowHomogeneous

open MeasureTheory Real

noncomputable def tilt (a V s : ℝ) : ℝ := exp (-(s*V+s^2/2)/a)

/-- `W`, with `a = σ²`. -/
noncomputable def tiltMass (a V : ℝ) : ℝ := sqrt (2*π*a)*exp (V^2/(2*a))

theorem tilt_eq {a : ℝ} (ha : 0 < a) (V s : ℝ) :
    tilt a V s = exp (V^2/(2*a))*exp (-(1/(2*a))*(s+V)^2) := by
  unfold tilt
  rw [← exp_add]; congr 1; field_simp; ring

theorem integral_tilt {a : ℝ} (ha : 0 < a) (V : ℝ) : ∫ s, tilt a V s = tiltMass a V := by
  simp_rw [tilt_eq ha,integral_const_mul]
  rw [integral_add_right_eq_self (fun s => exp (-(1/(2*a))*s^2)) V,integral_gaussian]
  unfold tiltMass
  rw [mul_comm]; congr 2; field_simp

theorem integrable_tilt {a : ℝ} (ha : 0 < a) (V : ℝ) : Integrable (tilt a V) := by
  have h := (integrable_exp_neg_mul_sq (b := 1/(2*a)) (by positivity)).comp_add_right V
  exact (h.const_mul (exp (V^2/(2*a)))).congr (.of_forall fun s => (tilt_eq ha V s).symm)

theorem integrable_shift_mul_tilt {a : ℝ} (ha : 0 < a) (V : ℝ) :
    Integrable fun s => (s+V)*tilt a V s := by
  have h := (integrable_mul_exp_neg_mul_sq (b := 1/(2*a)) (by positivity)).comp_add_right V
  refine (h.const_mul (exp (V^2/(2*a)))).congr (.of_forall fun s => ?_)
  simp only [tilt_eq ha]; ring

/-- `∫(V+s)B_s ds = 0`, which removes the main term of `E[V₀(T-T_H)]`. -/
theorem integral_shift_mul_tilt {a : ℝ} (ha : 0 < a) (V : ℝ) :
    ∫ s, (s+V)*tilt a V s = 0 := by
  have h₁ : (∫ s, (s+V)*tilt a V s) =
      exp (V^2/(2*a))*∫ s, (s+V)*exp (-(1/(2*a))*(s+V)^2) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun s => by simp only [tilt_eq ha]; ring)
  rw [h₁,integral_add_right_eq_self (fun s => s*exp (-(1/(2*a))*s^2)) V]
  have h₂ : (∫ s : ℝ, s*exp (-(1/(2*a))*s^2)) = 0 := by
    have h := integral_neg_eq_self (fun s : ℝ => s*exp (-(1/(2*a))*s^2)) volume
    simp only [neg_mul,integral_neg,even_two.neg_pow] at h ⊢
    linarith
  rw [h₂,mul_zero]

/-- `∫2sB_s ds = -2VW`. -/
theorem integral_two_mul_tilt {a : ℝ} (ha : 0 < a) (V : ℝ) :
    ∫ s, 2*s*tilt a V s = -2*V*tiltMass a V := by
  have h : (fun s => 2*s*tilt a V s) =
      fun s => 2*((s+V)*tilt a V s)-2*V*tilt a V s := by funext s; ring
  rw [h,integral_sub ((integrable_shift_mul_tilt ha V).const_mul 2)
    ((integrable_tilt ha V).const_mul (2*V)),integral_const_mul,integral_const_mul,
    integral_shift_mul_tilt ha,integral_tilt ha]
  ring

/-- `W ≥ √(2π)σ`. -/
theorem le_tiltMass {a : ℝ} (ha : 0 < a) (V : ℝ) : sqrt (2*π*a) ≤ tiltMass a V :=
  le_mul_of_one_le_right (sqrt_nonneg _) (one_le_exp (by positivity))

/-- `W ≤ √(2π)σ(1+2V²)` for `|V| ≤ 1` and `σ² ≥ 1/2`. -/
theorem tiltMass_le {a V : ℝ} (ha : 1/2 ≤ a) (hV : |V| ≤ 1) :
    tiltMass a V ≤ sqrt (2*π*a)*(1+2*V^2) := by
  have hV₂ : V^2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg V]
  refine mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg _)
  have h₁ : V^2/(2*a) ≤ V^2 := div_le_self (sq_nonneg _) (by linarith)
  refine (exp_le_exp.mpr h₁).trans ?_
  have h₂ := Real.abs_exp_sub_one_sub_id_le (x := V^2) (by rwa [abs_of_nonneg (sq_nonneg _)])
  have h₃ := (abs_le.mp h₂).2
  nlinarith [sq_nonneg V]

end WindowHomogeneous
