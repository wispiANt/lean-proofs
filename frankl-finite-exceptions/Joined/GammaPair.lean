module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Joined.GammaBranches
public import Joined.GammaSign

@[expose] public section

/-! Pull the two sides of the gamma integral onto a common positive axis. -/

open Set Filter MeasureTheory
open scoped Topology

noncomputable section

namespace Diffuse

def gammaBefore (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  (gammaN₂ x / (Real.exp x - 1) ^ 2) * g (gammaLower x)

def gammaAfter (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  (Real.exp x * gammaN₁ x / (Real.exp x - 1) ^ 2) * g (gammaUpper x)

theorem gammaBefore_integral (g : ℝ → ℝ) :
    (∫ x in Ioo 0 1, g x) = ∫ x in Ioi 0, gammaBefore g x := by
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun x hx => (gammaLower_hasDeriv hx).hasDerivWithinAt)
    (gammaLower_strictAnti.injOn.mono Ioi_subset_Ici_self) g
  rw [gammaLower_image] at h
  rw [h]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  have h1 : 0 ≤ gammaN₂ x / (Real.exp x - 1) ^ 2 :=
    div_nonneg (gammaN₂_pos (mem_Ioi.mp hx).ne').le (sq_nonneg _)
  dsimp only
  rw [neg_div, abs_neg, abs_of_nonneg h1, smul_eq_mul, gammaBefore]

theorem gammaAfter_integral (g : ℝ → ℝ) :
    (∫ x in Ioi 1, g x) = ∫ x in Ioi 0, gammaAfter g x := by
  have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun x hx => (gammaUpper_hasDeriv hx).hasDerivWithinAt)
    (gammaUpper_strictMono.injOn.mono Ioi_subset_Ici_self) g
  rw [gammaUpper_image] at h
  rw [h]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  have h1 : 0 ≤ Real.exp x * gammaN₁ x / (Real.exp x - 1) ^ 2 :=
    div_nonneg (mul_nonneg (Real.exp_nonneg x) (gammaN₁_pos (mem_Ioi.mp hx).ne').le) (sq_nonneg _)
  dsimp only
  rw [abs_of_nonneg h1, smul_eq_mul, gammaAfter]

theorem gammaBefore_integrable {g : ℝ → ℝ} (hg : IntegrableOn g (Ioo 0 1)) :
    IntegrableOn (gammaBefore g) (Ioi 0) := by
  have h := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun x hx => (gammaLower_hasDeriv hx).hasDerivWithinAt)
    (gammaLower_strictAnti.injOn.mono Ioi_subset_Ici_self) g
  rw [gammaLower_image] at h
  apply (h.mp hg).congr_fun _ measurableSet_Ioi
  intro x hx
  have h1 : 0 ≤ gammaN₂ x / (Real.exp x - 1) ^ 2 :=
    div_nonneg (gammaN₂_pos (mem_Ioi.mp hx).ne').le (sq_nonneg _)
  dsimp only
  rw [neg_div, abs_neg, abs_of_nonneg h1, smul_eq_mul, gammaBefore]

theorem gammaAfter_integrable {g : ℝ → ℝ} (hg : IntegrableOn g (Ioi 1)) :
    IntegrableOn (gammaAfter g) (Ioi 0) := by
  have h := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun x hx => (gammaUpper_hasDeriv hx).hasDerivWithinAt)
    (gammaUpper_strictMono.injOn.mono Ioi_subset_Ici_self) g
  rw [gammaUpper_image] at h
  apply (h.mp hg).congr_fun _ measurableSet_Ioi
  intro x hx
  have h1 : 0 ≤ Real.exp x * gammaN₁ x / (Real.exp x - 1) ^ 2 :=
    div_nonneg (mul_nonneg (Real.exp_nonneg x) (gammaN₁_pos (mem_Ioi.mp hx).ne').le) (sq_nonneg _)
  dsimp only
  rw [abs_of_nonneg h1, smul_eq_mul, gammaAfter]

def gammaBase (b x : ℝ) : ℝ := Real.exp (-b * x)

def gammaDifference (b x : ℝ) : ℝ :=
  gammaAfter (gammaBase b) x - gammaBefore (gammaBase b) x

theorem gammaDifference_continuous (b : ℝ) : ContinuousOn (gammaDifference b) (Ioi 0) := by
  intro x hx
  have hden : Real.exp x - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)).ne'
  have h1 := (gammaN₁_deriv x).continuousAt
  have h2 := (gammaN₂_deriv x).continuousAt
  have hL := (gammaLower_hasDeriv hx).continuousAt
  have hU := (gammaUpper_hasDeriv hx).continuousAt
  have hD : ContinuousAt (fun x : ℝ => (Real.exp x - 1) ^ 2) x := by fun_prop
  unfold gammaDifference gammaAfter gammaBefore gammaBase
  exact (((Real.continuous_exp.continuousAt.mul h1).div hD (pow_ne_zero _ hden)).mul
    (Real.continuous_exp.continuousAt.comp (hU.const_mul (-b)))).sub
    ((h2.div hD (pow_ne_zero _ hden)).mul (Real.continuous_exp.continuousAt.comp (hL.const_mul (-b))))
    |>.continuousWithinAt

theorem gammaDifference_integrable (b : ℝ) (hb : 0 < b) :
    IntegrableOn (gammaDifference b) (Ioi 0) := by
  have h := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hb) 0
  exact (gammaAfter_integrable (h.mono_set (Ioi_subset_Ioi zero_le_one))).sub
    (gammaBefore_integrable (h.mono_set Ioo_subset_Ioi_self))

theorem gammaDifference_eq (b : ℝ) {x : ℝ} (hx : 0 < x) :
    gammaDifference b x = gammaBefore (gammaBase b) x * (Real.exp (gammaLogRatio b x) - 1) := by
  have h1 := gammaN₁_pos hx.ne'
  have h2 := gammaN₂_pos hx.ne'
  have hden : Real.exp x - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)).ne'
  unfold gammaDifference gammaBefore gammaAfter gammaBase gammaLogRatio
  rw [Real.exp_sub, Real.exp_add, Real.exp_log h1, Real.exp_log h2]
  rw [gammaUpper, show -b * (gammaLower x + x) = -b * gammaLower x + (-b * x) by ring,
      Real.exp_add, show (1 - b) * x = x + (-b * x) by ring, Real.exp_add]
  field_simp [h2.ne', hden]

theorem gammaDifference_sign (b : ℝ) {x : ℝ} (hx : 0 < x) :
    (0 < gammaDifference b x ↔ 0 < gammaLogRatio b x) ∧
    (gammaDifference b x < 0 ↔ gammaLogRatio b x < 0) := by
  have h : 0 < gammaBefore (gammaBase b) x := by
    unfold gammaBefore gammaBase
    exact mul_pos (div_pos (gammaN₂_pos hx.ne') (sq_pos_of_pos
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)))) (Real.exp_pos _)
  rw [gammaDifference_eq b hx]
  constructor
  · rw [mul_pos_iff_of_pos_left h, sub_pos, Real.one_lt_exp_iff]
  · constructor
    · intro hh
      exact Real.exp_lt_one_iff.mp (sub_neg.mp (neg_of_mul_neg_right hh h.le))
    · intro hh
      exact mul_neg_of_pos_of_neg h (sub_neg.mpr (Real.exp_lt_one_iff.mpr hh))

theorem gammaDifference_integral_zero :
    (∫ x in Ioi 0, gammaDifference (Real.log 2) x) = 0 := by
  let b := Real.log 2
  have hb : 0 < b := Real.log_pos (by norm_num)
  have hi : IntegrableOn (gammaBase b) (Ioi 0) := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hb) 0
  change (∫ x in Ioi 0, (gammaAfter (gammaBase b) x - gammaBefore (gammaBase b) x)) = 0
  rw [integral_sub (gammaAfter_integrable (hi.mono_set (Ioi_subset_Ioi zero_le_one)))
    (gammaBefore_integrable (hi.mono_set Ioo_subset_Ioi_self)),
    ← gammaAfter_integral, ← gammaBefore_integral, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_Ioi_sub_Ioi hi zero_le_one]
  change (∫ x in Ioi (1 : ℝ), Real.exp (-b * x)) -
    ((∫ x in Ioi (0 : ℝ), Real.exp (-b * x)) - ∫ x in Ioi (1 : ℝ), Real.exp (-b * x)) = 0
  rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hb) 0,
    integral_exp_mul_Ioi (neg_lt_zero.mpr hb) 1, mul_zero, mul_one, Real.exp_zero,
    Real.exp_neg, show Real.exp b = 2 by exact Real.exp_log (by norm_num)]
  ring

end Diffuse
