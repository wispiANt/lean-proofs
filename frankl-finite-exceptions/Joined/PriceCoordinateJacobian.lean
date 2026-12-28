module

import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Joined.PriceSphere

@[expose] public section

/-! The coordinate change from a Gaussian coordinate to a direction cosine. -/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section

namespace Diffuse

def priceDirectionCosine (r z : ℝ) : ℝ :=
  z / Real.sqrt (z^2+r^2)

def priceCosineInverse (r t : ℝ) : ℝ :=
  r*t / Real.sqrt (1-t^2)

def priceCosineJacobian (r t : ℝ) : ℝ :=
  r / (Real.sqrt (1-t^2))^3

theorem price_directionCosine_mem (r : ℝ) (hr : 0 < r) (z : ℝ) :
    priceDirectionCosine r z ∈ Ioo (-1:ℝ) 1 := by
  have h : 0 < Real.sqrt (z^2+r^2) := Real.sqrt_pos.mpr (by positivity)
  have hb : |z| < Real.sqrt (z^2+r^2) := by
    refine (Real.lt_sqrt (abs_nonneg _)).2 ?_
    rw [sq_abs]
    linarith only [sq_pos_of_pos hr]
  exact abs_lt.mp (by
    rw [priceDirectionCosine,abs_div,abs_of_pos h]
    exact (div_lt_one h).mpr hb)

theorem price_cosineInverse_left (r : ℝ) (hr : 0 < r) (z : ℝ) :
    priceCosineInverse r (priceDirectionCosine r z) = z := by
  let D := Real.sqrt (z^2+r^2)
  have hD : 0 < D := Real.sqrt_pos.mpr (by positivity)
  have hD₂ : D^2 = z^2+r^2 := Real.sq_sqrt (by positivity)
  have h : 1-(z/D)^2 = (r/D)^2 := by
    field_simp [hD.ne']
    linarith only [hD₂]
  change r*(z/D) / Real.sqrt (1-(z/D)^2) = z
  rw [h,Real.sqrt_sq (div_nonneg hr.le hD.le)]
  field_simp [hr.ne',hD.ne']

theorem price_cosineInverse_right (r : ℝ) (hr : 0 < r) {t : ℝ} (ht : t ∈ Ioo (-1:ℝ) 1) :
    priceDirectionCosine r (priceCosineInverse r t) = t := by
  let D := Real.sqrt (1-t^2)
  have hS : 0 < 1-t^2 := by
    have h := mul_pos (sub_pos.mpr ht.2) (show 0 < 1+t by linarith only [ht.1])
    nlinarith only [h]
  have hD : 0 < D := Real.sqrt_pos.mpr hS
  have hD₂ : D^2 = 1-t^2 := Real.sq_sqrt hS.le
  have h : (r*t/D)^2+r^2 = (r/D)^2 := by
    field_simp [hD.ne']
    linarith only [hD₂]
  change (r*t/D) / Real.sqrt ((r*t/D)^2+r^2) = t
  rw [h,Real.sqrt_sq (div_nonneg hr.le hD.le)]
  field_simp [hr.ne',hD.ne']

theorem price_cosineInverse_hasDerivAt (r : ℝ) {t : ℝ} (ht : t ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt (priceCosineInverse r) (priceCosineJacobian r t) t := by
  let D := Real.sqrt (1-t^2)
  have hS : 0 < 1-t^2 := by
    have h := mul_pos (sub_pos.mpr ht.2) (show 0 < 1+t by linarith only [ht.1])
    nlinarith only [h]
  have hD : 0 < D := Real.sqrt_pos.mpr hS
  have hD₂ : D^2 = 1-t^2 := Real.sq_sqrt hS.le
  have h₁ := ((hasDerivAt_pow 2 t).const_sub 1).sqrt (by exact hS.ne')
  have hh := ((hasDerivAt_id t).const_mul r).div h₁ hD.ne'
  refine hh.congr_deriv ?_
  simp only [priceCosineJacobian,id_eq,mul_one,show (2:ℕ)-1 = 1 by decide,pow_one,Nat.cast_ofNat]
  change (r*D-r*t*(-(2*t)/(2*D)))/D^2 = r/D^3
  field_simp [hD.ne']
  nlinarith only [congrArg (fun x : ℝ => r*x) hD₂]

theorem price_directionCosine_gaussian_apply (r : ℝ) (hr : 0 < r) (A : Set ℝ)
    (hA : MeasurableSet A) :
    ((gaussianReal 0 1).map (priceDirectionCosine r)) A =
      ∫⁻ t in A ∩ Ioo (-1:ℝ) 1,
        ENNReal.ofReal (priceCosineJacobian r t)*gaussianPDF 0 1 (priceCosineInverse r t) := by
  let S := A ∩ Ioo (-1:ℝ) 1
  have hS : MeasurableSet S := hA.inter measurableSet_Ioo
  have hm : Measurable (priceDirectionCosine r) := by unfold priceDirectionCosine; fun_prop
  have hSet : (priceDirectionCosine r) ⁻¹' A = priceCosineInverse r '' S := by
    ext z
    constructor
    · intro hz
      exact ⟨priceDirectionCosine r z,⟨hz,price_directionCosine_mem r hr z⟩,
        price_cosineInverse_left r hr z⟩
    · rintro ⟨t,ht,rfl⟩
      change priceDirectionCosine r (priceCosineInverse r t) ∈ A
      rw [price_cosineInverse_right r hr ht.2]
      exact ht.1
  rw [Measure.map_apply hm hA,gaussianReal_of_var_ne_zero _ one_ne_zero,
    withDensity_apply _ (hm hA),hSet]
  have hi : InjOn (priceCosineInverse r) S := fun a ha b hb hab => by
    have he := congrArg (priceDirectionCosine r) hab
    simpa only [price_cosineInverse_right r hr ha.2,price_cosineInverse_right r hr hb.2] using he
  rw [lintegral_image_eq_lintegral_abs_deriv_mul hS
    (fun x hx => (price_cosineInverse_hasDerivAt r hx.2).hasDerivWithinAt) hi]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hS] with t ht
  have h : 0 ≤ priceCosineJacobian r t := div_nonneg hr.le (by positivity)
  rw [abs_of_nonneg h]

end Diffuse
