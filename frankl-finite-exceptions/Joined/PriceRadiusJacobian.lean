module

public import Joined.PriceCoordinateJacobian

@[expose] public section

/-! The change of variables from the scalar inner product of unit
directions to the radius of their sum. -/

open Set MeasureTheory
open scoped ENNReal
noncomputable section

namespace Diffuse

def pricePairRadius (t : ℝ) : ℝ := Real.sqrt (2+2*t)
def priceRadiusInverse (r : ℝ) : ℝ := r^2/2-1

theorem price_pairRadius_inverse {r : ℝ} (hr : 0 ≤ r) :
    pricePairRadius (priceRadiusInverse r) = r := by
  unfold pricePairRadius priceRadiusInverse
  rw [show 2+2*(r^2/2-1) = r^2 by ring,Real.sqrt_sq hr]

theorem price_radiusInverse_pairRadius {t : ℝ} (ht : -1 ≤ t) :
    priceRadiusInverse (pricePairRadius t) = t := by
  unfold pricePairRadius priceRadiusInverse
  rw [Real.sq_sqrt (by linarith only [ht])]
  ring

theorem price_pairRadius_mem {t : ℝ} (ht : t ∈ Ioo (-1:ℝ) 1) :
    pricePairRadius t ∈ Ioo (0:ℝ) 2 := by
  unfold pricePairRadius
  exact ⟨Real.sqrt_pos.mpr (by linarith only [ht.1]),
    (Real.sqrt_lt (by linarith only [ht.1]) (by norm_num)).mpr (by linarith only [ht.2])⟩

theorem price_radiusInverse_mem {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 2) :
    priceRadiusInverse r ∈ Ioo (-1:ℝ) 1 := by
  unfold priceRadiusInverse
  exact ⟨by nlinarith only [sq_pos_of_pos hr.1],
    by nlinarith only [mul_pos hr.1 (sub_pos.mpr hr.2),hr.2]⟩

theorem price_pairRadius_pushforward (D : ℝ → ℝ≥0∞) (A : Set ℝ) (hA : MeasurableSet A) :
    (∫⁻ t in (pricePairRadius ⁻¹' A) ∩ Ioo (-1:ℝ) 1, D t) =
      ∫⁻ r in A ∩ Ioo (0:ℝ) 2, ENNReal.ofReal r * D (priceRadiusInverse r) := by
  let S := A ∩ Ioo (0:ℝ) 2
  have hS : MeasurableSet S := hA.inter measurableSet_Ioo
  have hSet : pricePairRadius ⁻¹' A ∩ Ioo (-1:ℝ) 1 = priceRadiusInverse '' S := by
    ext t
    constructor
    · intro ht
      exact ⟨pricePairRadius t,⟨ht.1,price_pairRadius_mem ht.2⟩,
        price_radiusInverse_pairRadius ht.2.1.le⟩
    · rintro ⟨r,hr,rfl⟩
      refine ⟨?_,price_radiusInverse_mem hr.2⟩
      change pricePairRadius (priceRadiusInverse r) ∈ A
      rw [price_pairRadius_inverse hr.2.1.le]
      exact hr.1
  have hi : InjOn priceRadiusInverse S := by
    intro r hr s hs he
    have h := congrArg pricePairRadius he
    simpa only [price_pairRadius_inverse hr.2.1.le,price_pairRadius_inverse hs.2.1.le] using h
  have hd (x : ℝ) : HasDerivAt priceRadiusInverse x x := by
    have h := ((hasDerivAt_pow 2 x).div_const 2).sub_const 1
    unfold priceRadiusInverse
    convert h using 1
    norm_num
  rw [hSet,lintegral_image_eq_lintegral_abs_deriv_mul hS
    (fun x _ => (hd x).hasDerivWithinAt) hi]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hS] with r hr
  rw [abs_of_pos hr.2.1]

end Diffuse
