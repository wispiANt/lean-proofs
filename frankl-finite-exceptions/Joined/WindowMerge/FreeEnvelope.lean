module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Joined.WindowMerge.GrowingLoss

@[expose] public section

open MeasureTheory Set
namespace WindowMerge
attribute [local instance 10000] IsStrictOrderedRing.toCharZero
noncomputable section

theorem envelope_mass (a b : ℝ) (hab : a ≤ b) :
    (∫ t in a..b, (1+|t|)^(-3/2:ℝ)) ≤ 4 := by
  let f (t : ℝ) := (1+|t|)^(-3/2:ℝ)
  have hc : Continuous f := by
    unfold f
    exact (continuous_const.add continuous_abs).rpow_const (fun t => Or.inl (by exact ne_of_gt (show (0:ℝ) < 1+|t| by positivity)))
  let B := |a|+|b|
  have hB : 0 ≤ B := by unfold B; positivity
  have h : (∫ t in 0..B, f t) ≤ 2 := by
    rw [intervalIntegral.integral_congr (g := fun t : ℝ => (1+t)^(-3/2:ℝ)) (by
      intro t ht
      rw [uIcc_of_le hB] at ht
      simp only [f,abs_of_nonneg ht.1]),
      intervalIntegral.integral_comp_add_left (f := fun t : ℝ => t^(-3/2:ℝ)),
      add_zero,integral_rpow (Or.inr ⟨by norm_num,by
        rw [uIcc_of_le (by linarith : 1 ≤ 1+B)]
        simp⟩),Real.one_rpow]
    rw [show (-3/2:ℝ)+1 = -(1/2) by ring, div_neg, div_div_eq_mul_div,div_one]
    linarith only [Real.rpow_nonneg (show 0 ≤ 1+B by positivity) (-(1/2:ℝ))]
  have he : (∫ t in -B..0, f t) = ∫ t in 0..B, f t := by
    have hneg := intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := B) (f := f)
    simp only [neg_zero, f,abs_neg] at hneg
    exact hneg.symm
  have ha : -B ≤ a := by unfold B; linarith [neg_le_abs a, abs_nonneg b]
  have hb : b ≤ B := by unfold B; linarith [le_abs_self b, abs_nonneg a]
  refine (intervalIntegral.integral_mono_interval ha hab hb
    (ae_of_all _ fun t => show 0 ≤ f t by unfold f; positivity)
    (hc.intervalIntegrable _ _)).trans ?_
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-B) 0)
    (hc.intervalIntegrable 0 B),he]
  linarith only [h]

theorem envelope_bound (I R p h w b M q : ℝ) (hR : 0 ≤ R) (hp : 2 ≤ p)
    (hph : p ≤ h) (hh : h ≤ 13/5) (hw : 1 ≤ w) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (hi : I ≤ p*R^(p-1)*b) (hj : I ≤ p*b+p*R^(p-1)*q) (hq : R^p*q ≤ M) :
    I ≤ 3000000*(w^h*b)+(3/1000*M)*w^(-3/2:ℝ) := by
  have hp' : 0 ≤ p := by linarith
  have hw' : 0 < w := by linarith
  have he : 0 ≤ p-1 := by linarith
  by_cases hr : R ≤ 1000*w^(3/2:ℝ)
  · have hx := Real.rpow_le_rpow hR hr he
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 1000) (by positivity), ← Real.rpow_mul hw'.le] at hx
    have hk : (1000:ℝ)^(p-1) ≤ 1000000 := by
      refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 1000)
        (by linarith : p-1 ≤ 2)).trans ?_
      norm_num [Real.rpow_two]
    have hy := hx.trans (mul_le_mul hk
      (Real.rpow_le_rpow_of_exponent_le hw (by linarith : 3/2*(p-1) ≤ h))
      (by positivity) (by norm_num))
    have hz := mul_le_mul_of_nonneg_right
      (mul_le_mul (show p ≤ 3 by linarith) hy (by positivity) (by norm_num)) hb
    linarith only [hi,hz,show 0 ≤ (3/1000*M)*w^(-3/2:ℝ) by positivity]
  · have hr' := lt_of_not_ge hr
    have hr₀ : 0 < R := lt_of_lt_of_le (by positivity) hr'.le
    have ht : p*R^(p-1)*q ≤ (3/1000*M)*w^(-3/2:ℝ) := by
      rw [show (-3/2:ℝ) = -(3/2:ℝ) by ring,Real.rpow_neg hw'.le, ← div_eq_mul_inv]
      apply (le_div_iff₀ (by positivity : 0 < w^(3/2:ℝ))).mpr
      apply (mul_le_mul_iff_right₀ hr₀).mp
      have heq : R * (p*R^(p-1)*q*w^(3/2:ℝ)) = p*(R^p*q)*w^(3/2:ℝ) := by
        have H := Real.rpow_add hr₀ 1 (p-1)
        rw [show 1+(p-1)=p by ring,Real.rpow_one] at H
        rw [H]
        ring
      rw [heq]
      have hx := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq hp')
        (by positivity : 0 ≤ w^(3/2:ℝ))
      nlinarith only [hx,mul_le_mul_of_nonneg_right hr'.le hM,
        mul_le_mul_of_nonneg_right (show p ≤ 3 by linarith) (show 0 ≤ M*w^(3/2:ℝ) by positivity)]
    have ht' := mul_le_mul_of_nonneg_right (Real.one_le_rpow hw (by linarith : 0 ≤ h)) hb
    nlinarith only [hj,ht,ht',hb,mul_le_mul_of_nonneg_right (show p ≤ 3 by linarith) hb]
end
end WindowMerge
