module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Joined.WindowMerge.Cap

@[expose] public section

open Set MeasureTheory
open scoped BigOperators

namespace WindowMerge

noncomputable section

/-- A nondecreasing slope of the centered absolute power, including at the
corner of the absolute value when the exponent is one. -/
def capPowerSlope (m p z : ℝ) : ℝ :=
  if z < m then -(p*(m-z)^(p-1)) else p*(z-m)^(p-1)

theorem cap_power_slope_monotone (m p : ℝ) (hp : 1 ≤ p) :
    Monotone (capPowerSlope m p) := by
  have hp₀ : 0 ≤ p := zero_le_one.trans hp
  have hex : 0 ≤ p-1 := sub_nonneg.mpr hp
  intro x y h
  by_cases hy : y < m
  · have hx := h.trans_lt hy
    simp only [capPowerSlope, hx, hy, ite_true, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (sub_nonneg.mpr hy.le) (by linarith) hex) hp₀
  · by_cases hx : x < m
    · simp only [capPowerSlope, hx, hy, ite_true, ite_false]
      exact (neg_nonpos.mpr (mul_nonneg hp₀ (Real.rpow_nonneg (sub_nonneg.mpr hx.le) _))).trans
        (mul_nonneg hp₀ (Real.rpow_nonneg (sub_nonneg.mpr (le_of_not_gt hy)) _))
    · simp only [capPowerSlope, hx, hy, ite_false]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (sub_nonneg.mpr (le_of_not_gt hx)) (by linarith) hex) hp₀

theorem cap_power_slope_abs (m p z : ℝ) (hp : 1 ≤ p) :
    |capPowerSlope m p z| = p*|z-m|^(p-1) := by
  have hp₀ : 0 ≤ p := zero_le_one.trans hp
  by_cases hz : z < m
  · simp only [capPowerSlope, hz, ite_true, abs_neg, abs_of_nonpos (sub_nonpos.mpr hz.le), neg_sub]
    exact abs_of_nonneg (mul_nonneg hp₀ (Real.rpow_nonneg (sub_nonneg.mpr hz.le) _))
  · simp only [capPowerSlope, hz, ite_false, abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt hz))]
    exact abs_of_nonneg (mul_nonneg hp₀ (Real.rpow_nonneg (sub_nonneg.mpr (le_of_not_gt hz)) _))

theorem cap_power_slope_integrable (m p a b : ℝ) (hp : 1 ≤ p) :
    IntervalIntegrable (capPowerSlope m p) volume a b := by
  let L (z : ℝ) := -(p*(m-z)^(p-1))
  let R (z : ℝ) := p*(z-m)^(p-1)
  have hL : Continuous L :=
    ((Real.continuous_rpow_const (sub_nonneg.mpr hp)).comp (continuous_const.sub continuous_id)).const_mul p |>.neg
  have hR : Continuous R :=
    ((Real.continuous_rpow_const (sub_nonneg.mpr hp)).comp (continuous_id.sub continuous_const)).const_mul p
  have h₁ := hL.intervalIntegrable (μ := volume) a b
  have h₂ := hR.intervalIntegrable (μ := volume) a b
  have hLi : IntervalIntegrable ((Iio m).indicator L) volume a b :=
    ⟨h₁.1.indicator measurableSet_Iio, h₁.2.indicator measurableSet_Iio⟩
  have hRi : IntervalIntegrable ((Ici m).indicator R) volume a b :=
    ⟨h₂.1.indicator measurableSet_Ici, h₂.2.indicator measurableSet_Ici⟩
  convert hLi.add hRi using 1
  funext z
  by_cases hz : z < m
  · simp [capPowerSlope, L, R, hz, not_le_of_gt hz]
  · simp [capPowerSlope, L, R, hz, le_of_not_gt hz]

theorem cap_power_slope_integral (m p a b : ℝ) (hp : 1 ≤ p) (hab : a ≤ b) :
    (∫ z in a..b, capPowerSlope m p z) = |b-m|^p - |a-m|^p := by
  let L (z : ℝ) := -(p*(m-z)^(p-1))
  let R (z : ℝ) := p*(z-m)^(p-1)
  have hL : Continuous L :=
    ((Real.continuous_rpow_const (sub_nonneg.mpr hp)).comp (continuous_const.sub continuous_id)).const_mul p |>.neg
  have hR : Continuous R :=
    ((Real.continuous_rpow_const (sub_nonneg.mpr hp)).comp (continuous_id.sub continuous_const)).const_mul p
  have h_left (x y : ℝ) (hxy : x ≤ y) (hy : y ≤ m) :
      (∫ z in x..y, capPowerSlope m p z) = |y-m|^p - |x-m|^p := by
    rw [intervalIntegral.integral_congr_Ioo_of_le hxy (g := L)
      (fun z hz => by simp [capPowerSlope, L, hz.2.trans_le hy])]
    rw [abs_of_nonpos (sub_nonpos.mpr hy), abs_of_nonpos (sub_nonpos.mpr (hxy.trans hy)), neg_sub, neg_sub]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f := fun z : ℝ => (m-z)^p) (f' := L) hxy
      ((Real.continuous_rpow_const (zero_le_one.trans hp)).comp (continuous_const.sub continuous_id)).continuousOn
    · intro z _
      have hd : HasDerivAt (fun z => m-z) (-1) z := by
        have H := (hasDerivAt_const z m).sub (hasDerivAt_id z)
        change HasDerivAt (fun x : ℝ => m-x) (0-1) z at H
        simpa using H
      simpa [L] using hd.rpow_const (p := p) (Or.inr hp)
    · exact hL.intervalIntegrable _ _
  have h_right (x y : ℝ) (hxy : x ≤ y) (hx : m ≤ x) :
      (∫ z in x..y, capPowerSlope m p z) = |y-m|^p - |x-m|^p := by
    rw [intervalIntegral.integral_congr_Ioo_of_le hxy (g := R)
      (fun z hz => by simp [capPowerSlope, R, not_lt_of_ge (hx.trans hz.1.le)])]
    rw [abs_of_nonneg (sub_nonneg.mpr (hx.trans hxy)), abs_of_nonneg (sub_nonneg.mpr hx)]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f := fun z : ℝ => (z-m)^p) (f' := R) hxy
      ((Real.continuous_rpow_const (zero_le_one.trans hp)).comp (continuous_id.sub continuous_const)).continuousOn
    · intro z _
      have hd : HasDerivAt (fun z => z-m) 1 z := by
        have H := (hasDerivAt_id z).sub (hasDerivAt_const z m)
        change HasDerivAt (fun x : ℝ => x-m) (1-0) z at H
        simpa using H
      simpa [R] using hd.rpow_const (p := p) (Or.inr hp)
    · exact hR.intervalIntegrable _ _
  by_cases hb : b ≤ m
  · exact h_left a b hab hb
  by_cases ha : m ≤ a
  · exact h_right a b hab ha
  have ha' := (lt_of_not_ge ha).le
  have hb' := (lt_of_not_ge hb).le
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (cap_power_slope_integrable m p a m hp) (cap_power_slope_integrable m p m b hp),
    h_left a m ha' le_rfl, h_right m b hb' le_rfl]
  ring


/-- Absolute-power version of §14.2, with the exact factor p on the
integrated discrepancy. -/
theorem cap_power_moment {ι κ : Type*} [Fintype ι] [Fintype κ]
    (w J : ι → ℝ) (u S : κ → ℝ) (lo hi m p : ℝ)
    (hp : 1 ≤ p) (hlohi : lo ≤ hi) (hw : ∑ i, w i = 1) (hu : ∑ i, u i = 1)
    (hJ : ∀ i, J i ∈ Icc lo hi) (hS : ∀ i, S i ∈ Icc lo hi)
    (gain err : ℝ → ℝ)
    (hgain : ∀ z ∈ Icc lo hi, 0 ≤ gain z) (herr : ∀ z ∈ Icc lo hi, 0 ≤ err z)
    (hdiff : ∀ z ∈ Icc lo hi,
      0 ≤ cutoffTail u S z + (gain z - err z) ∧
        cutoffTail u S z + (gain z - err z) ≤ cutoffTail w J z)
    (hd : IntervalIntegrable (fun z => gain z - err z) volume lo hi)
    (hsd : IntervalIntegrable (fun z => capPowerSlope m p z * (gain z - err z)) volume lo hi)
    (hsabs : IntervalIntegrable (fun z => |z-m|^(p-1) * (gain z + err z)) volume lo hi)
    (hmean : lo ≤ (∑ i, u i * S i) + (∫ z in lo..hi, gain z - err z)) :
    ∃ c ∈ Icc lo hi,
      (∑ i, w i * min (J i) c) = (∑ i, u i * S i) + (∫ z in lo..hi, gain z - err z) ∧
      (∑ i, w i * |min (J i) c - m|^p) ≤ (∑ i, u i * |S i - m|^p) +
        p * (∫ z in lo..hi, |z-m|^(p-1) * (gain z + err z)) := by
  have habs : IntervalIntegrable
      (fun z => |capPowerSlope m p z| * (gain z + err z)) volume lo hi := by
    simpa only [cap_power_slope_abs m p _ hp, mul_assoc] using hsabs.const_mul p
  obtain ⟨c, hc, hcap, hbound⟩ :=
    cap_convex_order w J u S lo hi hlohi hw hu hJ hS gain err (capPowerSlope m p)
      hgain herr hdiff (cap_power_slope_integrable m p lo hi hp)
      (cap_power_slope_monotone m p hp) hd hsd habs hmean
  have h₁ (i) : (∫ z in lo..min (J i) c, capPowerSlope m p z) =
      |min (J i) c-m|^p-|lo-m|^p :=
    cap_power_slope_integral m p _ _ hp (le_min (hJ i).1 hc.1)
  have h₂ (i) : (∫ z in lo..S i, capPowerSlope m p z) = |S i-m|^p-|lo-m|^p :=
    cap_power_slope_integral m p _ _ hp (hS i).1
  simp_rw [h₁, h₂, cap_power_slope_abs m p _ hp, mul_assoc, intervalIntegral.integral_const_mul] at hbound
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw, hu, one_mul] at hbound
  exact ⟨c, hc, hcap, by linarith⟩

end
end WindowMerge
