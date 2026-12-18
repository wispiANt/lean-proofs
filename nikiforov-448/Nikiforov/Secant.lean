module

public import Mathlib.Analysis.Convex.Slope
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

public section
namespace Nikiforov.Balanced

/-- Secant comparison for the transfer, with x = λ², m = ((a+b)/2)²,
R = ρ² and a = (p-2)/2. The sign at the Perron endpoint is unrestricted. -/
theorem secant {ι : Type*} [Fintype ι] {a m R : ℝ} (ha : 1 ≤ a)
    (hm : 0 < m) (hR : m < R) (x w : ι → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hu : ∀ i, x i ≤ R)
    (hl : ∀ i, x i < m → 0 ≤ w i) (hr : ∀ i, m < x i → x i < R → w i ≤ 0)
    (h₂ : ∑ i, w i = 1) (h₄ : m ≤ ∑ i, w i * x i) :
    m^a ≤ ∑ i, w i * (x i)^a := by
  have hd := sub_pos.mpr hR
  have hc := convexOn_rpow ha
  have hpos := hm.trans hR
  have hdiff := sub_nonneg.mpr (Real.rpow_le_rpow hm.le hR.le (by linarith : 0 ≤ a))
  have term (i : ι) :
      w i * (m^a*(R-m) + (x i-m)*(R^a-m^a)) ≤ w i * (x i)^a * (R-m) := by
    rw [mul_assoc]
    rcases lt_trichotomy (x i) m with h | h | h
    · apply mul_le_mul_of_nonneg_left _ (hl i h)
      have H := hc.slope_mono_adjacent (hx i) hpos.le h hR
      linarith only [(div_le_div_iff₀ (sub_pos.mpr h) hd).mp H]
    · rw [h, sub_self, zero_mul, add_zero]
    rcases (hu i).eq_or_lt with ht | ht
    · rw [ht]; exact le_of_eq (by ring)
    apply mul_le_mul_of_nonpos_left _ (hr i h ht)
    have H := hc.slope_mono_adjacent hm.le hpos.le h ht
    linarith only [(div_le_div_iff₀ (sub_pos.mpr h) (sub_pos.mpr ht)).mp H]
  apply le_of_mul_le_mul_right _ hd
  rw [Finset.sum_mul]
  refine le_trans ?_ (Finset.sum_le_sum fun i _ => term i)
  simp_rw [mul_add, ← mul_assoc, mul_sub (w _) (x _) m]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul,
    Finset.sum_sub_distrib, ← Finset.sum_mul, h₂, one_mul, one_mul]
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr h₄) hdiff)

end Nikiforov.Balanced
