module

public import Joined.SparseHazard
public import Joined.SplitQuantileLaw

@[expose] public section

/-! Quantile inversion for the sparse split comparison. -/

open Set MeasureTheory ProbabilityTheory

noncomputable section

namespace Diffuse

private abbrev γ : Measure ℝ := gaussianReal 0 1

private theorem gaussianReal_tail_kernel (a : ℝ) :
    γ.real (Ioi a) = (1 / Real.sqrt (2 * Real.pi)) * splitGaussianTail a := by
  have hc : ∀ x, gaussianPDFReal 0 1 x =
      (1 / Real.sqrt (2 * Real.pi)) * splitGaussianKernel x := by
    intro x
    simp [gaussianPDFReal_def, splitGaussianKernel, neg_div, Nat.cast_ofNat]
  rw [measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero, ENNReal.toReal_ofReal]
  · simp_rw [hc]
    exact integral_const_mul _ _
  · exact integral_nonneg (gaussianPDFReal_nonneg _ _)

theorem gaussianNatQuantile_le_iff_tail (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (z : ℝ) (y : ℕ) :
    gaussianNatQuantile μ z ≤ y ↔ μ.real (Ioi y) ≤ (gaussianReal 0 1).real (Ioi z) := by
  rw [gaussianNatQuantile_le, cdf_eq_real, ← compl_Iic, ← compl_Iic,
    measureReal_compl measurableSet_Iic, measureReal_compl measurableSet_Iic]
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one]
  constructor <;> intro h <;> linarith

private theorem gaussianReal_tail_pos (a : ℝ) : 0 < γ.real (Ioi a) := by
  have hpos : γ (Ioi a) ≠ 0 := by
    intro h
    have hv := gaussianReal_absolutelyContinuous' 0 one_ne_zero h
    simp [Real.volume_Ioi] at hv
  exact ENNReal.toReal_pos hpos (measure_ne_top _ _)

/-- The Gaussian tail contraction absorbs a controlled multiplicative
upper-tail error at a candidate lattice point. -/
theorem gaussianNatQuantile_le_of_tail_error (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (z κ e : ℝ) (y : ℕ) (hz : 0 ≤ z) (hκ : 0 ≤ κ)
    (hbudget : e ≤ (1 + z) * κ / 3)
    (htail : μ.real (Ioi y) ≤ Real.exp e * (gaussianReal 0 1).real (Ioi (z + κ))) :
    gaussianNatQuantile μ z ≤ y := by
  apply (gaussianNatQuantile_le_iff_tail μ z y).mpr
  rw [gaussianReal_tail_kernel] at htail ⊢
  have hc : 0 ≤ (1 / Real.sqrt (2 * Real.pi)) := by positivity
  have hsh := mul_le_mul_of_nonneg_left (splitGaussian_tail_contract z κ hz hκ) hc
  have hm := mul_le_mul_of_nonneg_left hsh (Real.exp_nonneg e)
  refine htail.trans (hm.trans ?_)
  have he : Real.exp e * Real.exp (-(1 + z) * κ / 3) ≤ 1 := by
    rw [← Real.exp_add, Real.exp_le_one_iff]
    linarith
  have hp : 0 ≤ (1 / Real.sqrt (2 * Real.pi)) * splitGaussianTail z := by
    rw [← gaussianReal_tail_kernel]
    exact measureReal_nonneg
  calc
    _ = ((1 / Real.sqrt (2 * Real.pi)) * splitGaussianTail z) *
        (Real.exp e * Real.exp (-(1 + z) * κ / 3)) := by ring
    _ ≤ _ := mul_le_of_le_one_right hp he

/-- A strict multiplicative lower-tail margin forces the quantile
above the candidate lattice point. -/
theorem gaussianNatQuantile_gt_of_tail_error (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (z κ e : ℝ) (y : ℕ) (hκ : 0 ≤ κ) (hz : 0 ≤ z - κ)
    (hbudget : e < (1 + z - κ) * κ / 3)
    (htail : Real.exp (-e) * (gaussianReal 0 1).real (Ioi (z - κ)) ≤ μ.real (Ioi y)) :
    y < gaussianNatQuantile μ z := by
  apply lt_of_not_ge
  rw [gaussianNatQuantile_le_iff_tail]
  have hsh := splitGaussian_tail_contract (z - κ) κ hz hκ
  rw [sub_add_cancel] at hsh
  have hc : 0 ≤ (1 / Real.sqrt (2 * Real.pi)) := by positivity
  have hm := mul_le_mul_of_nonneg_left hsh hc
  have hbound : γ.real (Ioi z) ≤
      γ.real (Ioi (z - κ)) * Real.exp (-(1 + (z - κ)) * κ / 3) := by
    rw [gaussianReal_tail_kernel, gaussianReal_tail_kernel, mul_assoc]
    exact hm
  have hlt : Real.exp (-(1 + (z - κ)) * κ / 3) < Real.exp (-e) := by
    apply Real.exp_lt_exp.mpr
    linarith
  have htail' := mul_lt_mul_of_pos_left hlt (gaussianReal_tail_pos (z - κ))
  rw [mul_comm _ (Real.exp (-e))] at htail'
  exact not_le_of_gt ((hbound.trans_lt htail').trans_le htail)

end Diffuse
