module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Joined.WindowMerge.Cap

@[expose] public section

open scoped BigOperators

namespace WindowMerge

/-- The Bernoulli survival variance in §14.1 has the pointwise moment-tail
bound on either side of the center. -/
theorem cutoff_tail_moment {α : Type*} [Fintype α] (w X : α → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1) (m z p : ℝ) (hp : 0 ≤ p) :
    |z-m|^p * (cutoffTail w X z * (1-cutoffTail w X z)) ≤
      ∑ i, w i*|X i-m|^p := by
  classical
  let t := cutoffTail w X z
  let q := |z-m|^p
  have hq : 0 ≤ q := Real.rpow_nonneg (abs_nonneg _) _
  have ht₀ : 0 ≤ t := by
    unfold t cutoffTail
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (by split <;> norm_num)
  have ht₁ : t ≤ 1 := by
    rw [← hn]
    apply Finset.sum_le_sum
    intro i _
    split <;> simp [hw i]
  change q*(t*(1-t)) ≤ _
  by_cases hz : m ≤ z
  · have hA : q*t ≤ ∑ i, w i*|X i-m|^p := by
      dsimp [t]
      rw [cutoffTail, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      split
      · rename_i hi
        rw [mul_one, mul_comm q]
        apply mul_le_mul_of_nonneg_left _ (hw i)
        apply Real.rpow_le_rpow (abs_nonneg _) _ hp
        rw [abs_of_nonneg (sub_nonneg.mpr hz), abs_of_nonneg (sub_nonneg.mpr (hz.trans hi))]
        linarith
      · simp only [mul_zero]
        exact mul_nonneg (hw i) (Real.rpow_nonneg (abs_nonneg _) _)
    exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right ht₀ (by linarith)) hq).trans hA
  · have hcomp : 1-t = ∑ i, w i * (if z ≤ X i then 0 else 1) := by
      nth_rw 1 [← hn]
      dsimp [t, cutoffTail]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      split <;> ring
    have hA : q*(1-t) ≤ ∑ i, w i*|X i-m|^p := by
      rw [hcomp, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      split
      · simp only [mul_zero]
        exact mul_nonneg (hw i) (Real.rpow_nonneg (abs_nonneg _) _)
      · rename_i hi
        rw [mul_one, mul_comm q]
        apply mul_le_mul_of_nonneg_left _ (hw i)
        apply Real.rpow_le_rpow (abs_nonneg _) _ hp
        rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hz)),
          abs_of_nonpos (sub_nonpos.mpr ((lt_of_not_ge hi).trans_le (le_of_not_ge hz)).le)]
        linarith [lt_of_not_ge hi]
    exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sub_nonneg.mpr ht₁) ht₁) hq).trans hA

end WindowMerge
