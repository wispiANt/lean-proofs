module

public import FixedProof.GaussianContrast

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace Curved

set_option maxHeartbeats 800000 in
/-- The off-diagonal coordinate in the Gaussian conditional fill of
Theorem 57′ has the stated mean and variance. The distinguished
coordinate is excluded from the sample mean. -/
theorem gaussian_filled_coordinate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I : Finset ι) {j : ι} (hj : j ∈ I) (μ s : ℝ) :
    HasLaw (fun g : ι → ℝ => μ + s * (g j - (∑ l ∈ I, g l) / I.card))
      (gaussianReal μ (Real.toNNReal (s ^ 2 * (1 - 1 / (I.card : ℝ)))))
      (Measure.pi fun _ : ι => gaussianReal 0 1) := by
  let b : ι → ℝ := fun l => s * ((if l = j then 1 else 0) -
    if l ∈ I then (I.card : ℝ)⁻¹ else 0)
  have card0 : (I.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr ⟨j, hj⟩).ne'
  have var : ∑ l, b l ^ 2 = s ^ 2 * (1 - 1 / (I.card : ℝ)) := by
    have support : ∑ l, b l ^ 2 = ∑ l ∈ I, b l ^ 2 := by
      refine (sum_subset (subset_univ I) fun l _ hl => ?_).symm
      have hlj : l ≠ j := fun e => hl (e.symm ▸ hj)
      simp [b, hl, hlj]
    rw [support, ← add_sum_erase _ _ hj]
    have tail : ∑ l ∈ I.erase j, b l ^ 2 = ((I.erase j).card : ℝ) * (s * (-(I.card : ℝ)⁻¹)) ^ 2 := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun l hl => by simp [b, ne_of_mem_erase hl, mem_of_mem_erase hl]
    rw [tail, card_erase_of_mem hj, Nat.cast_sub (card_pos.mpr ⟨j, hj⟩), Nat.cast_one]
    simp only [b, ite_true, hj]
    field_simp
    ring
  have funEq (g : ι → ℝ) : ∑ l, b l * g l = s * (g j - (∑ l ∈ I, g l) / I.card) := by
    unfold b
    simp only [mul_assoc, ← mul_sum, sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul,
      sum_ite_eq', mem_univ, ite_true]
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, ← mul_sum]
    ring
  have H := gaussianReal_const_add (gaussian_contrast_law b) μ
  simp only [var, zero_add, funEq] at H
  exact H

end Curved
