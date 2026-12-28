module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-! Summing the local log ratios to a Gaussian lattice profile (§3.1). -/

open Finset

namespace Diffuse

/-- Summing local adjacent log-ratio errors preserves the cubic scale of
the Gaussian profile, with a uniform constant on the admissible interval. -/
theorem split_local_shape_between (q : ℕ → ℝ) (lo hi : ℕ) (hh : lo ≤ hi)
    (μ h v R C : ℝ) (hv : 0 < v) (hC : 0 ≤ C)
    (hR : ∀ j ∈ Finset.Ico lo hi, |(j : ℝ) - μ| ≤ R)
    (hlocal : ∀ j ∈ Finset.Ico lo hi,
      |Real.log (q (j + 1)) - Real.log (q j) + ((j : ℝ) - μ) / v| ≤
        C * (1 / h + ((j : ℝ) - μ) ^ 2 / h ^ 2)) :
    |Real.log (q hi) - Real.log (q lo) +
      (((hi : ℝ) - μ) ^ 2 - ((lo : ℝ) - μ) ^ 2) / (2 * v)| ≤
      ((hi - lo : ℕ) : ℝ) * (C * (1 / h + R ^ 2 / h ^ 2) + 1 / (2 * v)) := by
  let f (j : ℕ) := Real.log (q j) + ((j : ℝ) - μ) ^ 2 / (2 * v)
  have heq (j : ℕ) : f (j + 1) - f j =
      (Real.log (q (j + 1)) - Real.log (q j) + ((j : ℝ) - μ) / v) + 1 / (2 * v) := by
    dsimp [f]
    push_cast
    field_simp
    ring
  have hbound (j : ℕ) (hj : j ∈ Finset.Ico lo hi) :
      |f (j + 1) - f j| ≤ C * (1 / h + R ^ 2 / h ^ 2) + 1 / (2 * v) := by
    rw [heq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (by positivity : 0 ≤ 1 / (2 * v))]
    apply add_le_add_left
    refine (hlocal j hj).trans (mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) hC)
    apply div_le_div_of_nonneg_right _ (sq_nonneg h)
    have h := hR j hj
    have h' := abs_nonneg ((j : ℝ) - μ)
    nlinarith [sq_abs ((j : ℝ) - μ), mul_nonneg (sub_nonneg.mpr h) (by linarith : 0 ≤ R + |(j : ℝ) - μ|)]
  rw [show Real.log (q hi) - Real.log (q lo) +
      (((hi : ℝ) - μ) ^ 2 - ((lo : ℝ) - μ) ^ 2) / (2 * v) = f hi - f lo by dsimp [f]; ring]
  have hsum : (∑ j ∈ Finset.Ico lo hi, (f (j + 1) - f j)) = f hi - f lo := by
    simpa [Nat.succ_eq_add_one] using Finset.sum_Ico_sub f hh
  rw [← hsum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ Finset.Ico lo hi, (C * (1 / h + R ^ 2 / h ^ 2) + 1 / (2 * v)) :=
      Finset.sum_le_sum hbound
    _ = _ := by simp [Nat.card_Ico, nsmul_eq_mul]; ring

end Diffuse
