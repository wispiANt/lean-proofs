module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowCompare

private theorem sum_separated {ι : Type*} [Fintype ι] (f g : ι → ℝ) :
    (∑ i, ∑ j, f i * g j) = (∑ i, f i) * ∑ j, g j := by
  simp only [← Finset.mul_sum, ← Finset.sum_mul]

/-- The conditional exchange drift for a permutation score before averaging
over ordered pairs of positions. -/
theorem permutation_exchange_drift {ι : Type*} [Fintype ι] (a b : ι → ℝ)
    (ha : ∑ i, a i = 0) (hb : ∑ i, b i = 0) :
    (∑ i, ∑ j, (a i - a j) * (b i - b j)) =
      2 * (Fintype.card ι : ℝ) * (∑ i, a i * b i) := by
  have hpoint (i j : ι) :
      (a i - a j) * (b i - b j) =
        (a i * b i) * 1 - a i * b j - b i * a j + 1 * (a j * b j) := by ring
  simp only [hpoint, sum_add_distrib, sum_sub_distrib]
  simp only [sum_separated, sum_const,
    nsmul_eq_mul, card_univ, mul_one, ha, hb, zero_mul, sub_zero, ← mul_sum, sum_const_zero]
  ring_nf
  simp

/-- Conditional quadratic variation for the transposition exchange of a
centered permutation score, before division by the number of pairs. The
terms with equal positions vanish, so the sum may include the diagonal. -/
theorem permutation_exchange_quadratic {ι : Type*} [Fintype ι] (a b : ι → ℝ)
    (ha : ∑ i, a i = 0) (hb : ∑ i, b i = 0) :
    (∑ i, ∑ j, (a i - a j)^2 * (b i - b j)^2) =
      2 * (Fintype.card ι : ℝ) * (∑ i, a i ^ 2 * b i ^ 2) +
      2 * (∑ i, a i ^ 2) * (∑ i, b i ^ 2) + 4 * (∑ i, a i * b i)^2 := by
  have hpoint (i j : ι) :
      (a i - a j)^2 * (b i - b j)^2 =
        (a i ^ 2 * b i ^ 2) * 1 +
        (a i ^ 2) * (b j ^ 2) + (b i ^ 2) * (a j ^ 2) +
        1 * (a j ^ 2 * b j ^ 2) +
        (4 * (a i * b i)) * (a j * b j) -
        (2 * (a i ^ 2 * b i)) * b j -
        (2 * b i) * (a j ^ 2 * b j) -
        (2 * (a i * b i ^ 2)) * a j -
        (2 * a i) * (a j * b j ^ 2) := by ring
  simp only [hpoint, sum_add_distrib, sum_sub_distrib]
  simp only [sum_separated, sum_const,
    nsmul_eq_mul, card_univ, mul_one, ← mul_sum, ha, hb, mul_zero, zero_mul, sub_zero]
  simp only [← sum_mul, ← mul_sum, ha, hb, zero_mul, mul_zero, sub_zero]
  ring

end WindowCompare
