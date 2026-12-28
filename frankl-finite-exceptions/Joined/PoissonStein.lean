module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

@[expose] public section

/-! Poisson summation by parts for Step 3 of §5.1. -/

open ProbabilityTheory MeasureTheory
open scoped NNReal ProbabilityTheory

namespace Diffuse

/-- The Poisson recursion moves a multiplication by the count to a
forward shift of the test function. A bounded test may be discontinuous. -/
theorem poisson_count_shift_integral (r : ℝ≥0) (f : ℕ → ℝ)
    (A : ℝ) (hA : ∀ n, |f n| ≤ A) :
    (∫ n, (n : ℝ) * f n ∂poissonMeasure r) =
      (r : ℝ) * ∫ n, f (n + 1) ∂poissonMeasure r := by
  let q (n : ℕ) : ℝ := Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / n.factorial
  have hq (n : ℕ) : q (n+1) * ((n : ℝ)+1) = (r : ℝ) * q n := by
    have hn : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    dsimp [q]
    rw [pow_succ, Nat.factorial_succ]
    push_cast
    field_simp [hn.ne', show (n : ℝ) + 1 ≠ 0 by positivity]
  have hf : Integrable (fun n => f (n+1)) (poissonMeasure r) := by
    apply (memLp_top_of_bound Measurable.of_discrete.aestronglyMeasurable A ?_).integrable le_top
    exact ae_of_all _ (fun n => by simpa only [Real.norm_eq_abs] using hA (n+1))
  have hs : Summable (fun n => q n * f (n+1)) :=
    (hasSum_integral_poissonMeasure hf).summable
  let g (n : ℕ) := q n * ((n : ℝ) * f n)
  have hstep (n : ℕ) : g (n+1) = (r : ℝ) * (q n * f (n+1)) := by
    dsimp [g]
    rw [Nat.cast_add, Nat.cast_one, ← mul_assoc, hq]
    ring
  have hsum : Summable g := by
    apply (summable_nat_add_iff 1).mp
    simp_rw [hstep]
    exact hs.mul_left _
  rw [integral_poissonMeasure, integral_poissonMeasure' hf]
  change (∑' n, g n) = (r : ℝ) * ∑' n, q n * f (n+1)
  rw [← hsum.sum_add_tsum_nat_add 1, Finset.sum_range_one]
  have hzero : g 0 = 0 := by simp [g]
  rw [hzero, zero_add]
  simp_rw [hstep]
  rw [tsum_mul_left]

/-- The centered form of the Poisson shift identity. -/
theorem poisson_centered_shift_integral (r : ℝ≥0) (f : ℕ → ℝ)
    (A : ℝ) (hA : ∀ n, |f n| ≤ A) :
    (∫ n, ((n : ℝ) - r) * f n ∂poissonMeasure r) =
      (r : ℝ) * ((∫ n, f (n + 1) ∂poissonMeasure r) - ∫ n, f n ∂poissonMeasure r) := by
  have hf : Integrable f (poissonMeasure r) :=
    (memLp_top_of_bound Measurable.of_discrete.aestronglyMeasurable A
      (ae_of_all _ (fun n => by simpa only [Real.norm_eq_abs] using hA n))).integrable le_top
  have hi : Integrable (fun n : ℕ => (n : ℝ) * f n) (poissonMeasure r) := by
    rw [integrable_poissonMeasure_iff]
    let q (n : ℕ) : ℝ := Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / n.factorial
    have hq (n : ℕ) : q (n+1) * ((n : ℝ)+1) = (r : ℝ) * q n := by
      have hn : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
      dsimp [q]
      rw [pow_succ, Nat.factorial_succ]
      push_cast
      field_simp [hn.ne', show (n : ℝ) + 1 ≠ 0 by positivity]
    change Summable (fun n => q n * ‖(n : ℝ) * f n‖)
    apply (summable_nat_add_iff 1).mp
    have hstep (n : ℕ) : q (n+1) * ‖((n+1 : ℕ) : ℝ) * f (n+1)‖ =
        (r : ℝ) * (q n * ‖f (n+1)‖) := by
      rw [norm_mul, Real.norm_of_nonneg (Nat.cast_nonneg _), Nat.cast_add, Nat.cast_one, ← mul_assoc, hq]
      ring
    simp_rw [hstep]
    have hf' : Integrable (fun n => f (n+1)) (poissonMeasure r) :=
      (memLp_top_of_bound Measurable.of_discrete.aestronglyMeasurable A
        (ae_of_all _ (fun n => by simpa only [Real.norm_eq_abs] using hA (n+1)))).integrable le_top
    exact ((integrable_poissonMeasure_iff.mp hf').mul_left _)
  simp_rw [sub_mul]
  rw [integral_sub hi (hf.const_mul (r : ℝ)), integral_const_mul,
    poisson_count_shift_integral r f A hA, mul_sub]

end Diffuse
