module

public import Chord.PoissonMarkCount
public import Chord.PoissonJPositive

@[expose] public section

/-! Integrability and the centered cutoff moment of the Poisson count. -/

open MeasureTheory Set ProbabilityTheory
open scoped MeasureTheory NNReal ENNReal

namespace Chord

theorem poissonMeasure_succ_mul_real (r : ℝ≥0) (n : ℕ) :
    (poissonMeasure r).real {n+1} * ((n+1 : ℕ) : ℝ) =
      (r : ℝ)*(poissonMeasure r).real {n} := by
  have h := congrArg ENNReal.toReal (poissonMeasure_succ_mul_count r n)
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.coe_toReal,measureReal_def] using h

theorem poissonMeasure_integrable_count (r : ℝ≥0) :
    Integrable (fun n : ℕ => (n : ℝ)) (poissonMeasure r) := by
  rw [integrable_poissonMeasure_iff]
  simp only [Real.norm_of_nonneg (Nat.cast_nonneg _),← poissonMeasure_real_singleton]
  apply (summable_nat_add_iff 1).mp
  apply ((hasSum_one_poissonMeasure r).summable.mul_left (r : ℝ)).congr
  intro n
  simpa only [poissonMeasure_real_singleton] using (poissonMeasure_succ_mul_real r n).symm

theorem poisson_count_centered_sum_eq (r : ℝ≥0) (k : ℕ) :
    ∑ n ∈ Finset.range (k+1), (poissonMeasure r).real {n}*((r : ℝ)-n) =
      (r : ℝ)*poissonSlope k r := by
  induction k with
  | zero =>
    simp [poissonSlope,poissonMeasure_real_singleton,mul_comm]
  | succ k ih =>
    rw [Finset.sum_range_succ,ih,mul_sub,poissonMeasure_succ_mul_real,
      poissonMeasure_real_singleton r k,poissonMeasure_real_singleton r (k+1)]
    unfold poissonSlope
    ring

end Chord
