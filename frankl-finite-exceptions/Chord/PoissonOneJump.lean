module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! The first-order effect of adding an independent small-rate
compound Poisson sum, with a uniform remainder for bounded tests. -/

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped Topology NNReal

namespace Chord

noncomputable def poissonAverage (r : ℝ≥0) (a : ℕ → ℝ) : ℝ :=
  ∑' n : ℕ, (poissonMeasure r).real {n}*a n

theorem poissonAverage_remainder (r : ℝ≥0) (a : ℕ → ℝ) (ha : ∀ n, a n ∈ Set.Icc (0 : ℝ) 1) :
    |poissonAverage r a - Real.exp (-r)*(a 0+(r : ℝ)*a 1)| ≤
      1-Real.exp (-r)*(1+(r : ℝ)) := by
  let p (n : ℕ) := (poissonMeasure r).real {n}
  let q (n : ℕ) := p n*a n
  have hP : HasSum p 1 := by
    simpa only [p, poissonMeasure_real_singleton] using hasSum_one_poissonMeasure r
  have hq₀ (n : ℕ) : 0 ≤ q n := mul_nonneg measureReal_nonneg (ha n).1
  have hqp (n : ℕ) : q n ≤ p n := mul_le_of_le_one_right measureReal_nonneg (ha n).2
  have hQ : Summable q := Summable.of_nonneg_of_le hq₀ hqp hP.summable
  have hqsplit := hQ.sum_add_tsum_nat_add 2
  have hpsplit := hP.summable.sum_add_tsum_nat_add 2
  have hp01 : p 0 + p 1 = Real.exp (-r)*(1+(r : ℝ)) := by
    simp [p, poissonMeasure_real_singleton]
    ring
  have hq01 : q 0 + q 1 = Real.exp (-r)*(a 0+(r : ℝ)*a 1) := by
    simp [q,p,poissonMeasure_real_singleton]
    ring
  rw [Finset.sum_range_succ, Finset.sum_range_one, hp01, hP.tsum_eq] at hpsplit
  rw [Finset.sum_range_succ, Finset.sum_range_one, hq01] at hqsplit
  have htail₀ : 0 ≤ ∑' n, q (n+2) := tsum_nonneg (fun _ => hq₀ _)
  have htail : (∑' n, q (n+2)) ≤ ∑' n, p (n+2) :=
    ((summable_nat_add_iff 2).mpr hQ).tsum_le_tsum (fun _ => hqp _)
      ((summable_nat_add_iff 2).mpr hP.summable)
  change |(∑' n, q n) - Real.exp (-r)*(a 0+(r : ℝ)*a 1)| ≤ _
  rw [← hqsplit, add_sub_cancel_left, abs_of_nonneg htail₀]
  linarith only [htail,hpsplit]

end Chord
