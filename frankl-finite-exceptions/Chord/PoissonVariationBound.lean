module

public import Chord.PoissonAddition

@[expose] public section

/-! A uniform bound for removing one finite piece of an intensity. The
convolution changes every measurable event by at most the probability of
at least one new jump. -/

open MeasureTheory ProbabilityTheory
open scoped MeasureTheory NNReal

namespace Chord

theorem poissonAverage_dist_zero_le (r : ℝ≥0) (a : ℕ → ℝ)
    (ha : ∀ n, a n ∈ Set.Icc (0 : ℝ) 1) :
    |poissonAverage r a-a 0| ≤ 1-Real.exp (-r) := by
  let P (n : ℕ) := (poissonMeasure r).real {n}
  let Q (n : ℕ) := P n*a n
  have hP : HasSum P 1 := by
    simpa only [P,poissonMeasure_real_singleton] using hasSum_one_poissonMeasure r
  have hQ₀ (n : ℕ) : 0 ≤ Q n := mul_nonneg measureReal_nonneg (ha n).1
  have hQP (n : ℕ) : Q n ≤ P n := mul_le_of_le_one_right measureReal_nonneg (ha n).2
  have hQ := Summable.of_nonneg_of_le hQ₀ hQP hP.summable
  have hsplitP := hP.summable.sum_add_tsum_nat_add 1
  rw [Finset.sum_range_one,hP.tsum_eq] at hsplitP
  have hsplitQ := hQ.sum_add_tsum_nat_add 1
  rw [Finset.sum_range_one] at hsplitQ
  have hK₀ : 0 ≤ ∑' n, Q (n+1) := tsum_nonneg (fun n => hQ₀ (n+1))
  have hK₁ : (∑' n, Q (n+1)) ≤ ∑' n, P (n+1) :=
    ((summable_nat_add_iff 1).mpr hQ).tsum_le_tsum (fun n => hQP (n+1))
      ((summable_nat_add_iff 1).mpr hP.summable)
  have he : P 0 = Real.exp (-r) := by simp [P,poissonMeasure_real_singleton]
  have hP₁ : 0 ≤ 1-P 0 := by
    rw [he]
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr r.coe_nonneg))
  have hpos := mul_nonneg hP₁ (ha 0).1
  have hle := mul_le_of_le_one_right hP₁ (ha 0).2
  change |(∑' n, Q n)-a 0| ≤ 1-Real.exp (-r)
  rw [← hsplitQ,← he, abs_le]
  dsimp only [Q]
  constructor <;> linarith only [hK₀,hK₁,hsplitP,hpos,hle]

theorem conv_compoundPoissonLaw_event (P μ : Measure ℝ) [IsProbabilityMeasure P]
    [IsProbabilityMeasure μ] (r : ℝ≥0) {E : Set ℝ} (hE : MeasurableSet E) :
    (P ∗ compoundPoissonLaw r μ).real E =
      poissonAverage r (fun n => (P ∗ iidSumLaw n μ).real E) := by
  let g := E.indicator (1 : ℝ → ℝ)
  have hg (Q : Measure ℝ) [IsFiniteMeasure Q] : Integrable g Q :=
    (integrable_const 1).indicator hE
  have hprob : IsProbabilityMeasure (P ∗ compoundPoissonLaw r μ) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop : Measurable
      (fun q : ℝ × ℝ => q.1+q.2)).aemeasurable).mpr inferInstance
  have hI := hg (P ∗ compoundPoissonLaw r μ)
  rw [conv_compoundPoissonLaw P μ r] at hI
  rw [← integral_indicator_one hE, conv_compoundPoissonLaw P μ r,integral_sum_measure hI,poissonAverage]
  apply tsum_congr
  intro n
  rw [integral_smul_measure, integral_indicator_one hE, smul_eq_mul]
  rfl

theorem conv_compoundPoissonLaw_event_dist_le (P μ : Measure ℝ)
    [IsProbabilityMeasure P] [IsProbabilityMeasure μ] (r : ℝ≥0) {E : Set ℝ}
    (hE : MeasurableSet E) :
    |(P ∗ compoundPoissonLaw r μ).real E-P.real E| ≤ 1-Real.exp (-r) := by
  let a (n : ℕ) := (P ∗ iidSumLaw n μ).real E
  have ha (n : ℕ) : a n ∈ Set.Icc (0 : ℝ) 1 := by
    have hprob : IsProbabilityMeasure (P ∗ iidSumLaw n μ) :=
      (Measure.isProbabilityMeasure_map_iff (by fun_prop : Measurable
        (fun q : ℝ × ℝ => q.1+q.2)).aemeasurable).mpr inferInstance
    exact ⟨measureReal_nonneg,measureReal_le_one⟩
  have h₀ : a 0 = P.real E := by
    dsimp only [a]
    rw [iidSumLaw_zero,Measure.conv_dirac_zero]
  rw [conv_compoundPoissonLaw_event P μ r hE,← h₀]
  exact poissonAverage_dist_zero_le r a ha

end Chord
