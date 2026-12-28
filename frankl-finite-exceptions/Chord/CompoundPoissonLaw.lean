module

public import Chord.FiniteVariation
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

@[expose] public section

/-! A finite-rate compound Poisson law as a Poisson mixture of
the iid sum laws. -/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace Chord

noncomputable def compoundPoissonLaw (r : ℝ≥0) (μ : Measure ℝ) : Measure ℝ :=
  Measure.sum fun n => (poissonMeasure r {n}) • iidSumLaw n μ

instance compoundPoissonLaw_isProbability (r : ℝ≥0) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (compoundPoissonLaw r μ) := by
  constructor
  rw [compoundPoissonLaw, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
  simp_rw [poissonMeasure_singleton]
  have h : poissonMeasure r Set.univ = ∑' n : ℕ,
      ENNReal.ofReal (Real.exp (-r)*(r : ℝ)^n/n.factorial) := by
    rw [poissonMeasure, Measure.sum_apply _ MeasurableSet.univ]
    simp
  exact h.symm.trans measure_univ

theorem compoundPoissonLaw_nonneg (r : ℝ≥0) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ y ∂μ, 0 ≤ y) : ∀ᵐ y ∂compoundPoissonLaw r μ, 0 ≤ y := by
  unfold compoundPoissonLaw
  exact Measure.ae_sum_iff.mpr fun n => Measure.ae_smul_measure (iidSumLaw_nonneg n hμ) _

theorem laplace_compoundPoissonLaw (r : ℝ≥0) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ y ∂μ, 0 ≤ y) {t : ℝ} (ht : 0 ≤ t) :
    laplace (compoundPoissonLaw r μ) t = Real.exp (r*(laplace μ t-1)) := by
  let P := compoundPoissonLaw r μ
  let f (y : ℝ) := Real.exp (-t*y)
  have hfn : Measurable f := by dsimp [f]; fun_prop
  have hi : Integrable f P :=
    (integrable_const (1 : ℝ)).mono_nonneg hfn.aestronglyMeasurable
      (ae_of_all _ fun _ => (Real.exp_pos _).le)
      ((compoundPoissonLaw_nonneg r μ hμ).mono fun y hy =>
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) hy))
  change (∫ y, f y ∂P) = _
  change (∫ y, f y ∂Measure.sum (fun n => (poissonMeasure r {n}) • iidSumLaw n μ)) = _
  rw [integral_sum_measure hi]
  have he (n : ℕ) :
      (∫ y, f y ∂(poissonMeasure r {n}) • iidSumLaw n μ) =
        Real.exp (-r) * ((r : ℝ)*laplace μ t)^n/n.factorial := by
    rw [integral_smul_measure, smul_eq_mul]
    change (poissonMeasure r).real {n} * laplace (iidSumLaw n μ) t = _
    rw [poissonMeasure_real_singleton, iidSumLaw_laplace, mul_pow]
    ring
  simp_rw [he]
  simp_rw [mul_div_assoc]
  rw [tsum_mul_left]
  have h := (NormedSpace.expSeries_div_hasSum_exp ((r : ℝ)*laplace μ t)).tsum_eq
  rw [h, ← Real.exp_eq_exp_ℝ, ← Real.exp_add]
  congr 1
  ring

end Chord
