module

public import Chord.PoissonAddition
public import Chord.PoissonSizeBias

@[expose] public section

/-! Counting the finite-rate marked part of a Poisson sum. The joint
law retains the jump count together with the total of both parts. -/

open MeasureTheory ProbabilityTheory Set
open scoped MeasureTheory NNReal ENNReal

namespace Chord

theorem iidSumLaw_succ_of_nonneg (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ y ∂μ, 0 ≤ y) (n : ℕ) :
    iidSumLaw (n+1) μ = iidSumLaw n μ ∗ μ := by
  have hN : ∀ᵐ y ∂(iidSumLaw n μ ∗ μ), 0 ≤ y := by
    unfold Measure.conv
    apply (ae_map_iff (by fun_prop) measurableSet_Ici).mpr
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (iidSumLaw_nonneg n hμ),
      Measure.quasiMeasurePreserving_snd.ae hμ] with y hy₀ hy₁
    exact add_nonneg hy₀ hy₁
  have : IsProbabilityMeasure (iidSumLaw n μ ∗ μ) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop : Measurable
      (fun p : ℝ × ℝ => p.1+p.2)).aemeasurable).mpr inferInstance
  apply ext_of_laplace_eq (iidSumLaw_nonneg _ hμ) hN
  intro k
  rw [laplace_conv,iidSumLaw_laplace,iidSumLaw_laplace,pow_succ]

theorem poissonMeasure_succ_mul_count (r : ℝ≥0) (n : ℕ) :
    (poissonMeasure r {n+1}) * (n+1 : ℕ) = (r : ℝ≥0∞)*poissonMeasure r {n} := by
  have h (j : ℕ) : poissonMeasure r {j} =
      ENNReal.ofReal (Real.exp (-r)*(r : ℝ)^j/j.factorial) := by
    rw [← ofReal_measureReal (measure_ne_top _ _),poissonMeasure_real_singleton]
  rw [h,h]
  rw [show ((n+1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((n+1 : ℕ) : ℝ) from (ENNReal.ofReal_natCast (n+1)).symm,
    show (r : ℝ≥0∞) = ENNReal.ofReal (r : ℝ) by simp,
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [Nat.factorial_succ,pow_succ]
  push_cast
  field_simp

noncomputable def poissonMarkJoint (Q μ : Measure ℝ) (r : ℝ≥0) : Measure (ℕ × ℝ) :=
  Measure.sum (fun n => (poissonMeasure r {n}) •
    (Q ∗ iidSumLaw n μ).map (fun s => (n,s)))

theorem poissonMarkJoint_map_snd (Q μ : Measure ℝ) [IsProbabilityMeasure Q]
    [IsProbabilityMeasure μ] (r : ℝ≥0) :
    (poissonMarkJoint Q μ r).map Prod.snd = Q ∗ compoundPoissonLaw r μ := by
  rw [poissonMarkJoint,Measure.map_sum measurable_snd.aemeasurable,conv_compoundPoissonLaw]
  apply congrArg Measure.sum
  funext n
  rw [Measure.map_smul _ measurable_snd.aemeasurable,Measure.map_map measurable_snd (by fun_prop)]
  exact congrArg (fun R : Measure ℝ => poissonMeasure r {n} • R) Measure.map_id

theorem poissonMarkJoint_map_fst (Q μ : Measure ℝ) [IsProbabilityMeasure Q]
    [IsProbabilityMeasure μ] (r : ℝ≥0) :
    (poissonMarkJoint Q μ r).map Prod.fst = poissonMeasure r := by
  classical
  rw [poissonMarkJoint,Measure.map_sum measurable_fst.aemeasurable]
  have hprob (n : ℕ) : IsProbabilityMeasure (Q ∗ iidSumLaw n μ) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop : Measurable
      (fun p : ℝ × ℝ => p.1+p.2)).aemeasurable).mpr inferInstance
  have h (n : ℕ) : (((Q ∗ iidSumLaw n μ).map (fun s => (n,s))).map Prod.fst) = Measure.dirac n := by
    rw [Measure.map_map measurable_fst (by fun_prop)]
    have := hprob n
    change (Q ∗ iidSumLaw n μ).map (fun _ : ℝ => n) = Measure.dirac n
    rw [Measure.map_const,measure_univ,one_smul]
  simp_rw [Measure.map_smul _ measurable_fst.aemeasurable,h]
  exact Measure.sum_smul_dirac _

end Chord
