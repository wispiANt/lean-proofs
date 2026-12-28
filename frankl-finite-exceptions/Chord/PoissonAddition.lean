module

public import Chord.CompoundPoissonLaw
public import Chord.PoissonOneJump

@[expose] public section

/-! Adding an independent small-rate compound Poisson law to an existing
sum. The derivative of the cutoff is its one-jump change. -/

open MeasureTheory ProbabilityTheory
open scoped MeasureTheory NNReal

namespace Chord

theorem iidSumLaw_zero (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    iidSumLaw 0 μ = Measure.dirac 0 := by
  unfold iidSumLaw
  simp

theorem iidSumLaw_one (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    iidSumLaw 1 μ = μ := by
  unfold iidSumLaw
  rw [show (fun y : Fin 1 → ℝ => ∑ i, y i) = Function.eval 0 by funext y; simp]
  exact (measurePreserving_eval (fun _ : Fin 1 => μ) 0).map_eq

theorem conv_compoundPoissonLaw (P μ : Measure ℝ) [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    (r : ℝ≥0) :
    P ∗ compoundPoissonLaw r μ =
      Measure.sum (fun n => (poissonMeasure r {n}) • (P ∗ iidSumLaw n μ)) := by
  let f (q : ℝ × ℝ) := q.1+q.2
  have hf : Measurable f := by dsimp [f]; fun_prop
  have h (n : ℕ) :
      P ∗ ((poissonMeasure r {n}) • iidSumLaw n μ) =
        (poissonMeasure r {n}) • (P ∗ iidSumLaw n μ) := Measure.conv_smul_right _ _ _
  conv_lhs =>
    rw [Measure.conv, compoundPoissonLaw, Measure.prod_sum_right, Measure.map_sum hf.aemeasurable]
  exact congrArg Measure.sum (funext h)

theorem conv_compoundPoissonLaw_cutoff (P μ : Measure ℝ) [IsProbabilityMeasure P]
    [IsProbabilityMeasure μ] (r : ℝ≥0) (b : ℝ) :
    (P ∗ compoundPoissonLaw r μ).real (Set.Iic b) =
      poissonAverage r (fun n => (P ∗ iidSumLaw n μ).real (Set.Iic b)) := by
  let g := (Set.Iic b).indicator (1 : ℝ → ℝ)
  have hg (Q : Measure ℝ) [IsFiniteMeasure Q] : Integrable g Q :=
    (integrable_const 1).indicator measurableSet_Iic
  have hprob : IsProbabilityMeasure (P ∗ compoundPoissonLaw r μ) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop : Measurable
      (fun q : ℝ × ℝ => q.1+q.2)).aemeasurable).mpr inferInstance
  have hI := hg (P ∗ compoundPoissonLaw r μ)
  rw [conv_compoundPoissonLaw P μ r] at hI
  rw [← integral_indicator_one measurableSet_Iic, conv_compoundPoissonLaw P μ r,
    integral_sum_measure hI, poissonAverage]
  apply tsum_congr
  intro n
  rw [integral_smul_measure, integral_indicator_one measurableSet_Iic, smul_eq_mul]
  rfl

theorem laplace_conv (P Q : Measure ℝ) [IsFiniteMeasure P] [IsFiniteMeasure Q] (t : ℝ) :
    laplace (P ∗ Q) t = laplace P t*laplace Q t := by
  unfold laplace Measure.conv
  rw [integral_map (by fun_prop : Measurable (fun q : ℝ × ℝ => q.1+q.2)).aemeasurable
    (f := fun y : ℝ => Real.exp (-t*y)) (by fun_prop)]
  simp_rw [mul_add,Real.exp_add]
  exact integral_prod_mul (fun x : ℝ => Real.exp (-t*x)) (fun y : ℝ => Real.exp (-t*y))

theorem poissonSum_conv_intensity_add {c : ℝ} {ν η P Q : Measure ℝ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hν : Integrable (fun w : ℝ => w) ν) (hη : Integrable (fun w : ℝ => w) η)
    (hsν : ∀ᵐ w ∂ν, 0 ≤ w) (hsη : ∀ᵐ w ∂η, 0 ≤ w)
    (hP : PoissonSum P c ν id) (hQ : PoissonSum Q c η id) :
    PoissonSum (P ∗ Q) c (ν+η) id := by
  refine ⟨measurable_id, ?_, fun t ht => ?_⟩
  · have hadd : Measurable (fun z : ℝ × ℝ => z.1+z.2) := by fun_prop
    apply (ae_map_iff hadd.aemeasurable (measurableSet_le measurable_const measurable_id)).mpr
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hP.2.1,
      Measure.quasiMeasurePreserving_snd.ae hQ.2.1] with z hz₁ hz₂
    exact add_nonneg hz₁ hz₂
  · change laplace (P ∗ Q) t = _
    rw [laplace_conv]
    have hp : laplace P t = _ := hP.2.2 t ht
    have hq : laplace Q t = _ := hQ.2.2 t ht
    rw [hp, hq, ← Real.exp_add]
    have hIν := exp_deficit_integrable hν hsν ht
    have hIη := exp_deficit_integrable hη hsη ht
    rw [integral_add_measure hIν hIη, mul_add]

end Chord
