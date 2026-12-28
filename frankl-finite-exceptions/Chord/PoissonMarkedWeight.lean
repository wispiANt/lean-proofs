module

public import Chord.PoissonMarkCount

@[expose] public section

/-! Weighting a marked joint law by its count adds one independent
mark to the marginal law of the sum. -/

open MeasureTheory ProbabilityTheory Set
open scoped MeasureTheory NNReal ENNReal

namespace Chord

private theorem measure_sum_succ_of_zero {Ω : Type*} [MeasurableSpace Ω] (P : ℕ → Measure Ω)
    (hP : P 0 = 0) : Measure.sum P = Measure.sum (fun n => P (n+1)) := by
  ext A hA
  simp_rw [Measure.sum_apply _ hA]
  rw [tsum_eq_zero_add' CompleteLattice.summable,hP,zero_apply,zero_add]

private theorem conv_sum_left {ι : Type*} (P : ι → Measure ℝ) (μ : Measure ℝ) [SFinite μ] :
    Measure.sum P ∗ μ = Measure.sum (fun n => P n ∗ μ) := by
  unfold Measure.conv
  rw [Measure.prod_sum_left,Measure.map_sum (by fun_prop)]

private theorem measure_smul_sum {ι Ω : Type*} [MeasurableSpace Ω] (c : ℝ≥0∞) (P : ι → Measure Ω) :
    c • Measure.sum P = Measure.sum (fun n => c • P n) := by
  ext A hA
  simp only [smul_apply,smul_eq_mul,Measure.sum_apply _ hA,ENNReal.tsum_mul_left]

theorem poissonMarkJoint_weighted_map_snd (Q μ : Measure ℝ)
    [IsProbabilityMeasure Q] [IsProbabilityMeasure μ] (hμ : ∀ᵐ y ∂μ, 0 ≤ y) (r : ℝ≥0) :
    ((poissonMarkJoint Q μ r).withDensity (fun z => (z.1 : ℝ≥0∞))).map Prod.snd =
      (r : ℝ≥0∞) • ((Q ∗ compoundPoissonLaw r μ) ∗ μ) := by
  let R (n : ℕ) := Q ∗ iidSumLaw n μ
  let J (n : ℕ) := (R n).map (fun s => (n,s))
  let F (n : ℕ) := (poissonMeasure r {n}*(n : ℝ≥0∞)) • R n
  have hJ (n : ℕ) : (J n).withDensity (fun z => (z.1 : ℝ≥0∞)) =
      (n : ℝ≥0∞) • J n := by
    have he : (fun z : ℕ × ℝ => (z.1 : ℝ≥0∞)) =ᵐ[J n] (fun _ => (n : ℝ≥0∞)) :=
      (ae_map_iff (by fun_prop : Measurable (fun s : ℝ => (n,s))).aemeasurable
        (measurableSet_eq_fun (Measurable.of_discrete.comp measurable_fst) measurable_const)).mpr
        (ae_of_all _ fun _ => rfl)
    rw [withDensity_congr_ae he,withDensity_const]
  have hMap (n : ℕ) : (J n).map Prod.snd = R n := by
    unfold J
    rw [Measure.map_map measurable_snd (by fun_prop)]
    exact Measure.map_id
  have h' : ((poissonMarkJoint Q μ r).withDensity (fun z => (z.1 : ℝ≥0∞))).map Prod.snd =
      Measure.sum F := by
    unfold poissonMarkJoint
    change ((Measure.sum (fun n => poissonMeasure r {n} • J n)).withDensity
      (fun z => (z.1 : ℝ≥0∞))).map Prod.snd = _
    rw [withDensity_sum,Measure.map_sum measurable_snd.aemeasurable]
    apply congrArg Measure.sum
    funext n
    rw [withDensity_smul_measure,hJ,← mul_smul,Measure.map_smul _ measurable_snd.aemeasurable,hMap]
  rw [h',measure_sum_succ_of_zero F (by simp [F]),conv_compoundPoissonLaw,conv_sum_left,measure_smul_sum]
  apply congrArg Measure.sum
  funext n
  unfold F R
  rw [poissonMeasure_succ_mul_count,Measure.conv_smul_left,smul_smul,iidSumLaw_succ_of_nonneg μ hμ,
    Measure.conv_assoc]

end Chord
