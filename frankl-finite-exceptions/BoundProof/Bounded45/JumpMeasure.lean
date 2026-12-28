module

public import BoundProof.Bounded45.WeightedLimit
public import Chord.PoissonLawExistence
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

/-! Recover the jump intensity and the atom of drift from the finite weighted
measure on the closed interval. -/

namespace Bounded45

open Filter MeasureTheory
open scoped Topology ENNReal

noncomputable def jumpMeasure (Q : Measure ℝ) : Measure ℝ :=
  (Q.restrict (Set.Ioc 0 1)).withDensity (fun w => ((w⁻¹).toNNReal : ℝ≥0∞))

private theorem measurable_jumpDensity : Measurable (fun w : ℝ => (w⁻¹).toNNReal) :=
  measurable_real_toNNReal.comp measurable_inv

theorem jumpMeasure_support (Q : Measure ℝ) :
    ∀ᵐ w ∂jumpMeasure Q, w ∈ Set.Ioc (0 : ℝ) 1 := by
  exact (withDensity_absolutelyContinuous _ _) (ae_restrict_mem measurableSet_Ioc)

theorem jumpMeasure_weight_integrable (Q : Measure ℝ) [IsFiniteMeasure Q] :
    Integrable (fun w => w) (jumpMeasure Q) := by
  unfold jumpMeasure
  apply (integrable_withDensity_iff_integrable_coe_smul measurable_jumpDensity).2
  apply (integrable_const (1 : ℝ)).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := Q)] with w hw
  change 1 = ((w⁻¹).toNNReal : ℝ) * w
  rw [Real.coe_toNNReal _ (inv_nonneg.mpr hw.1.le), inv_mul_cancel₀ hw.1.ne']

theorem jumpMeasure_firstMoment (Q : Measure ℝ) [IsFiniteMeasure Q] :
    (∫ w, w ∂jumpMeasure Q) = Q.real (Set.Ioc (0 : ℝ) 1) := by
  unfold jumpMeasure
  rw [integral_withDensity_eq_integral_smul measurable_jumpDensity]
  calc
    _ = ∫ _w : ℝ, (1 : ℝ) ∂Q.restrict (Set.Ioc 0 1) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := Q)] with w hw
      change ((w⁻¹).toNNReal : ℝ) * w = 1
      rw [Real.coe_toNNReal _ (inv_nonneg.mpr hw.1.le), inv_mul_cancel₀ hw.1.ne']
    _ = _ := by simp [Measure.real, Measure.restrict_apply]

theorem jumpMeasure_kernel (Q : Measure ℝ) [IsFiniteMeasure Q] (a : ℝ) :
    (∫ w, Real.exp (-a * w) - 1 ∂jumpMeasure Q) =
      -(∫ w in Set.Ioc (0 : ℝ) 1, laplaceKernel a w ∂Q) := by
  unfold jumpMeasure
  rw [integral_withDensity_eq_integral_smul measurable_jumpDensity, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := Q)] with w hw
  change ((w⁻¹).toNNReal : ℝ) * (Real.exp (-a * w) - 1) = -laplaceKernel a w
  rw [Real.coe_toNNReal _ (inv_nonneg.mpr hw.1.le), laplaceKernel, ite_eq_right hw.1.ne']
  ring

theorem laplaceKernel_bounds {a w : ℝ} (ha : 0 ≤ a) (hw : 0 ≤ w) :
    0 ≤ laplaceKernel a w ∧ laplaceKernel a w ≤ a := by
  by_cases hz : w = 0
  · simp [hz, laplaceKernel, ha]
  have hp : 0 < w := lt_of_le_of_ne hw (Ne.symm hz)
  have hneg : -a * w ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) hw
  rw [laplaceKernel, ite_eq_right hz]
  exact ⟨div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr hneg)) hw,
    (div_le_iff₀ hp).2 (by linarith [Real.add_one_le_exp (-a * w)])⟩

private theorem restrict_compl_zero {Q : Measure ℝ}
    (hQ : ∀ᵐ w ∂Q, w ∈ Set.Icc (0 : ℝ) 1) :
    Q.restrict ({0}ᶜ : Set ℝ) = Q.restrict (Set.Ioc 0 1) := by
  apply Measure.restrict_congr_set
  filter_upwards [hQ] with w hw
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_Ioc]
  exact ⟨fun h => ⟨lt_of_le_of_ne hw.1 (Ne.symm h), hw.2⟩, fun h => h.1.ne'⟩

theorem kernel_split {Q : Measure ℝ} [IsFiniteMeasure Q]
    (hQ : ∀ᵐ w ∂Q, w ∈ Set.Icc (0 : ℝ) 1) {a : ℝ} (ha : 0 ≤ a) :
    (∫ w, laplaceKernel a w ∂Q) = a * Q.real {0} -
      (∫ w, Real.exp (-a * w) - 1 ∂jumpMeasure Q) := by
  have hint : Integrable (laplaceKernel a) Q := by
    apply (integrable_const a).mono_nonneg (continuous_laplaceKernel a).aestronglyMeasurable
    · exact hQ.mono fun _ hw => (laplaceKernel_bounds ha hw.1).1
    · exact hQ.mono fun _ hw => (laplaceKernel_bounds ha hw.1).2
  rw [jumpMeasure_kernel, sub_neg_eq_add]
  have hsplit := integral_add_compl (μ := Q) (s := ({0} : Set ℝ)) (measurableSet_singleton 0) hint
  rw [restrict_compl_zero hQ, integral_singleton, show laplaceKernel a 0 = a by simp [laplaceKernel],
    smul_eq_mul, mul_comm] at hsplit
  exact hsplit.symm

theorem weightedMeasure_mass_split {Q : Measure ℝ} [IsFiniteMeasure Q]
    (hQ : ∀ᵐ w ∂Q, w ∈ Set.Icc (0 : ℝ) 1) :
    Q.real Set.univ = Q.real {0} + ∫ w, w ∂jumpMeasure Q := by
  rw [jumpMeasure_firstMoment]
  have h := measure_add_measure_compl (μ := Q) (measurableSet_singleton (0 : ℝ))
  have h' : Q ({0}ᶜ : Set ℝ) = Q (Set.Ioc 0 1) := by
    have he := congrArg (fun M : Measure ℝ => M Set.univ) (restrict_compl_zero hQ)
    simpa only [Measure.restrict_apply_univ] using he
  rw [h'] at h
  simpa only [Measure.real, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] using
    (congrArg ENNReal.toReal h).symm


theorem jumpMeasure_unit_to_weighted {Q : Measure ℝ} [IsFiniteMeasure Q]
    (hQ : ∀ᵐ w ∂Q, w ∈ Set.Icc (0 : ℝ) 1) (hzero : Q.real {0} = 0)
    (hunit : ∀ᵐ w ∂jumpMeasure Q, w = 1) : ∀ᵐ w ∂Q, w = 1 := by
  have h0 : Q {0} = 0 := by
    rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hzero
    exact hzero.resolve_right (measure_ne_top _ _)
  have hne : ∀ᵐ w ∂Q, w ∉ ({0} : Set ℝ) := measure_eq_zero_iff_ae_notMem.mp h0
  have hpos : ∀ᵐ w ∂Q, w ∈ Set.Ioc (0 : ℝ) 1 := by
    filter_upwards [hQ, hne] with w hw hn
    exact ⟨lt_of_le_of_ne hw.1 (Ne.symm hn), hw.2⟩
  have hrest : Q.restrict (Set.Ioc 0 1) = Q := Measure.restrict_eq_self_of_ae_mem hpos
  have h := (ae_withDensity_iff measurable_jumpDensity.coe_nnreal_ennreal).1 hunit
  rw [hrest] at h
  filter_upwards [h, hpos] with w hw hp
  apply hw
  simp only [ENNReal.coe_ne_zero]
  exact (Real.toNNReal_pos.mpr (inv_pos.mpr hp.1)).ne'


end Bounded45
