module

import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Joined.GaussianHalfspace
public import Joined.GaussianMoments
public import Joined.GaussianMonotone

@[expose] public section

/-! Gaussian first moments when the cutoff depends on the end counts. -/

open Set MeasureTheory ProbabilityTheory Finset
open scoped ENNReal RealInnerProductSpace symmDiff
noncomputable section

namespace Diffuse

def sectionTestSet {T : Type*} {M : ℕ} (z : T → ℝ) (v : Vec M) (a : ℝ) :
    Set (T × Vec M) := {x | z x.1+⟪v,x.2⟫ ≤ a}

theorem sectionTestSet_measurable {T : Type*} [MeasurableSpace T] {M : ℕ}
    (z : T → ℝ) (hz : Measurable z) (v : Vec M) (a : ℝ) :
    MeasurableSet (sectionTestSet z v a) :=
  measurableSet_le ((hz.comp measurable_fst).add
    ((innerSL ℝ v).continuous.measurable.comp measurable_snd)) measurable_const

theorem section_test_first_moment {T : Type*} [Fintype T] [MeasurableSpace T] [DiscreteMeasurableSpace T]
    {M : ℕ} (π : PMF T) (z : T → ℝ) (v : Vec M) (hv : ‖v‖ ≠ 0) (a : ℝ) :
    (∫ x in sectionTestSet z v a, x.2 ∂π.toMeasure.prod (stdGaussian (Vec M))) =
      -(∑ τ, (π τ).toReal*gaussianPDFReal 0 1 ((a-z τ)/‖v‖)) • (‖v‖⁻¹ • v) := by
  let γ := stdGaussian (Vec M)
  let e := ‖v‖⁻¹ • v
  let E := sectionTestSet z v a
  have he : ‖e‖ = 1 := norm_smul_inv_norm (norm_ne_zero_iff.mp hv)
  have hE := sectionTestSet_measurable z Measurable.of_discrete v a
  have hgi : Integrable (fun x : Vec M => x) γ := IsGaussian.integrable_id
  rw [← integral_indicator hE,integral_prod _ ((hgi.comp_snd π.toMeasure).indicator hE)]
  have hf (τ : T) :
      (∫ g, E.indicator Prod.snd (τ,g) ∂γ) =
        -gaussianPDFReal 0 1 ((a-z τ)/‖v‖) • e := by
    let A : Set (Vec M) := {g | ⟪e,g⟫ ≤ (a-z τ)/‖v‖}
    have hm : MeasurableSet A :=
      measurableSet_le (innerSL ℝ e).continuous.measurable measurable_const
    have hs : (fun g => E.indicator Prod.snd (τ,g)) = A.indicator id := by
      funext g
      have heq : (τ,g) ∈ E ↔ g ∈ A := by
        change z τ+⟪v,g⟫ ≤ a ↔ ⟪‖v‖⁻¹ • v,g⟫ ≤ (a-z τ)/‖v‖
        rw [real_inner_smul_left,← div_eq_inv_mul,div_le_div_iff_of_pos_right (norm_pos_iff.mpr (norm_ne_zero_iff.mp hv))]
        constructor <;> intro h <;> linarith only [h]
      by_cases h : g ∈ A
      · simp only [indicator_of_mem h,indicator_of_mem (heq.mpr h),id_eq]
      · simp only [indicator_of_notMem h,indicator_of_notMem (heq.not.mpr h)]
    rw [hs,integral_indicator hm]
    exact stdGaussian_halfspace_first_moment e he _
  change (∫ τ, ∫ g, E.indicator Prod.snd (τ,g) ∂γ ∂π.toMeasure) = _
  simp_rw [hf]
  rw [integral_fintype Integrable.of_finite]
  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),measureReal_def,smul_smul,
    mul_neg,← Finset.sum_neg_distrib,← Finset.sum_smul]
  rw [show e = ‖v‖⁻¹ • v from rfl,smul_smul]

end Diffuse
