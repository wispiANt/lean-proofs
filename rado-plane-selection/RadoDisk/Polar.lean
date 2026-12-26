module

public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Integral.Prod
open MeasureTheory Set Real
open scoped ENNReal
public section
noncomputable section
namespace DiskSelection

@[expose] def slice (S : Set ℂ) (t : ℝ) : ℝ :=
  ∫ r in Ioi (0:ℝ), r • S.indicator (fun _ => (1:ℝ)) (Complex.polarCoord.symm (r,t))

theorem polar_area {S : Set ℂ} {R : ℝ} (hs : MeasurableSet S)
    (hb : ∀ z ∈ S, ‖z‖ ≤ R) :
    IntegrableOn (slice S) (Ioo (-π) π) ∧
    (∫ t in Ioo (-π) π, slice S t) = volume.real S := by
  let g : ℝ × ℝ → ℝ := fun p =>
    p.1 • S.indicator (fun _ => (1:ℝ)) (Complex.polarCoord.symm p)
  let A := Complex.polarCoord.symm ⁻¹' S
  have hc : Continuous (fun p : ℝ × ℝ => Complex.polarCoord.symm p) := by
    simp_rw [Complex.polarCoord_symm_apply]
    fun_prop
  have ha : MeasurableSet A := hs.preimage hc.measurable
  have hi : Integrable g ((volume.restrict (Ioi (0:ℝ))).prod
      (volume.restrict (Ioo (-π) π))) := by
    have hg : g = A.indicator Prod.fst := by
      funext p
      by_cases h : p ∈ A
      · rw [Set.indicator_of_mem h]
        change Complex.polarCoord.symm p ∈ S at h
        unfold g
        rw [Set.indicator_of_mem h, smul_eq_mul, mul_one]
      · rw [Set.indicator_of_notMem h]
        change Complex.polarCoord.symm p ∉ S at h
        unfold g
        rw [Set.indicator_of_notMem h, smul_zero]
    rw [hg, Measure.prod_restrict, ← Measure.volume_eq_prod, integrable_indicator_iff ha,
      IntegrableOn, Measure.restrict_restrict ha]
    apply (continuous_fst.continuousOn.integrableOn_compact
      ((isCompact_Icc (a := (0:ℝ)) (b := R)).prod
        (isCompact_Icc (a := -π) (b := π)))).mono_set
    rintro p ⟨hp, hp₁, hp₂⟩
    have h := hb _ hp
    rw [Complex.norm_polarCoord_symm] at h
    exact ⟨⟨le_of_lt hp₁, (le_abs_self _).trans h⟩, Ioo_subset_Icc_self hp₂⟩
  refine ⟨hi.integral_prod_right, ?_⟩
  have h := Complex.integral_comp_polarCoord_symm (S.indicator (fun _ => (1:ℝ)))
  rw [polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict] at h
  exact (integral_prod_symm g hi).symm.trans (h.trans (integral_indicator_one hs))

end DiskSelection
