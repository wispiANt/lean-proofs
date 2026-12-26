module
public import RadoDisk.Polar
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public section
noncomputable section
namespace DiskSelection
open MeasureTheory Real Set

/-- A ray may have gaps. Only containment in the interval is needed. -/
theorem slice_bound {S : Set ℂ} {t l u : ℝ} (hs : MeasurableSet S) (hl : 0 ≤ l)
    (hu : l ≤ u) (h : ∀ r : ℝ, 0 < r → Complex.polarCoord.symm (r,t) ∈ S → l < r ∧ r ≤ u) :
    slice S t ≤ (u^2-l^2)/2 := by
  let A := {r : ℝ | Complex.polarCoord.symm (r,t) ∈ S}
  have hc : Continuous (fun r : ℝ => Complex.polarCoord.symm (r,t)) := by
    simp_rw [Complex.polarCoord_symm_apply]
    fun_prop
  have ha : MeasurableSet A := hs.preimage hc.measurable
  have eq : (fun r : ℝ => r • S.indicator (fun _ => (1:ℝ))
      (Complex.polarCoord.symm (r,t))) = A.indicator (fun r => r) := by
    funext r
    by_cases hr : r ∈ A
    · rw [indicator_of_mem hr]
      change Complex.polarCoord.symm (r,t) ∈ S at hr
      rw [indicator_of_mem hr, smul_eq_mul, mul_one]
    · rw [indicator_of_notMem hr]
      change Complex.polarCoord.symm (r,t) ∉ S at hr
      rw [indicator_of_notMem hr, smul_zero]
  unfold slice
  rw [eq, setIntegral_indicator ha, ← integral_id, intervalIntegral.integral_of_le hu]
  apply setIntegral_mono_set
  · exact (continuous_id.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact hl.trans hr.1.le
  · exact Filter.Eventually.of_forall fun r hr => h r hr.1 hr.2
end DiskSelection
