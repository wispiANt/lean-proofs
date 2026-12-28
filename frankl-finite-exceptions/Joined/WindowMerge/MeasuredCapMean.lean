module

public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Order.IntermediateValue
public import Joined.WindowMerge.MeasuredCutoffLayer

@[expose] public section

open MeasureTheory Set

namespace WindowMerge

noncomputable section

/-- On any probability space the expected value of a deterministic
cap attains every mean up to the original cutoff mean. -/
theorem measured_cap_mean {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (J : Ω → ℝ)
    (hJ : Integrable J μ) (lo hi target : ℝ) (hlohi : lo ≤ hi)
    (hclip : ∀ᵐ x ∂μ, J x ∈ Icc lo hi) (hlt : lo ≤ target)
    (hht : target ≤ ∫ x, J x ∂μ) :
    ∃ c ∈ Icc lo hi, (∫ x, min (J x) c ∂μ) = target := by
  let F (c : ℝ) := ∫ x, min (J x) c ∂μ
  have hI (c : ℝ) : Integrable (fun x => min (J x) c) μ := by
    have hm : AEMeasurable (fun x => min (J x) c) μ := hJ.aemeasurable.min aemeasurable_const
    refine (hJ.abs.add (integrable_const |c|)).mono' hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    rcases le_total (J x) c with h | h
    · rw [min_eq_left h]
      exact le_add_of_nonneg_right (abs_nonneg _)
    · rw [min_eq_right h]
      exact le_add_of_nonneg_left (abs_nonneg _)
  have hLip : LipschitzWith 1 F := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro a b
    simp only [NNReal.coe_one,one_mul,Real.dist_eq]
    change |(∫ x, min (J x) a ∂μ)-(∫ x, min (J x) b ∂μ)| ≤ |a-b|
    rw [← integral_sub (hI a) (hI b)]
    have hh : |∫ x, min (J x) a-min (J x) b ∂μ| ≤ ∫ x, |min (J x) a-min (J x) b| ∂μ := by
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (μ := μ) (fun x => min (J x) a-min (J x) b))
    refine hh.trans ?_
    have hnorm := (hI a).sub (hI b) |>.abs
    have he : (∫ _ : Ω, |a-b| ∂μ) = |a-b| := by simp [integral_const,measureReal_def]
    rw [← he]
    refine integral_mono hnorm (integrable_const _) fun x => ?_
    simpa only [sub_self,abs_zero,max_eq_right (abs_nonneg (a-b))] using
      abs_min_sub_min_le_max (J x) a (J x) b
  have hleft : F lo = lo := by
    have hh : (fun x => min (J x) lo) =ᵐ[μ] fun _ => lo :=
      hclip.mono fun x hx => min_eq_right hx.1
    simp [F,integral_congr_ae hh,integral_const,measureReal_def]
  have hright : F hi = ∫ x, J x ∂μ := by
    exact integral_congr_ae (hclip.mono fun x hx => min_eq_left hx.2)
  apply intermediate_value_Icc hlohi hLip.continuous.continuousOn
  rw [hleft,hright]
  exact ⟨hlt,hht⟩

end
end WindowMerge
