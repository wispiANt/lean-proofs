module

public import Joined.PoissonGaussianPart

@[expose] public section

/-! Differentiation of the closed tail of a Gaussian convolution. -/

open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal
noncomputable section

namespace Diffuse

theorem poisson_gaussian_convolution_tail_derivative (α : ℝ≥0) (hα' : α ≠ 0)
    (Q : ProbabilityMeasure ℝ) (t : ℝ) :
    HasDerivAt (fun y => (poissonLawSum (poissonGaussianLaw α) Q : Measure ℝ).real (Iic y))
      (∫ z, gaussianPDFReal 0 α (t-z) ∂(Q : Measure ℝ)) t := by
  let F (x z : ℝ) := (gaussianReal 0 α).real (Iic (x-z))
  let f (x z : ℝ) := gaussianPDFReal 0 α (x-z)
  have hm (x : ℝ) : Measurable (F x) := by
    change Measurable (fun z : ℝ => (gaussianReal 0 α).real (Iic (x-z)))
    simp_rw [← cdf_eq_real]
    exact (cdf (gaussianReal 0 α)).mono.measurable.comp
      (by fun_prop : Measurable (fun z : ℝ => x-z))
  have hd (z y : ℝ) : HasDerivAt (fun b => F b z) (f y z) y := by
    have hh : HasDerivAt (fun x : ℝ => x-z) 1 y := (hasDerivAt_id y).sub_const z
    have hh' := (gaussian_tail_derivative α hα' (y-z)).comp y hh
    change HasDerivAt (fun b => F b z) (f y z*1) y at hh'
    simpa only [mul_one] using hh' 
  have hi : Integrable (F t) (Q : Measure ℝ) :=
    (integrable_const (1:ℝ)).mono' (hm t).aestronglyMeasurable (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact measureReal_le_one)
  have hbound : ∀ᵐ z ∂(Q : Measure ℝ), ∀ x ∈ (Set.univ : Set ℝ),
      ‖f x z‖ ≤ (Real.sqrt (2*Real.pi*α))⁻¹ :=
    ae_of_all _ fun z x _ => by
      rw [Real.norm_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
      exact gaussian_pdfReal_upper _ _
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (Q : Measure ℝ))
    (s := Set.univ) (F := F) (F' := f) univ_mem
    (Eventually.of_forall fun x => (hm x).aestronglyMeasurable) hi
    ((gaussian_pdfReal_continuous α).measurable.comp (by fun_prop)).aestronglyMeasurable
    hbound (integrable_const _) (ae_of_all _ fun z x _ => hd z x)
  refine h.2.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  change (poissonLawSum (poissonGaussianLaw α) Q : Measure ℝ).real (Iic y) = ∫ z, F y z ∂(Q : Measure ℝ)
  rw [poissonLawSum_closed_tail]
  rfl

end Diffuse
