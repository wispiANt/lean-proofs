module

public import Joined.Recover.GaussianBridgeProduct
public import Joined.Recover.GaussianSectionMass
public import Joined.Recover.LogWidthFinish
public import Joined.Recover.LogWidthGaussianBound

@[expose] public section

open Diffuse MeasureTheory ProbabilityTheory
open scoped Pointwise symmDiff

namespace Window.Recover

theorem bridgeCombine_inner {n : ℕ} (u : Vec n) (hu : ‖u‖ = 1)
    (x : ℝ × bridgeOrthogonal u) : inner ℝ u (bridgeCombine u x) = x.1 := by
  rw [bridgeCombine,inner_add_right,real_inner_smul_right,bridgeOrthogonal_inner,add_zero,
    real_inner_self_eq_norm_sq,hu]
  norm_num

/-- The combined section enlargement and rounding estimate, in the
longitudinal coordinates of the original Gaussian carrier. -/
theorem gaussian_carrier_rounding {n : ℕ} (u : Vec n) (hu : ‖u‖ = 1)
    {E : Set (Vec n)} (hE : IsClosed E) {d z : ℝ}
    (hd : 0 < d) (hd₁ : d ≤ 1)
    (hMono : ∀ {t s : ℝ}, t ≤ s → ∀ v : bridgeOrthogonal u,
      bridgeCombine u (s,v) ∈ E → bridgeCombine u (t,v) ∈ E) :
    let γ := stdGaussian (Vec n)
    let T : Set (Vec n) := {g | inner ℝ u g ≤ z}
    γ.real (E ∆ T) ≤
      (20/d)*(γ.real (E+transverseBall u d)-γ.real E)+|γ.real E-γ.real T| := by
  let ν := stdGaussian (bridgeOrthogonal u)
  let μ := gaussianReal 0 1
  let γ := stdGaussian (Vec n)
  let F := bridgeCombine u
  let E' := E+transverseBall u d
  let A := F ⁻¹' E
  let A' := F ⁻¹' E'
  let T : Set (Vec n) := {g | inner ℝ u g ≤ z}
  let T' : Set (ℝ × bridgeOrthogonal u) := {p | p.1 ≤ z}
  have hE' : IsClosed E' := hE.add_right_of_isCompact (transverseBall_compact u d)
  have hF := (bridgeCombine_continuous u).measurable
  have hGauss := bridge_gaussian_product u hu
  have hA : IsClosed A := hE.preimage (bridgeCombine_continuous u)
  have hA' : IsClosed A' := hE'.preimage (bridgeCombine_continuous u)
  have hT : MeasurableSet T := measurableSet_le (by fun_prop) measurable_const
  have hT' : F ⁻¹' T = T' := by
    ext p
    change inner ℝ u (bridgeCombine u p) ≤ z ↔ p.1 ≤ z
    rw [bridgeCombine_inner u hu]
  have hLaw (S : Set (Vec n)) (hS : MeasurableSet S) :
      (μ.prod ν).real (F ⁻¹' S) = γ.real S := by
    have hMap : (μ.prod ν).map F = γ := hGauss.map_eq
    unfold Measure.real
    rw [← Measure.map_apply hF hS,hMap]
  have hMonoA : Antitone (sectionMass ν A) := by
    intro t s hts
    exact measureReal_mono (fun v hv => hMono hts v hv)
  have hGrow (t : ℝ) : (d/5)*(sectionMass ν A t*(1-sectionMass ν A t)) ≤
      sectionMass ν A' t-sectionMass ν A t := by
    let S := Prod.mk t ⁻¹' A
    let S' := Prod.mk t ⁻¹' A'
    have hS : IsClosed S := hA.preimage (continuous_const.prodMk continuous_id)
    have hThick : Metric.thickening d S ⊆ S' := by
      intro x hx
      obtain ⟨y,hy,hxy⟩ := Metric.mem_thickening_iff.mp hx
      change F (t,x) ∈ E'
      refine Set.mem_add.mpr ⟨F (t,y),hy,(x-y : bridgeOrthogonal u).val,⟨bridgeOrthogonal_inner u _,?_⟩,?_⟩
      · rw [Metric.mem_closedBall,dist_zero_right]
        exact (show ‖(x-y : bridgeOrthogonal u)‖ ≤ d from (dist_eq_norm x y ▸ hxy).le)
      · simp only [F,bridgeCombine,Submodule.coe_sub]
        abel
    have hEnl := (HalfBound.enlargement hS hd hd₁)
    have hSsub : S ⊆ S' := (Metric.self_subset_thickening hd S).trans hThick
    have h := measureReal_mono (μ := ν) (Set.sdiff_subset_sdiff_left hThick)
    rw [measureReal_sdiff hSsub hS.measurableSet] at h
    change (1/5 : ℝ)*d*(sectionMass ν A t*(1-sectionMass ν A t)) ≤ _ at hEnl
    change _ ≤ sectionMass ν A' t-sectionMass ν A t at h
    exact (show (d/5)*(sectionMass ν A t*(1-sectionMass ν A t)) =
      (1/5 : ℝ)*d*(sectionMass ν A t*(1-sectionMass ν A t)) by ring).le.trans (hEnl.trans h)
  have hG := gaussian_section_growth μ ν hA.measurableSet hA'.measurableSet hGrow
  have hR := gaussian_section_rounding μ ν hA.measurableSet hMonoA z
  change (μ.prod ν).real (A ∆ T') ≤
    4*(∫ x, sectionMass ν A x*(1-sectionMass ν A x) ∂μ)+|(μ.prod ν).real A-(μ.prod ν).real T'|
    at hR
  have he : A ∆ T' = F ⁻¹' (E ∆ T) := by
    rw [← hT']
    rfl
  rw [he,hLaw _ (hE.measurableSet.symmDiff hT),hLaw _ hE.measurableSet,
    ← hT',hLaw _ hT] at hR
  rw [hLaw _ hE'.measurableSet,hLaw _ hE.measurableSet] at hG
  change γ.real (E ∆ T) ≤ _
  have hS : 4*(∫ x, sectionMass ν A x*(1-sectionMass ν A x) ∂μ) ≤
      (20/d)*(γ.real E'-γ.real E) := by
    have h := mul_le_mul_of_nonneg_left hG (show 0 ≤ 20/d by positivity)
    have he : 20/d*(d/5*(∫ x, sectionMass ν A x*(1-sectionMass ν A x) ∂μ)) =
        4*(∫ x, sectionMass ν A x*(1-sectionMass ν A x) ∂μ) := by field_simp [hd.ne'] <;> ring
    rwa [he] at h
  exact hR.trans (add_le_add_left hS _)

end Window.Recover
