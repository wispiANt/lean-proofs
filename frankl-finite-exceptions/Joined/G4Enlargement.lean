module

public import Mathlib.MeasureTheory.Measure.Interval
public import Mathlib.Probability.CDF
public import Joined.BridgeDirections
public import Joined.GaussianShift
public import Joined.TestLaw

@[expose] public section

/-! Gaussian mass estimates for an enlarged carrier and its
translation directions. -/

open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology RealInnerProductSpace symmDiff

noncomputable section

namespace Diffuse

def g4Halfspace {M : ℕ} (v : Vec M) (t : ℝ) : Set (Vec M) :=
  {x | t < ⟪v,x⟫}

theorem g4Halfspace_measurable {M : ℕ} (v : Vec M) (t : ℝ) :
    MeasurableSet (g4Halfspace v t) := (innerSL ℝ v).continuous.measurable measurableSet_Ioi

theorem g4_gaussian_cdf_zero : cdf (gaussianReal 0 1) 0 = 1/2 := by
  rw [cdf_eq_real,measureReal_def,gaussianReal_Iic_zero]

theorem g4_gaussian_cdf_strictMono : StrictMono (cdf (gaussianReal 0 1)) := by
  intro x y hxy
  let γ := gaussianReal 0 1
  have hpositive : γ (Ioc x y) ≠ 0 := by
    intro hz
    have hv := gaussianReal_absolutelyContinuous' 0 one_ne_zero hz
    rw [Real.volume_Ioc, ENNReal.ofReal_eq_zero] at hv
    exact (not_le_of_gt hxy) (sub_nonpos.mp hv)
  rw [← Iic_sdiff_Iic, measure_sdiff (Iic_subset_Iic.mpr hxy.le)
    measurableSet_Iic.nullMeasurableSet (measure_ne_top _ _)] at hpositive
  have hlt : γ (Iic x) < γ (Iic y) :=
    lt_of_le_of_ne (measure_mono (Iic_subset_Iic.mpr hxy.le))
      (fun h => hpositive (by rw [h, tsub_self]))
  rw [cdf_eq_real, cdf_eq_real, measureReal_def, measureReal_def]
  exact ENNReal.toReal_strict_mono (measure_ne_top _ _) hlt

theorem g4Halfspace_mass {M : ℕ} (v : Vec M) (hv : ‖v‖ = 1) (t : ℝ) :
    (stdGaussian (Vec M)).real (g4Halfspace v t) = 1-cdf (gaussianReal 0 1) t := by
  have hp := bridgeDirection_gaussian v hv
  have h : (stdGaussian (Vec M)).real (g4Halfspace v t) = (gaussianReal 0 1).real (Ioi t) := by
    change _ = (gaussianReal 0 1).real (Ioi t)
    rw [measureReal_def,measureReal_def,← hp.map_eq,Measure.map_apply hp.measurable measurableSet_Ioi]
    rfl
  rw [h,← compl_Iic,measureReal_compl measurableSet_Iic,cdf_eq_real]
  simp

theorem g4Halfspace_translate {M : ℕ} (v w : Vec M) (t : ℝ) :
    (fun x => x+w) ⁻¹' g4Halfspace v t = g4Halfspace v (t-⟪v,w⟫) := by
  ext x
  change (t < ⟪v,x+w⟫) ↔ (t-⟪v,w⟫ < ⟪v,x⟫)
  rw [inner_add_right,sub_lt_iff_lt_add]

theorem g4_symmDiff_of_subset {M : ℕ} (A E H : Set (Vec M))
    (hA : MeasurableSet A) (hAE : A ⊆ E) :
    let γ := stdGaussian (Vec M)
    γ.real (A ∆ H) ≤ γ.real H - γ.real A + 2*γ.real (E ∆ H) := by
  intro γ
  have he : E ∆ A = E \ A := by
    ext x
    simp only [Set.mem_symmDiff,Set.mem_sdiff]
    constructor
    · rintro (h|h)
      · exact h
      · exact (h.2 (hAE h.1)).elim
    · exact Or.inl
  have h := measureReal_symmDiff_le (μ := γ) (s := A) (t := E) H
  rw [symmDiff_comm A E,he,measureReal_sdiff hAE hA] at h
  have hm := le_measureReal_sdiff (μ := γ) (s₁ := E) (s₂ := H)
  have hd : E \ H ⊆ E ∆ H := fun _ hx => Set.mem_symmDiff.mpr (Or.inl hx)
  linarith only [h,hm,measureReal_mono (μ := γ) hd]

theorem g4_end_projection_inequality {M : ℕ} (A E : Set (Vec M))
    (hE : MeasurableSet E) (v : Vec M) (hv : ‖v‖ = 1)
    (V : Submodule ℝ (Vec M))
    (hAE : ∀ w ∈ V, ‖w‖ ≤ 1 → ∀ x ∈ A, x+w ∈ E) :
    let γ := stdGaussian (Vec M)
    let H := g4Halfspace v 0
    cdf (gaussianReal 0 1) ‖V.starProjection v‖ - 1/2 ≤
      γ.real (A ∆ H)+Real.exp (1/2)*Real.sqrt (γ.real (E ∆ H)) := by
  intro γ H
  let q := V.starProjection v
  have hhn : 0 ≤ γ.real (A ∆ H)+Real.exp (1/2)*Real.sqrt (γ.real (E ∆ H)) := by positivity
  by_cases hz : q = 0
  · simpa [q,hz,g4_gaussian_cdf_zero] using hhn
  let w : Vec M := (-‖q‖⁻¹) • q
  have hw : w ∈ V := V.smul_mem _ (V.starProjection_apply_mem _)
  have hwn : ‖w‖ = 1 := by
    rw [show w = (-‖q‖⁻¹) • q from rfl,norm_smul,Real.norm_eq_abs,abs_neg,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg q)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  have hvw : ⟪v,w⟫ = -‖q‖ := by
    have hq := V.starProjection_inner_eq_zero v q (V.starProjection_apply_mem _)
    change ⟪v-q,q⟫ = 0 at hq
    rw [inner_sub_left,real_inner_self_eq_norm_sq,sub_eq_zero] at hq
    rw [show w = (-‖q‖⁻¹) • q from rfl,real_inner_smul_right,hq,pow_two,← mul_assoc,
      neg_mul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz),neg_one_mul]
  let S := H \ (fun x => x+w) ⁻¹' H
  have hS : S = H \ g4Halfspace v ‖q‖ := by
    change H \ (fun x => x+w) ⁻¹' g4Halfspace v 0 = _
    rw [g4Halfspace_translate,hvw,zero_sub,neg_neg]
  have hs : γ.real S = cdf (gaussianReal 0 1) ‖q‖ - 1/2 := by
    rw [hS,measureReal_sdiff
      (show g4Halfspace v ‖q‖ ⊆ H from fun x hx => (norm_nonneg q).trans_lt hx)
      (g4Halfspace_measurable _ _), g4Halfspace_mass v hv, g4Halfspace_mass v hv,
      g4_gaussian_cdf_zero]
    ring
  rw [← hs]
  have hsub : S ⊆ (A ∆ H) ∪ ((fun x => x+w) ⁻¹' (E ∆ H)) := by
    intro x hx
    by_cases h : x ∈ A
    · exact Or.inr (Set.mem_symmDiff.mpr (Or.inl ⟨hAE w hw hwn.le x h,hx.2⟩))
    · exact Or.inl (Set.mem_symmDiff.mpr (Or.inr ⟨hx.1,h⟩))
  have hpre : γ.real ((fun x => x+w) ⁻¹' (E ∆ H)) =
      (γ.map (fun x => x+w)).real (E ∆ H) := by
    rw [measureReal_def,measureReal_def,Measure.map_apply (by fun_prop)
      (hE.symmDiff (g4Halfspace_measurable _ _))]
  refine ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans ?_
  rw [hpre]
  gcongr
  simpa only [hwn,one_pow] using
    stdGaussian_translate_small_mass w (E ∆ H) (hE.symmDiff (g4Halfspace_measurable _ _))

end Diffuse
