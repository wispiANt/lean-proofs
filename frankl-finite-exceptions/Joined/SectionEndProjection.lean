module

public import Joined.GaussianShift
public import Joined.SectionHalfspaceMoment

@[expose] public section

/-! A bounded translation of the Gaussian coordinate preserves small mass. -/

open Set MeasureTheory ProbabilityTheory Finset
open scoped ENNReal RealInnerProductSpace symmDiff
noncomputable section

namespace Diffuse

theorem section_translate_small_mass {T : Type*} [MeasurableSpace T] {M : ℕ}
    (π : Measure T) [IsProbabilityMeasure π] (w : Vec M)
    (A : Set (T × Vec M)) (hA : MeasurableSet A) :
    (π.prod (stdGaussian (Vec M))).real ((fun x : T × Vec M => (x.1,x.2+w)) ⁻¹' A) ≤
      Real.exp (‖w‖^2/2)*Real.sqrt ((π.prod (stdGaussian (Vec M))).real A) := by
  let γ := stdGaussian (Vec M)
  let Q := π.prod γ
  let f (x : T) := γ.real (Prod.mk x ⁻¹' A)
  let g (x : T) := γ.real ((fun z => z+w) ⁻¹' (Prod.mk x ⁻¹' A))
  let A' := (fun x : T × Vec M => (x.1,x.2+w)) ⁻¹' A
  have hA' : MeasurableSet A' := hA.preimage (by fun_prop)
  have hB (S : Set (T × Vec M)) (hS : MeasurableSet S) :
      Q.real S = ∫ x, γ.real (Prod.mk x ⁻¹' S) ∂π := by
    rw [measureReal_def,Measure.prod_apply hS]
    exact (integral_toReal (measurable_measure_prodMk_left hS).aemeasurable
      (ae_of_all _ fun _ => measure_lt_top _ _)).symm
  have hG (x : T) : g x ≤ Real.exp (‖w‖^2/2)*Real.sqrt (f x) := by
    have h := stdGaussian_translate_small_mass w (Prod.mk x ⁻¹' A)
      (hA.preimage (measurable_const.prodMk measurable_id))
    have he : (γ.map (fun z => z+w)).real (Prod.mk x ⁻¹' A) = g x := by
      have hB : MeasurableSet (Prod.mk x ⁻¹' A) :=
        hA.preimage (measurable_const.prodMk measurable_id)
      rw [measureReal_def,Measure.map_apply (by fun_prop : Measurable (fun z : Vec M => z+w)) hB]
      rfl
    exact he ▸ h
  have hf : Measurable f := (measurable_measure_prodMk_left hA).ennreal_toReal
  have hg : Measurable g := (measurable_measure_prodMk_left hA').ennreal_toReal
  have hf₀ (x : T) : 0 ≤ f x ∧ f x ≤ 1 := ⟨measureReal_nonneg,measureReal_le_one⟩
  have hg₀ (x : T) : 0 ≤ g x ∧ g x ≤ 1 := ⟨measureReal_nonneg,measureReal_le_one⟩
  have hfi : Integrable f π := (integrable_const 1).mono' hf.aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (hf₀ x).1]; exact (hf₀ x).2)
  have hgi : Integrable g π := (integrable_const 1).mono' hg.aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (hg₀ x).1]; exact (hg₀ x).2)
  have hSq (x : T) : (Real.sqrt (f x))^2 = f x := Real.sq_sqrt (hf₀ x).1
  have hLp : MemLp (fun x => Real.sqrt (f x)) 2 π := by
    apply (memLp_two_iff_integrable_sq (Real.continuous_sqrt.measurable.comp hf).aestronglyMeasurable).mpr
    simpa only [Function.comp_apply,hSq] using hfi
  rw [← show ENNReal.ofReal 2 = 2 by norm_num] at hLp
  have hCS := integral_mul_norm_le_Lp_mul_Lq (μ := π) Real.HolderConjugate.two_two hLp
    (memLp_const (1:ℝ) : MemLp (fun _ : T => (1:ℝ)) (ENNReal.ofReal 2) π)
  have hCS' : (∫ x, Real.sqrt (f x) ∂π) ≤ Real.sqrt (∫ x, f x ∂π) := by
    simpa only [norm_one,mul_one,Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.rpow_ofNat,hSq,
      one_pow,integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul,
      ← Real.sqrt_eq_rpow,Real.sqrt_one] using hCS
  change Q.real A' ≤ _ * Real.sqrt (Q.real A)
  rw [hB A' hA',hB A hA]
  change (∫ x, g x ∂π) ≤ _ * Real.sqrt (∫ x, f x ∂π)
  exact (integral_mono hgi ((hLp.integrable (by norm_num)).const_mul _) hG).trans
    (by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hCS' (Real.exp_nonneg _))

set_option maxHeartbeats 950000 in
theorem section_end_projection_inequality {T : Type*} [MeasurableSpace T] {M : ℕ}
    (π : Measure T) [IsProbabilityMeasure π] (z : T → ℝ) (hz : Measurable z)
    (A E : Set (T × Vec M)) (hE : MeasurableSet E) (v : Vec M) (V : Submodule ℝ (Vec M))
    (hAE : ∀ w ∈ V, ‖w‖ ≤ 1 → ∀ x ∈ A, (x.1,x.2+w) ∈ E) :
    let Q := π.prod (stdGaussian (Vec M))
    let H := sectionTestSet z v 0
    Q.real H-Q.real (sectionTestSet z v (-‖V.starProjection v‖)) ≤
      Q.real (A ∆ H)+Real.exp (1/2)*Real.sqrt (Q.real (E ∆ H)) := by
  intro Q H
  let q := V.starProjection v
  have hH := sectionTestSet_measurable z hz v 0
  by_cases hq : q = 0
  · change Q.real H-Q.real (sectionTestSet z v (-‖q‖)) ≤ _
    rw [hq,norm_zero,neg_zero,show sectionTestSet z v 0 = H from rfl,sub_self]
    positivity
  let w : Vec M := ‖q‖⁻¹ • q
  have hw : w ∈ V := V.smul_mem _ (V.starProjection_apply_mem _)
  have hwn : ‖w‖ = 1 := norm_smul_inv_norm hq
  have hvw : ⟪v,w⟫ = ‖q‖ := by
    have hh := V.starProjection_inner_eq_zero v q (V.starProjection_apply_mem _)
    change ⟪v-q,q⟫ = 0 at hh
    rw [inner_sub_left,real_inner_self_eq_norm_sq,sub_eq_zero] at hh
    rw [show w = ‖q‖⁻¹ • q from rfl,real_inner_smul_right,hh,pow_two,← mul_assoc,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hq),one_mul]
  let B := sectionTestSet z v (-‖q‖)
  let R (x : T × Vec M) := (x.1,x.2+w)
  have hR : R ⁻¹' H = B := by
    ext x
    change z x.1+⟪v,x.2+w⟫ ≤ 0 ↔ z x.1+⟪v,x.2⟫ ≤ -‖q‖
    rw [inner_add_right,hvw]
    constructor <;> intro h <;> linarith only [h]
  have hBH : B ⊆ H := fun _ hx => (show _ ≤ -‖q‖ from hx).trans (neg_nonpos.mpr (norm_nonneg _))
  have hBm := sectionTestSet_measurable z hz v (-‖q‖)
  change Q.real H-Q.real B ≤ _
  rw [← measureReal_sdiff hBH hBm]
  have hSub : H \ B ⊆ (A ∆ H) ∪ (R ⁻¹' (E ∆ H)) := by
    intro x hx
    by_cases ha : x ∈ A
    · have hr : R x ∉ H := by
        change x ∉ R ⁻¹' H
        rw [hR]
        exact hx.2
      exact Or.inr (mem_symmDiff.mpr (Or.inl ⟨hAE w hw hwn.le x ha,hr⟩))
    · exact Or.inl (mem_symmDiff.mpr (Or.inr ⟨hx.1,ha⟩))
  refine ((measureReal_mono (μ := Q) hSub).trans (measureReal_union_le _ _)).trans ?_
  have h := section_translate_small_mass π w (E ∆ H) (hE.symmDiff hH)
  rw [hwn,one_pow] at h
  exact add_le_add_right h _

end Diffuse
