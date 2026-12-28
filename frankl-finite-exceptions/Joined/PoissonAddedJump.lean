module

public import Mathlib.Probability.CDF
public import Joined.PoissonCompoundVariation
public import Joined.PoissonLawAlgebra

@[expose] public section

/-! The compensator cancels the moving cut in the first variation
for adding a finite nonnegative jump direction. -/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

noncomputable section

namespace Diffuse

def poissonLawTranslate (P : ProbabilityMeasure ℝ) (c : ℝ) : ProbabilityMeasure ℝ :=
  ⟨(P : Measure ℝ).map (fun x => x+c),
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance⟩

theorem poissonLawTranslate_mgf (P : ProbabilityMeasure ℝ) (c t : ℝ)
    (hi : Integrable (fun x : ℝ => Real.exp (t*x)) (P : Measure ℝ)) :
    Integrable (fun x : ℝ => Real.exp (t*x)) (poissonLawTranslate P c : Measure ℝ) ∧
    mgf id (poissonLawTranslate P c : Measure ℝ) t = Real.exp (t*c)*mgf id (P : Measure ℝ) t := by
  have hm : Measurable (fun x : ℝ => x+c) := by fun_prop
  have he (x : ℝ) : Real.exp (t*(x+c)) = Real.exp (t*c)*Real.exp (t*x) := by
    rw [mul_add,Real.exp_add,mul_comm]
  constructor
  · change Integrable _ (Measure.map (fun x => x+c) (P : Measure ℝ))
    rw [integrable_map_measure (by fun_prop) hm.aemeasurable]
    change Integrable (fun x => Real.exp (t*(x+c))) (P : Measure ℝ)
    simp_rw [he]
    exact hi.const_mul _
  · change (∫ x, Real.exp (t*x) ∂(Measure.map (fun x => x+c) (P : Measure ℝ))) = _
    rw [integral_map hm.aemeasurable (by fun_prop)]
    change (∫ x, Real.exp (t*(x+c)) ∂(P : Measure ℝ)) = _
    simp_rw [he]
    exact integral_const_mul _ _

theorem poissonLawTranslate_tail (P : ProbabilityMeasure ℝ) (c b : ℝ) :
    (poissonLawTranslate P c : Measure ℝ).real (Iic (b+c)) = (P : Measure ℝ).real (Iic b) := by
  have hm : Measurable (fun x : ℝ => x+c) := by fun_prop
  have he : (fun x => x+c) ⁻¹' Iic (b+c) = Iic b := by
    ext x
    exact add_le_add_iff_right c
  change ((P : Measure ℝ).map (fun x => x+c)).real _ = _
  rw [measureReal_def,Measure.map_apply hm measurableSet_Iic,he]
  rfl

def poissonAddedComponent (r : ℝ≥0) (Q : ProbabilityMeasure ℝ) : Measure ℝ :=
  poissonFiniteIntensityMeasure ((r : ℝ≥0∞) • (Q : Measure ℝ)) 0

def poissonAddedMean (r : ℝ≥0) (Q : ProbabilityMeasure ℝ) : ℝ :=
  (r:ℝ) * ∫ w, w ∂(Q : Measure ℝ)

private theorem poisson_added_mark_integrable (Q : ProbabilityMeasure ℝ)
    (hQ : (Q : Measure ℝ) (Icc (-1:ℝ) 1)ᶜ = 0) :
    Integrable id (Q : Measure ℝ) ∧ ∀ t : ℝ,
      Integrable (fun w : ℝ => Real.exp (t*w)) (Q : Measure ℝ) := by
  constructor
  · refine (integrable_const (1:ℝ)).mono' (by fun_prop) ?_
    filter_upwards [mem_ae_iff.mpr hQ] with w hw
    exact abs_le.mpr hw
  · intro t
    apply (integrable_const (Real.exp |t|)).mono' (by fun_prop)
    filter_upwards [mem_ae_iff.mpr hQ] with w hw
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg t) (abs_le.mpr hw)))

private theorem poisson_added_component_law (r : ℝ≥0) (Q : ProbabilityMeasure ℝ)
    (hQ : (Q : Measure ℝ) (Icc (-1:ℝ) 1)ᶜ = 0) :
    IsJumpLaw (poissonAddedComponent r Q)
      (poissonLawTranslate (poissonCompound r Q) (-poissonAddedMean r Q)) := by
  intro t
  letI : IsFiniteMeasure (((r : ℝ≥0∞) • (Q : Measure ℝ)) : Measure ℝ) :=
    ⟨by rw [Measure.smul_apply,measure_univ,smul_eq_mul,mul_one]; exact ENNReal.coe_lt_top⟩
  have hsup : (((r : ℝ≥0∞) • (Q : Measure ℝ)) : Measure ℝ) (Icc (-1:ℝ) 1)ᶜ = 0 := by
    rw [Measure.smul_apply,hQ,smul_zero]
  obtain ⟨hi,hExp⟩ := poisson_added_mark_integrable Q hQ
  obtain ⟨hcI,hcm⟩ := poissonCompound_mgf r Q t (hExp t)
  obtain ⟨hi',hm⟩ := poissonLawTranslate_mgf (poissonCompound r Q) (-poissonAddedMean r Q) t hcI
  refine ⟨hi',?_⟩
  change mgf id _ t = _
  rw [hm,hcm,← Real.exp_add,poissonAddedComponent,poisson_finite_intensity_exponent _ hsup]
  congr 1
  have hSub : Integrable (fun w : ℝ => Real.exp (t*w)-1) (Q : Measure ℝ) :=
    (hExp t).sub (integrable_const 1)
  unfold poissonAddedMean mgf
  rw [integral_smul_measure,ENNReal.coe_toReal,smul_eq_mul,integral_sub hSub ((show Integrable (fun w : ℝ => w) (Q : Measure ℝ) from hi).const_mul t),
    integral_sub (hExp t) (integrable_const 1),integral_const_mul]
  simp only [id_eq,integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,smul_eq_mul,one_mul,NNReal.coe_zero,zero_mul,zero_div,zero_add]
  ring

theorem poisson_added_component_finite (r : ℝ≥0) (Q : ProbabilityMeasure ℝ)
    (hQ : (Q : Measure ℝ) (Icc (-1:ℝ) 1)ᶜ = 0) :
    IsFiniteMeasure (poissonAddedComponent r Q) := by
    change IsFiniteMeasure ((0 : ℝ≥0∞) • Measure.dirac (0:ℝ) +
      (((r : ℝ≥0∞) • (Q : Measure ℝ)).withDensity (fun w => ((w^2).toNNReal : ℝ≥0∞))))
    rw [zero_smul,zero_add]
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,lintegral_smul_measure]
    refine ENNReal.mul_lt_top ENNReal.coe_lt_top ?_
    refine (lintegral_mono_ae (g := fun _ => (1:ℝ≥0∞)) ?_).trans_lt (by simp)
    filter_upwards [mem_ae_iff.mpr hQ] with w hw
    have hs : w^2 ≤ 1 := by nlinarith [sq_abs w,abs_nonneg w,abs_le.mpr hw]
    exact_mod_cast (Real.toNNReal_le_iff_le_coe.mpr (by simpa using hs) : (w^2).toNNReal ≤ 1)

theorem poisson_added_compensated_law (κ : Measure ℝ) [IsFiniteMeasure κ]
    (hκ : κ (Icc (-1:ℝ) 1)ᶜ = 0) (P : ProbabilityMeasure ℝ) (hP : IsJumpLaw κ P)
    (r : ℝ≥0) (Q : ProbabilityMeasure ℝ) (hQ : (Q : Measure ℝ) (Icc (-1:ℝ) 1)ᶜ = 0) :
    IsJumpLaw (κ+poissonAddedComponent r Q)
      (poissonLawTranslate (poissonLawSum P (poissonCompound r Q)) (-poissonAddedMean r Q)) := by
  let V := poissonCompound r Q
  let W := poissonLawTranslate V (-poissonAddedMean r Q)
  let η := poissonAddedComponent r Q
  have he : η = (r : ℝ≥0∞) • ((Q : Measure ℝ).withDensity (fun w => ((w^2).toNNReal : ℝ≥0∞))) := by
    change ((0:ℝ≥0∞) • Measure.dirac (0:ℝ)) +
        (((r : ℝ≥0∞) • (Q : Measure ℝ)).withDensity (fun w => ((w^2).toNNReal : ℝ≥0∞))) = _
    rw [zero_smul,zero_add,withDensity_smul_measure]
  have hη : η (Icc (-1:ℝ) 1)ᶜ = 0 := by
    rw [he,Measure.smul_apply,withDensity_absolutelyContinuous _ _ hQ,smul_zero]
  letI : IsFiniteMeasure η := poisson_added_component_finite r Q hQ
  have hl := poisson_jump_law_add κ η hκ hη P W hP (poisson_added_component_law r Q hQ)
  intro t
  have hVi := (poissonCompound_mgf r Q t ((poisson_added_mark_integrable Q hQ).2 t)).1
  have hWi := poissonLawTranslate_mgf V (-poissonAddedMean r Q) t hVi
  obtain ⟨hIi,hIm⟩ := poissonLawSum_mgf P V t (hP t).1 hVi
  obtain ⟨hTi,hTm⟩ := poissonLawTranslate_mgf (poissonLawSum P V) (-poissonAddedMean r Q) t hIi
  refine ⟨hTi,?_⟩
  have hB : mgf id (poissonLawSum P W : Measure ℝ) t = Real.exp (poissonExponent (κ+η) t) := (hl t).2
  change mgf id (poissonLawTranslate (poissonLawSum P V) (-poissonAddedMean r Q) : Measure ℝ) t = _
  rw [hTm,hIm,← hB,(poissonLawSum_mgf P W t (hP t).1 hWi.1).2,hWi.2]
  ring

theorem poisson_added_tail_first_variation (P Q : ProbabilityMeasure ℝ)
    (r : ℝ≥0) (hr : (r:ℝ) ≤ 1) (b : ℝ) :
    let F := cdf (P : Measure ℝ)
    let W := poissonLawTranslate (poissonLawSum P (poissonCompound r Q)) (-poissonAddedMean r Q)
    |(W : Measure ℝ).real (Iic (b-poissonAddedMean r Q))-F b-
      (r:ℝ)*((∫ w, F (b-w) ∂(Q : Measure ℝ))-F b)| ≤ 3*(r:ℝ)^2 := by
  intro F W
  have hf : Measurable (fun w : ℝ => F (b-w)) := F.mono.measurable.comp (by fun_prop)
  have hB (w : ℝ) : 0 ≤ F (b-w) ∧ F (b-w) ≤ 1 := ⟨cdf_nonneg _ _,cdf_le_one _ _⟩
  have h := poisson_compound_first_variation r hr Q _ hf hB
  have he : (W : Measure ℝ).real (Iic (b-poissonAddedMean r Q)) =
      ∫ z, F (b-z) ∂(poissonCompound r Q : Measure ℝ) := by
    change (poissonLawTranslate (poissonLawSum P (poissonCompound r Q)) (-poissonAddedMean r Q) : Measure ℝ).real
      (Iic (b+(-poissonAddedMean r Q))) = _
    rw [poissonLawTranslate_tail,poissonLawSum_closed_tail]
    simp only [F,cdf_eq_real]
  rw [he]
  simpa only [sub_zero] using h

end Diffuse
