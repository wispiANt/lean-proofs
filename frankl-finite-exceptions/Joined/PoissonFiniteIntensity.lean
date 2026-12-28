module

public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Joined.PoissonCompound

@[expose] public section

/-! Realization of a Gaussian component plus finitely many jumps on
average, allowing arbitrary bounded mark distributions. -/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

noncomputable section

namespace Diffuse

def poissonJumpWeight (w : ℝ) : ℝ≥0 := (w^2).toNNReal

def poissonFiniteIntensityMeasure (ν : Measure ℝ) (α : ℝ≥0) : Measure ℝ :=
  (α : ℝ≥0∞) • Measure.dirac 0 + ν.withDensity (fun w => poissonJumpWeight w)

private theorem measurable_poissonJumpWeight : Measurable poissonJumpWeight := by
  unfold poissonJumpWeight
  fun_prop

private theorem poisson_weighted_finite (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hν : ν (Icc (-1:ℝ) 1)ᶜ = 0) :
    IsFiniteMeasure (ν.withDensity (fun w => poissonJumpWeight w)) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  refine (lintegral_mono_ae (g := fun _ => (1:ℝ≥0∞)) ?_).trans_lt ?_
  · filter_upwards [mem_ae_iff.mpr hν] with w hw
    have hw' : |w| ≤ 1 := abs_le.mpr hw
    have hsq : w^2 ≤ 1 := by nlinarith [sq_abs w,abs_nonneg w]
    exact_mod_cast (Real.toNNReal_le_iff_le_coe.mpr (by simpa using hsq) : poissonJumpWeight w ≤ 1)
  · simp

private theorem poisson_weighted_support (ν : Measure ℝ) (hν : ν (Icc (-1:ℝ) 1)ᶜ = 0) :
    (ν.withDensity (fun w => poissonJumpWeight w)) (Icc (-1:ℝ) 1)ᶜ = 0 := by
  exact withDensity_absolutelyContinuous ν _ hν

private theorem poisson_mark_exp_integrable {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hν : ν (Icc (-1:ℝ) 1)ᶜ = 0) (t : ℝ) : Integrable (fun w : ℝ => Real.exp (t*w)) ν := by
  apply (integrable_const (Real.exp |t|)).mono' (by fun_prop)
  filter_upwards [mem_ae_iff.mpr hν] with w hw
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg t) (abs_le.mpr hw)))

private theorem poisson_mark_rate (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hν : ν (Icc (-1:ℝ) 1)ᶜ = 0) :
    ∃ (r : ℝ≥0) (P : ProbabilityMeasure ℝ),
      ν = (r : ℝ≥0∞) • (P : Measure ℝ) ∧ (P : Measure ℝ) (Icc (-1:ℝ) 1)ᶜ = 0 := by
  by_cases hz : ν = 0
  · refine ⟨0,⟨Measure.dirac 0,inferInstance⟩,by simp [hz],?_⟩
    change (Measure.dirac (0:ℝ)) (Icc (-1:ℝ) 1)ᶜ = 0
    rw [Measure.dirac_apply' _ measurableSet_Icc.compl]
    norm_num
  let V : FiniteMeasure ℝ := ⟨ν,inferInstance⟩
  have hV : V ≠ 0 := fun h => hz (by simpa [V] using congrArg FiniteMeasure.toMeasure h)
  refine ⟨V.mass,V.normalize,?_ ,?_⟩
  · exact congrArg FiniteMeasure.toMeasure (V.self_eq_mass_smul_normalize)
  · rw [FiniteMeasure.toMeasure_normalize_eq_of_ne_zero _ hV]
    simp [V,hν]

theorem poisson_finite_intensity_exponent (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hν : ν (Icc (-1:ℝ) 1)ᶜ = 0) (α : ℝ≥0) (t : ℝ) :
    poissonExponent (poissonFiniteIntensityMeasure ν α) t =
      (α:ℝ)*t^2/2 + ∫ w, Real.exp (t*w)-1-t*w ∂ν := by
  let u (w : ℝ) := ∫ y in (0:ℝ)..1, (1-y)*Real.exp (t*y*w)
  let ρ := ν.withDensity (fun w => poissonJumpWeight w)
  letI : IsFiniteMeasure ρ := poisson_weighted_finite ν hν
  have hρ : Integrable u ρ := poisson_jumpKernel_integrable ρ t (poisson_weighted_support ν hν)
  have hu₀ : u 0 = 1/2 := by
    change (∫ y in (0:ℝ)..1, (1-y)*Real.exp (t*y*0)) = 1/2
    simp only [mul_zero,Real.exp_zero,mul_one]
    change (∫ y : ℝ in (0:ℝ)..1, (fun _ : ℝ => 1) y-id y) = _
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      (continuous_id.intervalIntegrable _ _),intervalIntegral.integral_const]
    change (1-0)*1-(∫ y in (0:ℝ)..1, y) = _
    rw [integral_id]
    norm_num
  change t^2*(∫ w, u w ∂((α : ℝ≥0∞) • Measure.dirac 0 + ρ)) = _
  rw [integral_add_measure ((integrable_dirac (by simp) : Integrable u (Measure.dirac 0)).smul_measure
    ENNReal.coe_ne_top) hρ,integral_smul_measure,integral_dirac,ENNReal.coe_toReal,smul_eq_mul,hu₀]
  have he (w : ℝ) : t^2*(poissonJumpWeight w • u w) = Real.exp (t*w)-1-t*w := by
    have h := exp_remainder_integral (t*w)
    change t^2*(((w^2).toNNReal : ℝ)*u w) = _
    have hh : ((w^2).toNNReal : ℝ) = w^2 := Real.coe_toNNReal _ (sq_nonneg _)
    rw [hh,← mul_assoc,← mul_pow,← h]
    simp only [u,mul_right_comm t w]
  rw [show (∫ w, u w ∂ρ) = ∫ w, poissonJumpWeight w • u w ∂ν by
    exact integral_withDensity_eq_integral_smul measurable_poissonJumpWeight u]
  rw [mul_add,← integral_const_mul]
  simp_rw [he]
  ring

theorem poisson_finite_intensity_exists (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hν : ν (Icc (-1:ℝ) 1)ᶜ = 0) (α : ℝ≥0) :
    ∃ P : ProbabilityMeasure ℝ, IsJumpLaw (poissonFiniteIntensityMeasure ν α) P := by
  obtain ⟨r,Q,hr,hQ⟩ := poisson_mark_rate ν hν
  let b := ∫ w, w ∂ν
  let A := (gaussianReal 0 α).prod (poissonCompound r Q : Measure ℝ)
  let Z (p : ℝ × ℝ) := p.1+p.2-b
  have hZ : Measurable Z := by unfold Z; fun_prop
  refine ⟨⟨A.map Z,(Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr inferInstance⟩,?_⟩
  intro t
  obtain ⟨hi,hmgf⟩ := poissonCompound_mgf r Q t (poisson_mark_exp_integrable hQ t)
  have he (p : ℝ × ℝ) : Real.exp (t*Z p) =
      Real.exp (-t*b)*(Real.exp (t*p.1)*Real.exp (t*p.2)) := by
    rw [show t*Z p = -t*b+(t*p.1+t*p.2) by unfold Z; ring,Real.exp_add,Real.exp_add]
  have hI : Integrable (fun p => Real.exp (t*Z p)) A := by
    simp_rw [he]
    exact (Integrable.mul_prod (integrable_exp_mul_gaussianReal t) hi).const_mul _
  refine ⟨(integrable_map_measure (by fun_prop) hZ.aemeasurable).mpr hI,?_⟩
  change (∫ z, Real.exp (t*z) ∂(A.map Z)) = _
  rw [integral_map hZ.aemeasurable (by fun_prop)]
  simp_rw [he]
  dsimp only [A]
  rw [integral_const_mul,integral_prod_mul (fun x : ℝ => Real.exp (t*x))
    (fun x : ℝ => Real.exp (t*x)),show (∫ x : ℝ, Real.exp (t*x) ∂gaussianReal 0 α) =
      Real.exp ((α:ℝ)*t^2/2) by
        change mgf id (gaussianReal 0 α) t = _
        rw [mgf_id_gaussianReal]
        simp,
      show (∫ x : ℝ, Real.exp (t*x) ∂(poissonCompound r Q : Measure ℝ)) =
        Real.exp ((r:ℝ)*(mgf id (Q : Measure ℝ) t-1)) from hmgf]
  rw [← Real.exp_add,← Real.exp_add,poisson_finite_intensity_exponent ν hν]
  congr 1
  unfold b
  rw [hr,integral_smul_measure,ENNReal.coe_toReal,smul_eq_mul,integral_smul_measure,ENNReal.coe_toReal,smul_eq_mul]
  unfold mgf
  have hId : Integrable (fun x : ℝ => x) (Q : Measure ℝ) := by
    apply (integrable_const (1:ℝ)).mono' (by fun_prop)
    filter_upwards [mem_ae_iff.mpr hQ] with w hw
    exact abs_le.mpr hw
  have hExp := poisson_mark_exp_integrable hQ t
  have hSub : Integrable (fun x : ℝ => Real.exp (t*x)-1) (Q : Measure ℝ) :=
    hExp.sub (integrable_const 1)
  rw [integral_sub hSub (hId.const_mul t), integral_sub hExp (integrable_const 1),integral_const_mul]
  simp
  ring

end Diffuse
