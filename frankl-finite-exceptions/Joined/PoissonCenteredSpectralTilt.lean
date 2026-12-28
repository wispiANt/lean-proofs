module

public import Mathlib.Probability.Moments.Tilted
public import Joined.PoissonCutRemainder
public import Joined.PoissonSpectralTilt

@[expose] public section

/-! The centered exponentially tilted law, and its exact mean. -/

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace Diffuse

private theorem poisson_mgf_centered_tilt (μ : Measure ℝ) (s c t : ℝ) :
    mgf id ((μ.tilted (fun z => s*id z)).map (fun z => z-c)) t =
      Real.exp (-t*c) * (mgf id μ (s+t) / mgf id μ s) := by
  unfold mgf
  rw [integral_map (by fun_prop) (by fun_prop), integral_tilted_mul_eq_mgf]
  simp only [id_eq, smul_eq_mul]
  have he (x : ℝ) : Real.exp (s*x) / (∫ y, Real.exp (s*y) ∂μ) *
      Real.exp (t*(x-c)) =
      Real.exp (-t*c) * (Real.exp ((s+t)*x) / (∫ y, Real.exp (s*y) ∂μ)) := by
    rw [show t*(x-c) = -t*c+t*x by ring, Real.exp_add,
      show (s+t)*x = s*x+t*x by ring, Real.exp_add]
    ring
  change (∫ x, Real.exp (s*x) / (∫ y, Real.exp (s*y) ∂μ) *
    Real.exp (t*(x-c)) ∂μ) = _
  simp_rw [he, integral_const_mul, integral_div]

def poissonTiltMean (κ : Measure ℝ) (s : ℝ) : ℝ :=
  ∫ w, poissonMeanKernel s w ∂κ

theorem poisson_centered_spectralTilt (κ μ : Measure ℝ) [IsFiniteMeasure κ] [IsProbabilityMeasure μ]
    (hκ : κ (Icc (-1:ℝ) 1)ᶜ = 0) (hμ : IsJumpLaw κ μ) (s : ℝ) :
    IsJumpLaw (poissonSpectralTilt κ s)
      ((μ.tilted (fun z => s*id z)).map (fun z => z-poissonTiltMean κ s)) := by
  let T := μ.tilted (fun z => s*id z)
  let V := T.map (fun z => z-poissonTiltMean κ s)
  letI : IsProbabilityMeasure T := isProbabilityMeasure_tilted (hμ s).1
  letI : IsProbabilityMeasure V := (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  intro t
  have he (u : ℝ) : mgf id μ u = Real.exp (poissonExponent κ u) := (hμ u).2
  have hm : mgf id ((μ.tilted (fun z => s*id z)).map (fun z => z-poissonTiltMean κ s)) t =
      Real.exp (poissonExponent (poissonSpectralTilt κ s) t) := by
    rw [poisson_mgf_centered_tilt,he (s+t),he s,← Real.exp_sub,← Real.exp_add,
      ← poisson_exponent_spectralTilt κ s t hκ]
    congr 1
    unfold poissonTiltMean
    ring
  have hm' : mgf id V t = _ := hm
  exact ⟨mgf_pos_iff.mp (hm'.symm ▸ Real.exp_pos _),hm'⟩

theorem poisson_spectralTilt_mean (κ μ : Measure ℝ) [IsFiniteMeasure κ] [IsProbabilityMeasure μ]
    (hκ : κ (Icc (-1:ℝ) 1)ᶜ = 0) (hμ : IsJumpLaw κ μ) (s : ℝ) :
    (∫ z, z ∂μ.tilted (fun z => s*id z)) = poissonTiltMean κ s := by
  let K := poissonSpectralTilt κ s
  let m := poissonTiltMean κ s
  let T := μ.tilted (fun z => s*id z)
  let V := T.map (fun z => z-m)
  have hTV : IsJumpLaw K V := poisson_centered_spectralTilt κ μ hκ hμ s
  letI : IsFiniteMeasure K := poisson_spectralTilt_finite κ s hκ
  letI : IsProbabilityMeasure T := isProbabilityMeasure_tilted (hμ s).1
  letI : IsProbabilityMeasure V := (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  let P : ProbabilityMeasure ℝ := ⟨V,inferInstance⟩
  have hiV := (poisson_jump_memLp_two K P hTV).integrable
    (by norm_num : (1:ℝ≥0∞) ≤ 2)
  change Integrable (fun x : ℝ => x) (T.map (fun z => z-m)) at hiV
  rw [integrable_map_measure (by fun_prop) (by fun_prop)] at hiV
  have hiT : Integrable (fun x : ℝ => x) T := by
    convert hiV.add (integrable_const m) using 1
    funext x
    exact (sub_add_cancel x m).symm
  have hzero := (poisson_jump_mean_second K V (poisson_spectralTilt_support κ s hκ) hTV).1
  change (∫ z, z ∂T.map (fun z => z-m)) = 0 at hzero
  rw [integral_map (by fun_prop) (by fun_prop),integral_sub hiT (integrable_const m)] at hzero
  simpa only [integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul,
    sub_eq_zero] using hzero

theorem poisson_exponent_hasDerivAt (κ μ : Measure ℝ) [IsFiniteMeasure κ]
    [IsProbabilityMeasure μ] (hκ : κ (Icc (-1:ℝ) 1)ᶜ = 0) (hμ : IsJumpLaw κ μ) (s : ℝ) :
    HasDerivAt (poissonExponent κ) (poissonTiltMean κ s) s := by
  have hexp : integrableExpSet id μ = Set.univ := by
    ext t
    exact iff_true_intro (hμ t).1
  have hi : s ∈ interior (integrableExpSet id μ) := by simp [hexp]
  have he : cgf id μ = poissonExponent κ := by
    funext t
    have hm : mgf id μ t = Real.exp (poissonExponent κ t) := (hμ t).2
    rw [cgf,hm,Real.log_exp]
  have hh := (analyticAt_cgf hi).differentiableAt.hasDerivAt
  rw [← integral_tilted_mul_self hi,he] at hh
  rw [← poisson_spectralTilt_mean κ μ hκ hμ s]
  exact hh

end Diffuse
