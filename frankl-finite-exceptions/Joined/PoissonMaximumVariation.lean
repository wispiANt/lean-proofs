module

public import Joined.PoissonAttainment
public import Joined.PoissonRemovedJump

@[expose] public section

/-! One-sided variational inequalities at any maximizer of the Poisson
tail advantage. -/

open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal

noncomputable section

namespace Diffuse

private theorem poisson_maximum_right_tangent {d m A C : ℝ}
    (h : ∀ᶠ t in 𝓝[>] (0:ℝ),
      t*A-C*t^2 ≤ poissonThresholdEnvelope (d+t*m)-poissonThresholdEnvelope d) :
    A ≤ max (-poissonSlopeLo d*m) (-poissonSlopeHi d*m) := by
  let g (t : ℝ) := poissonThresholdEnvelope (d+t*m)
  have hg := hasDerivWithinAt_iff_tendsto_slope.mp (poissonThresholdEnvelope_deriv_right d m)
  have hs : Ici (0:ℝ) \ {0} = Ioi 0 := by ext t; simp [lt_iff_le_and_ne,ne_comm]
  rw [hs] at hg
  have hc : Tendsto (fun t : ℝ => C*t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [id_eq,mul_zero] using (tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0)).const_mul C
  have he := hg.add hc
  rw [add_zero] at he
  apply le_of_tendsto_of_tendsto tendsto_const_nhds he
  filter_upwards [h,self_mem_nhdsWithin] with t ht hpos
  change 0 < t at hpos
  have hzero : g 0 = poissonThresholdEnvelope d := by simp [g]
  have h' : t*A-C*t^2 ≤ g t - g 0 := by rw [hzero]; exact ht
  rw [slope_def_field,sub_zero]
  apply (sub_le_iff_le_add).mp
  apply (le_div_iff₀ hpos).mpr
  change (A-C*t)*t ≤ g t-g 0
  nlinarith only [h']

def poissonMaximizes (κ : Measure ℝ) (P : ProbabilityMeasure ℝ) (d : ℝ) : Prop :=
  ∀ (η : Measure ℝ) [IsFiniteMeasure η], η (Icc (-1:ℝ) 1)ᶜ = 0 →
    ∀ (Q : ProbabilityMeasure ℝ), IsJumpLaw η Q → ∀ e > 0,
      (Q : Measure ℝ).real (Iic (-e))-poissonThresholdEnvelope e ≤
        (P : Measure ℝ).real (Iic (-d))-poissonThresholdEnvelope d

theorem poisson_maximum_added_direction (κ : Measure ℝ) [IsFiniteMeasure κ]
    (hκ : κ (Icc (-1:ℝ) 1)ᶜ = 0) (P : ProbabilityMeasure ℝ) (hP : IsJumpLaw κ P)
    (d : ℝ) (hd : 0 < d) (hmax : poissonMaximizes κ P d)
    (Q : ProbabilityMeasure ℝ) (hQ : (Q : Measure ℝ) (Icc (-1:ℝ) 1)ᶜ = 0)
    (rate : ℝ≥0) :
    let F := cdf (P : Measure ℝ)
    let m := poissonAddedMean rate Q
    (rate:ℝ)*((∫ w, F (-d-w) ∂(Q : Measure ℝ))-F (-d)) ≤
      max (-poissonSlopeLo d*m) (-poissonSlopeHi d*m) := by
  intro F m
  let A := (rate:ℝ)*((∫ w, F (-d-w) ∂(Q : Measure ℝ))-F (-d))
  let C := 3*(rate:ℝ)^2
  change A ≤ _
  apply poisson_maximum_right_tangent (C := C)
  have he : Tendsto (fun t : ℝ => d+t*m) (𝓝[>] (0:ℝ)) (𝓝 d) := by
    have hc : Continuous (fun t : ℝ => d+t*m) := by fun_prop
    simpa only [zero_mul,add_zero] using
      (hc.continuousAt (x := (0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hrate : Tendsto (fun t : ℝ => t*(rate:ℝ)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [id_eq,zero_mul] using
      (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0)).mul_const (rate:ℝ)
  filter_upwards [he.eventually (lt_mem_nhds hd),hrate.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)),
    self_mem_nhdsWithin] with t ht hr hp
  change 0 < t at hp
  let r : ℝ≥0 := (t*(rate:ℝ)).toNNReal
  have hre : (r:ℝ) = t*(rate:ℝ) := Real.coe_toNNReal _ (by positivity)
  have hMean : poissonAddedMean r Q = t*m := by
    simp only [poissonAddedMean,m,hre,mul_assoc]
  let W := poissonLawTranslate (poissonLawSum P (poissonCompound r Q)) (-poissonAddedMean r Q)
  let η := poissonAddedComponent r Q
  letI : IsFiniteMeasure η := poisson_added_component_finite r Q hQ
  have hη : η (Icc (-1:ℝ) 1)ᶜ = 0 := by
    change ((0:ℝ≥0∞) • Measure.dirac (0:ℝ) +
      (((r:ℝ≥0∞) • (Q : Measure ℝ)).withDensity (fun w => ((w^2).toNNReal : ℝ≥0∞)))) _ = 0
    rw [zero_smul,zero_add,withDensity_absolutelyContinuous _ _]
    rw [Measure.smul_apply,hQ,smul_zero]
  have hb := hmax (κ+η) (by rw [Measure.add_apply,hκ,hη,add_zero]) W
    (poisson_added_compensated_law κ hκ P hP r Q hQ) (d+t*m) ht
  have hf := poisson_added_tail_first_variation P Q r (hre.trans_le hr.le) (-d)
  change |(W : Measure ℝ).real (Iic (-d-poissonAddedMean r Q))-F (-d)-
    (r:ℝ)*((∫ w,F (-d-w) ∂(Q : Measure ℝ))-F (-d))| ≤ 3*(r:ℝ)^2 at hf
  rw [hMean,show -d-t*m = -(d+t*m) by ring,hre] at hf
  have hLower := (abs_le.mp hf).1
  have hF : F (-d) = (P : Measure ℝ).real (Iic (-d)) := cdf_eq_real _ _
  rw [← hF] at hb
  dsimp only [A,C]
  nlinarith only [hLower,hb]

end Diffuse
