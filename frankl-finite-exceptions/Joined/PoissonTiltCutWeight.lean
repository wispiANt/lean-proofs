module

public import Joined.PoissonTiltCutShift
public import Joined.TiltKernel

@[expose] public section

/-! The contribution to the tilted derivative per unit of squared-jump mass. -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section

namespace Diffuse

def poissonTiltCutWeight (κ : Measure ℝ) (P : ProbabilityMeasure ℝ) (hP : IsJumpLaw κ P)
    (b L s w : ℝ) : ℝ :=
  if w = 0 then Real.exp (s*b-poissonExponent κ s)*L
  else Real.exp (s*w)*(-poissonGainRatio (poissonCenteredTilt κ P hP s)
    (b-poissonTiltMean κ s) w)

theorem poisson_displacement_bounds {b w z : ℝ} (hz : z ∈ poissonJumpInterval b w) :
    min 0 w ≤ z-b+w ∧ z-b+w ≤ max 0 w ∧ |z-b+w| ≤ |w| := by
  by_cases hw : 0 ≤ w
  · have h := sub_le_self b hw
    rw [poissonJumpInterval,min_eq_right h,max_eq_left h] at hz
    have h₀ : 0 ≤ z-b+w := by linarith only [hz.1]
    have h₁ : z-b+w ≤ w := by linarith only [hz.2]
    simp only [min_eq_left hw,max_eq_right hw,abs_of_nonneg hw,abs_of_nonneg h₀,h₀,h₁,and_self]
  · have hw' := (lt_of_not_ge hw).le
    have h : b ≤ b-w := by linarith only [hw']
    rw [poissonJumpInterval,min_eq_left h,max_eq_right h] at hz
    have h₀ : z-b+w ≤ 0 := by linarith only [hz.2]
    have h₁ : w ≤ z-b+w := by linarith only [hz.1]
    simp only [min_eq_right hw',max_eq_left hw',abs_of_nonpos hw',abs_of_nonpos h₀,h₀,h₁,
      neg_le_neg_iff,and_self]

theorem poisson_tiltCutWeight_nonneg (κ : Measure ℝ) (P : ProbabilityMeasure ℝ)
    (hP : IsJumpLaw κ P) (b L s : ℝ) (hL : 0 ≤ L) (w : ℝ) :
    0 ≤ poissonTiltCutWeight κ P hP b L s w := by
  unfold poissonTiltCutWeight
  split
  · exact mul_nonneg (Real.exp_nonneg _) hL
  · rw [poisson_gainRatio_interval]
    exact mul_nonneg (Real.exp_nonneg _) (div_nonneg measureReal_nonneg (abs_nonneg _))

theorem poisson_tiltCutWeight_nonzero_upper (κ : Measure ℝ) (P : ProbabilityMeasure ℝ)
    (hP : IsJumpLaw κ P) (b L s w M : ℝ) (hw : w ≠ 0)
    (hJ : cdf (P : Measure ℝ) b-cdf (P : Measure ℝ) (b-w) = L*w)
    (hM : ∀ z ∈ poissonJumpInterval b w, Real.exp (s*(z-b+w)) ≤ M) :
    poissonTiltCutWeight κ P hP b L s w ≤ L*(Real.exp (s*b-poissonExponent κ s)*M) := by
  rw [poissonTiltCutWeight,if_neg hw,poisson_gainRatio_interval]
  change Real.exp (s*w)*((((P : Measure ℝ).tilted (fun z => s*id z)).map
    (fun z => z-poissonTiltMean κ s)).real (poissonJumpInterval (b-poissonTiltMean κ s) w)/|w|) ≤ _
  rw [poisson_tilt_interval_mass_translate κ (P : Measure ℝ) hP,← mul_div_assoc]
  apply (div_le_iff₀ (abs_pos.mpr hw)).mpr
  have h := poisson_tilt_interval_ub κ P hP b s w M hM
  rw [poisson_stationary_interval P b L w hJ] at h
  linarith only [h,show L*|w| *(Real.exp (s*b-poissonExponent κ s)*M) =
    L*(Real.exp (s*b-poissonExponent κ s)*M)*|w| by ring]

theorem poisson_tiltCutWeight_nonzero_lower (κ : Measure ℝ) (P : ProbabilityMeasure ℝ)
    (hP : IsJumpLaw κ P) (b L s w M : ℝ) (hw : w ≠ 0)
    (hJ : cdf (P : Measure ℝ) b-cdf (P : Measure ℝ) (b-w) = L*w)
    (hM : ∀ z ∈ poissonJumpInterval b w, M ≤ Real.exp (s*(z-b+w))) :
    L*(Real.exp (s*b-poissonExponent κ s)*M) ≤ poissonTiltCutWeight κ P hP b L s w := by
  rw [poissonTiltCutWeight,if_neg hw,poisson_gainRatio_interval]
  change _ ≤ Real.exp (s*w)*((((P : Measure ℝ).tilted (fun z => s*id z)).map
    (fun z => z-poissonTiltMean κ s)).real (poissonJumpInterval (b-poissonTiltMean κ s) w)/|w|)
  rw [poisson_tilt_interval_mass_translate κ (P : Measure ℝ) hP,← mul_div_assoc]
  apply (le_div_iff₀ (abs_pos.mpr hw)).mpr
  have h := poisson_tilt_interval_lb κ P hP b s w M hM
  rw [poisson_stationary_interval P b L w hJ] at h
  linarith only [h,show L*|w| *(Real.exp (s*b-poissonExponent κ s)*M) =
    L*(Real.exp (s*b-poissonExponent κ s)*M)*|w| by ring]

theorem poisson_stationary_ae_squared_measure (κ : Measure ℝ) (P : ProbabilityMeasure ℝ)
    (b L : ℝ)
    (hJ : ∀ᵐ w ∂poissonLevyMeasure κ,
      cdf (P : Measure ℝ) b-cdf (P : Measure ℝ) (b-w) = L*w) :
    ∀ᵐ w ∂κ, cdf (P : Measure ℝ) b-cdf (P : Measure ℝ) (b-w) = L*w := by
  let S := ({0} : Set ℝ)ᶜ
  have hSm : MeasurableSet S := (measurableSet_singleton _).compl
  have h₀ : 0 ∉ S := by simp [S]
  apply ae_of_ae_restrict_of_ae_restrict_compl S
  · have ha : κ.restrict S ≪ (poissonLevyMeasure κ).restrict S := by
      rw [← poisson_weight_levy_restrict κ S hSm h₀]
      exact withDensity_absolutelyContinuous _ _
    exact ha.ae_le (ae_restrict_of_ae hJ)
  · filter_upwards [ae_restrict_mem hSm.compl] with w hw
    have hw' : w = 0 := by simpa [S] using hw
    simp [hw']

theorem poisson_tiltCutWeight_integrable (κ : Measure ℝ) [IsFiniteMeasure κ]
    (hκ : κ (Icc (-1:ℝ) 1)ᶜ = 0) (P : ProbabilityMeasure ℝ) (hP : IsJumpLaw κ P)
    (b L s : ℝ) (hL : 0 ≤ L)
    (hJ : ∀ᵐ w ∂κ, cdf (P : Measure ℝ) b-cdf (P : Measure ℝ) (b-w) = L*w) :
    Integrable (poissonTiltCutWeight κ P hP b L s) κ := by
  let A := Real.exp (s*b-poissonExponent κ s)
  let C := L*(A*Real.exp |s|)
  have hm : Measurable (poissonTiltCutWeight κ P hP b L s) := by
    unfold poissonTiltCutWeight
    exact measurable_const.ite (measurableSet_singleton (0:ℝ))
      ((by fun_prop : Measurable (fun w : ℝ => Real.exp (s*w))).mul
        (poisson_gainRatio_measurable _ _).neg)
  apply (integrable_const C).mono' hm.aestronglyMeasurable
  filter_upwards [hJ,mem_ae_iff.mpr hκ] with w hw hws
  rw [Real.norm_of_nonneg (poisson_tiltCutWeight_nonneg κ P hP b L s hL w)]
  by_cases hn : w = 0
  · subst w
    rw [poissonTiltCutWeight,if_pos rfl]
    have h := mul_le_mul_of_nonneg_left (Real.one_le_exp (abs_nonneg s)) (Real.exp_nonneg (s*b-poissonExponent κ s))
    rw [mul_one] at h
    exact (mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left h hL)
  · apply poisson_tiltCutWeight_nonzero_upper κ P hP b L s w _ hn hw
    intro z hz
    apply Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _)
      ((poisson_displacement_bounds hz).2.2.trans (abs_le.mpr hws))

end Diffuse
