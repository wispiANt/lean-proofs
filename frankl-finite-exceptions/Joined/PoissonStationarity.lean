module

public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Joined.PoissonVariationCone

@[expose] public section

/-! The first-variation equality on every bounded-away-from-zero
portion of the Lévy measure. -/

open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal

noncomputable section

namespace Diffuse

def poissonLevyMeasure (κ : Measure ℝ) : Measure ℝ :=
  κ.withDensity (fun w => ENNReal.ofReal ((w^2)⁻¹))

def poissonMarkShell (ε : ℝ) : Set ℝ := {w | ε ≤ |w|}

private theorem poisson_markShell_measurable (ε : ℝ) : MeasurableSet (poissonMarkShell ε) :=
  measurableSet_le measurable_const continuous_abs.measurable

theorem poisson_levy_shell_finite (κ : Measure ℝ) [IsFiniteMeasure κ] {ε : ℝ} (hε : 0 < ε) :
    IsFiniteMeasure ((poissonLevyMeasure κ).restrict (poissonMarkShell ε)) := by
  rw [poissonLevyMeasure,restrict_withDensity (poisson_markShell_measurable ε)]
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  refine (lintegral_mono_ae (g := fun _ => ENNReal.ofReal ((ε^2)⁻¹)) ?_).trans_lt ?_
  · filter_upwards [ae_restrict_mem (poisson_markShell_measurable ε)] with w hw
    exact ENNReal.ofReal_le_ofReal (inv_anti₀ (sq_pos_of_ne_zero hε.ne')
      (by rw [← sq_abs w]; exact pow_le_pow_left₀ hε.le hw 2))
  · rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

set_option maxHeartbeats 900000 in
theorem poisson_weight_levy_restrict (κ : Measure ℝ) (S : Set ℝ)
    (hS : MeasurableSet S) (hS₀ : 0 ∉ S) :
    poissonDirectionWeight ((poissonLevyMeasure κ).restrict S) = κ.restrict S := by
  let μ := κ.restrict S
  let f (w : ℝ) := ENNReal.ofReal ((w^2)⁻¹)
  let g (w : ℝ) := ENNReal.ofReal (w^2)
  have hf : Measurable f := ((measurable_id.pow_const 2).inv).ennreal_ofReal
  have hg : Measurable g := (measurable_id.pow_const 2).ennreal_ofReal
  unfold poissonDirectionWeight poissonLevyMeasure
  rw [restrict_withDensity hS]
  change (μ.withDensity f).withDensity g = μ
  rw [← withDensity_mul μ hf hg]
  refine (withDensity_congr_ae (f := f*g) (g := 1) ?_).trans withDensity_one
  filter_upwards [show ∀ᵐ w ∂μ, w ∈ S from ae_restrict_mem hS] with w hw
  have hn : w ≠ 0 := fun h => hS₀ (h ▸ hw)
  change ENNReal.ofReal ((w^2)⁻¹)*ENNReal.ofReal (w^2) = 1
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg _)),inv_mul_cancel₀ (pow_ne_zero _ hn),
    ENNReal.ofReal_one]

private theorem poisson_variation_shell_identity (κ : Measure ℝ) [IsFiniteMeasure κ]
    (hκ : κ (Icc (-1:ℝ) 1)ᶜ = 0) (P : ProbabilityMeasure ℝ) (b f L : ℝ)
    (hL : ∀ z ∈ poissonVariationCone κ P b f, z.2 ≤ -L*z.1)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᵐ w ∂(poissonLevyMeasure κ).restrict (poissonMarkShell ε),
      cdf (P : Measure ℝ) b-cdf (P : Measure ℝ) (b-w) = L*w := by
  let S := poissonMarkShell ε
  let ν := (poissonLevyMeasure κ).restrict S
  let F := cdf (P : Measure ℝ)
  letI : IsFiniteMeasure ν := poisson_levy_shell_finite κ hε
  let a (w : ℝ) := F (b-w)-F b+L*w
  have hν : ν (Icc (-1:ℝ) 1)ᶜ = 0 :=
    le_antisymm ((Measure.restrict_le_self (μ := poissonLevyMeasure κ) (s := S) _).trans_eq
      (withDensity_absolutelyContinuous _ _ hκ)) bot_le
  have hI : Integrable a ν :=
    (poisson_direction_gain_integrable P b ν).add ((poisson_direction_moment_integrable ν hν).const_mul L)
  have hzero : a =ᵐ[ν] 0 := by
    apply hI.ae_eq_zero_of_forall_setIntegral_eq_zero
    intro W hW _
    let η := ν.restrict W
    let v : FiniteMeasure ℝ := ⟨η,inferInstance⟩
    have hSW : MeasurableSet (W ∩ S) := hW.inter (poisson_markShell_measurable ε)
    have hη : (v : Measure ℝ) (Icc (-1:ℝ) 1)ᶜ = 0 :=
      le_antisymm ((Measure.restrict_le_self (μ := ν) (s := W) _).trans_eq hν) bot_le
    have hWe : poissonDirectionWeight η = κ.restrict (W ∩ S) := by
      change poissonDirectionWeight (((poissonLevyMeasure κ).restrict S).restrict W) = _
      rw [Measure.restrict_restrict hW]
      apply poisson_weight_levy_restrict κ _ hSW
      intro hz
      have hh := hz.2
      change ε ≤ |(0:ℝ)| at hh
      simp only [abs_zero] at hh
      exact (not_le_of_gt hε) hh
    have hrem : poissonRemovable κ (v : Measure ℝ) :=
      ⟨1,by change poissonDirectionWeight η ≤ _; rw [hWe,ENNReal.coe_one,one_smul]; exact Measure.restrict_le_self⟩
    have hZeroR : poissonRemovable κ (0 : Measure ℝ) := by
      refine ⟨0,?_⟩
      simp [poissonDirectionWeight,withDensity_zero_left]
    let z : ℝ × ℝ := (poissonDirectionMoment η,poissonDirectionGain P b η)
    have hz : z ∈ poissonVariationCone κ P b f := by
      refine ⟨v,0,0,hη,by simp,by simpa using hZeroR,by simp,?_⟩
      simp [z,v,poissonDirectionMoment,poissonDirectionGain]
    have hnz : -z ∈ poissonVariationCone κ P b f := by
      refine ⟨0,v,0,by simp,hη,hrem,by simp,?_⟩
      simp [z,v,poissonDirectionMoment,poissonDirectionGain]
    have hEq := poisson_first_variation_equality _ hL hz hnz
    change poissonDirectionGain P b η = -L*poissonDirectionMoment η at hEq
    change (∫ w, a w ∂η) = 0
    rw [integral_add (poisson_direction_gain_integrable P b η)
      ((poisson_direction_moment_integrable η hη).const_mul L),integral_const_mul]
    change poissonDirectionGain P b η+L*poissonDirectionMoment η = 0
    linarith only [hEq]
  filter_upwards [hzero] with w hw
  change F (b-w)-F b+L*w = 0 at hw
  change F b-F (b-w) = L*w
  linarith only [hw]

theorem poisson_maximum_stationary (κ : Measure ℝ) [IsFiniteMeasure κ]
    (hκ : κ (Icc (-1:ℝ) 1)ᶜ = 0) (P : ProbabilityMeasure ℝ) (hP : IsJumpLaw κ P)
    (d : ℝ) (hd : 0 < d) (hmax : poissonMaximizes κ P d) :
    ∃ L ∈ Icc (poissonSlopeLo d) (poissonSlopeHi d),
      (κ {0} ≠ 0 → HasDerivAt (cdf (P : Measure ℝ)) L (-d)) ∧
      ∀ ε > 0, ∀ᵐ w ∂(poissonLevyMeasure κ).restrict (poissonMarkShell ε),
        cdf (P : Measure ℝ) (-d)-cdf (P : Measure ℝ) (-d-w) = L*w := by
  obtain ⟨f,L,hL,hf,hCone⟩ := poisson_maximum_common_slope κ hκ P hP d hd hmax
  refine ⟨L,hL,?_,fun ε hε => poisson_variation_shell_identity κ hκ P (-d) f L hCone ε hε⟩
  intro hα
  have hZero : poissonRemovable κ (0 : Measure ℝ) := by
    refine ⟨0,?_⟩
    simp [poissonDirectionWeight,withDensity_zero_left]
  let z : ℝ × ℝ := (1,-f)
  have hz : z ∈ poissonVariationCone κ P (-d) f := by
    refine ⟨0,0,1,by simp,by simp,by simpa using hZero,fun h => (hα h).elim,?_⟩
    simp [z,poissonDirectionGain,poissonDirectionMoment]
  have hnz : -z ∈ poissonVariationCone κ P (-d) f := by
    refine ⟨0,0,-1,by simp,by simp,by simpa using hZero,fun h => (hα h).elim,?_⟩
    simp [z,poissonDirectionGain,poissonDirectionMoment]
  have he := poisson_first_variation_equality _ hCone hz hnz
  change -f = -L*1 at he
  exact (hf hα).congr_deriv (by linarith only [he])

/-- Equation (5.2) at a maximizing law, including its Gaussian part. -/
theorem poisson_maximum_stationary_ae (κ : Measure ℝ) [IsFiniteMeasure κ]
    (hκ : κ (Icc (-1:ℝ) 1)ᶜ = 0) (P : ProbabilityMeasure ℝ) (hP : IsJumpLaw κ P)
    (d : ℝ) (hd : 0 < d) (hmax : poissonMaximizes κ P d) :
    ∃ L ∈ Icc (poissonSlopeLo d) (poissonSlopeHi d),
      (κ {0} ≠ 0 → HasDerivAt (cdf (P : Measure ℝ)) L (-d)) ∧
      ∀ᵐ w ∂poissonLevyMeasure κ,
        cdf (P : Measure ℝ) (-d)-cdf (P : Measure ℝ) (-d-w) = L*w := by
  obtain ⟨L,hL,hG,hS⟩ := poisson_maximum_stationary κ hκ P hP d hd hmax
  refine ⟨L,hL,hG,?_⟩
  let ν := poissonLevyMeasure κ
  let F := cdf (P : Measure ℝ)
  have h₀ : ν {0} = 0 := by
    change (κ.withDensity (fun x => ENNReal.ofReal ((x^2)⁻¹))) {0} = 0
    rw [withDensity_apply _ (measurableSet_singleton _),Measure.restrict_singleton,
      lintegral_smul_measure,lintegral_dirac (0 : ℝ) (fun x : ℝ => ENNReal.ofReal ((x^2)⁻¹))]
    simp
  let ε (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have hdε (n : ℕ) : 0 < ε n := by unfold ε; positivity
  have ha (n : ℕ) : ∀ᵐ w ∂ν, w ∈ poissonMarkShell (ε n) →
      F (-d)-F (-d-w) = L*w :=
    (ae_restrict_iff' (poisson_markShell_measurable _)).mp (hS _ (hdε n))
  have hAll : ∀ᵐ w ∂ν, ∀ n, w ∈ poissonMarkShell (ε n) →
      F (-d)-F (-d-w) = L*w := ae_all_iff.mpr ha
  filter_upwards [hAll,mem_ae_iff.mpr (show ν (({0}: Set ℝ)ᶜ)ᶜ = 0 by rw [compl_compl,h₀])] with
    w hw hne
  have hpos : 0 < |w| := abs_pos.mpr hne
  obtain ⟨n,hn⟩ := exists_nat_ge (1/|w|)
  apply hw n
  change 1/((n:ℝ)+1) ≤ |w|
  apply (div_le_iff₀ (by positivity)).mpr
  have hh := (div_le_iff₀ hpos).mp hn
  nlinarith only [hh,abs_nonneg w]

end Diffuse
