module

public import Joined.PoissonMaximizing
public import Joined.PoissonMaximumMoment
public import Joined.PoissonSignedCutComparison
public import Joined.PoissonTiltBalance
public import Joined.PoissonUnitConditions

@[expose] public section

/-! The critical Poisson comparison and its equality case. -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal
noncomputable section

namespace Diffuse

set_option maxHeartbeats 1400000 in
theorem poisson_maximizer_extremizer (κ : Measure ℝ) [IsFiniteMeasure κ]
    (hκ : κ (Icc (-1:ℝ) 1)ᶜ = 0) (P : ProbabilityMeasure ℝ) (hP : IsJumpLaw κ P)
    (d : ℝ) (hd : 0 < d) (hmax : poissonMaximizes κ P d)
    (hp : poissonThresholdEnvelope d ≤ (P : Measure ℝ).real (Iic (-d))) :
    (P : Measure ℝ).real (Iic (-d)) = Real.exp (-d) ∧
      d ≤ Real.log 2 ∧ κ = ENNReal.ofReal d • Measure.dirac 1 := by
  let μ := (P : Measure ℝ)
  let p := μ.real (Iic (-d))
  let V := κ.real univ
  obtain ⟨L,hG,hJ,hd₂,hL,hL₁,hV,hpc⟩ := poisson_maximum_cut_parameters κ hκ P hP d hd hmax hp
  have hJ' := poisson_stationary_ae_squared_measure κ P (-d) L hJ
  have hd₁ : d < 1 := hd₂.trans_lt (by
    have h := Real.log_lt_sub_one_of_pos (by norm_num : (0:ℝ) < 2) (by norm_num)
    norm_num at h
    exact h)
  let D (s : ℝ) := ∫ w, poissonTiltCutWeight κ P hP (-d) L s w ∂κ
  let K' (sign y : ℝ) := Real.exp (-poissonExponent κ (sign*y)) *
    deriv (fun t => poissonExponent κ (sign*t)) y
  have hK (sign : ℝ) : TiltIntegralConditions sign d (tiltPrimitive κ sign) (K' sign) :=
    poisson_tilt_actual_conditions κ hκ sign d ⟨hd,hd₁⟩
  obtain ⟨hU₁,hU₂⟩ := poisson_tilt_unit_conditions V d measureReal_nonneg ⟨hd,hd₁⟩
  have hD (s : ℝ) : HasDerivAt (tiltedTailMass μ (-d)) (-D s) s :=
    poisson_tiltedTailMass_stationary_deriv κ hκ P hP (-d) L s hL.le hG hJ'
  have hD₀ (s : ℝ) : 0 ≤ D s :=
    integral_nonneg (poisson_tiltCutWeight_nonneg κ P hP (-d) L s hL.le)
  have hExp (sign y : ℝ) : deriv (fun t => poissonExponent κ (sign*t)) y =
      poissonTiltMean κ (sign*y)*sign := by
    have h := (poisson_exponent_hasDerivAt κ μ hκ hP (sign*y)).comp y
      (hasDerivAt_id y |>.const_mul sign)
    simpa only [Function.comp_def,id_eq,mul_one] using h.deriv
  have hplus (y : ℝ) (hy : 0 < y) : D y ≤ L*(tiltWeight 1 d y*K' 1 y) := by
    have h := (poisson_signed_weight_compare_integral κ hκ P hP (-d) L y hL.le hy.le hJ').1
    have hs : 0 < 1-Real.exp (-y) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hy))
    rw [mul_comm (1-Real.exp (-y))] at h
    apply (le_div_iff₀ hs).mpr at h
    have he : L*(tiltWeight 1 d y*K' 1 y) =
        L*Real.exp (y*(-d)-poissonExponent κ y)*poissonTiltMean κ y/(1-Real.exp (-y)) := by
      unfold K' tiltWeight positiveTiltWeight
      rw [hExp]
      simp only [if_true,one_mul,mul_one]
      rw [show y*(-d)-poissonExponent κ y = -d*y + -poissonExponent κ y by ring,Real.exp_add]
      ring
    rw [he]
    exact h
  have hminus (y : ℝ) (hy : 0 < y) : L*(tiltWeight (-1) d y*K' (-1) y) ≤ D (-y) := by
    have h := (poisson_signed_weight_compare_integral κ hκ P hP (-d) L y hL.le hy.le hJ').2
    have hs : 0 < Real.exp y-1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hy)
    rw [mul_comm (Real.exp y-1)] at h
    apply (div_le_iff₀ hs).mpr at h
    have he : L*(tiltWeight (-1) d y*K' (-1) y) =
        L*Real.exp ((-y)*(-d)-poissonExponent κ (-y))*(-poissonTiltMean κ (-y))/(Real.exp y-1) := by
      rw [show tiltWeight (-1) d y = negativeTiltWeight d y by
        rw [negativeTiltWeight_complement d y hy,tiltWeight,if_neg (by norm_num : (-1:ℝ) ≠ 1)]]
      unfold K' negativeTiltWeight
      rw [hExp]
      simp only [neg_one_mul,mul_neg,mul_one]
      simp only [neg_mul,mul_neg,neg_neg]
      rw [show y*d-poissonExponent κ (-y) = d*y + -poissonExponent κ (-y) by ring,Real.exp_add]
      ring
    rw [he]
    exact h
  have hpExp : Real.exp (-d) ≤ p := (le_max_left _ _).trans hp
  obtain ⟨hMass₁,hMass₂⟩ := jumpLaw_tiltedTailMass_weighted_compare κ μ hP (-d)
    ((Real.exp_pos _).trans_le hpExp) hpc D
    (fun y => tiltWeight 1 d y*K' 1 y) (fun y => tiltWeight (-1) d y*K' (-1) y)
    L hL hD hD₀ (hK 1).intWeightDerivative (hK (-1)).intWeightDerivative hplus hminus
  have hEnd := poisson_step_five κ hκ d p L hd hd₂ hL hpExp measureReal_le_one hV
    (K' 1) (K' (-1)) (hK 1) (hK (-1)) hU₁ hU₂ hMass₁ hMass₂
  exact ⟨hEnd.1,hd₂,hEnd.2⟩

/-- Theorem 5.1 for all squared-jump measures, with equality necessity. -/
theorem poisson_maximum (κ μ : Measure ℝ) [IsFiniteMeasure κ] [IsProbabilityMeasure μ]
    (hsupp : κ (Set.Icc (-1 : ℝ) 1)ᶜ = 0) (hlaw : IsJumpLaw κ μ)
    (d : ℝ) (hd : 0 < d) :
    let p := (μ (Set.Iic (-d))).toReal
    p ≤ max (Real.exp (-d)) (1 / 2) ∧
      (p = max (Real.exp (-d)) (1 / 2) →
        d ≤ Real.log 2 ∧ κ = ENNReal.ofReal d • Measure.dirac 1) := by
  intro p
  let P : ProbabilityMeasure ℝ := ⟨μ,inferInstance⟩
  have hAll (η : Measure ℝ) [IsFiniteMeasure η] (Q : ProbabilityMeasure ℝ) (e : ℝ)
      (hη : η (Icc (-1:ℝ) 1)ᶜ = 0) (hQ : IsJumpLaw η Q) (he : 0 < e) :
      (Q : Measure ℝ).real (Iic (-e)) ≤ poissonThresholdEnvelope e := by
    by_contra! hbad
    obtain ⟨K,R,t,hK,hR,ht,hRbad,hopt⟩ :=
      poisson_positive_advantage_is_attained (⟨η,inferInstance⟩ : FiniteMeasure ℝ) Q e hη hQ he hbad
    have hmax : poissonMaximizes (K : Measure ℝ) R t := by
      intro η' hFin hη' Q' hQ' e' he'
      exact hopt ⟨η',hFin⟩ Q' e' hη' hQ' he'
    have hR' := poisson_maximizer_extremizer K hK R hR t ht hmax hRbad.le
    rw [hR'.1] at hRbad
    exact (not_lt_of_ge (le_max_left _ _)) hRbad
  refine ⟨hAll κ P d hsupp hlaw hd,fun h => ?_⟩
  have hmax : poissonMaximizes κ P d := by
    intro η hFin hη Q hQ e he
    change (Q : Measure ℝ).real (Iic (-e))-poissonThresholdEnvelope e ≤ p-poissonThresholdEnvelope d
    change p = poissonThresholdEnvelope d at h
    rw [h,sub_self]
    exact sub_nonpos.mpr (hAll η Q e hη hQ he)
  change p = poissonThresholdEnvelope d at h
  exact (poisson_maximizer_extremizer κ hsupp P hlaw d hd hmax h.ge).2

end Diffuse
