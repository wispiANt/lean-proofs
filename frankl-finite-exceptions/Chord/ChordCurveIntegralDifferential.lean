module

public import Chord.ChordCurveDifferential
public import Chord.ChordCurveIntegralDerivative
public import Chord.ChordCurveExistence

@[expose] public section

/-! Fréchet differentiation of the half-line integrals and continuity
of the integrated differential. -/

open Filter MeasureTheory Set Real
open scoped Topology

namespace Chord.AnalyticKernel

noncomputable def curveHalfIntegral (d : ℕ) (σ : ℝ) (p : CurveParameters) : ℝ :=
  ∫ a in Ioi 0, curveWeight d p.1 p.2.1 p.2.2 (σ*a)

noncomputable def halfIntegralDifferential (d : ℕ) (σ : ℝ) (p : CurveParameters) :
    CurveParameters →L[ℝ] ℝ :=
  ∫ a in Ioi 0, curveDifferential d p (σ*a)

private theorem continuous_curveDifferential_arg (d : ℕ) (p : CurveParameters)
    (hV : 0 ≤ p.2.2) : Continuous (curveDifferential d p) := by
  have h₁ := continuous_curveSlope_arg d p.1 p.2.1 1 0 0 hV
  have h₂ := continuous_curveSlope_arg d p.1 p.2.1 0 1 0 hV
  have h₃ := continuous_curveSlope_arg d p.1 p.2.1 0 0 1 hV
  unfold curveDifferential
  fun_prop

private theorem continuousAt_curveDifferential_param (d : ℕ) (p : CurveParameters)
    (s : ℝ) (hV : 0 ≤ p.2.2) : ContinuousAt (fun x : CurveParameters => curveDifferential d x s) p := by
  have hg (m : ℝ) : ContinuousAt (fun t : ℝ => g t s) m := (hasDerivAt_g_mean m s).continuousAt
  have hg₁ : Continuous (fun m : ℝ => g₁ m s) := by
    unfold g₁ integrand
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) 0 s
  have hA : ContinuousAt (fun x : CurveParameters => g x.1 s) p :=
    (hg p.1).comp continuous_fst.continuousAt
  have hB : Continuous (fun x : CurveParameters => g₁ x.1 s) := hg₁.comp continuous_fst
  let hN (x : CurveParameters) := curveDenominator d x.1 x.2.2 s
  have hn : ContinuousAt hN p := by unfold hN curveDenominator; fun_prop
  have hn₀ := (curveDenominator_pos d p.1 s hV).ne'
  have hT : ContinuousAt (fun x : CurveParameters => curveWeight d x.1 x.2.1 x.2.2 s) p := by
    unfold curveWeight
    exact (by fun_prop : ContinuousAt (fun x : CurveParameters => Real.exp ((1-x.1-x.2.1)*s)) p).div
      (hn.pow _) (pow_ne_zero _ hn₀)
  have hSlope (M D W : ℝ) :
      ContinuousAt (fun x : CurveParameters => curveSlope d x.1 x.2.1 x.2.2 M D W s) p := by
    have hQ : ContinuousAt (fun x : CurveParameters =>
        (1+1/(d : ℝ))*(W*g x.1 s-x.2.2*M*g₁ x.1 s)/hN x) p :=
      (by fun_prop : ContinuousAt (fun x : CurveParameters =>
        (1+1/(d : ℝ))*(W*g x.1 s-x.2.2*M*g₁ x.1 s)) p).div hn hn₀
    unfold curveSlope
    exact hT.mul (hQ.const_sub _)
  unfold curveDifferential
  exact (((hSlope 1 0 0).smul continuousAt_const).add
    ((hSlope 0 1 0).smul continuousAt_const)).add ((hSlope 0 0 1).smul continuousAt_const)

noncomputable def curveWeightedHalfIntegral (d : ℕ) (σ : ℝ) (w : ℝ → ℝ) (p : CurveParameters) : ℝ :=
  ∫ a in Ioi 0, w a*curveWeight d p.1 p.2.1 p.2.2 (σ*a)

noncomputable def weightedHalfIntegralDifferential (d : ℕ) (σ : ℝ) (w : ℝ → ℝ) (p : CurveParameters) :
    CurveParameters →L[ℝ] ℝ :=
  ∫ a in Ioi 0, w a • curveDifferential d p (σ*a)

theorem weightedHalfIntegral_differential_and_continuity {d : ℕ} (hd : 0 < d) (p : CurveParameters)
    {w : ℝ → ℝ} (hw : Continuous w) {σ θ : ℝ} (hσ : |σ| = 1) (hV : 0 < p.2.2) (hθ : 0 < θ)
    (hI : IntegrableOn (fun a => |w a| *(exp (2*θ*a)*curveWeight d p.1 p.2.1 p.2.2 (σ*a))) (Ioi 0)) :
    HasFDerivAt (curveWeightedHalfIntegral d σ w) (weightedHalfIntegralDifferential d σ w p) p ∧
      ContinuousAt (weightedHalfIntegralDifferential d σ w) p := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let C : ℝ := (d : ℝ)+3
  let r := min (p.2.2/2) (θ/C)
  let F (x : CurveParameters) (a : ℝ) := curveWeight d x.1 x.2.1 x.2.2 (σ*a)
  let F' (x : CurveParameters) (a : ℝ) := curveDifferential d x (σ*a)
  let B := ((d : ℝ)+1)/(p.2.2/2)
  let G (a : ℝ) := ((2 : ℝ)^(d+1)*(C/θ+B))*(exp (2*θ*a)*F p a)
  have hC : 0 < C := by unfold C; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  have hr : 0 < r := lt_min (half_pos hV) (div_pos hθ hC)
  have hδ (x : CurveParameters) (hx : x ∈ Metric.ball p r) :
      p.2.2/2 ≤ x.2.2 ∧ |x.2.1-p.2.1|+((d : ℝ)+2)*|x.1-p.1| ≤ θ := by
    have h := (Metric.mem_ball.mp hx).le
    rw [dist_eq_norm] at h
    have h₁ := (norm_fst_le (x-p)).trans h
    have h₂ := (norm_fst_le (x-p).2).trans ((norm_snd_le (x-p)).trans h)
    have h₃ := (norm_snd_le (x-p).2).trans ((norm_snd_le (x-p)).trans h)
    change ‖x.1-p.1‖ ≤ r at h₁
    change ‖x.2.1-p.2.1‖ ≤ r at h₂
    change ‖x.2.2-p.2.2‖ ≤ r at h₃
    rw [Real.norm_eq_abs] at h₁ h₂ h₃
    have hh := (le_div_iff₀ hC).mp (min_le_right (p.2.2/2) (θ/C))
    have hmul := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (d : ℝ)+2 by positivity)
    refine ⟨?_,?_⟩
    · have hNeg := (neg_le_neg (h₃.trans (min_le_left _ _))).trans (neg_abs_le (x.2.2-p.2.2))
      linarith only [hNeg]
    · unfold C at hh
      nlinarith only [h₂,hmul,hh]
  have hG : Integrable (fun a => |w a| *G a) μ := by
    refine (hI.const_mul ((2 : ℝ)^(d+1)*(C/θ+B))).congr (ae_of_all _ (fun a => ?_))
    unfold G
    ring
  have hFMeas (x : CurveParameters) (hx : 0 ≤ x.2.2) : AEStronglyMeasurable (F x) μ := by
    have h : Continuous (F x) := (continuous_curveWeight_arg d x.1 x.2.1 hx).comp
      (continuous_const.mul continuous_id)
    exact h.aestronglyMeasurable
  have hF'Meas (x : CurveParameters) (hx : 0 ≤ x.2.2) : AEStronglyMeasurable (F' x) μ := by
    have h : Continuous (F' x) := (continuous_curveDifferential_arg d x hx).comp
      (continuous_const.mul continuous_id)
    exact h.aestronglyMeasurable
  have hWFMeas (x : CurveParameters) (hx : 0 ≤ x.2.2) :
      AEStronglyMeasurable (fun a => w a*F x a) μ := hw.aestronglyMeasurable.mul (hFMeas x hx)
  have hWF'Meas (x : CurveParameters) (hx : 0 ≤ x.2.2) :
      AEStronglyMeasurable (fun a => w a • F' x a) μ := hw.aestronglyMeasurable.smul (hF'Meas x hx)
  have hFInt : Integrable (fun a => w a*F p a) μ := by
    apply hI.mono' (hWFMeas p hV.le)
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi] with a ha
    have hT : 0 ≤ F p a := (curveWeight_pos d p.1 p.2.1 (σ*a) hV.le).le
    rw [norm_mul,Real.norm_eq_abs,Real.norm_of_nonneg hT]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (Real.one_le_exp_iff.mpr (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hθ.le) ha.le)) hT
  have huniform : ∀ᵐ a ∂μ, ∀ x ∈ Metric.ball p r, ‖F' x a‖ ≤ G a := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi] with a ha x hx
    have ha₀ : 0 ≤ a := ha.le
    have habs : |σ*a| = a := by rw [abs_mul, hσ, one_mul, abs_of_nonneg ha₀]
    obtain ⟨hVx,hsh⟩ := hδ x hx
    have hv : 0 < x.2.2 := (half_pos hV).trans_le hVx
    have hT := curveWeight_le_of_parameter_shift d p.1 x.1 p.2.1 x.2.1 (σ*a)
      (V := p.2.2) (V' := x.2.2) hV.le (show (1/2 : ℝ) ∈ Ioc 0 1 by norm_num)
      (by linarith only [hVx])
    rw [habs, show (1/2 : ℝ)⁻¹ = 2 by norm_num] at hT
    have hT' : F x a ≤ (2 : ℝ)^(d+1)*exp (θ*a)*F p a :=
      hT.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hsh ha₀))
          (by positivity)) (curveWeight_pos d _ _ _ hV.le).le)
    have hD := norm_curveDifferential_le hd x (σ*a) hv
    rw [habs] at hD
    have hB' : ((d : ℝ)+1)/x.2.2 ≤ B :=
      div_le_div_of_nonneg_left (by positivity) (half_pos hV) hVx
    have he₁ : 1 ≤ exp (θ*a) := one_le_exp_iff.mpr (mul_nonneg hθ.le ha₀)
    have he₂ : a ≤ exp (θ*a)/θ := by
      apply (le_div_iff₀ hθ).mpr
      have he := add_one_le_exp (θ*a)
      nlinarith only [he]
    have hh : C*a+B ≤ (C/θ+B)*exp (θ*a) := by
      have h₁ := mul_le_mul_of_nonneg_left he₂ hC.le
      have h₂ := mul_le_mul_of_nonneg_left he₁ hB
      exact (add_le_add h₁ (by simpa only [mul_one] using h₂)).trans_eq (by ring)
    refine hD.trans ?_
    change F x a*(C*a+_) ≤ G a
    calc
      _ ≤ F x a*(C*a+B) :=
        mul_le_mul_of_nonneg_left (add_le_add_right hB' _) (curveWeight_pos d _ _ _ hv.le).le
      _ ≤ _ := (mul_le_mul hT' hh (add_nonneg (mul_nonneg hC.le ha₀) hB)
        (mul_nonneg (mul_nonneg (by positivity) (exp_pos _).le)
          (curveWeight_pos d _ _ _ hV.le).le)).trans_eq (by
          unfold G
          rw [show 2*θ*a = θ*a+θ*a by ring,exp_add]
          ring)
  have huniform' : ∀ᵐ a ∂μ, ∀ x ∈ Metric.ball p r, ‖w a • F' x a‖ ≤ |w a| *G a := by
    filter_upwards [huniform] with a ha x hx
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (ha x hx) (abs_nonneg _)
  have hmem := Metric.ball_mem_nhds p hr
  have hMeas : ∀ᶠ x in 𝓝 p, AEStronglyMeasurable (fun a => w a*F x a) μ := by
    filter_upwards [hmem] with x hx
    exact hWFMeas x ((half_pos hV).le.trans (hδ x hx).1)
  have hDiff : ∀ᵐ a ∂μ, ∀ x ∈ Metric.ball p r,
      HasFDerivAt (fun y => w a*F y a) (w a • F' x a) x :=
    ae_of_all _ fun a x hx =>
      (hasFDerivAt_curveWeight hd x (σ*a) ((half_pos hV).le.trans (hδ x hx).1)).const_smul (w a)
  refine ⟨hasFDerivAt_integral_of_dominated_of_fderiv_le hmem hMeas hFInt
      (hWF'Meas p hV.le) huniform' hG hDiff,?_⟩
  have hMeas' : ∀ᶠ x in 𝓝 p, AEStronglyMeasurable (fun a => w a • F' x a) μ := by
    filter_upwards [hmem] with x hx
    exact hWF'Meas x ((half_pos hV).le.trans (hδ x hx).1)
  have hBnd : ∀ᶠ x in 𝓝 p, ∀ᵐ a ∂μ, ‖w a • F' x a‖ ≤ |w a| *G a := by
    filter_upwards [hmem] with x hx
    exact huniform'.mono fun a ha => ha x hx
  have hlim : ∀ᵐ a ∂μ, Tendsto (fun x => w a • F' x a) (𝓝 p) (𝓝 (w a • F' p a)) :=
    ae_of_all _ fun a =>
      ((continuousAt_curveDifferential_param d p (σ*a) hV.le).const_smul (w a)).tendsto
  exact tendsto_integral_filter_of_dominated_convergence (fun a => |w a| *G a) hMeas' hBnd hG hlim

theorem halfIntegral_differential_and_continuity {d : ℕ} (hd : 0 < d) (p : CurveParameters)
    {σ θ : ℝ} (hσ : |σ| = 1) (hV : 0 < p.2.2) (hθ : 0 < θ)
    (hI : IntegrableOn (fun a => exp (2*θ*a)*curveWeight d p.1 p.2.1 p.2.2 (σ*a)) (Ioi 0)) :
    HasFDerivAt (curveHalfIntegral d σ) (halfIntegralDifferential d σ p) p ∧
      ContinuousAt (halfIntegralDifferential d σ) p := by
  have hI' : IntegrableOn (fun a : ℝ => |(1 : ℝ)| *(exp (2*θ*a)*curveWeight d p.1 p.2.1 p.2.2 (σ*a))) (Ioi 0) := by
    simpa only [abs_one,one_mul] using hI
  have h := weightedHalfIntegral_differential_and_continuity hd p (w := fun _ => (1 : ℝ))
    continuous_const hσ hV hθ hI'
  have hF : curveWeightedHalfIntegral d σ (fun _ => (1 : ℝ)) = curveHalfIntegral d σ := by
    funext q
    simp only [curveWeightedHalfIntegral,curveHalfIntegral,one_mul]
  have hD : weightedHalfIntegralDifferential d σ (fun _ => (1 : ℝ)) = halfIntegralDifferential d σ := by
    funext q
    simp only [weightedHalfIntegralDifferential,halfIntegralDifferential,one_smul]
  rwa [hF,hD] at h

end Chord.AnalyticKernel
