module

public import Chord.ChordCurveDomination
public import Chord.ChordCurveSlopeBound
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

/-! Differentiation of either half-line kernel integral along an affine
parameter path. -/

open Filter MeasureTheory Set
open scoped Topology

namespace Chord.AnalyticKernel

private theorem continuous_kernel (m : ℝ) : Continuous (g m) :=
  continuous_iff_continuousAt.mpr fun s => (hasDerivAt_g m s).continuousAt

private theorem continuous_kernel_first_moment (m : ℝ) : Continuous (g₁ m) := by
  unfold g₁
  have hc : Continuous (fun r : ℝ => r*integrand m r) := by unfold integrand; fun_prop
  exact intervalIntegral.continuous_primitive (fun a b => hc.intervalIntegrable a b) 0

theorem continuous_curveWeight_arg (d : ℕ) (m δ : ℝ) {V : ℝ} (hV : 0 ≤ V) :
    Continuous (curveWeight d m δ V) := by
  have hg := continuous_kernel m
  have hn : Continuous (curveDenominator d m V) := by unfold curveDenominator; fun_prop
  unfold curveWeight
  exact (by fun_prop : Continuous (fun s : ℝ => Real.exp ((1-m-δ)*s))).div (hn.pow _)
    (fun s => pow_ne_zero _ (curveDenominator_pos d m s hV).ne')

theorem continuous_curveSlope_arg (d : ℕ) (m δ M D W : ℝ) {V : ℝ} (hV : 0 ≤ V) :
    Continuous (curveSlope d m δ V M D W) := by
  have hg := continuous_kernel m
  have hg₁ := continuous_kernel_first_moment m
  have hn : Continuous (curveDenominator d m V) := by unfold curveDenominator; fun_prop
  have hf : Continuous (fun s => (W*g m s-V*M*g₁ m s)/curveDenominator d m V s) :=
    (by fun_prop : Continuous (fun s => W*g m s-V*M*g₁ m s)).div hn
      (fun s => (curveDenominator_pos d m s hV).ne')
  have ht := continuous_curveWeight_arg d m δ hV
  unfold curveSlope
  simp_rw [mul_div_assoc (1+1/(d : ℝ))]
  exact ht.mul ((continuous_id.const_mul (-(M+D))).sub (hf.const_mul _))

theorem hasDerivAt_integral_curveWeight_line {d : ℕ} (hd : 0 < d)
    {m δ V θ σ : ℝ} (hV : 0 < V) (hθ : 0 < θ) (hσ : |σ| = 1)
    (hdom : IntegrableOn (fun a => Real.exp (2*θ*a)*curveWeight d m δ V (σ*a)) (Ioi 0))
    (M D W : ℝ) :
    HasDerivAt
      (fun r : ℝ => ∫ a in Ioi 0, curveWeight d (m+r*M) (δ+r*D) (V+r*W) (σ*a))
      (∫ a in Ioi 0, curveSlope d m δ V M D W (σ*a)) 0 := by
  let C := |D|+((d : ℝ)+2)*|M|
  let B := ((d : ℝ)+1)*|W|/(V/2)
  let ρ := min (V/(2*(|W|+1))) (θ/(C+1))
  let F (r a : ℝ) := curveWeight d (m+r*M) (δ+r*D) (V+r*W) (σ*a)
  let F' (r a : ℝ) := curveSlope d (m+r*M) (δ+r*D) (V+r*W) M D W (σ*a)
  let G (a : ℝ) := ((2 : ℝ)^(d+1)*(C/θ+B))*(Real.exp (2*θ*a)*curveWeight d m δ V (σ*a))
  let μ := volume.restrict (Ioi (0 : ℝ))
  have hC : 0 ≤ C := by unfold C; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  have hρ : 0 < ρ := lt_min (by positivity) (by positivity)
  have hnear (r : ℝ) (hr : r ∈ Metric.ball (0 : ℝ) ρ) :
      V/2 ≤ V+r*W ∧ |(δ+r*D)-δ|+((d : ℝ)+2)*|(m+r*M)-m| ≤ θ := by
    have hr' : |r| ≤ ρ := by
      have h : |r| < ρ := by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hr
      exact h.le
    have hW := (le_min_iff.mp hr').1
    have hC' := (le_min_iff.mp hr').2
    have hW' := (le_div_iff₀ (show 0 < 2*(|W|+1) by positivity)).mp hW
    have hC'' := (le_div_iff₀ (show 0 < C+1 by positivity)).mp hC'
    have hW'' := neg_abs_le (r*W)
    rw [abs_mul] at hW''
    refine ⟨by linarith only [hW',hW'',abs_nonneg r],?_⟩
    rw [add_sub_cancel_left,add_sub_cancel_left,abs_mul,abs_mul]
    unfold C at hC''
    nlinarith only [hC'',abs_nonneg r]
  have hG : Integrable G μ := hdom.const_mul _
  have hF : Integrable (F 0) μ := by
    apply hdom.mono' _ _
    · have h : Continuous (fun a : ℝ => curveWeight d m δ V (σ*a)) :=
        (continuous_curveWeight_arg d m δ hV.le).comp
        (continuous_const.mul continuous_id : Continuous (fun a : ℝ => σ*a))
      simpa only [F,zero_mul,add_zero] using h.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi] with a ha
      have he := Real.one_le_exp_iff.mpr (show 0 ≤ 2*θ*a by
        exact mul_nonneg (by positivity) ha.le)
      simpa only [F,zero_mul,add_zero,Real.norm_of_nonneg (curveWeight_pos d m δ (σ*a) hV.le).le,
        one_mul] using mul_le_mul_of_nonneg_right he (curveWeight_pos d m δ (σ*a) hV.le).le
  have hFm : ∀ᶠ r in 𝓝 (0 : ℝ), AEStronglyMeasurable (F r) μ := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hρ] with r hr
    exact ((continuous_curveWeight_arg d (m+r*M) (δ+r*D) ((half_pos hV).le.trans (hnear r hr).1)).comp
      (continuous_const.mul continuous_id)).aestronglyMeasurable
  have hDm : AEStronglyMeasurable (F' 0) μ := by
    have h : Continuous (fun a : ℝ => curveSlope d m δ V M D W (σ*a)) :=
      (continuous_curveSlope_arg d m δ M D W hV.le).comp
        (continuous_const.mul continuous_id : Continuous (fun a : ℝ => σ*a))
    simpa only [F',zero_mul,add_zero] using h.aestronglyMeasurable
  have hBound : ∀ᵐ a ∂μ, ∀ r ∈ Metric.ball (0 : ℝ) ρ, ‖F' r a‖ ≤ G a := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi] with a ha r hr
    have ha' : 0 ≤ a := ha.le
    have hAbs : |σ*a| = a := by rw [abs_mul,hσ,one_mul,abs_of_nonneg ha']
    obtain ⟨hmin,hshift⟩ := hnear r hr
    have hv : 0 < V+r*W := (half_pos hV).trans_le hmin
    have hD' := abs_curveSlope_le hd (m+r*M) (δ+r*D) M D W (σ*a) hv
    rw [hAbs] at hD'
    have hV' : (1/2 : ℝ)*V ≤ V+r*W := by linarith only [hmin]
    have hT := curveWeight_le_of_parameter_shift d m (m+r*M) δ (δ+r*D) (σ*a)
      hV.le (show (1/2 : ℝ) ∈ Ioc 0 1 by norm_num) hV'
    rw [hAbs] at hT
    have h₁ : F r a ≤ (2 : ℝ)^(d+1)*Real.exp (θ*a)*curveWeight d m δ V (σ*a) := by
      rw [show (1/2 : ℝ)⁻¹ = 2 by norm_num] at hT
      exact hT.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hshift ha'))
          (by positivity)) (curveWeight_pos d m δ (σ*a) hV.le).le)
    have h₂ : ((d : ℝ)+1)*|W|/(V+r*W) ≤ B :=
      div_le_div_of_nonneg_left (by positivity) (half_pos hV) hmin
    have he₁ : 1 ≤ Real.exp (θ*a) := Real.one_le_exp_iff.mpr (mul_nonneg hθ.le ha')
    have he₂ : θ*a ≤ Real.exp (θ*a) := by linarith only [Real.add_one_le_exp (θ*a)]
    have he₃ : a ≤ Real.exp (θ*a)/θ := by
      apply (le_div_iff₀ hθ).mpr
      simpa only [mul_comm] using he₂
    have h₃ : C*a+B ≤ (C/θ+B)*Real.exp (θ*a) := by
      have hca := mul_le_mul_of_nonneg_left he₃ hC
      have hcb := mul_le_mul_of_nonneg_left he₁ hB
      exact (add_le_add hca (by simpa only [mul_one] using hcb)).trans_eq (by ring)
    rw [Real.norm_eq_abs]
    apply hD'.trans
    change F r a * (C*a+_) ≤ G a
    calc
      _ ≤ F r a * (C*a+B) := mul_le_mul_of_nonneg_left (add_le_add_right h₂ _) (curveWeight_pos d _ _ _ hv.le).le
      _ ≤ _ := (mul_le_mul h₁ h₃ (add_nonneg (mul_nonneg hC ha') hB)
        (mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)
          (curveWeight_pos d m δ (σ*a) hV.le).le)).trans_eq (by
          unfold G
          rw [show 2*θ*a = θ*a+θ*a by ring,Real.exp_add]
          ring)
  have hDeriv : ∀ᵐ a ∂μ, ∀ r ∈ Metric.ball (0 : ℝ) ρ, HasDerivAt (fun t => F t a) (F' r a) r :=
    ae_of_all _ fun a r hr => by
      have hV' := (half_pos hV).le.trans (hnear r hr).1
      have h := hasDerivAt_curveWeight_parameters hd.ne' (s := σ*a) (t := r)
        (((hasDerivAt_id r).mul_const M).const_add m)
        (((hasDerivAt_id r).mul_const D).const_add δ)
        (((hasDerivAt_id r).mul_const W).const_add V) hV'
      simpa only [F,F',curveSlope,id_eq,one_mul] using h
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds (0 : ℝ) hρ)
    hFm hF hDm hBound hG hDeriv).2
  simpa only [μ,F,F',zero_mul,add_zero] using h

end Chord.AnalyticKernel
