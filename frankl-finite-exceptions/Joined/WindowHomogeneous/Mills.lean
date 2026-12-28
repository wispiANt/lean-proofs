module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-! The Mills ratio `e^{x²/2}∫_x^∞ e^{-y²/2}dy` and its first three rational bounds. -/

namespace WindowHomogeneous

open Real Filter MeasureTheory Set
open scoped Topology

noncomputable def bell (x : ℝ) : ℝ := exp (-x^2/2)
noncomputable def rootTau : ℝ := sqrt (2*π)

theorem bell_pos (x : ℝ) : 0 < bell x := exp_pos _

theorem bell_deriv (x : ℝ) : HasDerivAt bell (-x*bell x) x := by
  have h := (((hasDerivAt_pow 2 x).neg.div_const 2).exp)
  refine h.congr_deriv ?_
  simp [bell]; ring

theorem bell_continuous : Continuous bell := by unfold bell; fun_prop

theorem bell_eq (x : ℝ) : bell x = exp (-(1/2)*x^2) := by unfold bell; congr 1; ring

theorem rootTau_pos : 0 < rootTau := by unfold rootTau; positivity

theorem bell_integrable : Integrable bell := by
  have := integrable_exp_neg_mul_sq (b := 1/2) (by norm_num)
  exact this.congr (.of_forall fun x => (bell_eq x).symm)

theorem bell_half : ∫ x in Ioi (0:ℝ), bell x = rootTau/2 := by
  simp_rw [bell_eq,integral_gaussian_Ioi]
  unfold rootTau; congr 2; ring

/-- The upper tail `∫_x^∞ e^{-y²/2}dy`. -/
noncomputable def tail (x : ℝ) : ℝ := rootTau/2-∫ y in (0:ℝ)..x, bell y

theorem tail_zero : tail 0 = rootTau/2 := by simp [tail]

theorem tail_deriv (x : ℝ) : HasDerivAt tail (-bell x) x := by
  have := (intervalIntegral.integral_hasDerivAt_right (bell_continuous.intervalIntegrable 0 x)
    (bell_continuous.stronglyMeasurableAtFilter _ _) bell_continuous.continuousAt).const_sub (rootTau/2)
  exact this

theorem tail_tendsto : Tendsto tail atTop (𝓝 0) := by
  have h := intervalIntegral_tendsto_integral_Ioi (0:ℝ) bell_integrable.integrableOn tendsto_id
  rw [bell_half] at h
  have h₁ := h.const_sub (rootTau/2)
  rw [sub_self] at h₁
  exact h₁

theorem bell_le (x : ℝ) (hx : 0 < x) : bell x ≤ 2/x^2 := by
  have h := add_one_le_exp (x^2/2)
  have h₁ : bell x*exp (x^2/2) = 1 := by unfold bell; rw [← exp_add]; simp; ring
  rw [le_div_iff₀ (by positivity)]
  nlinarith [bell_pos x]

theorem bell_mul_tendsto {f : ℝ → ℝ} (hf : ∀ x, 1 ≤ x → |f x| ≤ 1) :
    Tendsto (fun x => bell x*f x) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => 2/x^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
  refine squeeze_zero_norm' ?_ h
  filter_upwards [eventually_ge_atTop 1] with x hx
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (bell_pos x)]
  exact (mul_le_of_le_one_right (bell_pos x).le (hf x hx)).trans (bell_le x (by linarith))

/-- `e^{x²/2}∫_x^∞ e^{-y²/2}dy`. -/
noncomputable def mills (x : ℝ) : ℝ := tail x/bell x

theorem mills_zero : mills 0 = rootTau/2 := by simp [mills,tail_zero,bell]

theorem mills_deriv (x : ℝ) : HasDerivAt mills (x*mills x-1) x := by
  have hb := (bell_pos x).ne'
  refine ((tail_deriv x).div (bell_deriv x) hb).congr_deriv ?_
  unfold mills; field_simp; ring

theorem mills_continuous : Continuous mills :=
  continuous_iff_continuousAt.mpr fun x => (mills_deriv x).continuousAt

/-- Comparison of the tail with `e^{-x²/2}f`. -/
theorem tail_compare {f f' : ℝ → ℝ} (hd : ∀ x, 0 < x → HasDerivAt f (f' x) x)
    (hf : ∀ x, 1 ≤ x → |f x| ≤ 1) :
    ((∀ x, 0 < x → f' x-x*f x+1 ≤ 0) → ∀ x, 0 < x → mills x ≤ f x) ∧
    ((∀ x, 0 < x → 0 ≤ f' x-x*f x+1) → ∀ x, 0 < x → f x ≤ mills x) := by
  let F := fun x => bell x*f x-tail x
  have hF (x : ℝ) (hx : 0 < x) : HasDerivAt F (bell x*(f' x-x*f x+1)) x := by
    refine (((bell_deriv x).mul (hd x hx)).sub (tail_deriv x)).congr_deriv ?_
    ring
  have hl : Tendsto F atTop (𝓝 0) := by simpa using (bell_mul_tendsto hf).sub tail_tendsto
  have hc : ContinuousOn F (Ioi 0) := fun x hx => (hF x hx).continuousAt.continuousWithinAt
  constructor
  · intro h x hx
    have hm : AntitoneOn F (Ioi 0) := antitoneOn_of_deriv_nonpos (convex_Ioi 0) hc
      (fun y hy => by
        rw [interior_Ioi] at hy; exact (hF y hy).differentiableAt.differentiableWithinAt)
      fun y hy => by
        rw [interior_Ioi] at hy; rw [(hF y hy).deriv]
        exact mul_nonpos_of_nonneg_of_nonpos (bell_pos y).le (h y hy)
    have h₀ : 0 ≤ F x := le_of_tendsto' (hl.comp (tendsto_atTop_mono (fun y => le_max_right x y) tendsto_id))
      fun y => by
        change _
        exact hm hx (lt_of_lt_of_le hx (le_max_left x y)) (le_max_left x y)
    unfold mills; rw [div_le_iff₀ (bell_pos x)]
    simp only [F] at h₀; linarith
  · intro h x hx
    have hm : MonotoneOn F (Ioi 0) := monotoneOn_of_deriv_nonneg (convex_Ioi 0) hc
      (fun y hy => by
        rw [interior_Ioi] at hy; exact (hF y hy).differentiableAt.differentiableWithinAt)
      fun y hy => by
        rw [interior_Ioi] at hy; rw [(hF y hy).deriv]
        exact mul_nonneg (bell_pos y).le (h y hy)
    have h₀ : F x ≤ 0 := ge_of_tendsto' (hl.comp (tendsto_atTop_mono (fun y => le_max_right x y) tendsto_id))
      fun y => by
        change _
        exact hm hx (lt_of_lt_of_le hx (le_max_left x y)) (le_max_left x y)
    unfold mills; rw [le_div_iff₀ (bell_pos x)]
    simp only [F] at h₀; linarith

theorem mills_le_one {x : ℝ} (hx : 0 < x) : x*mills x ≤ 1 := by
  have h := (tail_compare (f := fun x => x⁻¹) (f' := fun x => -(x^2)⁻¹)
    (fun x hx => hasDerivAt_inv hx.ne') (fun x hx => by
      rw [abs_of_pos (by positivity)]; exact inv_le_one_of_one_le₀ hx)).1
    (fun x hx => by
      rw [mul_inv_cancel₀ hx.ne']
      have : 0 ≤ (x^2)⁻¹ := by positivity
      linarith) x hx
  calc _ ≤ x*x⁻¹ := mul_le_mul_of_nonneg_left h hx.le
    _ = 1 := mul_inv_cancel₀ hx.ne'

theorem le_mills {x : ℝ} (hx : 0 < x) : x ≤ (1+x^2)*mills x := by
  have h := (tail_compare (f := fun x => x/(1+x^2)) (f' := fun x => (1-x^2)/(1+x^2)^2)
    (fun x hx => by
      have := (hasDerivAt_id x).div ((hasDerivAt_pow 2 x).const_add 1) (by positivity)
      refine this.congr_deriv ?_
      simp; ring) (fun x hx => by
      have : 0 < x := by linarith
      rw [abs_of_nonneg (by positivity),div_le_one (by positivity)]; nlinarith)).2
    (fun x hx => by
      have : (1-x^2)/(1+x^2)^2-x*(x/(1+x^2))+1 = 2/(1+x^2)^2 := by field_simp; ring
      rw [this]; positivity) x hx
  rw [div_le_iff₀ (by positivity)] at h; linarith

theorem mills_le {x : ℝ} (hx : 0 < x) : (x^3+3*x)*mills x ≤ x^2+2 := by
  have h := (tail_compare (f := fun x => (x^2+2)/(x^3+3*x))
    (f' := fun x => (2*x*(x^3+3*x)-(x^2+2)*(3*x^2+3))/(x^3+3*x)^2)
    (fun x hx => by
      have := ((hasDerivAt_pow 2 x).add_const 2).div
        ((hasDerivAt_pow 3 x).add ((hasDerivAt_id x).const_mul 3))
        (by change x^3+3*x ≠ 0; positivity)
      refine this.congr_deriv ?_
      simp) (fun x hx => by
      have : 0 < x := by linarith
      rw [abs_of_nonneg (by positivity),div_le_one (by positivity)]; nlinarith [sq_nonneg (x-1)])).1
    (fun x hx => by
      have : (2*x*(x^3+3*x)-(x^2+2)*(3*x^2+3))/(x^3+3*x)^2-x*((x^2+2)/(x^3+3*x))+1 =
          -(6/(x^3+3*x)^2) := by field_simp; ring
      rw [this]; have : 0 < 6/(x^3+3*x)^2 := by positivity
      linarith) x hx
  rw [le_div_iff₀ (by positivity)] at h; linarith

theorem mills_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ mills x := by
  have := le_mills hx
  by_contra h
  nlinarith [mul_neg_of_pos_of_neg (by positivity : 0 < 1+x^2) (not_le.mp h)]

end WindowHomogeneous
