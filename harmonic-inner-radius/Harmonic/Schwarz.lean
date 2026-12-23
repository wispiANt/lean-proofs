module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public section

open Complex Metric Set
namespace Harmonic

/-- Schwarz's lemma with a double zero after moving the value M to zero. -/
theorem derivative_error {p : ℂ → ℂ} {M : ℝ} (hm : 0 < M)
    (hd : DifferentiableOn ℂ p (ball 0 (Real.sqrt (1/2))))
    (hb : ∀ z ∈ ball (0 : ℂ) (Real.sqrt (1/2)), ‖p z‖ < 2*M)
    (hp : p 0 = M) (hp' : HasDerivAt p 0 0)
    {z : ℂ} (hz : ‖z‖ ≤ 1/2) :
    ‖p z - M‖ ≤ M * (3*‖z‖^2 + 4*‖z‖^4) := by
  let F := fun x => 2 * (p x - M) / (4 * M - p x)
  have ha (x : ℂ) (hx : x ∈ ball (0 : ℂ) (Real.sqrt (1/2))) :
      2 * ‖p x - M‖ < ‖4 * (M : ℂ) - p x‖ := by
    have h : ‖p x‖^2 < (2*M)^2 := by nlinarith [hb x hx, norm_nonneg (p x)]
    rw [Complex.sq_norm, normSq_apply] at h
    apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
    rw [mul_pow, Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
    norm_num
    nlinarith
  have hn (x : ℂ) (hx : x ∈ ball (0 : ℂ) (Real.sqrt (1/2))) :
      4 * (M : ℂ) - p x ≠ 0 :=
    norm_pos_iff.mp (lt_of_le_of_lt (by positivity) (ha x hx))
  have hf : DifferentiableOn ℂ F (ball 0 (Real.sqrt (1/2))) :=
    ((hd.sub_const _).const_mul _).div (hd.const_sub _) hn
  have h0 : F 0 = 0 := by simp [F, hp]
  have h0' : HasDerivAt F 0 0 := by
    simpa [F, Pi.div_def] using (((hp'.sub_const (M : ℂ)).const_mul 2).div
      (hp'.const_sub (4 * (M : ℂ))) (hn 0 (mem_ball_self (by positivity))))
  have hmap : MapsTo F (ball 0 (Real.sqrt (1/2))) (closedBall (F 0) 1) := by
    intro x hx
    rw [h0, mem_closedBall, dist_zero_right]
    simp only [F, norm_div, norm_mul, norm_ofNat]
    exact (div_le_one (norm_pos_iff.mpr (hn x hx))).mpr (ha x hx).le
  have hz' : z ∈ ball (0 : ℂ) (Real.sqrt (1/2)) := by
    rw [mem_ball, dist_zero_right, Real.lt_sqrt (norm_nonneg _)]
    nlinarith [norm_nonneg z]
  have H := dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO (n := 1) hf hmap
    (by simpa using h0'.isLittleO.norm_right) hz'
  rw [h0, dist_zero_right, dist_zero_right, one_mul, div_pow, Real.sq_sqrt (by norm_num)] at H
  simp only [F, norm_div, norm_mul, norm_ofNat] at H
  rw [div_le_iff₀ (norm_pos_iff.mpr (hn z hz'))] at H
  have he : ‖4 * (M : ℂ) - p z‖ ≤ 3*M + ‖p z - M‖ := by
    rw [show 4 * (M : ℂ) - p z = 3 * M - (p z - M) by ring]
    simpa [norm_mul, abs_of_pos hm] using norm_sub_le (3 * (M : ℂ)) (p z - M)
  have h1 := mul_le_mul_of_nonneg_left he (sq_nonneg ‖z‖)
  have h2 : ‖z‖^2 ≤ 1/4 := by nlinarith [norm_nonneg z]
  apply le_of_mul_le_mul_left _ (show 0 < 1-‖z‖^2 by linarith)
  linarith [mul_nonneg (show 0 ≤ M * ‖z‖^4 by positivity) (show 0 ≤ 1-4*‖z‖^2 by linarith)]

/-- Integrate the real part in the direction of the radius. -/
theorem radial {w : ℂ → ℂ} {M : ℝ}
    (hw : DifferentiableOn ℂ w (ball 0 1)) (h0 : w 0 = 0)
    (he : ∀ z : ℂ, ‖z‖ ≤ 1/2 → ‖deriv w z - M‖ ≤ M * (3*‖z‖^2 + 4*‖z‖^4))
    (z : ℂ) (hz : ‖z‖ = 1/2) : 7*M/20 ≤ ‖w z‖ := by
  let u := 2*z
  have hu : ‖u‖ = 1 := by norm_num [u, norm_mul, hz]
  have hn : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  let f := fun t : ℂ => w (t*u) / u
  let B := fun t : ℝ => M * (t - t^3 - 4*t^5/5)
  let B' := fun t : ℝ => M * (1 - 3*t^2 - 4*t^4)
  have hB (t : ℝ) : HasDerivAt B (B' t) t := by
    unfold B B'
    convert (((hasDerivAt_id' t).sub ((hasDerivAt_id' t).pow 3)).sub
      ((((hasDerivAt_id' t).pow 5).const_mul 4).div_const 5)).const_mul M using 1
    ring
  have ht (t : ℝ) (h : t ∈ Icc (0 : ℝ) (1/2)) : ‖(t : ℂ)*u‖ = t := by
    simp [hu, abs_of_nonneg h.1]
  have hf (t : ℝ) (h : t ∈ Icc (0 : ℝ) (1/2)) :
      HasDerivAt (fun s : ℝ => (f s).re) (deriv w (t*u)).re t := by
    have hx : (t : ℂ)*u ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball, dist_zero_right, ht t h]
      linarith [h.2]
    have H := ((hw.differentiableAt (isOpen_ball.mem_nhds hx)).hasDerivAt.comp
      (t : ℂ) ((hasDerivAt_id' (t : ℂ)).mul_const u)).div_const u
    apply HasDerivAt.real_of_complex
    simpa [f, Function.comp_def, hn] using H
  have H := image_le_of_deriv_right_le_deriv_boundary
    (f := B) (f' := B') (B := fun t : ℝ => (f t).re)
    (B' := fun t : ℝ => (deriv w (t*u)).re) (a := 0) (b := 1/2)
    (fun t _ => (hB t).continuousAt.continuousWithinAt)
    (fun t _ => (hB t).hasDerivWithinAt) (by simp [f, B, h0])
    (fun t h => (hf t h).continuousAt.continuousWithinAt)
    (fun t h => (hf t (Ico_subset_Icc_self h)).hasDerivWithinAt) (by
      intro t h
      have heq := ht t (Ico_subset_Icc_self h)
      have ht' := he (t*u) (heq.trans_le h.2.le)
      rw [heq] at ht'
      have hl := (abs_re_le_norm (deriv w (t*u) - M)).trans ht'
      rw [sub_re, ofReal_re] at hl
      unfold B'
      linarith [(abs_le.mp hl).1]) (right_mem_Icc.mpr (by norm_num))
  have H' := H.trans (re_le_norm _)
  have hzu : ((↑((1:ℝ)/2) : ℂ)*u) = z := by unfold u; push_cast; ring
  unfold f B at H'
  rw [hzu, norm_div, hu] at H'
  linarith

/-- A maximum of the weighted derivative forces stationarity in the
complex direction conjugate to the derivative of p. -/
theorem stationary {p : ℂ → ℂ} {M : ℝ} (hd : DifferentiableAt ℂ p 0)
    (hp : p 0 = M) (hb : ∀ z ∈ ball (0 : ℂ) 1, (1-‖z‖^2)*‖p z‖ ≤ M) :
    HasDerivAt p 0 0 := by
  let v := starRingEnd ℂ (deriv p 0)
  let f := fun t : ℝ => (1-t^2*‖v‖^2)*(p (t*v)).re
  have hmax : IsLocalMax f 0 := by
    have hc : Continuous (fun t : ℝ => (t : ℂ)*v) := by fun_prop
    filter_upwards [hc.continuousAt.preimage_mem_nhds
      (isOpen_ball.mem_nhds (show ((↑(0:ℝ) : ℂ)*v) ∈ ball (0 : ℂ) 1 by simp))] with t ht
    change (t : ℂ)*v ∈ ball (0 : ℂ) 1 at ht
    change f t ≤ f 0
    have h : ‖(t : ℂ)*v‖ < 1 := by simpa using ht
    have hn : 0 ≤ 1-‖(t : ℂ)*v‖^2 := by nlinarith [norm_nonneg ((t : ℂ)*v)]
    have he := (mul_le_mul_of_nonneg_left (re_le_norm _) hn).trans (hb _ ht)
    simpa [f, hp, norm_mul, mul_pow] using he
  have hD : HasDerivAt (fun t : ℂ => p (t*v)) (deriv p 0*v) ↑(0:ℝ) := by
    have h : HasDerivAt p (deriv p 0) ((↑(0:ℝ) : ℂ)*v) := by simpa using hd.hasDerivAt
    simpa [Function.comp_def] using h.comp (↑(0:ℝ) : ℂ)
      ((hasDerivAt_id' (↑(0:ℝ) : ℂ)).mul_const v)
  have he := hmax.hasDerivAt_eq_zero
    (((((hasDerivAt_id' (0:ℝ)).pow 2).mul_const (‖v‖^2)).const_sub 1).mul hD.real_of_complex)
  simp [v, mul_conj] at he
  simpa [he] using hd.hasDerivAt

theorem half_circle {w : ℂ → ℂ} {M : ℝ}
    (hw : AnalyticOnNhd ℂ w (ball 0 1)) (h0 : w 0 = 0)
    (hm : 0 < M) (hp : deriv w 0 = M)
    (hb : ∀ z ∈ ball (0 : ℂ) 1, (1-‖z‖^2)*‖deriv w z‖ ≤ M)
    (z : ℂ) (hz : ‖z‖ = 1/2) : 7*M/20 ≤ ‖w z‖ := by
  have hi : ball (0 : ℂ) (Real.sqrt (1/2)) ⊆ ball 0 1 :=
    ball_subset_ball (by rw [Real.sqrt_le_iff]; norm_num)
  have hd : DifferentiableOn ℂ (deriv w) (ball 0 (Real.sqrt (1/2))) :=
    fun x hx => (hw x (hi hx)).deriv.differentiableAt.differentiableWithinAt
  have hb' : ∀ x ∈ ball (0 : ℂ) (Real.sqrt (1/2)), ‖deriv w x‖ < 2*M := by
    intro x hx
    have h := hb x (hi hx)
    rw [mem_ball, dist_zero_right, Real.lt_sqrt (norm_nonneg _)] at hx
    nlinarith [mul_pos (show 0 < 1/2 - ‖x‖^2 by linarith) hm,
      mul_nonneg (show 0 ≤ 1 - ‖x‖^2 by linarith) (norm_nonneg (deriv w x)),
      mul_nonneg (show 0 ≤ 1/2 - ‖x‖^2 by linarith) (norm_nonneg (deriv w x))]
  have hp' := stationary (hw 0 (by simp)).deriv.differentiableAt hp hb
  exact radial hw.differentiableOn h0 (fun _ h => derivative_error hm hd hb' hp hp' h) z hz

theorem half_circle_norm {w : ℂ → ℂ} {M : ℝ}
    (hw : AnalyticOnNhd ℂ w (ball 0 1)) (h0 : w 0 = 0)
    (hm : 0 < M) (hp : ‖deriv w 0‖ = M)
    (hb : ∀ z ∈ ball (0 : ℂ) 1, (1-‖z‖^2)*‖deriv w z‖ ≤ M)
    (z : ℂ) (hz : ‖z‖ = 1/2) : 7*M/20 ≤ ‖w z‖ := by
  let c := (M:ℂ)/deriv w 0
  have hc : ‖c‖ = 1 := by simp [c, hp, abs_of_pos hm, hm.ne']
  have hd (x : ℂ) (hx : x ∈ ball (0 : ℂ) 1) :
      deriv (fun y => c*w y) x = c*deriv w x := deriv_const_mul _ (hw x hx).differentiableAt
  have h : deriv (fun y => c*w y) 0 = M := by
    rw [hd 0 (by simp)]
    exact div_mul_cancel₀ _ (norm_ne_zero_iff.mp (hp.trans_ne hm.ne'))
  have H := half_circle (w := fun y => c*w y) (analyticOnNhd_const.mul hw)
    (by simp [h0]) hm h (fun x hx => by rw [hd x hx, norm_mul, hc, one_mul]; exact hb x hx) z hz
  simpa [hc] using H

end Harmonic
