module
public import Mathlib

@[expose] public section
/-! The scalar trigonometric majorant with the single constant `h = 27/200`. -/
namespace FangHuang
open Real Set

/-- A function with nonnegative second derivative and a critical point at the left end. -/
private theorem from_left {f f' f'' : ℝ → ℝ} (h1 : ∀ x, HasDerivAt f (f' x) x)
    (h2 : ∀ x, HasDerivAt f' (f'' x) x) {a b : ℝ} (hc : f' a = 0)
    (hp : ∀ x ∈ Icc a b, 0 ≤ f'' x) {x : ℝ} (hx : x ∈ Icc a b) : f a ≤ f x := by
  have m : MonotoneOn f' (Icc a b) := monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun x _ => (h2 x).continuousAt.continuousWithinAt)
    (fun x _ => (h2 x).differentiableAt.differentiableWithinAt)
    (fun x hx => by rw [(h2 x).deriv]; exact hp x (interior_subset hx))
  have ha : a ∈ Icc a b := ⟨le_rfl, hx.1.trans hx.2⟩
  have m1 : MonotoneOn f (Icc a b) := monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun x _ => (h1 x).continuousAt.continuousWithinAt)
    (fun x _ => (h1 x).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      rw [(h1 x).deriv, ← hc]
      have hx := interior_subset hx
      exact m ha hx hx.1)
  exact m1 ha hx hx.1

private theorem from_right {f f' f'' : ℝ → ℝ} (h1 : ∀ x, HasDerivAt f (f' x) x)
    (h2 : ∀ x, HasDerivAt f' (f'' x) x) {a b : ℝ} (hc : f' b = 0)
    (hp : ∀ x ∈ Icc a b, 0 ≤ f'' x) {x : ℝ} (hx : x ∈ Icc a b) : f b ≤ f x := by
  have m : MonotoneOn f' (Icc a b) := monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun x _ => (h2 x).continuousAt.continuousWithinAt)
    (fun x _ => (h2 x).differentiableAt.differentiableWithinAt)
    (fun x hx => by rw [(h2 x).deriv]; exact hp x (interior_subset hx))
  have hb : b ∈ Icc a b := ⟨hx.1.trans hx.2, le_rfl⟩
  have m1 : AntitoneOn f (Icc a b) := antitoneOn_of_deriv_nonpos (convex_Icc a b)
    (fun x _ => (h1 x).continuousAt.continuousWithinAt)
    (fun x _ => (h1 x).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      rw [(h1 x).deriv, ← hc]
      have hx := interior_subset hx
      exact m hx hb hx.2)
  exact m1 hx hb hx.2

private theorem middle {f f' f'' : ℝ → ℝ} (h1 : ∀ x, HasDerivAt f (f' x) x)
    (h2 : ∀ x, HasDerivAt f' (f'' x) x) {a b : ℝ}
    (hp : ∀ x ∈ Icc a b, f'' x ≤ 0) (ha : 0 ≤ f a) (hb : 0 ≤ f b)
    {x : ℝ} (hx : x ∈ Icc a b) : 0 ≤ f x := by
  have e1 : deriv f = f' := funext fun x => (h1 x).deriv
  have c : ConcaveOn ℝ (Icc a b) f := concaveOn_of_deriv2_nonpos (convex_Icc a b)
    (fun x _ => (h1 x).continuousAt.continuousWithinAt)
    (fun x _ => (h1 x).differentiableAt.differentiableWithinAt)
    (fun x _ => by rw [e1]; exact (h2 x).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      simp only [Function.iterate_succ, Function.iterate_zero, Function.comp, id, e1]
      rw [(h2 x).deriv]; exact hp x (interior_subset hx))
  have hab : a ≤ b := hx.1.trans hx.2
  have := c.min_le_of_mem_Icc (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hx
  exact (le_min ha hb).trans this

private noncomputable def psi (x : ℝ) : ℝ := x^2/π - x + sin x - 27*π/400 * sin x ^ 2

private theorem psi_nonneg {x : ℝ} (h0 : 0 ≤ x) (hx : x ≤ π/2) : 0 ≤ psi x := by
  have p1 := pi_gt_d4
  have p2 := pi_lt_d4
  have pp := pi_pos
  obtain ⟨k, hk⟩ : ∃ k, k = 27*π/400 := ⟨_, rfl⟩
  have k1 : 0.212 < k := by rw [hk]; linarith
  have k2 : k < 0.2121 := by rw [hk]; linarith
  let f' : ℝ → ℝ := fun x => 2*x/π - 1 + cos x - 2*k*(sin x * cos x)
  let f'' : ℝ → ℝ := fun x => 2/π - 2*k - sin x + 4*k*sin x^2
  have hpsi : psi = fun x => x^2/π - x + sin x - k * sin x ^ 2 := by
    funext x; rw [psi, hk]
  have h1 (x : ℝ) : HasDerivAt psi (f' x) x := by
    rw [hpsi]
    have : HasDerivAt (fun x => x^2/π - x + sin x - k * sin x ^ 2) _ x :=
      ((((hasDerivAt_pow 2 x).div_const π).sub (hasDerivAt_id' x)).add (hasDerivAt_sin x)).sub
        (((hasDerivAt_sin x).pow 2).const_mul k)
    refine this.congr_deriv ?_
    simp only [f']; push_cast; ring
  have h2 (x : ℝ) : HasDerivAt f' (f'' x) x := by
    have : HasDerivAt (fun x => 2*x/π - 1 + cos x - 2*k*(sin x * cos x)) _ x :=
      (((((hasDerivAt_id' x).const_mul 2).div_const π).sub_const 1).add (hasDerivAt_cos x)).sub
        (((hasDerivAt_sin x).mul (hasDerivAt_cos x)).const_mul (2*k))
    refine this.congr_deriv ?_
    simp only [f'']
    linear_combination (-2*k) * sin_sq_add_cos_sq x
  have q1 : 0.6366 < 2/π := by rw [lt_div_iff₀ pp]; linarith
  have q2 : 2/π < 0.6367 := by rw [div_lt_iff₀ pp]; linarith
  let D := √(1 - 16*k*(2/π - 2*k))
  have hD : D^2 = 1 - 16*k*(2/π - 2*k) := sq_sqrt (by nlinarith)
  have hD0 : 0 ≤ D := sqrt_nonneg _
  have hD1 : D ≤ 0.6 := by
    refine (sq_le_sq₀ hD0 (by norm_num)).mp ?_
    rw [hD]; nlinarith
  have hD2 : 0.4 ≤ D := by
    refine (sq_le_sq₀ (by norm_num) hD0).mp ?_
    rw [hD]; nlinarith
  let S1 := (1-D)/(8*k)
  let S2 := (1+D)/(8*k)
  have hS1 : 0 ≤ S1 := div_nonneg (by linarith) (by linarith)
  have hS2 : S2 ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hS : S1 ≤ S2 := div_le_div_of_nonneg_right (by linarith) (by linarith)
  have fac (x) : f'' x = 4*k*((sin x - S1)*(sin x - S2)) := by
    have k0 : k ≠ 0 := by linarith
    have a1 : 8*k*S1 = 1-D := mul_div_cancel₀ _ (by positivity)
    have a2 : 8*k*S2 = 1+D := mul_div_cancel₀ _ (by positivity)
    have : (16*k) * (4*k*((sin x - S1)*(sin x - S2))) =
        (8*k*sin x - 8*k*S1) * (8*k*sin x - 8*k*S2) := by ring
    apply mul_left_cancel₀ (show 16*k ≠ 0 by positivity)
    rw [this, a1, a2]
    simp only [f'']
    linear_combination hD
  have z0 : f' 0 = 0 := by simp [f']
  have z1 : f' (π/2) = 0 := by simp [f']; field_simp; ring
  have e0 : psi 0 = 0 := by simp [psi]
  have e1 : 0 ≤ psi (π/2) := by
    have : psi (π/2) = 1 - 127*π/400 := by
      simp only [psi, sin_pi_div_two]; field_simp; ring
    rw [this]; linarith
  let t1 := arcsin S1
  let t2 := arcsin S2
  have st1 : sin t1 = S1 := sin_arcsin (by linarith) (by linarith)
  have st2 : sin t2 = S2 := sin_arcsin (by linarith) hS2
  have t10 : 0 ≤ t1 := arcsin_nonneg.mpr hS1
  have t12 : t1 ≤ t2 := monotone_arcsin hS
  have t2p : t2 ≤ π/2 := arcsin_le_pi_div_two _
  have mono {x y : ℝ} (h0 : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ π/2) : sin x ≤ sin y :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith) hy hxy
  have a1 {x} (hx : x ∈ Icc 0 t1) : 0 ≤ psi x := by
    rw [← e0]
    refine from_left h1 h2 z0 (fun y hy => ?_) hx
    rw [fac]
    have := mono hy.1 hy.2 (t12.trans t2p)
    rw [st1] at this
    have := mul_nonneg_of_nonpos_of_nonpos (show sin y - S1 ≤ 0 by linarith)
      (show sin y - S2 ≤ 0 by linarith)
    positivity
  have a3 {x} (hx : x ∈ Icc t2 (π/2)) : 0 ≤ psi x := by
    refine e1.trans (from_right h1 h2 z1 (fun y hy => ?_) hx)
    rw [fac]
    have := mono (t10.trans t12) hy.1 hy.2
    rw [st2] at this
    have := mul_nonneg (show 0 ≤ sin y - S1 by linarith) (show 0 ≤ sin y - S2 by linarith)
    positivity
  rcases le_total x t1 with h | h
  · exact a1 ⟨h0, h⟩
  rcases le_total x t2 with h' | h'
  · refine middle h1 h2 (a := t1) (b := t2) (fun y hy => ?_) (a1 ⟨t10, le_rfl⟩) (a3 ⟨le_rfl, t2p⟩) ⟨h, h'⟩
    rw [fac]
    have b1 := mono t10 hy.1 (hy.2.trans t2p)
    have b2 := mono (t10.trans hy.1) hy.2 t2p
    rw [st1] at b1; rw [st2] at b2
    have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ sin y - S1 by linarith)
      (show sin y - S2 ≤ 0 by linarith)
    nlinarith
  · exact a3 ⟨h', hx⟩

noncomputable def Phi (u : ℝ) : ℝ :=
  u^2 - 1 + 4/π * cos (π*u/2) - 27/200 * (1 + cos (π*u))

theorem Phi_neg (u : ℝ) : Phi (-u) = Phi u := by
  unfold Phi
  rw [show π * -u/2 = -(π*u/2) by ring, show π * -u = -(π*u) by ring, cos_neg, cos_neg]; ring

private theorem Phi_sin (v : ℝ) :
    Phi (1+v) = v^2 + 2*v - 4/π * sin (π*v/2) - 27/100 * sin (π*v/2)^2 := by
  unfold Phi
  rw [show π*(1+v)/2 = π*v/2 + π/2 by ring, show π*(1+v) = 2*(π*v/2) + π by ring,
    cos_add_pi_div_two, cos_add_pi, cos_two_mul, cos_sq']
  ring

theorem Phi_nonneg (u : ℝ) : 0 ≤ Phi u := by
  wlog hu : 0 ≤ u generalizing u
  · rw [← Phi_neg]; exact this _ (by linarith)
  have pp := pi_pos
  rcases le_total u 1 with h | h
  · have := psi_nonneg (x := π*(1-u)/2) (by have := mul_nonneg pp.le (sub_nonneg.mpr h); linarith)
      (by nlinarith)
    have e : Phi u = 4/π * psi (π*(1-u)/2) := by
      rw [show u = 1 + (u-1) by ring, Phi_sin, psi,
        show π*(u-1)/2 = -(π*(1-u)/2) by ring, sin_neg,
        show 1 - (1 + (u-1)) = 1-u by ring]
      field_simp; ring
    rw [e]; positivity
  · rw [show u = 1 + (u-1) by ring, Phi_sin]
    set v := u-1
    have hv : 0 ≤ v := by simp only [v]; linarith
    have ha : 0 ≤ π*v/2 := by positivity
    have s1 := sin_le ha
    have s2 : sin (π*v/2)^2 ≤ (π*v/2)^2 := sin_sq_le_sq
    have s3 : 4/π * sin (π*v/2) ≤ 2*v := by
      calc _ ≤ 4/π * (π*v/2) := by gcongr
        _ = 2*v := by field_simp; ring
    have s4 : (27/100 : ℝ) * (π*v/2)^2 ≤ v^2 := by
      have : π^2 ≤ 10 := by have := pi_lt_d2; nlinarith
      nlinarith [sq_nonneg v]
    linarith

theorem majorant (u : ℝ) : 8 * max (|u| - 2) 0 ≤ Phi u := by
  wlog hu : 0 ≤ u generalizing u
  · rw [← Phi_neg, ← abs_neg]; exact this _ (by linarith)
  rw [abs_of_nonneg hu]
  rcases le_total u 2 with h | h
  · rw [max_eq_right (by linarith)]; simpa using Phi_nonneg u
  · rw [max_eq_left (by linarith)]
    have := Phi_nonneg (u-4)
    have e : Phi u = Phi (u-4) + 8*(u-2) := by
      unfold Phi
      rw [show π*(u-4)/2 = π*u/2 - 2*π by ring, cos_sub_two_pi,
        show π*(u-4) = π*u - (2:ℕ)*(2*π) by push_cast; ring, cos_sub_nat_mul_two_pi]
      ring
    linarith

end FangHuang
