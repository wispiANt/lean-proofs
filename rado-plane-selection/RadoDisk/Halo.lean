module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Scalar estimates for the three-ray disk selection argument. -/
public section
noncomputable section
namespace DiskSelection
open Real

@[expose] def charge (s : ℝ) : ℝ :=
  39/5*s^2 - 4/5*((1 + 2*s)^2 - 39/5) - (7/2)^2/3

theorem charge_pos {s : ℝ} (hs : 13/20 ≤ s) : 0 < charge s := by
  unfold charge
  nlinarith [sq_nonneg (s - 13/20)]

-- A positive decomposition on the entire half-line s ≥ 13/20.
theorem halo_poly {s m : ℝ} (hs : 13/20 ≤ s) (hm : m = 3 + 2*s) :
    (4/15)^2 * (2*m + 3*(7/2))^2 * (m-7/2)^3 * (20/7) <
    (m-1) * (3.14 * charge s)^2 := by
  subst m
  let y := s - 13/20
  let z := s - 87/100
  have hy : 0 ≤ y := sub_nonneg.mpr hs
  rw [← sub_pos]
  convert (show 0 < 1734003116372059/2187500000000000 +
      35752756614143/39375000000000*y +
      z^2*(5493588254107/39375000000 + 850145789489/656250000*y) +
      z^4*(247579732199/196875000 + 770277223/1968750*y) by positivity) using 1
  unfold charge
  dsimp [z,y]
  ring

theorem halo_bound {s m : ℝ} (hs : 13/20 ≤ s) (hm : m = 3 + 2*s) :
    4/15 * (2*m + 3*(7/2)) * (m-7/2) * √(20/7*(m-7/2)/(m-1)) ≤ π * charge s := by
  have h : 0 < m - 1 := by linarith
  have ha : 0 < m - 7/2 := by linarith
  have hp := charge_pos hs
  apply le_trans _ (mul_le_mul_of_nonneg_right pi_gt_d2.le hp.le)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), ← mul_div_assoc, div_le_iff₀ h]
  linarith only [halo_poly hs hm]

theorem angle_sq {θ y : ℝ} (hy : 0 ≤ y) (hmax : y ≤ 3/8) (ht : |θ| ≤ π)
    (hcos : 1 - 1.3*y ≤ cos θ) : θ^2 ≤ 20/7*y := by
  let x := √(20/7*y)
  have hx : x^2 = 20/7*y := Real.sq_sqrt (by positivity)
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hxp : x ≤ π := by nlinarith [pi_gt_three]
  have hb := Real.cos_le_one_sub_sq_div_two_add_pow_four x
  rw [show x^4 = (x^2)^2 by ring, hx] at hb
  have hc : cos x ≤ cos |θ| := by
    rw [Real.cos_abs]
    nlinarith [mul_nonneg hy (sub_nonneg.mpr hmax)]
  have hh := (Real.strictAntiOn_cos.le_iff_ge ⟨hx0,hxp⟩ ⟨abs_nonneg θ,ht⟩).mp hc
  nlinarith [sq_abs θ, abs_nonneg θ]

-- The actual center distance d may be strictly smaller than D = 1+s.
theorem halo_cos {r d D y θ : ℝ} (hr : 7/2 ≤ r) (hd : 0 < d)
    (hdD : d ≤ D) (hD : 1.65 ≤ D) (hD2 : D ≤ 2)
    (hy : 0 ≤ y) (hmax : y ≤ 3/8) (he : 2*D*y = 2*D+1-r)
    (hmem : r^2 + d^2 - 2*d*r*cos θ ≤ (D+1)^2) :
    1 - 1.3*y ≤ cos θ := by
  let b := D - d
  have hb : 0 ≤ b := sub_nonneg.mpr hdD
  have h1 : -0.55*y ≤ r - D - 1.3*r*y := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ 1-1.3*y by linarith)]
  have h2 : 0.1*D ≤ 2*D*(0.3*r-1) := by
    nlinarith [mul_nonneg (show 0 ≤ D by linarith) (sub_nonneg.mpr hr)]
  have h3 : 0.3025*y ≤ 0.1*D := by
    nlinarith [mul_nonneg (show 0 ≤ D by linarith) (sub_nonneg.mpr hmax)]
  have h4 : 0 ≤ r^2 + d^2 - 2*d*r*(1-1.3*y) - (D+1)^2 := by
    have id : r^2 + d^2 - 2*d*r*(1-1.3*y) - (D+1)^2 =
        b^2 + 2*b*(r-D-1.3*r*y) + 2*D*y*(0.3*r-1) := by
      dsimp [b]
      linear_combination (r+1)*he
    rw [id]
    nlinarith only [sq_nonneg (b-0.55*y), mul_le_mul_of_nonneg_left h1 hb,
      mul_le_mul_of_nonneg_left (h3.trans h2) hy]
  have hr0 : 0 < r := by linarith
  apply le_of_mul_le_mul_left _ (show 0 < 2*d*r by positivity)
  linarith

@[expose] def roof (m θ : ℝ) : ℝ := m - (m-1)/(20/7)*θ^2

@[expose] def cutoff (m : ℝ) : ℝ := √(20/7*(m-7/2)/(m-1))

theorem radial_bound {s r d θ : ℝ} (hs : 13/20 ≤ s) (hs1 : s ≤ 1)
    (hr : 7/2 ≤ r) (hd : 0 ≤ d) (hdD : d ≤ 1+s) (ht : |θ| ≤ π)
    (hmem : r^2 + d^2 - 2*d*r*cos θ ≤ (2+s)^2) :
    r ≤ roof (3+2*s) θ ∧ |θ| ≤ cutoff (3+2*s) := by
  have hr0 : 0 < r := by linarith
  have hd0 : 0 < d := by
    rcases hd.eq_or_lt with h|h
    · subst d
      nlinarith
    exact h
  have hrm : r ≤ 3+2*s := by
    have hab : (r-d)^2 ≤ (2+s)^2 := by
      nlinarith [mul_le_mul_of_nonneg_left (Real.cos_le_one θ)
        (show 0 ≤ 2*d*r by positivity)]
    have : r-d ≤ 2+s := le_of_sq_le_sq hab (by linarith)
    linarith
  let y := (3+2*s-r)/(3+2*s-1)
  have den : 0 < 3+2*s-1 := by linarith
  have hy : 0 ≤ y := div_nonneg (sub_nonneg.mpr hrm) den.le
  have hmax : y ≤ 3/8 := (div_le_iff₀ den).mpr (by linarith)
  have he : y*(3+2*s-1) = 3+2*s-r := div_mul_cancel₀ _ den.ne'
  have hc := halo_cos hr hd0 hdD (by linarith) (by linarith) hy hmax
    (by linarith) (θ := θ) (by linarith)
  have hx := mul_le_mul_of_nonneg_right (angle_sq hy hmax ht hc) den.le
  constructor
  · unfold roof
    linarith
  · unfold cutoff
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs, le_div_iff₀ den]
    linarith

theorem roof_integral (m T : ℝ) (h : (m-1)/(20/7)*T^2 = m-7/2) :
    (∫ θ in -T..T, ((roof m θ)^2 - (7/2)^2)/2) =
    4/15 * (2*m + 3*(7/2)) * (m-7/2) * T := by
  let b := (m-1)/(20/7)
  change b*T^2 = m-7/2 at h
  have f : (fun θ => ((roof m θ)^2 - (7/2)^2)/2) =
      fun θ => (m^2-(7/2)^2)/2 - (m*b)*θ^2 + (b^2/2)*θ^4 := by
    funext θ
    unfold roof
    dsimp [b]
    ring
  rw [f, intervalIntegral.integral_add, intervalIntegral.integral_sub,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_pow, integral_pow]
  · simp only [smul_eq_mul]
    norm_num
    linear_combination (T * (2/10*(b*T^2 + (m-7/2)) - 2*m/3))*h
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem halo_integral {s : ℝ} (hs : 13/20 ≤ s) :
    let m := 3+2*s
    (∫ θ in -(cutoff m)..cutoff m, ((roof m θ)^2 - (7/2)^2)/2) ≤ π * charge s := by
  let m := 3+2*s
  have hd : 0 < m-1 := by unfold m; linarith
  have ha : 0 < m-7/2 := by unfold m; linarith
  have h : (m-1)/(20/7)*(cutoff m)^2 = m-7/2 := by
    unfold cutoff
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  dsimp only
  rw [roof_integral m _ h]
  exact halo_bound hs rfl

end DiskSelection
