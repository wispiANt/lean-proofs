module
public import SignBounds.LinearPolynomial
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

@[expose] public noncomputable section
namespace QuadraticSigns.Certificate
open Real Set

private theorem sin_aux (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 1) :
    0 ≤ sin x - x*cos x - x^3/(18/5) := by
  let f (t : ℝ) := sin t - t*cos t - t^3/(18/5)
  have hd (t : ℝ) : HasDerivAt f (t * (sin t - 5*t/6)) t := by
    unfold f
    convert ((Real.hasDerivAt_sin t).sub ((hasDerivAt_id' t).mul
      (Real.hasDerivAt_cos t))).sub (((hasDerivAt_id' t).pow 3).div_const (18/5)) using 1
    ring
  have h : MonotoneOn f (Icc 0 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => t * (sin t - 5*t/6))
      (convex_Icc _ _) (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).hasDerivWithinAt)
    intro t ht
    obtain ⟨hl,hu⟩ := interior_subset ht
    apply mul_nonneg hl
    nlinarith [Real.sin_ge_sub_cube hl,
      mul_nonneg hl (show 0 ≤ 1-t^2 by nlinarith)]
  have hh := h (left_mem_Icc.mpr (show (0:ℝ) ≤ 1 by norm_num)) ⟨hx,hu⟩ hx
  simpa [f] using hh

private def ratio (t : ℝ) := sin t / t + t^2/(36/5)

private theorem ratio_anti : AntitoneOn ratio (Ioc 0 1) := by
  have hd (t : ℝ) (ht : 0 < t) :
      HasDerivAt ratio ((cos t * t - sin t) / t^2 + t/(18/5)) t := by
    unfold ratio
    convert ((Real.hasDerivAt_sin t).div (hasDerivAt_id' t) ht.ne').add
      (((hasDerivAt_id' t).pow 2).div_const (36/5)) using 1
    ring
  apply antitoneOn_of_hasDerivWithinAt_nonpos
    (f' := fun t => (cos t * t - sin t) / t^2 + t/(18/5)) (convex_Ioc _ _)
    (fun t h => (hd t h.1).continuousAt.continuousWithinAt)
    (fun t h => (hd t (interior_subset h).1).hasDerivWithinAt)
  intro t ht
  obtain ⟨hl,hu⟩ := interior_subset ht
  rw [← le_neg_iff_add_nonpos_right, div_le_iff₀ (sq_pos_of_pos hl)]
  linarith [sin_aux t hl.le hu]

/-- A direct quadratic lower tangent to cos(sqrt y), with y in [0,1]. -/
theorem cos_tangent (t x : ℝ) (ht : 0 < t) (hu : t ≤ 1)
    (hx : 0 ≤ x) (hv : x ≤ 1) :
    cos t - sin t/(2*t)*(x^2-t^2) + (x^2-t^2)^2/(144/5) ≤ cos x := by
  let f (u : ℝ) := cos u - u^4/(144/5) + ratio t/2 * u^2
  let g (u : ℝ) := -sin u - u^3/(36/5) + ratio t*u
  have hd (u : ℝ) : HasDerivAt f (g u) u := by
    unfold f g
    convert ((Real.hasDerivAt_cos u).sub (((hasDerivAt_id' u).pow 4).div_const (144/5))).add
      (((hasDerivAt_id' u).pow 2).const_mul (ratio t/2)) using 1
    ring
  have hg (u : ℝ) (h : 0 < u) : g u = u * (ratio t - ratio u) := by
    unfold g ratio
    field_simp
    ring
  have H : f t ≤ f x := by
    rcases le_total x t with h|h
    · have h' : AntitoneOn f (Icc 0 t) := by
        apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := g) (convex_Icc _ _)
          (fun u _ => (hd u).continuousAt.continuousWithinAt)
          (fun u _ => (hd u).hasDerivWithinAt)
        intro u hu'
        rw [interior_Icc] at hu'
        rw [hg u hu'.1]
        exact mul_nonpos_of_nonneg_of_nonpos hu'.1.le (sub_nonpos.mpr
          (ratio_anti ⟨hu'.1,hu'.2.le.trans hu⟩ ⟨ht,hu⟩ hu'.2.le))
      exact h' ⟨hx,h⟩ ⟨ht.le,le_rfl⟩ h
    · have h' : MonotoneOn f (Icc t 1) := by
        apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := g) (convex_Icc _ _)
          (fun u _ => (hd u).continuousAt.continuousWithinAt)
          (fun u _ => (hd u).hasDerivWithinAt)
        intro u hu'
        obtain ⟨hl,hr⟩ := interior_subset hu'
        rw [hg u (ht.trans_le hl)]
        exact mul_nonneg (ht.le.trans hl) (sub_nonneg.mpr
          (ratio_anti ⟨ht,hu⟩ ⟨ht.trans_le hl,hr⟩ hl))
      exact h' ⟨le_rfl,hu⟩ ⟨h,hv⟩ h
  unfold f ratio at H
  field_simp at H ⊢
  linarith

theorem cos_diff_sq (t x : ℝ) :
    (cos x - cos t)^2 ≤ (x^2-t^2)^2/4 := by
  rw [Real.cos_sub_cos, mul_pow, mul_pow]
  have h := mul_le_mul (Real.sin_sq_le_sq (x := (x+t)/2))
    (Real.sin_sq_le_sq (x := (x-t)/2)) (sq_nonneg _) (sq_nonneg _)
  linarith

theorem theta_pos : 0 < theta := Real.arccos_pos.mpr (by norm_num)
theorem theta_cos : cos theta = 14/15 := Real.cos_arccos (by norm_num) (by norm_num)
theorem theta_sin_sq : sin theta ^ 2 = 29/225 := by
  have h := Real.sin_sq_add_cos_sq theta
  rw [theta_cos] at h
  linarith

theorem theta_le : theta ≤ 2/5 := by
  by_contra! h
  have hpi : theta < π/2 := Real.arccos_lt_pi_div_two.mpr (by norm_num)
  have hs := Real.sin_le_sin_of_le_of_le_pi_div_two
    (show -(π/2) ≤ 2/5 by linarith [Real.pi_pos]) hpi.le h.le
  nlinarith [Real.sin_ge_sub_cube (show (0:ℝ) ≤ 2/5 by norm_num), theta_sin_sq]

def kappa : ℝ := theta * sin theta * slope (14/15) / 2

theorem kappa_lower : 29/30 < kappa := by
  have hpi : theta < π/2 := Real.arccos_lt_pi_div_two.mpr (by norm_num)
  have hs : 0 < sin theta := Real.sin_pos_of_pos_of_lt_pi theta_pos
    (by linarith [Real.pi_pos])
  have h1 := mul_lt_mul_of_pos_right (Real.sin_lt theta_pos) hs
  have h2 := mul_lt_mul_of_pos_left at_d.1 (mul_pos theta_pos hs)
  unfold kappa
  nlinarith [theta_sin_sq]

theorem spectrum_one : spectrum.P 1 = P (14/15) := by
  rw [spectrum_eval, mul_one, theta_cos]

theorem spectrum_nonneg (u : ℝ) : 0 ≤ spectrum.P u := by
  rw [spectrum_eval]
  exact nonneg _ (Real.neg_one_le_cos _) (Real.cos_le_one _)

theorem spectrum_majorant : spectrum.Majorant kappa := by
  refine ⟨by linarith [kappa_lower], by rw [spectrum_one]; exact at_d.2.1.le,
    spectrum_nonneg, ?_⟩
  intro u
  rw [spectrum_one]
  by_cases h : 17/4 ≤ u^2
  · have h1 := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ kappa by linarith [kappa_lower])
    linarith [spectrum_nonneg u, kappa_lower, at_d.2.2]
  rw [spectrum_eval]
  let x := |theta*u|
  have hn : 0 ≤ x := abs_nonneg _
  have hx : x^2 = theta^2 * u^2 := by unfold x; rw [sq_abs, mul_pow]
  have h2 : x^2 ≤ 17/25 := by
    rw [hx]
    have ht : theta^2 ≤ 4/25 := by nlinarith [theta_pos, theta_le]
    nlinarith [mul_le_mul_of_nonneg_right ht (sq_nonneg u)]
  have hl : 13/20 ≤ cos x := by
    linarith [Real.one_sub_sq_div_two_le_cos (x := x)]
  have hh := tangent (cos x) hl (Real.cos_le_one _)
  have ht := cos_tangent theta x theta_pos (by linarith [theta_le]) hn (by nlinarith)
  have hs := cos_diff_sq theta x
  rw [theta_cos] at ht hs
  have h3 := mul_le_mul_of_nonneg_left ht
    (show 0 ≤ slope (14/15) by linarith [at_d.1])
  have h4 := mul_le_mul_of_nonneg_right at_d.1.le (sq_nonneg (x^2-theta^2))
  have h5 : slope (14/15) * (sin theta / (2*theta) * (x^2-theta^2)) =
      kappa * (u^2-1) := by
    rw [hx]
    unfold kappa
    have := theta_pos
    field_simp
  rw [← Real.cos_abs]
  change _ ≤ P (cos x)
  linarith only [hh, hs, h3, h4, h5, sq_nonneg (x^2-theta^2)]

theorem linear_box_of_power {n : ℕ} (h : spectrum.PowerBound) : LinearBox n :=
  spectrum.box spectrum_majorant h

end QuadraticSigns.Certificate
