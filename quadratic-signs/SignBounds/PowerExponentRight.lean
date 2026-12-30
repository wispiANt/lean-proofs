module
public import SignBounds.PowerExponent
public import SignBounds.LinearTangent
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

theorem exponent_monotone : MonotoneOn (fun t => (1 - cos t)/t^2 + (1 - cos t)/5)
    (Ioc 0 1) := by
  let f := fun t => (1 - cos t)/t^2 + (1 - cos t)/5
  let g := fun t => (sin t * t - 2 * (1 - cos t)) / t^3 + sin t / 5
  have hd (t : ℝ) (ht : 0 < t) : HasDerivAt f (g t) t := by
    have h := (Real.hasDerivAt_cos t).const_sub 1
    unfold f g
    convert (h.div ((hasDerivAt_id' t).pow 2) (by exact pow_ne_zero 2 ht.ne')).add (h.div_const 5) using 1
    simp only [Pi.pow_apply]
    field_simp
    ring
  apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := g) (convex_Ioc _ _)
    (fun t h => (hd t h.1).continuousAt.continuousWithinAt)
    (fun t h => (hd t (interior_subset h).1).hasDerivWithinAt)
  intro t ht
  obtain ⟨hl,hu⟩ := interior_subset ht
  have hs := Real.sin_ge_sub_cube hl.le
  have hs' : 5*t/6 ≤ sin t := by
    nlinarith [mul_nonneg hl.le (show 0 ≤ 1-t^2 by nlinarith)]
  unfold g
  rw [← neg_le_iff_add_nonneg, le_div_iff₀ (show 0 < t^3 by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hs hl.le,
    mul_le_mul_of_nonneg_right hs' (show 0 ≤ t^3 by positivity),
    Real.one_sub_sq_div_two_le_cos (x := t)]

/-- Companion exponent for the right-hand slope boxes in the closed argument. -/
theorem exponent_bound_right (v : ℝ) (hv : 1 < v) (hv' : v^2 ≤ 6/5) :
    let s := 15*(1-Real.cos (theta*v))
    1 < s ∧ s ≤ v^2 ∧ 3/v^2 ≥ 3-(31/10)*(s-1)/s := by
  let s := 15*(1-cos (theta*v))
  have ht := theta_pos
  have hp : 0 < v := by linarith
  have hu : theta ≤ 1 := by linarith [theta_le]
  have htv : theta < theta*v := lt_mul_of_one_lt_right ht hv
  have hh : theta*v ≤ 1 := by
    have hv2 : v ≤ 2 := by nlinarith
    nlinarith [theta_le]
  have hr : theta*v ≤ π := by
    have hp' : 2 ≤ π := Real.two_le_pi
    linarith
  have hs : 1 < s := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi ht.le hr htv
    unfold s; linarith [theta_cos]
  have hs0 : 0 < s := by linarith
  have h1 := exponent_antitone (show theta ∈ Ioc 0 π from ⟨ht,htv.le.trans hr⟩)
    ⟨ht.trans htv,hr⟩ htv.le
  have h2 := exponent_monotone (show theta ∈ Ioc 0 1 from ⟨ht,hu⟩) ⟨ht.trans htv,hh⟩ htv.le
  have hc : theta^2 ≤ 1/6 := by nlinarith [theta_le]
  have h3 : s/v^2 + theta^2*(s-1)/12 ≤ 1 := by
    dsimp only at h1
    rw [theta_cos] at h1
    unfold s
    field_simp at h1 ⊢
    linarith only [h1]
  have h4 : 1 ≤ s/v^2 + theta^2*(s-1)/5 := by
    dsimp only at h2
    rw [theta_cos] at h2
    unfold s
    field_simp at h2 ⊢
    linarith only [h2]
  refine ⟨hs, ?_, ?_⟩
  · apply (div_le_one (show 0 < v^2 by positivity)).mp
    linarith [mul_nonneg (sq_nonneg theta) (sub_nonneg.mpr hs.le)]
  · change 3/v^2 ≥ 3-(31/10)*(s-1)/s
    rw [ge_iff_le, ← mul_le_mul_iff_left₀ hs0, sub_mul, div_mul_cancel₀ _ hs0.ne']
    rw [show 3/v^2 * s = 3*(s/v^2) by ring]
    linarith only [h4, mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hs.le)]

end QuadraticSigns.Certificate
