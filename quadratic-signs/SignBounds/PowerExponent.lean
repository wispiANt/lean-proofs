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

private theorem from_origin (f g : ℝ → ℝ) (hf : f 0 = 0)
    (hd : ∀ t, HasDerivAt f (g t) t)
    (hg : ∀ t, 0 ≤ t → t ≤ π → 0 ≤ g t)
    (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ π) : 0 ≤ f x := by
  have hm : MonotoneOn f (Icc 0 π) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := g)
      (convex_Icc _ _) (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).hasDerivWithinAt)
    intro t ht
    exact hg _ (interior_subset ht).1 (interior_subset ht).2
  exact hf ▸ hm (left_mem_Icc.mpr Real.pi_pos.le) ⟨hx,hu⟩ hx

private theorem sin_sub_nonneg (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ π) :
    0 ≤ sin x - x * cos x := by
  refine from_origin (fun t => sin t - t * cos t) (fun t => t * sin t)
    (by simp) ?_ ?_ x hx hu
  · intro t
    convert (Real.hasDerivAt_sin t).sub ((hasDerivAt_id' t).mul (Real.hasDerivAt_cos t)) using 1
    ring
  · exact fun t hl hr => mul_nonneg hl (Real.sin_nonneg_of_nonneg_of_le_pi hl hr)

private theorem trig_aux (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ π) :
    0 ≤ sin x - x * cos x - x^2 * sin x / 4 - x^3 * cos x / 12 := by
  refine from_origin (fun t => sin t - t * cos t - t^2 * sin t / 4 - t^3 * cos t / 12)
    (fun t => t/2 * (sin t - t * cos t) + t^3 * sin t / 12) (by simp) ?_ ?_ x hx hu
  · intro t
    have hi := hasDerivAt_id' t
    have hs := Real.hasDerivAt_sin t
    have hc := Real.hasDerivAt_cos t
    convert ((hs.sub (hi.mul hc)).sub (((hi.pow 2).mul hs).div_const 4)).sub
      (((hi.pow 3).mul hc).div_const 12) using 1
    simp only [Pi.pow_apply]
    ring
  · intro t hl hr
    have h1 := sin_sub_nonneg t hl hr
    have h2 := Real.sin_nonneg_of_nonneg_of_le_pi hl hr
    positivity

/-- A differential proof avoids inverse-trigonometric power series. -/
theorem exponent_numerator (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ π) :
    0 ≤ 2 * (1 - cos x) - x * sin x - x^3 * sin x / 12 := by
  refine from_origin (fun t => 2 * (1 - cos t) - t * sin t - t^3 * sin t / 12)
    (fun t => sin t - t * cos t - t^2 * sin t / 4 - t^3 * cos t / 12)
    (by simp) ?_ trig_aux x hx hu
  intro t
  have hi := hasDerivAt_id' t
  have hs := Real.hasDerivAt_sin t
  have hc := Real.hasDerivAt_cos t
  convert (((hc.const_sub 1).const_mul 2).sub (hi.mul hs)).sub
    (((hi.pow 3).mul hs).div_const 12) using 1
  simp only [Pi.pow_apply]
  ring

theorem exponent_antitone : AntitoneOn (fun t => (1 - cos t)/t^2 + (1 - cos t)/12)
    (Ioc 0 π) := by
  let f := fun t => (1 - cos t)/t^2 + (1 - cos t)/12
  let g := fun t => (sin t * t - 2 * (1 - cos t)) / t^3 + sin t / 12
  have hd (t : ℝ) (ht : 0 < t) : HasDerivAt f (g t) t := by
    have h := (Real.hasDerivAt_cos t).const_sub 1
    unfold f g
    convert (h.div ((hasDerivAt_id' t).pow 2) (by exact pow_ne_zero 2 ht.ne')).add (h.div_const 12) using 1
    simp only [Pi.pow_apply]
    field_simp
    ring
  apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := g) (convex_Ioc _ _)
    (fun t h => (hd t h.1).continuousAt.continuousWithinAt)
    (fun t h => (hd t (interior_subset h).1).hasDerivWithinAt)
  intro t ht
  obtain ⟨hl,hu⟩ := interior_subset ht
  unfold g
  rw [← le_neg_iff_add_nonpos_right, div_le_iff₀ (show 0 < t^3 by positivity)]
  linarith only [exponent_numerator t hl.le hu]

theorem exponent_bound (v : ℝ) (hv : 0 < v) (hv' : v ≤ 1) :
    let s := 15*(1-Real.cos (theta*v))
    0 < s ∧ s ≤ 1 ∧ (s = 1 → v = 1) ∧ 3/v^2 ≥ 3+(279/92)*(1-s)/s := by
  let s := 15*(1-cos (theta*v))
  have ht : 0 < theta := Real.arccos_pos.mpr (by norm_num)
  have hu : theta ≤ π := Real.arccos_le_pi _
  have hc : cos theta = 14/15 := Real.cos_arccos (by norm_num) (by norm_num)
  have htv : theta*v ≤ theta := mul_le_of_le_one_right ht.le hv'
  have hh : 0 < theta*v := mul_pos ht hv
  have hs : 0 < s := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (htv.trans hu) hh
    rw [Real.cos_zero] at this
    unfold s; linarith
  have hlt (h : v < 1) : s < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi hh.le hu (mul_lt_of_lt_one_right ht h)
    unfold s; linarith
  have hs' : s ≤ 1 := by
    rcases hv'.eq_or_lt with e | h
    · unfold s; rw [e, mul_one, hc]; norm_num
    · exact (hlt h).le
  refine ⟨hs,hs',fun h => hv'.eq_or_lt.resolve_right (fun hl => (hlt hl).ne h),?_⟩
  have h1 := exponent_antitone (show theta*v ∈ Ioc 0 π from ⟨hh,htv.trans hu⟩)
    ⟨ht,hu⟩ htv
  have h2 : 12 ≤ 92*theta^2 := by
    linarith [Real.one_sub_sq_div_two_le_cos (x := theta)]
  have h3 : 1-s ≤ 92*theta^2*(1-s)/12 := by
    linarith [mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hs')]
  have h4 : 1 + theta^2*(1-s)/12 ≤ s/v^2 := by
    dsimp only at h1
    rw [hc] at h1
    unfold s
    field_simp at h1 ⊢
    linarith only [h1]
  change 3/v^2 ≥ 3+(279/92)*(1-s)/s
  rw [ge_iff_le, ← mul_le_mul_iff_left₀ hs, add_mul, div_mul_cancel₀ _ hs.ne']
  rw [show 3/v^2 * s = 3*(s/v^2) by ring]
  linarith only [h3,h4]

end QuadraticSigns.Certificate
