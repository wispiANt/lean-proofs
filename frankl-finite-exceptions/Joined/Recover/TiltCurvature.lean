module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

namespace Window.Recover

set_option maxHeartbeats 850000 in
/-- A chord bound with the uniform second-derivative improvement on
the unit interval, for either sign of the exponential parameter. -/
theorem exponential_chord {A L B C : ℝ} (hA : 0 ≤ A)
    (hC : C ≤ A*L^2*Real.exp (min 0 L)) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    A*(Real.exp (L*x)-1)-B*x ≤
      x*(A*(Real.exp L-1)-B)-C/2*x*(1-x) := by
  let f (y : ℝ) := A*(Real.exp (L*y)-1)-B*y-C/2*y^2
  let g (y : ℝ) := A*(L*Real.exp (L*y))-B-C*y
  have hf (y : ℝ) : HasDerivAt f (g y) y := by
    have h := ((hasDerivAt_id y).const_mul L).exp
    have hh := ((h.sub (hasDerivAt_const y (1 : ℝ))).const_mul A).sub
      ((hasDerivAt_id y).const_mul B)
    have hj := hh.sub (((hasDerivAt_id y).mul (hasDerivAt_id y)).const_mul (C/2))
    convert hj using 1 <;> (try funext z) <;> dsimp [f,g] <;> ring
  have hg (y : ℝ) : HasDerivAt g (A*L^2*Real.exp (L*y)-C) y := by
    have h := (((hasDerivAt_id y).const_mul L).exp.const_mul L).const_mul A
    have hh := (h.sub (hasDerivAt_const y B)).sub ((hasDerivAt_id y).const_mul C)
    convert hh using 1 <;> (try funext z) <;> dsimp [g] <;> ring
  have hd : deriv f = g := funext fun y => (hf y).deriv
  have hConv : ConvexOn ℝ (Set.Icc 0 1) f := by
    refine convexOn_of_deriv2_nonneg' (convex_Icc _ _)
      (fun y _ => (hf y).differentiableAt.differentiableWithinAt) ?_ ?_
    · rw [hd]
      exact fun y _ => (hg y).differentiableAt.differentiableWithinAt
    · intro y hy
      change 0 ≤ deriv (deriv f) y
      rw [hd,(hg y).deriv,sub_nonneg]
      apply hC.trans
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      by_cases hl : 0 ≤ L
      · rw [min_eq_left hl]
        exact mul_nonneg hl hy.1
      · rw [min_eq_right (le_of_not_ge hl)]
        have hh := mul_le_mul_of_nonpos_left hy.2 (le_of_not_ge hl)
        simpa only [mul_one] using hh
  have h := hConv.2 (show (0 : ℝ) ∈ Set.Icc 0 1 by norm_num)
    (show (1 : ℝ) ∈ Set.Icc 0 1 by norm_num)
    (show 0 ≤ 1-x by linarith only [hx']) hx (sub_add_cancel 1 x)
  change f ((1-x)*0+x*1) ≤ (1-x)*f 0+x*f 1 at h
  simp [f] at h
  nlinarith only [h]

end Window.Recover
