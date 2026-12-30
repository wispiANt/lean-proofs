module
public import SignBounds.PowerExponentRight
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

@[expose] public noncomputable section
namespace QuadraticSigns.Certificate
open Real Set

/-- Cubic upper bound for J^(1-b), obtained by truncating in 1-J. -/
def rightCubic (b J : ℝ) := 1-(1-b)*(1-J)-(1-b)*b*(1-J)^2/2-
  (1-b)*b*(1+b)*(1-J)^3/6

private def rightSlope (b J : ℝ) :=
  (1-b)*(1+b*(1-J)+b*(1+b)*(1-J)^2/2)

private theorem rightDeriv (b t : ℝ) : HasDerivAt (rightCubic b) (rightSlope b t) t := by
  have h := (hasDerivAt_id' t).const_sub 1
  unfold rightCubic rightSlope
  convert ((((h.const_mul (1-b)).const_sub 1).sub
      (((h.pow 2).const_mul ((1-b)*b)).div_const 2)).sub
      (((h.pow 3).const_mul ((1-b)*b*(1+b))).div_const 6)) using 1
  ring

theorem rightMonotone {b : ℝ} (hb : 0 ≤ b) (hu : b ≤ 1) : Monotone (rightCubic b) := by
  apply monotone_of_hasDerivAt_nonneg (rightDeriv b)
  intro x
  unfold rightSlope
  apply mul_nonneg (sub_nonneg.mpr hu)
  nlinarith [sq_nonneg (1+b*(1-x)), mul_nonneg hb (sq_nonneg (1-x))]

theorem cubic_rpow {J b : ℝ} (hj : 0 < J) (hu : J ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    J ^ ((1:ℝ)-b) ≤ rightCubic b J := by
  let f t := rightCubic b t * Real.exp (log t * (b-1))
  let g t := (rightSlope b t + rightCubic b t * (t⁻¹ * (b-1))) * Real.exp (log t * (b-1))
  have hd (t : ℝ) (ht : 0 < t) : HasDerivAt f (g t) t := by
    unfold f g
    convert (rightDeriv b t).mul (((Real.hasDerivAt_log ht.ne').mul_const (b-1)).exp) using 1
    ring
  have h : AntitoneOn f (Ioc 0 1) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := g)
      (convex_Ioc _ _) (fun t h => (hd t h.1).continuousAt.continuousWithinAt)
      (fun t h => (hd t (interior_subset h).1).hasDerivWithinAt)
    intro t ht
    obtain ⟨hl,hu⟩ := interior_subset ht
    apply mul_nonpos_of_nonpos_of_nonneg _ (Real.exp_pos _).le
    apply le_of_mul_le_mul_left _ hl
    rw [mul_zero]
    have id : t*(rightSlope b t + rightCubic b t * (t⁻¹ * (b-1))) =
        -((1-b)*b*(1+b)*(2+b)*(1-t)^3/6) := by
      unfold rightSlope rightCubic
      field_simp
      ring
    rw [id]
    have := sub_nonneg.mpr hu
    have := sub_nonneg.mpr hb'
    exact neg_nonpos.mpr (by positivity)
  have hm := h ⟨hj,hu⟩ ⟨zero_lt_one,le_rfl⟩ hu
  have h1 : f 1 = 1 := by simp [f,rightCubic]
  rw [h1] at hm
  rw [Real.rpow_def_of_pos hj]
  unfold f at hm
  rw [show log J*(b-1) = -(log J*(1-b)) by ring, Real.exp_neg, ← div_eq_mul_inv] at hm
  simpa using (le_div_iff₀ (Real.exp_pos _)).mp hm

def rightPoly (t A : ℝ) :=
  let c := (31/10)*t
  let s := 1+t
  A^2 * (s^3-(s-c)*s^2*(1-A)-(s-c)*c*s*(1-A)^2/2-
    (s-c)*c*(s+c)*(1-A)^3/6)

theorem rightBound {J A v t : ℝ} (hj : 0 ≤ J) (hu : J ≤ 1) (ha : J ≤ A)
    (ht : 0 < t) (ht' : t ≤ 1/5) (he : 3-(31/10)*t/(1+t) ≤ 3/v^2) :
    (1+t)^3 * J^((3:ℝ)/v^2) ≤ rightPoly t A := by
  let b := (31/10)*t/(1+t)
  have hb : 0 ≤ b := by unfold b; positivity
  have hu' : b ≤ 1 := by unfold b; rw [div_le_iff₀ (by positivity)]; linarith
  have h1 : J^((3:ℝ)/v^2) ≤ J^2 * rightCubic b J := by
    rcases hj.eq_or_lt with e|h
    · have hp : 0 < 3/v^2 := lt_of_lt_of_le (show 0 < 3-b by linarith) he
      rw [← e, Real.zero_rpow hp.ne', zero_pow (by decide : 2 ≠ 0), zero_mul]
    apply (Real.rpow_le_rpow_of_exponent_ge h hu he).trans
    rw [show 3-(31/10)*t/(1+t) = ((2:ℕ):ℝ)+(1-b) by unfold b; push_cast; ring,
      Real.rpow_add h, Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left (cubic_rpow h hu hb hu') (sq_nonneg _)
  have h2 : J^2 * rightCubic b J ≤ A^2 * rightCubic b A := by
    have hn : 0 ≤ rightCubic b J := by
      rcases hj.eq_or_lt with e|h
      · rw [← e]
        have id : rightCubic b 0 = b*(1+b)*(2+b)/6 := by unfold rightCubic; ring
        rw [id]; positivity
      exact (Real.rpow_nonneg hj _).trans (cubic_rpow h hu hb hu')
    exact mul_le_mul (pow_le_pow_left₀ hj ha 2) (rightMonotone hb hu' ha) hn (sq_nonneg _)
  apply (mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity : 0 ≤ (1+t)^3)).trans
  apply le_of_eq
  unfold rightCubic rightPoly b
  dsimp only
  field_simp

end QuadraticSigns.Certificate
