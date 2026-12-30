module
public import SignBounds.LinearAverage
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

@[expose] public noncomputable section
namespace QuadraticSigns.Certificate
open Real Set

def series (t : ℝ) := 1+t/2+t^2/3+t^3/4

def expPoly (z : ℝ) := (1+z/4+(z/4)^2/2+(z/4)^3/6+(z/4)^4/24)^4

theorem expPoly_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : expPoly x ≤ expPoly y := by
  unfold expPoly
  have hd := div_le_div_of_nonneg_right h (show (0:ℝ) ≤ 4 by norm_num)
  apply pow_le_pow_left₀ (by positivity)
  linarith [pow_le_pow_left₀ (by positivity) hd 2, pow_le_pow_left₀ (by positivity) hd 3,
    pow_le_pow_left₀ (by positivity) hd 4]

theorem expPoly_lower {x : ℝ} (hx : 0 ≤ x) : 1+x ≤ expPoly x := by
  unfold expPoly
  calc
    1+x ≤ (1+x/4)^4 := by
      have h : 0 ≤ x^4/256+ x^3/16 + 3*x^2/8 := by positivity
      linarith
    _ ≤ _ := by
      apply pow_le_pow_left₀ (by positivity)
      have h : 0 ≤ (x/4)^2/2+(x/4)^3/6+(x/4)^4/24 := by positivity
      linarith

theorem expPoly_le_exp {x : ℝ} (hx : 0 ≤ x) : expPoly x ≤ exp x := by
  have h := Real.sum_le_exp_of_nonneg (show 0 ≤ x / 4 by positivity) 5
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  have hh := pow_le_pow_left₀ (by positivity) h 4
  rw [← Real.exp_nat_mul, show ((4:ℕ):ℝ)*(x/4) = x by push_cast; ring] at hh
  exact hh

theorem series_log {J : ℝ} (hj : 0 < J) (hu : J ≤ 1) :
    (1-J) * series (1-J) ≤ -log J := by
  let f (t : ℝ) := log t + (1-t) + (1-t)^2/2 + (1-t)^3/3 + (1-t)^4/4
  have hd (t : ℝ) (ht : 0 < t) : HasDerivAt f ((1-t)^4/t) t := by
    have h := (hasDerivAt_id' t).const_sub 1
    unfold f
    convert ((((Real.hasDerivAt_log ht.ne').add h).add ((h.pow 2).div_const 2)).add
      ((h.pow 3).div_const 3)).add ((h.pow 4).div_const 4) using 1
    field_simp
    ring
  have h : MonotoneOn f (Ioc 0 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => (1-t)^4/t)
      (convex_Ioc _ _) (fun t h => (hd t h.1).continuousAt.continuousWithinAt)
      (fun t h => (hd t (interior_subset h).1).hasDerivWithinAt)
    intro t ht
    have h := (interior_subset ht).1
    positivity
  have hm := h ⟨hj,hu⟩ ⟨zero_lt_one,le_rfl⟩ hu
  simp only [f,Real.log_one] at hm
  unfold series
  linarith

theorem power_estimate {J v s r : ℝ} (hj : 0 ≤ J) (hu : J ≤ 1)
    (hs : 0 < s) (hs' : s ≤ 1) (he : 3 + (279/92)*(1-s)/s ≤ 3/v^2)
    (hr : 0 ≤ r) (hb : r ≤ (279/92)*((1-J)/s)*series (1-J)) :
    J ^ ((3:ℝ)/v^2) * expPoly ((1-s)*r) ≤ J^3 := by
  have hpos := sub_nonneg.mpr hs'
  have h0 : 0 < 3 + (279/92)*(1-s)/s := by positivity
  rcases hj.eq_or_lt with e|h
  · rw [← e, Real.zero_rpow (h0.trans_le he).ne', zero_mul]
    norm_num
  have hq : log J ≤ 0 := Real.log_nonpos hj hu
  have hr' : (1-s)*r ≤ (279/92)*(1-s)/s * (-log J) := by
    calc
      _ ≤ (1-s)*((279/92)*((1-J)/s)*series (1-J)) := mul_le_mul_of_nonneg_left hb hpos
      _ = (279/92)*(1-s)/s * ((1-J)*series (1-J)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (series_log h hu) (by positivity)
  apply (mul_le_mul_of_nonneg_left (expPoly_le_exp (mul_nonneg hpos hr))
    (Real.rpow_nonneg hj _)).trans
  rw [Real.rpow_def_of_pos h, ← Real.exp_add, ← Real.exp_log h, ← Real.exp_nat_mul]
  simp only [Real.log_exp, Real.exp_le_exp]
  push_cast
  linarith [mul_le_mul_of_nonpos_left he hq]

end QuadraticSigns.Certificate
