module

public import FixedProof.Clip
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

/-! The far Taylor bound in compose57 §6, step 19. -/
namespace Curved
noncomputable section
open Real intervalIntegral

theorem continuous_weight (l : ℝ) : Continuous (weight l) := by
  unfold weight
  fun_prop

theorem remainder (l y e : ℝ) :
    primitive l (y+e) - primitive l y - e * weight l y =
      ∫ s in (0:ℝ)..e, (weight l (y+s) - weight l y) := by
  have h := continuous_weight l
  have hc : Continuous (fun s : ℝ => weight l (y+s)) := h.comp (continuous_const.add continuous_id)
  rw [integral_sub (hc.intervalIntegrable _ _)
    intervalIntegrable_const, integral_comp_add_left, add_zero, integral_const,
    sub_zero, smul_eq_mul]
  unfold primitive
  rw [← integral_add_adjacent_intervals (h.intervalIntegrable 0 y)
    (h.intervalIntegrable y (y+e))]
  ring

private theorem exp_twice (z : ℝ) : exp z = exp (z/2)^2 := by
  rw [sq, ← exp_add, add_halves]

theorem increment_pos {l y A s : ℝ} (hl : 0 ≤ l)
    (ha : 2*l*(|y|+1) ≤ A) (hs : 0 ≤ s) :
    weight l (y+s) - weight l y ≤ lowerWeight l y A * (exp (A*s)-1) := by
  have ha0 : 0 ≤ A := le_trans (by positivity) ha
  have hq : 1/2 ≤ 1 - exp (-A/2)/2 := by
    linarith [exp_le_one_iff.mpr (show -A/2 ≤ 0 by linarith)]
  have hb : -2*l*y ≤ A := by
    nlinarith [mul_le_mul_of_nonneg_left (neg_le_abs y) hl]
  have hx : weight l (y+s) ≤ weight l y * exp (A*s/2) := by
    unfold weight
    rw [← exp_add, exp_le_exp]
    linarith [mul_le_mul_of_nonneg_right hb hs, mul_nonneg hl (sq_nonneg s)]
  have hf := forward (one_le_exp_iff.mpr (show 0 ≤ A*s/2 by positivity)) hq
  rw [← exp_twice] at hf
  unfold lowerWeight
  linarith [mul_le_mul_of_nonneg_left hf (show 0 ≤ weight l y from (exp_pos _).le)]

theorem increment_neg {l y A s : ℝ} (hl : 0 ≤ l)
    (ha : 2*l*(|y|+1) ≤ A) (hs : s ≤ 0) (hs' : -1 ≤ s) :
    lowerWeight l y A * (exp (A*s)-1) ≤ weight l (y+s) - weight l y := by
  have ha0 : 0 ≤ A := le_trans (by positivity) ha
  have hb : -2*l*y - l*s ≤ A := by
    linarith [mul_le_mul_of_nonneg_left (neg_le_abs y) hl,
      mul_le_mul_of_nonneg_left hs' hl]
  have hx : weight l y * exp (A*s/2) ≤ weight l (y+s) := by
    unfold weight
    rw [← exp_add, exp_le_exp]
    linarith [mul_le_mul_of_nonpos_right hb hs]
  have hf := backward (exp_pos (A*s/2)).le
    (exp_le_one_iff.mpr (by linarith [mul_nonpos_of_nonneg_of_nonpos ha0 hs]))
    (exp_le_exp.mpr (show -A/2 ≤ A*s/2 by linarith [mul_le_mul_of_nonneg_left hs' ha0]))
  rw [← exp_twice] at hf
  unfold lowerWeight
  linarith [mul_le_mul_of_nonneg_left hf (show 0 ≤ weight l y from (exp_pos _).le)]

theorem far_taylor {l y A e : ℝ} (hl : 0 ≤ l)
    (ha : 2*l*(|y|+1) ≤ A) (he : -1 ≤ e) :
    primitive l (y+e) - primitive l y - e * weight l y ≤
      lowerWeight l y A * penalty A e := by
  rw [remainder, penalty, ← integral_const_mul]
  have hf : Continuous (fun s => weight l (y+s) - weight l y) :=
    ((continuous_weight l).comp (continuous_const.add continuous_id)).sub continuous_const
  have hg : Continuous (fun s => lowerWeight l y A * (exp (A*s)-1)) := by fun_prop
  rcases le_total 0 e with h|h
  · exact integral_mono_on h (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)
      (fun _ hs => increment_pos hl ha hs.1)
  · rw [integral_symm, integral_symm e 0, neg_le_neg_iff]
    exact integral_mono_on h (hg.intervalIntegrable _ _) (hf.intervalIntegrable _ _)
      (fun _ hs => increment_neg hl ha hs.2 (he.trans hs.1))

end
end Curved
