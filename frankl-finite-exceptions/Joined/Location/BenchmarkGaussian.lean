module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Tactic

@[expose] public section

namespace Location

open Set MeasureTheory

private theorem gaussian_mul_pow_integrable (j : ℕ) :
    Integrable (fun y : ℝ => y^j * Real.exp (-y^2 / 2)) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
    (show (-1 : ℝ) < j by linarith [Nat.cast_nonneg (α := ℝ) j])
  refine h.congr (Filter.Eventually.of_forall fun y => ?_)
  dsimp
  rw [Real.rpow_natCast]
  congr 2
  ring

/-- The exact integral of the first skew correction up to the midpoint
cutoff. At cutoff zero it equals one, including its sign. -/
theorem benchmark_gaussian_skew_integral (c : ℝ) :
    (∫ y in Iic c, (y^3 - 3 * y) * Real.exp (-y^2 / 2)) =
      (1 - c^2) * Real.exp (-c^2 / 2) := by
  let F (y : ℝ) := (1 - y^2) * Real.exp (-y^2 / 2)
  let G (y : ℝ) := (y^3 - 3 * y) * Real.exp (-y^2 / 2)
  have hd (y : ℝ) : HasDerivAt F (G y) y := by
    have hp := (hasDerivAt_id y).pow 2
    have hq := hp.neg.div_const 2
    have hF := (hp.const_sub 1).mul hq.exp
    convert hF using 1
    · funext t
      simp [F]
    · simp [G]
      ring
  have hF : Integrable F := by
    have h := (gaussian_mul_pow_integrable 0).sub (gaussian_mul_pow_integrable 2)
    refine h.congr (Filter.Eventually.of_forall fun y => ?_)
    dsimp [F]
    ring
  have hG : Integrable G := by
    have h := (gaussian_mul_pow_integrable 3).sub ((gaussian_mul_pow_integrable 1).const_mul 3)
    refine h.congr (Filter.Eventually.of_forall fun y => ?_)
    dsimp [G]
    ring
  have hl := tendsto_zero_of_hasDerivAt_of_integrableOn_Iic
    (a := c) (fun y _ => hd y) hG.integrableOn hF.integrableOn
  simpa [F, G] using integral_Iic_of_hasDerivAt_of_tendsto'
    (a := c) (fun y _ => hd y) hG.integrableOn hl

end Location
