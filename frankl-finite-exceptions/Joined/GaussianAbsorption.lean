module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Tactic

@[expose] public section

namespace Window.Pairs
noncomputable section

/-- Absorb the fixed polynomial and exponential-linear factors of the
§32.3 derivative envelope into a fixed Gaussian of weaker decay. -/
theorem gaussian_absorbs_polynomial_exp (a b t : ℝ) (ha : 0 < a) (n : ℕ) :
    (1+|t|)^n * Real.exp (-a*t^2+b*(1+|t|)) ≤
      (n.factorial : ℝ) * Real.exp (1+b+(1+b)^2/(2*a)) *
        Real.exp (-(a/2)*t^2) := by
  let x := 1+|t|
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hfac : (0 : ℝ) < n.factorial := by positivity
  have hp := (div_le_iff₀ hfac).mp (Real.pow_div_factorial_le_exp x hx n)
  have hs : 0 ≤ (a * |t| - (1+b))^2 / (2*a) := by positivity
  have hident :
      1+b+(1+b)^2/(2*a) - (a/2)*t^2 - (x+(-a*t^2+b*x)) =
        (a*|t|-(1+b))^2/(2*a) := by
    dsimp [x]
    field_simp
    nlinarith only [sq_abs t, congrArg (fun y : ℝ => a^2*y) (sq_abs t)]
  change x^n * Real.exp (-a*t^2+b*x) ≤ _
  calc
    _ ≤ (Real.exp x * n.factorial) * Real.exp (-a*t^2+b*x) :=
      mul_le_mul_of_nonneg_right hp (Real.exp_nonneg _)
    _ = n.factorial * Real.exp (x+(-a*t^2+b*x)) := by rw [Real.exp_add x (-a*t^2+b*x)]; ring
    _ ≤ n.factorial * Real.exp (1+b+(1+b)^2/(2*a) - (a/2)*t^2) := by
      gcongr
      linarith only [hs,hident]
    _ = _ := by rw [sub_eq_add_neg, Real.exp_add (1+b+(1+b)^2/(2*a)) (-((a/2)*t^2)), neg_mul, mul_assoc]

end
end Window.Pairs
