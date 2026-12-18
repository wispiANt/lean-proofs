module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

public section
namespace Nikiforov.Completion

/-- Curvature estimate for the quartic majorant at scale ρ. -/
theorem curvature {q ρ : ℝ} (hq : 0 < q) (hu : q < 1) (hr : 0 < ρ) (x : ℝ) :
    |x|^q ≤ (ρ / Real.sqrt 2)^q * (1-q/2 + q*x^2/ρ^2) := by
  have h := rpow_one_add_le_one_add_mul_self
    (show -1 ≤ 2*x^2/ρ^2-1 by linarith [show 0 ≤ 2*x^2/ρ^2 by positivity])
    (show 0 ≤ q/2 by positivity) (show q/2 ≤ 1 by linarith)
  rw [show 1+(2*x^2/ρ^2-1) = 2*x^2/ρ^2 by ring,
    show 1+q/2*(2*x^2/ρ^2-1) = 1-q/2+q*x^2/ρ^2 by ring] at h
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h (by positivity))
  have he (z : ℝ) (hz : 0 ≤ z) : z^q = (z^2)^(q/2) := by
    rw [← Real.rpow_natCast_mul hz, Nat.cast_ofNat, show 2*(q/2) = q by ring]
  rw [he _ (abs_nonneg x), he (ρ/Real.sqrt 2) (by positivity),
    ← Real.mul_rpow (sq_nonneg _) (by positivity), sq_abs, div_pow,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  congr 1
  field_simp

theorem quartic_remainder {a b d e Q : ℝ} (hb : b ≤ a) (he : e ≤ d)
    (hm : 0 ≤ Q-2*a+d) : 4*a+2*b-4*d+e ≤ 3*Q := by linarith

end Nikiforov.Completion
