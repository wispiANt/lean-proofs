module

public import Joined.NodeGeometricSum

@[expose] public section

open Window WindowTree
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem node_strip_power (d i P A C s θ : ℝ)
    (hd : 0 ≤ d) (hd' : d ≤ 1) (hP : 0 < P) (hA : 0 ≤ A) (hC : 0 ≤ C) (hθ : 0 < θ)
    (hs : 4*(C+1) ≤ s*θ*P^2)
    (hstrip : d ≤ A/P*Real.exp (C*(i/P)^2))
    (htail : 10*P ≤ |i| → d ≤ Real.exp (-s*i^2/4)) :
    d^(1+θ) ≤ A/P*Real.exp (100*(C+1)+1)*Real.exp (-|i|/P) := by
  have ha : |i|/P ≤ (i/P)^2 + 1 := by
    rw [← abs_of_pos hP,← abs_div,abs_of_pos hP]
    nlinarith [sq_abs (i/P),sq_nonneg (|i/P|-1)]
  rw [Real.rpow_add_of_nonneg hd (by norm_num) hθ.le,Real.rpow_one,mul_assoc (A/P),
    ← Real.exp_add]
  rcases le_total (10*P) |i| with hi|hi
  · refine (mul_le_mul hstrip (Real.rpow_le_rpow hd (htail hi) hθ.le)
      (Real.rpow_nonneg hd _) (by positivity)).trans ?_
    rw [← Real.exp_mul,mul_assoc,← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right hs (sq_nonneg (i/P))
    rw [mul_assoc (s*θ),← mul_pow,mul_div_cancel₀ _ hP.ne'] at h
    rw [neg_div]
    linarith
  · refine (mul_le_of_le_one_right hd (Real.rpow_le_one hd hd' hθ.le)).trans (hstrip.trans ?_)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.exp_le_exp.mpr
    have hu : |i/P| ≤ 10 := by rw [abs_div,abs_of_pos hP,div_le_iff₀ hP];linarith
    have hx : (i/P)^2 ≤ 100 := by nlinarith [sq_abs (i/P),abs_nonneg (i/P)]
    rw [neg_div]
    linarith [mul_le_mul_of_nonneg_left hx hC, (div_le_iff₀ hP).mpr hi]

end Window.Pairs
