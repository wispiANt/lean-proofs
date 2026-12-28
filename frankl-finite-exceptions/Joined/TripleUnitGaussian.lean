module

public import Joined.GaussianIntegral
public import Joined.GaussianSum
public import Joined.SmoothParts
public import Joined.TripleProductLine

@[expose] public section

open MeasureTheory ProbabilityTheory
open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem triple_unit_gaussian (q : ℝ≥0) (H τ : ℝ) (ht : 0 ≤ τ)
    (hn : H = Real.sqrt (1+q*τ^2)) (x : ℝ) :
    gaussianMean τ (fun z => tripleProductWeight q 0 H (1,0) (-1,0) (1*x+z) x) = 1 := by
  have h := quadratic_integral 0 (τ^2).toNNReal q q.coe_nonneg
  rw [WindowCompare.gaussian_integral_scaled _ (by fun_prop), Real.coe_toNNReal _ (sq_nonneg τ),
    Real.sqrt_sq ht] at h
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,neg_zero,zero_div,Real.exp_zero,mul_one] at h
  unfold gaussianMean tripleProductWeight
  simp only [one_mul,mul_one,mul_neg,NNReal.coe_zero,zero_mul,add_zero,
    show ∀ z : ℝ, x+z+ -x=z by intro;ring,Nat.cast_ofNat]
  rw [integral_const_mul,h,hn,mul_inv_cancel₀ (by positivity)]

end Window.Pairs
