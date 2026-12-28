module

public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Joined.FinitePowerIncrease

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem finite_leaf_power {Ω : Type*} (S : Finset Ω) (w G : Ω → ℝ) (p h : ℝ)
    (hw : ∀ x ∈ S, 0 ≤ w x) (hu : ∑ x ∈ S, w x = 1) (hp : 1 ≤ p) (hh : p ≤ h) :
    (centeredPowerNorm S w p G)^2 ≤ 4*(∑ x ∈ S, w x * |G x|^h)^(2/h) := by
  have hp' : 0 < p := by linarith
  have hh' : 0 < h := by linarith
  let A := ∑ x ∈ S, w x * |G x|^h
  have ha : 0 ≤ A := sum_nonneg fun x hx => mul_nonneg (hw x hx) (by positivity)
  have bound (t : ℝ) (ht : 0 < t) (ht' : t ≤ h) :
      (∑ x ∈ S, w x * |G x|^t) ≤ A^(t/h) := by
    have hj := (Real.concaveOn_rpow (by positivity : 0 ≤ t/h) ((div_le_one hh').mpr ht')).le_map_sum
      (t := S) (w := w) (p := fun x => |G x|^h) hw hu
      (fun x _ => show 0 ≤ |G x|^h by positivity)
    simp only [smul_eq_mul,← Real.rpow_mul (abs_nonneg _),show h*(t/h) = t by field_simp] at hj
    exact hj
  have hn : weightedPowerNorm S w p G ≤ A^(1/h) := by
    refine (Real.rpow_le_rpow (sum_nonneg fun x hx => mul_nonneg (hw x hx) (by positivity))
      (bound p hp' hh) (by positivity : 0 ≤ 1/p)).trans_eq ?_
    rw [← Real.rpow_mul ha,show p/h*(1/p) = 1/h by field_simp]
  have hm : |∑ x ∈ S, w x*G x| ≤ A^(1/h) := by
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (bound 1 (by norm_num) (by linarith)))
    exact sum_le_sum fun x hx => by rw [abs_mul,abs_of_nonneg (hw x hx),Real.rpow_one]
  have hc := weighted_power_recenter S w G p 0 (∑ x ∈ S, w x*G x) hp hw hu
  simp only [sub_zero,zero_sub,abs_neg] at hc
  have hnn : 0 ≤ centeredPowerNorm S w p G :=
    Real.rpow_nonneg (sum_nonneg fun x hx => mul_nonneg (hw x hx) (by positivity)) _
  refine (pow_le_pow_left₀ hnn (hc.trans (add_le_add hn hm)) 2).trans_eq ?_
  change (A^(1/h)+A^(1/h))^2 = 4*A^(2/h)
  rw [← two_mul,mul_pow,← Real.rpow_two (A^(1/h)),← Real.rpow_mul ha,
    show 1/h*2 = 2/h by ring]
  norm_num

end Window.Pairs
