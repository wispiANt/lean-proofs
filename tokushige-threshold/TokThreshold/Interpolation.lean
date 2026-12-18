module

public import TokThreshold.Restriction
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Differentiating the normalized mass one atom at a time. -/
open Finset EF
namespace TokThreshold
variable {m : ℕ}

private lemma power_deriv (x : ℝ) (hx : x ≠ 0) (k : ℕ) :
    (k : ℝ) * x^(k-1) = k*x^k/x := by
  cases k with
  | zero => simp
  | succ k => rw [Nat.succ_sub_one, pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ hx]

theorem normalized_deriv (s : ℕ) (H : Family m) (u : ℝ) (hu : 0 < u) (hh : u < 1) :
    HasDerivAt (fun x => μ x H / x^s)
      (excess s H u / (u^s*u*(1-u))) u := by
  have sum_div (f : PointSet m → ℝ) (z : ℝ) : (∑ X ∈ H, f X) / z = ∑ X ∈ H, f X / z := by
    simp only [div_eq_mul_inv,sum_mul]
  simp only [μ, excess, sum_div]
  apply HasDerivAt.fun_sum
  intro X _
  have hq := sub_pos.mpr hh
  have h := hasDerivAt_id' u
  convert ((h.fun_pow X.card).fun_mul
    ((h.const_sub 1).fun_pow (m-X.card))).fun_div (h.fun_pow s) (pow_ne_zero s hu.ne') using 1
  simp only [power_deriv u hu.ne', power_deriv (1-u) hq.ne']
  simp only [Nat.cast_sub
    (show X.card ≤ m by simpa using card_le_univ X)]
  field_simp
  ring

theorem interpolation : Interpolation := by
  intro m s H inc pair u v hu huv hv
  have h (x : ℝ) (hx : x ∈ Set.Icc u v) := normalized_deriv s H x
    (hu.trans_le hx.1) (hx.2.trans_lt (by linarith))
  have mono : MonotoneOn (fun x => μ x H / x^s) (Set.Icc u v) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc u v)
      (fun x hx => (h x hx).continuousAt.continuousWithinAt)
      (fun x hx => (h x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    have hi : x ∈ Set.Icc u v := interior_subset hx
    have hp := hu.trans_le hi.1
    have hh := hi.2.trans hv
    rw [(h x hi).deriv]
    exact div_nonneg (excess_nonneg inc pair x hp hh)
      (mul_nonneg (mul_nonneg (pow_nonneg hp.le _) hp.le) (by linarith))
  have le := mono (Set.left_mem_Icc.mpr huv) (Set.right_mem_Icc.mpr huv) huv
  rw [div_le_div_iff₀ (pow_pos hu _) (pow_pos (hu.trans_le huv) _)] at le
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos (hu.trans_le huv) _), mul_comm (u^s)]
  exact le
end TokThreshold
