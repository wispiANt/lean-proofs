module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowTree

variable {Ω : Type*}

/-- A cubic positive-part exchange test controls the fourth moment
beyond twice its threshold. Apply it with both signs of the score. -/
theorem curvature_fourth_tail (S : Finset Ω) (w Z : Ω → ℝ) (u Bplus Bminus : ℝ)
    (hu : 0 ≤ u) (hw : ∀ x ∈ S, 0 ≤ w x)
    (hplus : (∑ x ∈ S, w x * (Z x * (max 0 (Z x-u))^3)) ≤ Bplus)
    (hminus : (∑ x ∈ S, w x * ((-Z x) * (max 0 (-Z x-u))^3)) ≤ Bminus) :
    (∑ x ∈ S, w x * (if 2*u < |Z x| then (Z x)^4 else 0)) ≤ 8*(Bplus+Bminus) := by
  have hterm (z : ℝ) : 0 ≤ z * (max 0 (z-u))^3 := by
    by_cases h : z-u ≤ 0
    · simp [max_eq_left h]
    · have hz : 0 ≤ z := by linarith
      exact mul_nonneg hz (pow_nonneg (le_max_left _ _) _)
  have hpos (z : ℝ) (hz : 2*u < z) : z^4 ≤ 8*(z*(max 0 (z-u))^3) := by
    have hz₀ : 0 ≤ z := by linarith
    have hp : z/2 ≤ max 0 (z-u) := (by linarith : z/2 ≤ z-u).trans (le_max_right _ _)
    have h := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (show 0 ≤ z/2 by positivity) hp 3) hz₀
    nlinarith only [h]
  have hpoint (z : ℝ) : (if 2*u < |z| then z^4 else 0) ≤
      8*(z*(max 0 (z-u))^3 + (-z)*(max 0 (-z-u))^3) := by
    split_ifs with ht
    · cases le_total 0 z with
      | inl hz =>
        rw [abs_of_nonneg hz] at ht
        linarith only [hpos z ht, hterm (-z)]
      | inr hz =>
        rw [abs_of_nonpos hz] at ht
        have h := hpos (-z) ht
        rw [neg_pow, show (-1 : ℝ)^4 = 1 by norm_num, one_mul] at h
        linarith only [h, hterm z]
    · exact mul_nonneg (by norm_num) (add_nonneg (hterm z) (hterm (-z)))
  have hsum := sum_le_sum (s := S) fun x hx => mul_le_mul_of_nonneg_left (hpoint (Z x)) (hw x hx)
  have hs :
      (∑ x ∈ S, w x * (8 * (Z x * max 0 (Z x - u) ^ 3 + -Z x * max 0 (-Z x - u) ^ 3))) =
        8*((∑ x ∈ S, w x * (Z x * (max 0 (Z x-u))^3)) +
          (∑ x ∈ S, w x * ((-Z x) * (max 0 (-Z x-u))^3))) := by
    rw [mul_add, mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl (fun x _ => by ring)
  exact (hs ▸ hsum).trans (mul_le_mul_of_nonneg_left (add_le_add hplus hminus) (by norm_num))

/-- The projected error from a quadratic-growth test removed outside
the clip costs the product of the fourth tail and residual second
moment bounds. The conclusion uses the scale in (24.8). -/
theorem curvature_remove_quadratic_tail
    (S : Finset Ω) (w R v g : Ω → ℝ) (u C M D K : ℝ) (hC : 0 ≤ C)
    (hM : 0 ≤ M) (hD : 0 ≤ D) (hK : 0 < K) (hw : ∀ x ∈ S, 0 ≤ w x)
    (hg : ∀ x ∈ S, |g x| ≤ C * (v x)^2)
    (hR : (∑ x ∈ S, w x * (R x)^2) ≤ M*D)
    (hv : (∑ x ∈ S, w x * (if u < |v x| then (v x)^4 else 0)) ≤ M^3*D/K^2) :
    |∑ x ∈ S, w x * R x * (if u < |v x| then g x else 0)| ≤ C*M^2*D/K := by
  let a (x : Ω) := Real.sqrt (w x)*R x
  let b (x : Ω) := Real.sqrt (w x)*(if u < |v x| then g x else 0)
  have ha (x : Ω) (hx : x ∈ S) : a x^2 = w x * (R x)^2 := by
    dsimp only [a]
    rw [mul_pow, Real.sq_sqrt (hw x hx)]
  have hab (x : Ω) (hx : x ∈ S) : a x*b x = w x * R x * (if u < |v x| then g x else 0) := by
    rw [show a x*b x = (Real.sqrt (w x))^2*R x * (if u < |v x| then g x else 0) by
      dsimp [a,b]; ring, Real.sq_sqrt (hw x hx)]
  have hb : (∑ x ∈ S, b x^2) ≤ C^2 * (M^3*D/K^2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hv (sq_nonneg C))
    rw [mul_sum]
    refine sum_le_sum fun x hx => ?_
    dsimp only [b]
    rw [mul_pow, Real.sq_sqrt (hw x hx), mul_left_comm]
    split_ifs with h
    · apply mul_le_mul_of_nonneg_left _ (hw x hx)
      have hp := pow_le_pow_left₀ (abs_nonneg _) (hg x hx) 2
      rw [sq_abs, mul_pow, ← pow_mul] at hp
      exact hp
    · simp
  have hsum := sum_mul_sq_le_sq_mul_sq S a b
  rw [sum_congr rfl hab, sum_congr rfl ha] at hsum
  have hsum' := hsum.trans (mul_le_mul hR hb (sum_nonneg fun x _ => sq_nonneg (b x)) (by positivity))
  apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) (by positivity)
  rw [sq_abs]
  refine hsum'.trans_eq ?_
  ring

end WindowTree
