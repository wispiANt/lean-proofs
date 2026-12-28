module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowSlices

/-- Fourth-moment form of the tensorization used in §2.9. The hypotheses
are the two component (L^2)-to-(L^4) estimates with constant one. -/
theorem tensor_fourth_moment {X Y U V : Type*} [Fintype X] [Fintype Y]
    [Fintype U] [Fintype V] (μ : X → ℝ) (ν : Y → ℝ) (a : U → ℝ) (b : V → ℝ)
    (hν : ∀ y, 0 ≤ ν y) (ha : ∀ u, 0 ≤ a u) (hb : ∀ v, 0 ≤ b v)
    (K : X → U → ℝ) (L : Y → V → ℝ)
    (hK : ∀ f : U → ℝ, (∑ x, μ x * (∑ u, K x u * f u)^4) ≤
      (∑ u, a u * (f u)^2)^2)
    (hL : ∀ f : V → ℝ, (∑ y, ν y * (∑ v, L y v * f v)^4) ≤
      (∑ v, b v * (f v)^2)^2)
    (f : U → V → ℝ) :
    (∑ y, ν y * ∑ x, μ x * (∑ u, K x u * ∑ v, L y v * f u v)^4) ≤
      (∑ u, a u * ∑ v, b v * (f u v)^2)^2 := by
  let g (u : U) (y : Y) := ∑ v, L y v * f u v
  let en (u : U) := ∑ v, b v * (f u v)^2
  have en_nonneg (u : U) : 0 ≤ en u :=
    sum_nonneg fun v _ => mul_nonneg (hb v) (sq_nonneg _)
  have hpair (u w : U) : (∑ y, ν y * (g u y)^2 * (g w y)^2) ≤ en u * en w := by
    have hc := sum_sq_le_sum_mul_sum_of_sq_le_mul (univ : Finset Y)
      (r := fun y => ν y * (g u y)^2 * (g w y)^2)
      (f := fun y => ν y * (g u y)^4) (g := fun y => ν y * (g w y)^4)
      (fun y _ => mul_nonneg (hν y) (by positivity))
      (fun y _ => mul_nonneg (hν y) (by positivity))
      (fun y _ => by ring_nf; exact le_rfl)
    have hbound := mul_le_mul (hL (f u)) (hL (f w))
      (show 0 ≤ ∑ y, ν y * (g w y)^4 from
        sum_nonneg fun y _ => mul_nonneg (hν y) (by positivity))
      (sq_nonneg (en u))
    change (∑ y, ν y * (g u y)^4) * (∑ y, ν y * (g w y)^4) ≤
      (en u)^2 * (en w)^2 at hbound
    rw [← mul_pow] at hbound
    exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0)
      (mul_nonneg (en_nonneg u) (en_nonneg w)) (hc.trans hbound)
  calc
    _ ≤ ∑ y, ν y * (∑ u, a u * (g u y)^2)^2 := by
      exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hK (fun u => g u y)) (hν y)
    _ = ∑ u, ∑ w, (a u * a w) * ∑ y, ν y * (g u y)^2 * (g w y)^2 := by
      have expand (y : Y) : ν y * (∑ u, a u * (g u y)^2)^2 =
          ∑ u, ∑ w, (a u * a w) * (ν y * (g u y)^2 * (g w y)^2) := by
        rw [pow_two, sum_mul_sum, mul_sum]
        refine sum_congr rfl fun u _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun w _ => by ring
      simp_rw [expand, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun u _ => sum_comm
    _ ≤ ∑ u, ∑ w, (a u * a w) * (en u * en w) := by
      exact sum_le_sum fun u _ => sum_le_sum fun w _ =>
        mul_le_mul_of_nonneg_left (hpair u w) (mul_nonneg (ha u) (ha w))
    _ = _ := by
      rw [pow_two, sum_mul_sum]
      exact sum_congr rfl fun u _ => sum_congr rfl fun w _ => by ring

end WindowSlices
