module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Tactic
public import Joined.Window.Defs

@[expose] public section

open Finset Window
open scoped BigOperators

namespace WindowRanks

/-- An L² operator bound on one part lifts through any uniform
conditional law on a second independent part. -/
theorem conditional_product_l2_lift {X Y U V : Type*}
    (A : Finset X) (B : Finset Y) (S : Finset U) (T : Finset V)
    (K : U → Finset V) (op : (Y → ℝ) → X → ℝ) (C : ℝ)
    (hC : 0 ≤ C)
    (hMarginal : ∀ f : V → ℝ, (𝔼 u ∈ S, 𝔼 v ∈ K u, f v) = 𝔼 v ∈ T, f v)
    (hOp : ∀ f : Y → ℝ,
      (𝔼 x ∈ A, (op f x)^2) ≤ C^2*(𝔼 y ∈ B, (f y)^2))
    (f : Y → V → ℝ) :
    (𝔼 x ∈ A, 𝔼 u ∈ S, (𝔼 v ∈ K u, op (fun y => f y v) x)^2) ≤
      C^2*(𝔼 y ∈ B, 𝔼 v ∈ T, (f y v)^2) := by
  have hStep (u : U) (x : X) :
      (𝔼 v ∈ K u, op (fun y => f y v) x)^2 ≤
        𝔼 v ∈ K u, (op (fun y => f y v) x)^2 := by
    by_cases h : (K u).Nonempty
    · have H := expect_mul_sq_le_sq_mul_sq (K u) (fun v => op (fun y => f y v) x) (fun _ => 1)
      simpa only [mul_one,one_pow,expect_const h] using H
    · rw [not_nonempty_iff_eq_empty.mp h]
      simp
  refine (expect_le_expect (fun x _ => expect_le_expect (fun u _ => hStep u x))).trans ?_
  simp only [hMarginal]
  rw [expect_comm A T]
  refine (expect_le_expect (fun v _ => hOp (fun y => f y v))).trans_eq ?_
  rw [← mul_expect,expect_comm T B]

end WindowRanks
