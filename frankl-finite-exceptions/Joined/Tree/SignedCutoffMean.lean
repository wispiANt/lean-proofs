module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Tactic
public import Joined.Tree.GreedyCutoffs
public import Joined.Tree.GreedyOrders
public import Joined.Tree.LastPassing

@[expose] public section

open scoped BigOperators

namespace WindowTree

open Finset

/-- The mean of any bounded integer law is its bottom plus the sum of
its finite survival probabilities. -/
theorem signed_integer_mean_from_survival {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (lo hi : ℤ) (_ : lo ≤ hi) (X : Ω → ℤ) (hX : ∀ x, X x ∈ Icc lo hi) :
    (𝔼 x, (X x : ℝ)) = (lo : ℝ)+∑ z ∈ Ioc lo hi, 𝔼 x, if z ≤ X x then (1 : ℝ) else 0 := by
  have h (x : Ω) : (X x : ℝ) = (lo : ℝ)+∑ z ∈ Ioc lo hi, if z ≤ X x then (1 : ℝ) else 0 := by
    have h' : (Ioc lo hi).filter (fun z => z ≤ X x) = Ioc lo (X x) := by
      ext z
      have hx := (mem_Icc.mp (hX x)).2
      simp only [mem_filter,mem_Ioc]
      omega
    rw [← sum_filter,h',sum_const,nsmul_eq_mul,mul_one,Int.card_Ioc]
    have hw := Int.toNat_of_nonneg (sub_nonneg.mpr (mem_Icc.mp (hX x)).1)
    rw [← Int.cast_natCast,hw,Int.cast_sub]
    ring
  rw [expect_congr rfl (fun x _ => h x),expect_add_distrib,Fintype.expect_const,expect_sum_comm]

end WindowTree
