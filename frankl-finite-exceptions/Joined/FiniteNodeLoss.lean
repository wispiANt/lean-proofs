module

public import Joined.Tree

@[expose] public section

open Finset
open scoped NNReal BigOperators
namespace Window.Pairs
set_option maxHeartbeats 1200000

theorem finite_node_loss {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (G S J : Ω → ℤ)
    (l u : ℤ) (hJ : ∀ x, J x ∈ Icc l u) (hS : ∀ x, S x ∈ Icc l u) :
    (∑ x, w x*((G x:ℝ)-↑(min (S x) (J x)))) =
      (∑ x, w x*((G x:ℝ)-S x)) +
      ∑ i ∈ Ioc l u, ∑ x, if J x < i ∧ i ≤ S x then w x else 0 := by
  rw [sum_comm (s := Ioc l u),← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  have hi : Ioc (J x) (S x) ⊆ Ioc l u :=
    Ioc_subset_Ioc (mem_Icc.mp (hJ x)).1 (mem_Icc.mp (hS x)).2
  have he := congrArg (Int.cast : ℤ → ℝ) (cap_loss_split (G x) (S x) (J x))
  rw [node_loss_count _ _ _ hi] at he
  simp only [Int.cast_sub,Int.cast_add,Int.cast_sum,Int.cast_ite,Int.cast_one,Int.cast_zero] at he
  rw [he,mul_add,mul_sum]
  simp only [mul_ite,mul_one,mul_zero]

end Window.Pairs
