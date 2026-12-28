module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Joined.FiniteHistoryAverage

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowRanks

/-- The conditional average of a finite signed sum is the sum of its
conditional averages, including on zero-weight history fibers. -/
theorem finite_history_average_sum {Ω H I : Type*} [Fintype Ω]
    (w : Ω → ℝ) (h : Ω → H) (S : Finset I) (F : I → Ω → ℝ) (o : Ω) :
    finiteHistoryAverage w (fun x => ∑ j ∈ S, F j x) h o =
      ∑ j ∈ S, finiteHistoryAverage w (F j) h o := by
  classical
  unfold finiteHistoryAverage
  simp only [mul_sum,sum_div]
  congr 1
  exact sum_comm

theorem finite_history_average_sub {Ω H : Type*} [Fintype Ω]
    (w F G : Ω → ℝ) (h : Ω → H) (o : Ω) :
    finiteHistoryAverage w (fun x => F x-G x) h o =
      finiteHistoryAverage w F h o-finiteHistoryAverage w G h o := by
  classical
  unfold finiteHistoryAverage
  simp only [mul_sub,sum_sub_distrib,sub_div]

/-- The mean absolute conditional drift of a sum is no greater than
the sum of its individual drift bounds. -/
theorem finite_history_average_sum_abs {Ω H I : Type*} [Fintype Ω]
    (w : Ω → ℝ) (h : Ω → H) (S : Finset I) (F : I → Ω → ℝ) (B : I → ℝ)
    (hB : ∀ j ∈ S, (𝔼 o : Ω, |finiteHistoryAverage w (F j) h o|) ≤ B j) :
    (𝔼 o : Ω, |finiteHistoryAverage w (fun x => ∑ j ∈ S, F j x) h o|) ≤ ∑ j ∈ S, B j := by
  simp only [finite_history_average_sum]
  refine (expect_le_expect (fun o _ => abs_sum_le_sum_abs _ _)).trans ?_
  rw [expect_sum_comm]
  exact sum_le_sum hB

end WindowRanks
