module

public import Joined.FiniteHistoryAverage

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowRanks

/-- Pairing with a test of the history permits replacement by the
conditional drift. This is the conditional pairing used with the rank
passing indicator. -/
theorem finite_history_pairing {Ω H : Type*} [Fintype Ω] [Fintype H]
    (w f : Ω → ℝ) (h : Ω → H) (hw : ∀ x, 0 ≤ w x) (g : H → ℝ) :
    (∑ x, w x*g (h x)*f x) = ∑ x, w x*g (h x)*finiteHistoryAverage w f h x := by
  classical
  have hOp (F : Ω → ℝ) : (∑ x, w x*g (h x)*F x) =
      ∑ y : H, g y*(∑ x, if h x = y then w x*F x else 0) := by
    calc
      _ = ∑ x, ∑ y : H, if h x = y then g y*(w x*F x) else 0 := by
        apply sum_congr rfl
        intro x _
        rw [sum_eq_single (h x)]
        · simp; ring
        · intro y _ hy
          simp [Ne.symm hy]
        · simp
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro y _
        rw [mul_sum]
        exact sum_congr rfl fun x _ => by split_ifs <;> ring
  rw [hOp,hOp]
  apply sum_congr rfl
  intro y _
  exact congrArg (fun z : ℝ => g y*z) (finite_history_average_integral w f h hw (· = y)).symm

/-- A bounded predictable rank test times a step increment is
controlled by the average magnitude of the conditional drift. -/
theorem finite_history_bounded_correlation {Ω H : Type*} [Fintype Ω] [Fintype H]
    (w f : Ω → ℝ) (h : Ω → H) (hw : ∀ x, 0 ≤ w x) (g : H → ℝ)
    (hg : ∀ x, |g x| ≤ 1) :
    |∑ x, w x*g (h x)*f x| ≤ ∑ x, w x*|finiteHistoryAverage w f h x| := by
  rw [finite_history_pairing w f h hw g]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  rw [abs_mul,abs_mul,abs_of_nonneg (hw x)]
  nlinarith only [mul_nonneg (mul_nonneg (hw x) (sub_nonneg.mpr (hg (h x))))
    (abs_nonneg (finiteHistoryAverage w f h x))]

end WindowRanks
