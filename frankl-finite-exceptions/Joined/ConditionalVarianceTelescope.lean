module

public import Joined.FiniteHistoryAverage
public import Joined.FiniteMartingaleBudget

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowRanks

open Classical in
/-- A finite conditional average removes exactly the squared norm
of its orthogonal residual. -/
theorem finite_conditional_variance_difference {Ω H : Type*} [Fintype Ω] [Fintype H]
    (w f : Ω → ℝ) (h : Ω → H) (hw : ∀ x, 0 ≤ w x) :
    let A := finiteHistoryAverage w f h
    (∑ x, w x*(f x-A x)^2) = (∑ x, w x*(f x)^2)-(∑ x, w x*(A x)^2) := by
  classical
  intro A
  let d (x : Ω) := f x-A x
  let a (z : H) := if hZ : ∃ x, h x = z then A (Classical.choose hZ) else 0
  have hA (x : Ω) : A x = a (h x) := by
    have hy : ∃ y, h y = h x := ⟨x,rfl⟩
    unfold a
    rw [dif_pos hy]
    exact finite_history_average_eq_of_hist_eq w f h (Classical.choose_spec hy).symm
  have hMean (z : H) : (∑ x ∈ univ.filter (fun x => h x = z), w x*d x) = 0 := by
    have H := finite_history_average_integral w f h hw (fun y => y = z)
    rw [← sum_filter,← sum_filter] at H
    dsimp only [d,A]
    simp only [mul_sub,sum_sub_distrib,H,sub_self]
  have hOrth := finite_increment_predictable_orthogonal w d h a hMean
  change (∑ x, w x*a (h x)*(f x-A x)) = 0 at hOrth
  simp only [← hA] at hOrth
  have hEq (x : Ω) : w x*(f x-A x)^2 =
      w x*(f x)^2-w x*(A x)^2-2*(w x*A x*(f x-A x)) := by ring
  simp only [hEq,sum_sub_distrib,← mul_sum,hOrth,mul_zero,sub_zero]

/-- A consistent sequence of conditional averages has a telescoping
terminal squared difference. -/
theorem finite_conditional_variance_telescope {Ω H : Type*} [Fintype Ω] [Fintype H]
    (N : ℕ) (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x)
    (F : ℕ → Ω → ℝ) (h : ℕ → Ω → H)
    (hTerminal : ∀ x, F 0 x = finiteHistoryAverage w (F N) (h 0) x)
    (hStep : ∀ i < N, ∀ x, F i x = finiteHistoryAverage w (F (i+1)) (h i) x) :
    (∑ x, w x*(F N x-F 0 x)^2) =
      ∑ i ∈ range N, ∑ x, w x*(F (i+1) x-F i x)^2 := by
  let A (i : ℕ) := ∑ x, w x*(F i x)^2
  have hEnd : (∑ x, w x*(F N x-F 0 x)^2) = A N-A 0 := by
    simp only [A,hTerminal]
    exact finite_conditional_variance_difference w (F N) (h 0) hw
  have hDiff (i : ℕ) (hi : i < N) : (∑ x, w x*(F (i+1) x-F i x)^2) = A (i+1)-A i := by
    simp only [A,hStep i hi]
    exact finite_conditional_variance_difference w (F (i+1)) (h i) hw
  rw [hEnd,sum_congr rfl (fun i hi => hDiff i (mem_range.mp hi))]
  have hSum (n : ℕ) : (∑ i ∈ range n, (A (i+1)-A i)) = A n-A 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ,ih]; ring
  exact (hSum N).symm

end WindowRanks
