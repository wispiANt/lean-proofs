module

public import Joined.FiniteHistoryAverage
public import Joined.FiniteMartingaleHorizon

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowRanks

open Classical in
/-- A predictable martingale can use a different square budget at
each time. The total budget is their finite sum. -/
theorem finite_martingale_varying_square {Ω H : Type*} [Fintype Ω] [Fintype H]
    (N : ℕ) (w : Ω → ℝ) (M : ℕ → Ω → ℝ) (h : ℕ → Ω → H)
    (current : ℕ → H → ℝ) (η : ℕ → ℝ)
    (hZero : ∀ x, M 0 x = 0)
    (hAdapted : ∀ n < N, ∀ x, M n x = current n (h n x))
    (hMean : ∀ n < N, ∀ y,
      (∑ x ∈ univ.filter (fun x => h n x = y), w x*(M (n+1) x-M n x)) = 0)
    (hSecond : ∀ n < N, (∑ x, w x*(M (n+1) x-M n x)^2) ≤ η n) :
    ∀ n ≤ N, (∑ x, w x*(M n x)^2) ≤ ∑ j ∈ range n, η j := by
  intro n
  induction n with
  | zero => simp [hZero]
  | succ n ih =>
    intro hnN
    have hn : n < N := by omega
    have hOrth : (∑ x, w x*M n x*(M (n+1) x-M n x)) = 0 := by
      have H := finite_increment_predictable_orthogonal w
        (fun x => M (n+1) x-M n x) (h n) (current n) (hMean n hn)
      exact (sum_congr rfl (fun x _ => congrArg
        (fun z => w x*z*(M (n+1) x-M n x)) (hAdapted n hn x))).trans H
    have hEq : (∑ x, w x*(M (n+1) x)^2) =
        (∑ x, w x*(M n x)^2)+2*(∑ x, w x*M n x*(M (n+1) x-M n x))+
          (∑ x, w x*(M (n+1) x-M n x)^2) := by
      simp only [mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    rw [hEq,hOrth,mul_zero,add_zero,sum_range_succ]
    exact add_le_add (ih hn.le) (hSecond n hn)

open Classical in
/-- An interval of at most n steps after a random stop has total
weighted activation at most n, even in the original time indexing. -/
theorem stopped_interval_activation {Ω : Type*} [Fintype Ω]
    (N n : ℕ) (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x)
    (τ : Ω → ℕ) (E : ℕ → Ω → Prop) :
    (∑ i ∈ range N, ∑ x, if (τ x ≤ i ∧ i < τ x+n) ∧ E i x then w x else 0) ≤
      (n : ℝ)*∑ x, w x := by
  classical
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro x _
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have hS : (range N).filter (fun i => (τ x ≤ i ∧ i < τ x+n) ∧ E i x) ⊆ Ico (τ x) (τ x+n) :=
    fun i hi => mem_Ico.mpr (mem_filter.mp hi).2.1
  have hCard : ((range N).filter (fun i => (τ x ≤ i ∧ i < τ x+n) ∧ E i x)).card ≤ n := by
    simpa only [Nat.card_Ico, Nat.add_sub_cancel_left] using card_le_card hS
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hCard) (hw x)

end WindowRanks
