module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Joined.FiniteStoppedProcess

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowRanks

open Classical in
/-- Conditional zero drift and an energy bound on the increments control
the terminal square moment on every deterministic horizon. This also
applies to increments cut off on a predictable event. -/
theorem finite_martingale_horizon_square {Ω H : Type*} [Fintype Ω] [Fintype H]
    (N : ℕ) (w : Ω → ℝ) (M : ℕ → Ω → ℝ) (h : ℕ → Ω → H)
    (current : ℕ → H → ℝ) (η : ℝ) (hη : 0 ≤ η)
    (hZero : ∀ x, M 0 x = 0)
    (hAdapted : ∀ n < N, ∀ x, M n x = current n (h n x))
    (hMean : ∀ n < N, ∀ y,
      (∑ x ∈ univ.filter (fun x => h n x = y), w x*(M (n+1) x-M n x)) = 0)
    (hSecond : ∀ n < N, (∑ x, w x*(M (n+1) x-M n x)^2) ≤ η) :
    ∀ n ≤ N, (∑ x, w x*(M n x)^2) ≤ (n : ℝ)*η := by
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
    rw [hEq,hOrth,mul_zero,add_zero]
    have h := add_le_add (ih hn.le) (hSecond n hn)
    push_cast
    linarith only [h]

open Classical in
/-- With a first-hit square estimate on each dyadic horizon, the growing
threshold (2^jeta^{1/4}) has a total failure probability of at most
(4sqrt{eta}), uniformly in the number of horizons. -/
theorem finite_martingale_dyadic_horizon {Ω : Type*} [Fintype Ω]
    (w : Ω → ℝ) (E : ℕ → Ω → Prop) (η : ℝ) (hη : 0 < η)
    (J : ℕ) (hw : ∀ x, 0 ≤ w x)
    (hHit : ∀ j < J, (∑ x, if E j x then w x else 0) ≤
      ((2 : ℝ)^(j+1)*η)/((2 : ℝ)^j*η^(1/4 : ℝ))^2) :
    (∑ x, if ∃ j < J, E j x then w x else 0) ≤ 4*Real.sqrt η := by
  classical
  have hPow : (η^(1/4 : ℝ))^2 = Real.sqrt η := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hη.le,Real.sqrt_eq_rpow]
    congr 1
    norm_num
  have hInv (j : ℕ) : ((2 : ℝ)^(j+1)*η)/((2 : ℝ)^j*η^(1/4 : ℝ))^2 =
      2*Real.sqrt η*(1/2 : ℝ)^j := by
    rw [mul_pow,hPow,pow_succ,div_pow,one_pow]
    have hPos : 0 < Real.sqrt η := Real.sqrt_pos_of_pos hη
    have hS := Real.sq_sqrt hη.le
    field_simp [hPos.ne']
    <;> nlinarith only [hS]
  have H := rounding_dyadic_failure_bound w E η 2 hη.le (by norm_num) J hw
    (fun j hj => (hHit j hj).trans_eq (hInv j))
  convert H using 1 <;> ring

end WindowRanks
