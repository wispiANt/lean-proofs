module

public import Mathlib.Algebra.Order.Floor.Semiring
public import Joined.RoundingMomentTailSum

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowRanks

/-- A quadratic envelope outside scale S is enough to sum all
rank norms. The bound is uniform in the cutoff clip. -/
theorem rounding_quadratic_tail_sum (S C : ℝ) (hS : 1 ≤ S) (hC : 0 ≤ C)
    (N : ℕ) (a : ℕ → ℝ) (ha : ∀ j, a j ∈ Set.Icc 0 1)
    (hTail : ∀ j : ℕ, S ≤ j → a j ≤ C*(S/(j : ℝ))^2) :
    (∑ j ∈ range N, a j) ≤ 2*(1+2*C)*S := by
  classical
  let B := ⌈S⌉₊
  have hB : S ≤ (B : ℝ) := Nat.le_ceil S
  have hB₁ : 1 ≤ B := by exact_mod_cast hS.trans hB
  have hB' : 0 < (B : ℝ) := zero_lt_one.trans_le (hS.trans hB)
  have hBS : (B : ℝ) ≤ 2*S := by
    have H := Nat.ceil_lt_add_one (show 0 ≤ S by linarith)
    dsimp [B]
    linarith only [H,hS]
  have hN : N ≤ B*2^N := by
    have hN₁ : N ≤ 2^N := Nat.lt_two_pow_self.le
    exact hN₁.trans (by simpa only [one_mul] using Nat.mul_le_mul_right (2^N) hB₁)
  refine (sum_le_sum_of_subset_of_nonneg (range_mono hN) (fun j _ _ => (ha j).1)).trans ?_
  have H := rounding_dyadic_tail_sum B N a C (1/4) hC (by norm_num)
    (fun j _ => (ha j).2) (fun d _ j hj => ?_)
  · refine H.trans ?_
    norm_num only at *
    calc
      _ = (B : ℝ)*(1+2*C) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hBS (by positivity)).trans_eq (by ring)
  · have hJ : ((B : ℝ)*(2 : ℝ)^d) ≤ j := by exact_mod_cast (mem_Ico.mp hj).1
    have hJ₀ : 0 < (j : ℝ) := (mul_pos hB' (by positivity)).trans_le hJ
    have hStem : (B : ℝ) ≤ j := by
      exact (le_mul_of_one_le_right hB'.le (one_le_pow₀ (by norm_num))).trans hJ
    have hD : S/(j : ℝ) ≤ 1/(2 : ℝ)^d := by
      apply (div_le_div_iff₀ hJ₀ (by positivity)).mpr
      exact (mul_le_mul_of_nonneg_right hB (by positivity)).trans (by simpa only [one_mul] using hJ)
    refine (hTail j (hB.trans hStem)).trans (mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ (by positivity) hD 2).trans_eq ?_) hC)
    rw [div_pow,one_pow,← pow_mul,pow_mul']
    rw [← one_div_pow]
    norm_num

end WindowRanks
