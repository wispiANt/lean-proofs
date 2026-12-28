module

public import Joined.TrialRankTails
public import Joined.TrialSplitDiagonal

@[expose] public section

open Finset
open scoped BigOperators

namespace Window.Pairs

/-- Summing the one-step costs retains the two support factors. -/
theorem trial_mixed_rank_budget (I J Z : Finset ℤ)
    (hZ : ∀ i ∈ I, ∀ j ∈ J, i + j ∈ Z)
    (hZ' : ∀ i ∈ I, ∀ j ∈ J, i + j - 1 ∈ Z)
    (W : ℤ → ℤ → ℤ → ℝ) (earlier : ℤ → ℤ → ℝ)
    (S A K C₀ C₁ : ℝ) (hS : 1 ≤ S) (hA : 1 ≤ A) (hK : 0 < K)
    (h₀ : 0 ≤ C₀) (h₁ : 0 ≤ C₁) (q u : ℤ → ℝ)
    (hq : ∀ i ∈ I, 0 ≤ q i ∧ q i ≤ 1) (hu : ∀ j ∈ J, 0 ≤ u j ∧ u j ≤ 1)
    (hqM : ∀ i ∈ I, q i ^ 4 * (i.natAbs : ℝ) ^ 16 ≤ A ^ 4 * S ^ 16)
    (huM : ∀ j ∈ J, u j ^ 4 * (j.natAbs : ℝ) ^ 16 ≤ A ^ 4 * S ^ 16)
    (hstep : ∀ i ∈ I, ∀ j ∈ J, |earlier i j - W (i+j-1) i j| ≤
      C₀ / K * (q i ^ 2 * u j ^ 2) + C₁ / K * (q i * u j)) :
    |(∑ z ∈ Z, ∑ i ∈ I.filter (fun i => z-i ∈ J), W z i (z-i)) -
      (∑ z ∈ Z, ∑ i ∈ I.filter (fun i => z-i+1 ∈ J), earlier i (z-i+1)) -
      (∑ i ∈ I, ∑ j ∈ J, (W (i+j) i j - W (i+j-1) i j))| ≤
      (C₀+C₁) * (64*A)^2 * S^2 / K := by
  have hq' : (∑ i ∈ I, q i) ≤ 64*A*S := by
    simpa using trial_rank_tail_sum I S A q hS hA hq hqM 0 (by decide)
  have hu' : (∑ j ∈ J, u j) ≤ 64*A*S := by
    simpa using trial_rank_tail_sum J S A u hS hA hu huM 0 (by decide)
  have sq_le {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) : x ^ 2 ≤ x := by nlinarith
  have he (i) (hi : i ∈ I) (j) (hj : j ∈ J) : |earlier i j - W (i+j-1) i j| ≤
      ((C₀+C₁)/K) * (q i * u j) := by
    rw [add_div, add_mul]
    refine (hstep i hi j hj).trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) le_rfl)
    exact mul_le_mul (sq_le (hq i hi).1 (hq i hi).2) (sq_le (hu j hj).1 (hu j hj).2)
      (sq_nonneg _) (hq i hi).1
  refine (trial_split_mixed_comparison I J Z hZ hZ' W earlier
    (fun i j => ((C₀+C₁)/K) * (q i * u j)) he).trans ?_
  simp only [← mul_sum, ← sum_mul]
  have hprod := mul_le_mul hq' hu' (sum_nonneg fun j hj => (hu j hj).1)
    (by linarith [mul_nonneg (show 0 ≤ 64*A by linarith) (show 0 ≤ S by linarith)])
  exact (mul_le_mul_of_nonneg_left hprod (show 0 ≤ (C₀+C₁)/K by positivity)).trans_eq
    (by ring)

end Window.Pairs
