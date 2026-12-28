module

public import Joined.RoundingStoppedMartingale

@[expose] public section

open Finset
open scoped BigOperators

namespace WindowRanks

open Classical in
/-- A martingale increment with zero weighted sum on each history fiber
has zero weighted product with every function of that history. -/
theorem finite_increment_predictable_orthogonal {Ω H : Type*} [Fintype Ω] [Fintype H]
    (w d : Ω → ℝ) (history : Ω → H) (test : H → ℝ)
    (hMean : ∀ y, (∑ x ∈ univ.filter (fun x => history x = y), w x*d x) = 0) :
    (∑ x, w x*test (history x)*d x) = 0 := by
  classical
  calc
    _ = ∑ x, ∑ y : H, if history x = y then test y*(w x*d x) else 0 := by
      apply sum_congr rfl
      intro x _
      rw [sum_eq_single (history x)]
      · simp; ring
      · intro y _ hy
        simp [Ne.symm hy]
      · simp
    _ = ∑ y : H, test y*(∑ x ∈ univ.filter (fun x => history x = y), w x*d x) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro y _
      rw [← sum_filter, mul_sum]
    _ = 0 := by simp [hMean]

open Classical in
/-- Orthogonal increments stopped at a first hit satisfy the finite
squared maximal bound. On a history at step n, the stopped value
multiplied by the indicator that the process has already stopped is
known, so the predictable product with the next increment vanishes. -/
theorem finite_stopped_process_square_tail {Ω H : Type*} [Fintype Ω] [Fintype H]
    (N : ℕ) (w : Ω → ℝ) (M : ℕ → Ω → ℝ) (τ : Ω → ℕ)
    (history : ℕ → Ω → H) (test : ℕ → H → ℝ) (E : Ω → Prop)
    (a : ℝ) (ha : 0 < a) (hw : ∀ x, 0 ≤ w x) (hτ : ∀ x, τ x ≤ N)
    (hHit : ∀ x, E x → a ≤ |M (τ x) x|)
    (hPred : ∀ n < N, ∀ x,
      (if τ x ≤ n then M (τ x) x else 0) = test n (history n x))
    (hMean : ∀ n < N, ∀ y,
      (∑ x ∈ univ.filter (fun x => history n x = y), w x*(M (n+1) x-M n x)) = 0) :
    (∑ x, if E x then w x else 0) ≤ (∑ x, w x*(M N x)^2)/a^2 := by
  classical
  apply rounding_stopped_square_tail w (fun x => M (τ x) x) (M N) E a ha hw hHit
  have hTail (x : Ω) :
      M N x - M (τ x) x = ∑ n ∈ range N, if τ x ≤ n then M (n+1) x-M n x else 0 := by
    have hGen (k : ℕ) : k ≤ N →
        M k x - M (min (τ x) k) x =
          ∑ n ∈ range k, if τ x ≤ n then M (n+1) x-M n x else 0 := by
      induction k with
      | zero => simp
      | succ k ih =>
        intro hk
        rw [sum_range_succ,← ih (by omega)]
        split_ifs with h
        · rw [min_eq_left h,min_eq_left (by omega : τ x ≤ k+1)]
          ring
        · rw [min_eq_right (by omega : k ≤ τ x),min_eq_right (by omega : k+1 ≤ τ x)]
          ring
    simpa only [min_eq_left (hτ x)] using hGen N le_rfl
  simp_rw [hTail,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro n hn
  have hn' := mem_range.mp hn
  calc
    _ = ∑ x, w x*test n (history n x)*(M (n+1) x-M n x) := by
      apply sum_congr rfl
      intro x _
      rw [← hPred n hn' x]
      split_ifs <;> ring
    _ = 0 := finite_increment_predictable_orthogonal w _ (history n) (test n) (hMean n hn')

end WindowRanks
