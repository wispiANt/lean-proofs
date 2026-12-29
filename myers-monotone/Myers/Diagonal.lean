module

public import Myers.Initial

@[expose] public section

open Finset
namespace Myers.Three

theorem diagonal {M : Type*} [AddCommMonoid M] (f : ℕ → ℕ → M) (q : ℕ) :
    ∑ m ∈ range q, ∑ i ∈ range (m+1), f i (m-i) =
    ∑ i ∈ range q, ∑ j ∈ range (q-i), f i j := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [sum_range_succ, ih, sum_range_succ (fun i => ∑ j ∈ range (q+1-i), f i j),
      sum_range_succ (fun i => f i (q-i)), ← add_assoc, ← sum_add_distrib]
    congr 1
    · refine sum_congr rfl fun i hi => ?_
      rw [show q+1-i = q-i+1 by have := mem_range.mp hi; omega, sum_range_succ]
    · simp

theorem staircase (q x j : ℕ) (hj : 0 < j) :
    (∑ i ∈ range x, (q-1-i).choose j) + (q-x).choose (j+1) = q.choose (j+1) := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [sum_range_succ, add_assoc, ← ih]
    congr 1
    rw [show q-1-x = q-(x+1) by omega, ← Nat.choose_succ_succ']
    by_cases h : x < q
    · rw [show q-(x+1)+1 = q-x by omega]
    rw [show q-(x+1) = 0 by omega, show q-x = 0 by omega,
      Nat.choose_eq_zero_of_lt (show 0+1 < j+1 by omega), Nat.choose_eq_zero_of_lt (by omega)]

theorem stair2 (q x : ℕ) : (∑ i ∈ range x, (q-1-i)) + (q-x).choose 2 = q.choose 2 := by
  simpa using staircase q x 1 (by decide)

theorem tent (q d : ℕ) :
    ∑ m ∈ range q, (m+1)*(q-2-m-d) = (q-d).choose 3 := by
  have h := diagonal (fun i j => q-2-i-j-d) q
  have h1 (m i : ℕ) (hi : i ∈ range (m+1)) : q-2-i-(m-i)-d = q-2-m-d := by
    have := mem_range.mp hi; omega
  have h2 (i : ℕ) : ∑ j ∈ range (q-i), (q-2-i-j-d) = (q-d-1-i).choose 2 := by
    have he := stair2 (q-d-1-i) (q-i)
    rw [show q-d-1-i-(q-i) = 0 by omega, Nat.choose_eq_zero_of_lt (by decide), add_zero] at he
    rw [← he]
    exact sum_congr rfl fun _ _ => by omega
  have he := staircase (q-d) q 2 (by decide)
  rw [show q-d-q = 0 by omega, Nat.choose_eq_zero_of_lt (by decide), add_zero] at he
  simpa only [sum_congr rfl (h1 _), sum_const, card_range, smul_eq_mul, h2, he] using h
end Myers.Three
