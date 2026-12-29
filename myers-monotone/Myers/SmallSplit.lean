module

public import Myers.SmallRows

@[expose] public section

open Finset Myers.Retain
namespace Myers.Small

theorem sum_inc (q k j : ℕ) (hj : 0 < j) :
    ∑ t ∈ range q, (t-k).choose j = (q-k).choose (j+1) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [sum_range_succ,ih]
    by_cases h : k ≤ q
    · rw [show q+1-k=q-k+1 by omega, Nat.choose_succ_succ', add_comm]
    · rw [show q+1-k=0 by omega, show q-k=0 by omega]
      simp [Nat.choose_eq_zero_of_lt hj]

theorem sum_dec (q n j : ℕ) (hj : 0 < j) :
    ∑ i ∈ range n, (q-i).choose j ≤ (q+1).choose (j+1) := by
  induction n generalizing q with
  | zero => simp
  | succ n ih =>
    cases q with
    | zero => simp [Nat.choose_eq_zero_of_lt hj]
    | succ q =>
      rw [sum_range_succ',Nat.sub_zero,Nat.choose_succ_succ' (q+1) j]
      simp only [Nat.succ_sub_succ_eq_sub]
      simpa [add_comm] using Nat.add_le_add_left (ih q) ((q+1).choose j)

theorem choose_split (a t : ℕ) :
    t.choose 2 = (t-a).choose 2 + ∑ i ∈ range a, (t-1-i) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [ih,sum_range_succ]
    by_cases h : a < t
    · rw [show t-a = (t-(a+1))+1 by omega, Nat.choose_succ_succ',Nat.choose_one_right,
        show 1+1=(2:ℕ) by rfl,show t-1-a = t-(a+1) by omega]
      omega
    · rw [show t-a = 0 by omega, show t-(a+1)=0 by omega, show t-1-a=0 by omega,add_zero]

theorem split_cost (q a : ℕ) (o : ℕ → ℕ) :
    phi q (∑ i ∈ range a, o i) ≤
      (q-a).choose 3 + ∑ i ∈ range a, (q-1-i-o i).choose 2 := by
  have le (t : ℕ) :
      t.choose 2 - (∑ i ∈ range a, o i) ≤
        (t-a).choose 2 + ∑ i ∈ range a, (t-(1+i+o i)).choose 1 := by
    apply Nat.sub_le_iff_le_add.mpr
    rw [choose_split a t,add_assoc,← sum_add_distrib]
    exact Nat.add_le_add_left (sum_le_sum fun i _ => by rw [Nat.choose_one_right]; omega) _
  refine (sum_le_sum (s := range q) (fun t _ => le t)).trans_eq ?_
  rw [sum_add_distrib,sum_comm (s := range q) (t := range a),sum_inc q a 2 (by decide)]
  refine congrArg _ (sum_congr rfl fun i _ => ?_)
  rw [sum_inc _ _ 1 (by decide),show q-(1+i+o i)=q-1-i-o i by omega]

theorem increase (x y N u : ℕ) (h : x ≤ y) (hN : N ≤ x)
    (hu : 0 < N → x+u ≤ y) : x.choose 2 + N*u ≤ y.choose 2 := by
  by_cases h0 : 0 < N
  · refine le_trans ?_ (Nat.choose_le_choose 2 (hu h0))
    clear h hu
    induction u with
    | zero => simp
    | succ u ih =>
      rw [← add_assoc, Nat.choose_succ_succ' (x+u) 1, Nat.choose_one_right,
        show 1+1=(2:ℕ) by rfl,Nat.mul_succ]
      omega
  · simpa [show N=0 by omega] using Nat.choose_le_choose 2 h

theorem split_charge (q a b : ℕ) (o u : ℕ → ℕ)
    (ho : ∀ i < a, o i + i + 1 ≤ a) (hu : ∀ i, u i ≤ b) :
    phi (q-b) (∑ i ∈ range a, o i) + (q-(a+b)) * (∑ i ∈ range a, u i) ≤
    g q (a+b) + ∑ i ∈ range a, (q-1-i-(o i+(b-u i))).choose 2 := by
  have e := split_cost (q-b) a o
  rw [show q-b-a=q-(a+b) by omega] at e
  refine (Nat.add_le_add_right e _).trans ?_
  rw [add_assoc, mul_sum, ← sum_add_distrib]
  refine Nat.add_le_add_left (sum_le_sum fun i hi => ?_) _
  have := ho i (mem_range.mp hi)
  have := hu i
  apply increase <;> omega

end Myers.Small
