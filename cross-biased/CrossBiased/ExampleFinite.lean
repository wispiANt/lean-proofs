module

public import CrossBiased.Main

@[expose] public section

open Finset
namespace CrossBiased

def core (m : ℕ) : Point (m+2) := univ.filter fun i => i.val < m

theorem core_card (m : ℕ) : (core m).card = m := by
  let e : Fin m ↪ Fin (m+2) := Fin.castLEEmb (by omega)
  have h : core m = univ.map e := by
    ext i
    simp only [core, mem_filter, mem_univ, true_and, mem_map]
    constructor
    · intro hi
      exact ⟨⟨i.val,hi⟩,Fin.ext rfl⟩
    · rintro ⟨a,_,rfl⟩
      exact a.isLt
  rw [h, card_map, card_univ, Fintype.card_fin]

/-- The boundary construction of Bulgakov, Kozachinskiy and Vyalyi
with the core threshold generalized to arbitrary t. -/
theorem witness_cross (m t : ℕ) (ht : 1 ≤ t) (hp : m % 2 = (t-1) % 2) :
    Cross t (witness m t) := by
  intro x hx y hy
  let S := core m
  have hs : S.card = m := core_card m
  change x ∈ univ.filter (fun x : Point (m+2) =>
    (m+(t-1))/2 < (x ∩ S).card ∨ ((m+(t-1))/2 = (x ∩ S).card ∧ 1 ≤ (x \ S).card)) at hx
  change y ∈ univ.filter (fun y : Point (m+2) =>
    (m+(t-1))/2 < (y ∩ S).card ∨ ((m+(t-1))/2 = (y ∩ S).card ∧ 2 ≤ (y \ S).card)) at hy
  simp only [mem_filter, mem_univ, true_and] at hx hy
  have h₁ := card_union_add_card_inter (x ∩ S) (y ∩ S)
  have h₂ := card_le_card (show (x ∩ S) ∪ (y ∩ S) ⊆ S from
    union_subset inter_subset_right inter_subset_right)
  have h₃ := card_le_card (show (x ∩ S) ∩ (y ∩ S) ⊆ x ∩ y by
    intro a ha
    simp only [mem_inter] at *
    tauto)
  have h₄ := card_union_add_card_inter x y
  have h₅ := card_le_univ (x ∪ y)
  rw [Fintype.card_fin] at h₅
  have h₆ := card_sdiff_add_card_inter x S
  have h₇ := card_sdiff_add_card_inter y S
  omega

namespace Certificate

def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => total f k + f k

def weight (n a b k : ℕ) := a^k * (b-a)^(n-k)

def boundary (a b c : ℕ) :=
  total (fun k => choose 21 k * total (fun j => choose 2 j *
    if 11 < k ∨ (11 = k ∧ c ≤ j) then weight 23 a b (k+j) else 0) 3) 22

def tail (a b m i : ℕ) :=
  total (fun k => if m ≤ i+k then choose m k * weight m a b k else 0) (m+1) *
    b^(23-m)

def challenger := boundary 14 29 1 * boundary 4999999 10000000 2

def rival (i j : ℕ) :=
  tail 14 29 (2+i+j) i * tail 4999999 10000000 (2+i+j) j

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem comparison :
    allBelow (fun i => allBelow (fun j => decide (rival i j < challenger)) (22-i)) 22 = true := by
  decide +kernel

theorem total_eq (f : ℕ → ℕ) (n : ℕ) :
    (total f n : ℝ) = ∑ k ∈ range n, (f k : ℝ) := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, Nat.cast_add, ih, sum_range_succ]

theorem scale (a b n k : ℕ) (ha : a ≤ b) (hb : 0 < b) (hk : k ≤ n) :
    atom n (a / (b : ℝ)) k * (b : ℝ)^n = (weight n a b k : ℝ) := by
  have h : (b : ℝ) ≠ 0 := by positivity
  unfold atom weight
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub ha,
    one_sub_div h, div_pow, div_pow, div_mul_div_comm,
    ← pow_add, Nat.add_sub_of_le hk, div_mul_cancel₀ _ (pow_ne_zero _ h)]

theorem boundary_eq (a b c : ℕ) (ha : a ≤ b) (hb : 0 < b) :
    mu (a / (b : ℝ)) (countRow (core 21) (fun k j => 11 < k ∨ (11 = k ∧ c ≤ j))) *
      (b : ℝ)^23 = (boundary a b c : ℝ) := by
  rw [count_mu, card_compl, Fintype.card_fin, core_card, boundary, total_eq, sum_mul]
  apply sum_congr rfl
  intro k hk
  have h : k ≤ 21 := by simp at hk; omega
  rw [Nat.cast_mul, choose, ← Nat.choose_eq_factorial_div_factorial h, mul_assoc,
    total_eq, sum_mul]
  congr 1
  apply sum_congr rfl
  intro j hj
  have hj' : j ≤ 2 := by simp at hj; omega
  rw [Nat.cast_mul, choose, ← Nat.choose_eq_factorial_div_factorial hj', mul_assoc]
  split <;> simp [scale a b 23 (k+j) ha hb (by omega)]

theorem tail_eq (a b m i : ℕ) (ha : a ≤ b) (hb : 0 < b) (hm : m ≤ 23) :
    H m (a / (b : ℝ)) i * (b : ℝ)^23 = (tail a b m i : ℝ) := by
  rw [tail, Nat.cast_mul, Nat.cast_pow, total_eq, show (b : ℝ)^23 =
    (b : ℝ)^m * (b : ℝ)^(23-m) by rw [← pow_add, Nat.add_sub_of_le hm],
    ← mul_assoc, H, sum_mul]
  congr 1
  apply sum_congr rfl
  intro k hk
  have h : k ≤ m := by simp at hk; omega
  simp only [show ((m : ℤ) - k ≤ i) = (m ≤ i+k) by exact propext (by omega)]
  split
  · rw [mul_assoc, scale a b m k ha hb h, Nat.cast_mul, choose,
      ← Nat.choose_eq_factorial_div_factorial h]
  · simp

theorem beats (i j : ℕ) (h : 2+i+j ≤ 23) :
    bp 2 (14/29) (1/2-1/10^7) i j <
      score (14/29) (1/2-1/10^7) (witness 21 2) := by
  have hrow := checked comparison (show i < 22 by omega)
  have hcell := checked hrow (show j < 22-i by omega)
  have hc : rival i j < challenger := of_decide_eq_true hcell
  have h' : (rival i j : ℝ) < (challenger : ℝ) := Nat.cast_lt.mpr hc
  rw [rival, challenger, Nat.cast_mul, Nat.cast_mul,
    ← tail_eq 14 29 _ _ (by decide) (by decide) h,
    ← tail_eq 4999999 10000000 _ _ (by decide) (by decide) h,
    ← boundary_eq 14 29 1 (by decide) (by decide),
    ← boundary_eq 4999999 10000000 2 (by decide) (by decide),
    mul_mul_mul_comm, mul_mul_mul_comm (mu _ _) _ (mu _ _) _] at h'
  have h'' := lt_of_mul_lt_mul_right h' (by positivity)
  rw [show (1/2-1/10^7 : ℝ) = 4999999/10000000 by norm_num]
  simp only [Nat.cast_ofNat] at h''
  exact h''

end Certificate

theorem finite_example : FiniteExample := by
  unfold FiniteExample
  dsimp only
  have hc := witness_cross 21 2 (by decide) (by decide)
  obtain ⟨b,hb⟩ := blocks_max (show 2 ≤ 23 by decide) (14/29) (1/2-1/10^7)
  obtain ⟨w,hw⟩ := products_max 23 2 (14/29) (1/2-1/10^7)
  refine ⟨hc,b,w,hb,hw,?_,hw.2 ⟨_,hc,rfl⟩⟩
  obtain ⟨i,j,h,rfl⟩ := hb.1
  exact Certificate.beats i j h

end CrossBiased
