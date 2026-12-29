module

public import Myers.Average
public import Myers.Window

@[expose] public section

open Finset
namespace Myers.Three
variable {n : ℕ} (π : Equiv.Perm (Fin n)) (q : ℕ) (Y : Finset (Fin n)) (x y : Fin n → ℕ)

theorem cross_bound (i j : ℕ) :
    ∑ v ∈ region Y x y i j, deg (Blue π) (region Y x y i j) v ≤
    ∑ v ∈ Y, ∑ u ∈ Y with Blue π u v, if i < x u ∧ j < y v then 1 else 0 := by
  rw [region, sum_filter]
  apply sum_le_sum
  intro v hv
  split
  next h =>
    rw [← card_filter]
    apply card_le_card
    intro u hu
    obtain ⟨hu,hr⟩ := mem_filter.mp hu
    obtain ⟨hu,hx,_⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hu,hr⟩,hx,h.2⟩
  next => exact Nat.zero_le _

theorem cross_total :
    ∑ i ∈ range q, ∑ j ∈ range (q-i),
      ∑ v ∈ region Y x y i j, deg (Blue π) (region Y x y i j) v ≤
    ∑ v ∈ Y, ∑ u ∈ Y with Blue π u v, x u * y v := by
  refine le_trans (sum_le_sum (s := range q) (fun i _ =>
    sum_le_sum (s := range (q-i)) (fun j _ => cross_bound π Y x y i j))) ?_
  simp_rw [sum_comm (s := range (q-_)) (t := Y)]
  rw [sum_comm]
  apply sum_le_sum
  intro v hv
  simp_rw [sum_comm (s := range (q-_)) (t := Y.filter (fun u => Blue π u v))]
  rw [sum_comm]
  apply sum_le_sum
  intro u hu
  have aux (k z : ℕ) : (∑ i ∈ range k, if i < z then 1 else 0) ≤ z := by
    rw [← card_filter]
    exact (card_le_card (show {i ∈ range k | i < z} ⊆ range z from
      fun _ h => mem_range.mpr (mem_filter.mp h).2)).trans_eq (card_range _)
  calc
    _ ≤ ∑ i ∈ range q, (if i < x u then 1 else 0) * y v := by
      refine sum_le_sum fun i _ => ?_
      by_cases h : i < x u
      · simpa [h] using aux (q-i) (y v)
      · simp [h]
    _ ≤ _ := by rw [← sum_mul]; exact Nat.mul_le_mul_right _ (aux _ _)

theorem vertex_total :
    #Y*q.choose 3 ≤
      (∑ v ∈ Y, ((q-x v).choose 3 + (q-y v).choose 3)) +
      ∑ i ∈ range q, ∑ j ∈ range (q-i), (q-2-i-j)*#(region Y x y i j) := by
  have h := sum_le_sum (s := Y) fun v _ => box_bound q (x v) (y v)
  rw [sum_add_distrib, sum_const, smul_eq_mul, sum_comm (s := Y) (t := range q)] at h
  refine h.trans (Nat.add_le_add_left ?_ _)
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  rw [region, mul_comm, ← smul_eq_mul, ← sum_const, sum_filter]

theorem middle_bound :
    #Y*q.choose 3 ≤
      (∑ v ∈ Y, ((q-x v).choose 3 + (q-y v).choose 3)) +
      (∑ v ∈ Y, ∑ u ∈ Y with Blue π u v, x u * y v) +
      3*(q+1).choose 4 + #(free (Blue π) 4 Y) := by
  have h := averaged π q Y x y
  simp only [score, sum_sub_distrib] at h
  have he := cross_total π q Y x y
  have hv := vertex_total q Y x y
  zify at he hv ⊢
  linarith
end Myers.Three
