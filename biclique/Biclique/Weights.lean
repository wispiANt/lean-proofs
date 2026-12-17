module
public import Biclique.Layout
@[expose] public section
namespace Biclique
open Finset
open scoped Classical

theorem rounded_weight {s k b W f w : ℕ} (hs : 1 ≤ s)
    (large : 1000*s*s*(W+1) ≤ k) (rows : k/s ≤ b) (wp : 0 < W)
    (freq : f * (b/W) ≤ w) :
    1000*s*k*f ≤ 1000*s*s*w*W + k*f := by
  have a := Nat.mod_lt k hs
  have c := Nat.mod_lt b wp
  have loss : k ≤ s*(b/W)*W+s*(W+1) := by
    have z := Nat.div_add_mod b W
    have e : b ≤ b/W*W+W := by rw [mul_comm]; omega
    linarith only [Nat.mul_le_mul_left s (rows.trans e),Nat.div_add_mod k s,a]
  linarith only [Nat.mul_le_mul_left (1000*s*f) loss,Nat.mul_le_mul_right f large,
    Nat.mul_le_mul_right (1000*s*s*W) freq]

theorem weight_hot {s k W f w : ℕ} (_hs : 1 ≤ s) (wp : 0 < W)
    (le : f ≤ W) (weight : 1000*s*k*f ≤ 1000*s*s*w*W+k*f)
    (hi : 1000*s*W < 1000*s*f + W) : 500*s*k ≤ 500*s*s*w+k := by
  apply Nat.le_of_mul_le_mul_right _ wp
  linarith only [weight,Nat.mul_le_mul_left k hi.le,Nat.mul_le_mul_left k le]

theorem weight_cold {r s k W f w : ℕ} (hs : 1 ≤ s) (wp : 0 < W)
    (weight : 1000*s*k*f ≤ 1000*s*s*w*W+k*f)
    (lo : 5*r*s*w < k) : 4*r*f < W := by
  by_contra! h
  have h1 : 900*s*k*f ≤ 1000*s*s*w*W := by
    linarith only [weight,Nat.mul_le_mul_right (k*f) hs,Nat.zero_le (k*f)]
  linarith only [Nat.mul_le_mul_left (4*r) h1,
    Nat.mul_le_mul_left (900*s*k) h,Nat.mul_lt_mul_of_pos_left lo (Nat.mul_pos hs wp),
    Nat.zero_le (s*k*W)]

theorem weight_total {B : Type} {s k W : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k)
    (x : Finset B) (f w : B → ℕ) (le : ∑ v ∈ x, w v ≤ 2*k)
    (weight : ∀ v ∈ x, 1000*s*k*f v ≤ 1000*s*s*w v*W+k*f v) :
    ∑ v ∈ x, f v ≤ 3*s*W := by
  have e := sum_le_sum weight
  simp only [sum_add_distrib,← sum_mul,← mul_sum] at e
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hs hk)
  linarith only [e,Nat.mul_le_mul_left (1000*s*s*W) le,
    Nat.mul_le_mul_right (k*∑ v ∈ x, f v) hs,Nat.zero_le (s*s*k*W)]
end Biclique
