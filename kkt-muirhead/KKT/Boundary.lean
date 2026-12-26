module

public import KKT.Base

@[expose] public section

/-!
# Zero inputs

After removing a zero, normalize each remaining factor by P (m+1) x.
The two normalized columns have combined m-th powers at most one,
strictly below one for positive x. Apply AM–GM to each column.
-/
namespace KKT
open Finset

lemma posP {m : ℕ} (hm : 0 < m) {x : ℝ} (hx : 0 ≤ x) : 0 < P m x := by
  exact sum_pos' (fun i _ => pow_nonneg hx i) ⟨0, mem_range.mpr hm, by simp⟩

lemma shiftP (m : ℕ) (x : ℝ) : P (m+1) x = x * P m x + 1 := by
  simp only [P, sum_range_succ', pow_zero, mul_sum, pow_succ']

private lemma binom {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (k : ℕ) :
    a^(k+2) + ((k:ℝ)+2)*t*a^(k+1) < (a+t)^(k+2) := by
  induction k with
  | zero => norm_num; nlinarith
  | succ k ih =>
    have h := mul_lt_mul_of_pos_right ih (show 0 < a+t by positivity)
    rw [pow_succ (a+t) (k+2), Nat.cast_succ, pow_succ a (k+2), pow_succ a (k+1)]
    rw [pow_succ a (k+1)] at h
    linarith only [h, show 0 < ((k:ℝ)+2)*t^2*a^(k+1) by positivity]

private lemma scalar (m : ℕ) (hm : 2 ≤ m) (x : ℝ) (hx : 0 < x) :
    (P m x)^m + (x * P m x)^m < (P (m+1) x)^m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k+2 := ⟨m-2, by omega⟩
  have hp := posP (show 0 < k+2 by omega) hx.le
  rcases le_total x 1 with h|h
  · have hb : P (k+2) x ≤ (k:ℝ)+2 := by
      simpa [P] using sum_le_sum (s := range (k+2)) (fun i _ => pow_le_one₀ hx.le h (n := i))
    rw [show P (k+2+1) x = P (k+2) x + x^(k+2) from sum_range_succ _ _, mul_pow]
    refine lt_of_le_of_lt (add_le_add_right ?_ _) (binom hp (pow_pos hx _) k)
    rw [pow_succ (P (k+2) x) (k+1)]
    exact (show _ ≤ _ from by
      convert mul_le_mul_of_nonneg_right hb (show 0 ≤ x^(k+2) * P (k+2) x^(k+1) by positivity) using 1 <;> ring)
  · have hb : P (k+2) x ≤ ((k:ℝ)+2)*x^(k+1) := by
      simpa [P] using sum_le_sum (s := range (k+2)) (fun i hi =>
        pow_le_pow_right₀ h (show i ≤ k+1 from Nat.le_of_lt_succ (mem_range.mp hi)))
    rw [shiftP (k+2), add_comm]
    refine lt_of_le_of_lt (add_le_add_right ?_ _) (binom (mul_pos hx hp) one_pos k)
    rw [pow_succ (P (k+2) x) (k+1), mul_pow]
    convert mul_le_mul_of_nonneg_right hb (pow_nonneg hp.le (k+1)) using 1 <;> ring

private lemma am {ι : Type} (t : Finset ι) (m : ℕ) (hm : 2 ≤ m) (ht : t.card = m)
    (z : ι → ℝ) (hz : ∀ i, 0 ≤ z i) :
    (∏ i ∈ t, z i) ≤ (∑ i ∈ t, (z i)^m) / (m:ℝ) := by
  have h := Real.geom_mean_le_arith_mean t (fun _ => 1) (fun i => z i ^ m)
    (by simp) (by simp [ht]; omega) (fun i _ => pow_nonneg (hz i) _)
  simpa only [Real.rpow_one, one_mul, sum_const, nsmul_eq_mul, mul_one, ht, prod_pow,
    Real.pow_rpow_inv_natCast (prod_nonneg (fun i _ => hz i)) (show m ≠ 0 by omega)] using h

theorem boundary {ι : Type} (t : Finset ι) (m : ℕ) (hm : 2 ≤ m) (ht : t.card = m)
    (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (hne : ∃ i ∈ t, 0 < x i) :
    (1 + ∏ i ∈ t, x i) * (∏ i ∈ t, P m (x i)) < ∏ i ∈ t, P (m+1) (x i) := by
  let z i := P m (x i) / P (m+1) (x i)
  have hp i := posP (Nat.succ_pos m) (hx i)
  have hz i : 0 ≤ z i := div_nonneg (posP (by omega : 0 < m) (hx i)).le (hp i).le
  have aux (i : ι) (hi : 0 < x i) : z i ^ m + (x i * z i) ^ m < 1 := by
    unfold z
    rw [← mul_div_assoc, div_pow, div_pow, ← add_div, div_lt_one (pow_pos (hp i) _)]
    exact scalar m hm _ hi
  have hs : (∑ i ∈ t, (z i ^ m + (x i * z i) ^ m)) < ∑ _i ∈ t, (1:ℝ) := by
    apply sum_lt_sum
    · intro i _
      rcases (hx i).eq_or_lt with hi|hi
      · have h0 (n : ℕ) (hn : 0 < n) : P n 0 = 1 := by
          cases n with
          | zero => omega
          | succ n => simp [shiftP]
        simp [z, ← hi, h0 m (by omega), h0 _ (Nat.succ_pos m), show m ≠ 0 by omega]
      exact (aux i hi).le
    obtain ⟨i, hi, hpos⟩ := hne
    exact ⟨i, hi, aux i hpos⟩
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, ht] at hs
  have h := add_le_add (am t m hm ht z hz)
    (am t m hm ht (fun i => x i * z i) (fun i => mul_nonneg (hx i) (hz i)))
  rw [← add_div, prod_mul_distrib, ← one_add_mul] at h
  have h' := lt_of_le_of_lt h ((div_lt_one (by positivity : (0:ℝ) < m)).mpr hs)
  unfold z at h'
  rw [prod_div_distrib, ← mul_div_assoc, div_lt_one (prod_pos (fun i _ => hp i))] at h'
  exact h'
end KKT
