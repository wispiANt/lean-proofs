module

public import Myers.LargeTail
public import Myers.ScalarIntercept

@[expose] public section

namespace Myers.K7.Limit
open Finset Rect

theorem w_ratio (s i l : ℕ) (hi : l ≤ i) :
    (((i:ℚ)+s+1)/(l+s+1:ℚ))^s * w (s+1) (l+1) ≤ w (s+1) (i+1) := by
  change _ * B s (l+1) ≤ B s (i+1)
  induction s with
  | zero => simp [B,R,w_choose]
  | succ s ih =>
    rw [Nat.cast_succ,pow_succ,B_succ_s,B_succ_s,Nat.cast_succ,Nat.cast_succ]
    have hi' : (l:ℚ) ≤ i := by exact_mod_cast hi
    have he : ((i:ℚ)+(s+1:ℚ)+1)/(l+(s+1:ℚ)+1) ≤ ((i:ℚ)+s+1)/(l+s+1:ℚ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hk := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he s)
      (Bpos s (l+1)).le).trans ih
    have eq : ((i:ℚ)+(s+1:ℚ)+1)/(l+(s+1:ℚ)+1)*((l:ℚ)+1+s+1) = (i:ℚ)+1+s+1 := by
      field_simp; ring
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith only [mul_le_mul_of_nonneg_right hk (show 0 ≤ (i:ℚ)+1+s+1 by positivity),
      congrArg (fun z : ℚ => (((i:ℚ)+(s+1:ℚ)+1)/(l+(s+1:ℚ)+1))^s * B s (l+1) * z) eq]

theorem w_shift (s l : ℕ) :
    (w s (l+1) : ℚ) * ((l:ℚ)+1) = (s:ℚ)*B s l := by
  have he := B_succ s l
  rw [eq_div_iff (by positivity)] at he
  unfold B at *
  rw [R_sub,Nat.cast_add] at he
  linarith

theorem excess_lower (o : Bool) (s h i l : ℕ) (hs : 1 ≤ s) (hi : i+l=h) :
    (w s (i+1) : ℚ) * (B (s+o.toNat) l * l / (s+o.toNat+1:ℚ)) ≤ excess o s h l := by
  rw [← Nat.cast_add,← C_eq,excess,C,Nat.cast_sum,Nat.cast_sum,mul_sum]
  apply sum_le_sum
  intro j hj
  have hj := mem_range.mp hj
  have hm : Monotone (w s) := by
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
    exact w_mono _
  rw [Nat.cast_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hm (by omega))) (by positivity)
end Myers.K7.Limit
