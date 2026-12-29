module

public import Myers.ScalarSmall
public import Myers.LargeRatio

@[expose] public section

/-! Intercept comparison on successive ranks, both parities. -/
namespace Myers.K7
open Finset Rect
variable (o : Bool) (s h : ℕ)

theorem C_eq (i : ℕ) : (C s i : ℚ) = B s i * i / (s+1) := by
  induction i with
  | zero => simp [C]
  | succ i ih =>
    have he : C s (i+1) = C s i + R s i := sum_range_succ _ _
    rw [he,Nat.cast_add,ih,B_succ,Nat.cast_succ]
    change _ + B s i = _
    field_simp
    ring

theorem intercept_lower {i : ℕ} (hi : i ≤ h) (hs : 1 ≤ s) :
    (C s i : ℚ) * w (s+o.toNat) (h-i) ≤ I o s h i := by
  have hm : Monotone (w (s+o.toNat)) := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show s+o.toNat ≠ 0 by omega)
    rw [hk]; exact w_mono k
  suffices C s i * w (s+o.toNat) (h-i) ≤ I o s h i by exact_mod_cast this
  rw [C,I,sum_mul]
  refine sum_le_sum fun p hp => Nat.mul_le_mul_left _ (hm ?_)
  have := mem_range.mp hp
  omega

theorem intercept_step {i : ℕ} (hi : i ≤ h) (hs : 1 ≤ s) :
    (i:ℚ) * I o s h (i+1) ≤ (i+s+1:ℚ) * I o s h i := by
  have he : I o s h (i+1) = I o s h i + R s i * w (s+o.toNat) (h-i) := sum_range_succ _ _
  have hl := intercept_lower o s h hi hs
  rw [C_eq,B,div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at hl
  rw [he,Nat.cast_add,Nat.cast_mul]
  linarith

theorem intercept_ratio (hs : 2 ≤ s) {i m : ℕ} (hi : 1 ≤ i) (him : i ≤ m) (hm : m ≤ h) :
    I o s h m * (B s i)^2 ≤ (I o s h i : ℚ) * (B s m)^2 := by
  induction m,him using Nat.le_induction with
  | base => exact le_rfl
  | succ m hmi ih =>
    specialize ih (by omega)
    have h₁ := intercept_step o s h (show m ≤ h by omega) (by omega)
    have hm' : (1:ℚ) ≤ m := by exact_mod_cast hi.trans hmi
    have hs' : (2:ℚ) ≤ s := by exact_mod_cast hs
    have hk : ((m:ℚ)+1)^2 ≤ m*(m+s+1:ℚ) := by nlinarith
    have hpos : 0 < (m:ℚ) := by linarith
    rw [B_succ,div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
    calc
      _ ≤ I o s h (m+1) * (B s i)^2 * (m*(m+s+1:ℚ)) :=
        mul_le_mul_of_nonneg_left hk (by positivity)
      _ = ((m:ℚ)*I o s h (m+1)) * (B s i)^2 * (m+s+1:ℚ) := by ring
      _ ≤ ((m+s+1:ℚ)*I o s h m) * (B s i)^2 * (m+s+1:ℚ) := by gcongr
      _ = (I o s h m * (B s i)^2) * (m+s+1:ℚ)^2 := by ring
      _ ≤ (I o s h i * (B s m)^2) * (m+s+1:ℚ)^2 := by gcongr
      _ = _ := by ring

end Myers.K7
