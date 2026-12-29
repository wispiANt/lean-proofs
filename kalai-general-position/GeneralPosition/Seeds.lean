module

public import GeneralPosition.Amplify

@[expose] public section

namespace Cascade.Far
noncomputable section
variable {c D : ℕ}

theorem growth_block {c : ℕ} (_hc : 24 ≤ c) :
    65536*(c:ℝ) ≤ growth c ^ 400 := by
  have h : (16:ℝ) ≤ 1.03^100 := by norm_num
  have hh := pow_le_pow_left₀ (by norm_num) h 4
  rw [← pow_mul] at hh
  unfold growth
  rw [mul_pow,root_pow]
  exact mul_le_mul_of_nonneg_right (by norm_num at hh ⊢; exact hh) (Nat.cast_nonneg _)

theorem raw_growth (hc : 24 ≤ c) (hd : D ≤ 10^36*c^8) :
    (D:ℝ) ≤ (1/200)*growth c^(2^12-1 : ℕ) := by
  have he := growth_one hc
  have h1 : (1:ℝ) ≤ c := by exact_mod_cast (show 1 ≤ c by omega)
  have hh := pow_le_pow_left₀ (by positivity) (growth_block hc) 10
  rw [← pow_mul,mul_pow] at hh
  have hD : (D:ℝ) ≤ 10^36*(c:ℝ)^8 := by exact_mod_cast hd
  have hm := pow_le_pow_right₀ he (by decide : (400*10:ℕ) ≤ 2^12-1)
  have hu := pow_le_pow_right₀ h1 (by decide : (8:ℕ) ≤ 10)
  apply le_trans _ (mul_le_mul_of_nonneg_left (hh.trans hm) (by norm_num : (0:ℝ) ≤ 1/200))
  linarith only [hD,hu,pow_nonneg (Nat.cast_nonneg (α := ℝ) c) 8]

theorem tau_lower (hc : 24 ≤ c) : 1 ≤ (c:ℝ)^2*tau c := by
  have hh : (24:ℝ) ≤ c := by exact_mod_cast hc
  have hd : 0 < (c:ℝ)-7 := by linarith
  have he := growth_one hc
  unfold growth at he
  unfold tau
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left he (sq_nonneg (c:ℝ))]

theorem tree_growth (hc : 24 ≤ c) (D : ℕ) :
    (D:ℝ) ≤ ((c:ℝ)*(tau c*D)/16384)*growth c^(2^10-1 : ℕ) := by
  have hm := (growth_block hc).trans (pow_le_pow_right₀ (growth_one hc)
    (by decide : (400:ℕ) ≤ 2^10-1))
  have ht : 0 ≤ tau c := by unfold tau;have := root_nn c; positivity
  have h := mul_le_mul_of_nonneg_left hm (show 0 ≤ (c:ℝ)*(tau c*D) by positivity)
  rw [div_mul_eq_mul_div]
  apply le_trans _ (div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 16384))
  linarith only [mul_le_mul_of_nonneg_right (tau_lower hc) (Nat.cast_nonneg (α := ℝ) D),
    Nat.cast_nonneg (α := ℝ) D]

end
end Cascade.Far
