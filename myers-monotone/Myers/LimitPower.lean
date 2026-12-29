module

public import Myers.LimitRatio

@[expose] public section

namespace Myers.K7.Limit
variable {s h i l : ℕ} {o : Bool}

theorem ratio_lower (hs : 2 ≤ s) (hs' : s ≤ 28) (hh : cutoff o s - s ≤ h)
    (_hl : 6 ≤ l) (hi : i+l=h)
    (he : root3 s*N o s h ≤ 2*i+s+1) :
    ratio s (start s) ≤ ((i:ℚ)+s)/(l+s:ℚ) := by
  obtain ⟨_,_,hr,hr',_⟩ := checks s hs hs'
  have hle := (show (start s:ℚ) ≤ (h:ℚ)+s by exact_mod_cast start_le o s h hh).trans (N_le o s h)
  have hs₂ : (2:ℚ) ≤ s := by exact_mod_cast hs
  have hm : ratio s (start s) ≤ ratio s (N o s h) := by
    simpa [ratio,sub_sub_cancel] using moving_ratio hs₂ (show (0:ℚ) ≤ 1 by norm_num)
      (show 0 < 2-root3 s by linarith) (by linarith) (by positivity) hle
  apply hm.trans
  unfold ratio
  have h0 : 0 ≤ N o s h := le_trans (by positivity) hle
  have hd : 0 < (2-root3 s)*N o s h+s := by
    linarith [mul_nonneg (show 0 ≤ 2-root3 s by linarith) h0]
  have hden : 2*((l:ℚ)+s) ≤ (2-root3 s)*N o s h+s := by
    have hn : 2*((h:ℚ)+s)+1 ≤ 2*N o s h := by
      unfold N; linarith [Nat.cast_nonneg (α:=ℚ) o.toNat]
    linarith [show (i:ℚ)+l=h by exact_mod_cast hi]
  rw [div_le_div_iff₀ hd (by linarith)]
  linarith only [mul_le_mul_of_nonneg_right he (show 0 ≤ (l:ℚ)+s by positivity),
    mul_le_mul_of_nonneg_left hden (show 0 ≤ (i:ℚ)+s by positivity)]

theorem l3_numeric (hs : 2 ≤ s) (hs' : s ≤ 28) (hh : cutoff o s - s ≤ h)
    (hl : 1 ≤ l) (hi : i+l=h)
    (he : root3 s*N o s h ≤ 2*i+s+1) :
    l ≤ i ∧ 5*(s+2:ℚ)*(l+1) ≤ 2*s*l*(((i:ℚ)+s)/(l+s:ℚ))^(s-1) := by
  obtain ⟨h64,_,_,_,_,hone,hlarge,hsmall⟩ := checks s hs hs'
  have hs₂ : (2:ℚ) ≤ s := by exact_mod_cast hs
  by_cases h6 : 6 ≤ l
  · have hr := ratio_lower hs hs' hh h6 hi he
    have hl' : (6:ℚ) ≤ l := by exact_mod_cast h6
    have hx := hone.trans hr
    rw [le_div_iff₀ (by linarith)] at hx
    constructor
    · exact_mod_cast (show (l:ℚ) ≤ i by linarith)
    have hp := pow_le_pow_left₀ (by linarith) hr (s-1)
    linarith only [mul_le_mul_of_nonneg_left hlarge (Nat.cast_nonneg (α:=ℚ) l),
      mul_le_mul_of_nonneg_left hp (show 0 ≤ (s:ℚ)*l by positivity),
      mul_le_mul_of_nonneg_left hl' (show 0 ≤ (s:ℚ) + 2 by positivity)]
  have hn := start_le o s h hh
  have ht : (5:ℚ) ≤ start s := by exact_mod_cast (show 5 ≤ start s by omega)
  have h₁ : (1:ℚ) ≤ l := by exact_mod_cast hl
  have h₂ : (l:ℚ) ≤ 5 := by exact_mod_cast (show l ≤ 5 by omega)
  have h₃ : (start s:ℚ) ≤ (i:ℚ)+l+s := by exact_mod_cast (show start s ≤ i+l+s by omega)
  have hr : ((start s:ℚ)-5)/(s+5:ℚ) ≤ ((i:ℚ)+s)/(l+s:ℚ) :=
    div_le_div₀ (by linarith) (by linarith) (by linarith) (by linarith)
  have hp := pow_le_pow_left₀ (div_nonneg (by linarith) (by positivity)) hr (s-1)
  refine ⟨by omega,?_⟩
  linarith only [mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg (α:=ℚ) l),
    mul_le_mul_of_nonneg_left hp (show 0 ≤ (s:ℚ)*l by positivity),
    mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (s+2:ℚ) by positivity)]
end Myers.K7.Limit
