module

public import Myers.SparseBase

@[expose] public section

/-! Arithmetic estimates for the normalized slopes. -/
namespace Myers.K7.Spr
variable {s h m : ℕ} (c : Conditions s h m) (o : Bool)

theorem omega_symm (s m : ℕ) : omega₀ s m = omega₀ m s := by
  rw [omega₀,omega₀,add_comm s,mul_comm]

theorem even_id (o s m) : d o s (2*m) m * omega₀ (s+o.toNat) m = 1 := by
  have h1 := Bpos s m
  have h2 := Bpos (s+1) m
  have h3 := Bpos (2*s) (2*m)
  have h4 := Bpos (2*s+1) (2*m)
  cases o
  · change B (2*s) (2*m) / (B s m * B s m) * omega₀ s m = 1
    have := omega₀_pos s m
    rw [omega₀_eq]
    field_simp
  change B (2*s+1) (2*m) / (B s m * B (s+1) m) * omega₀ (s+1) m = 1
  have e := omega₀_eq (s+1) m
  rw [show 2*(s+1)=2*s+1+1 by omega, B_succ_s (2*s+1)] at e
  have e' : B (2*s+1) (2*m) * omega₀ (s+1) m = B s m * B (s+1) m := by
    apply mul_right_cancel₀ (show ((m:ℚ)+s+1)/(s+1) ≠ 0 by positivity)
    calc
      _ = B (s+1) m * B (s+1) m := by rw [e]; push_cast; field_simp; ring
      _ = _ := by rw [B_succ_s s]; ring
  rw [div_mul_eq_mul_div,e',div_self (by positivity)]

theorem omega_small (s m : ℕ) (hs : 16 ≤ s) (hm : 1 ≤ m) :
    omega₀ s m ≤ 17/33 := by
  refine (omega₀_anti s hm).trans ?_
  rw [omega_symm]
  refine (omega₀_anti 1 hs).trans ?_
  rw [omega_symm,show 1=0+1 by rfl,omega₀_step]
  have hz : omega₀ 16 0 = 1 := by
    have : wallis 0 = 1 := by norm_num [wallis,B,R,w_choose]
    simp [omega₀,this,(wallis_pos 16).ne']
  rw [hz]
  norm_num

theorem omega_smaller (s m : ℕ) (hs : 32 ≤ s) (hm : 2 ≤ m) :
    omega₀ s m ≤ 39/100 := by
  refine (omega₀_anti s hm).trans ?_
  rw [omega_symm]
  refine (omega₀_anti 2 hs).trans ?_
  rw [omega_symm,show 2=1+1 by rfl,omega₀_step,omega₀_step 32 0]
  have hz : omega₀ 32 0 = 1 := by
    have : wallis 0 = 1 := by norm_num [wallis,B,R,w_choose]
    simp [omega₀,this,(wallis_pos 32).ne']
  rw [hz]
  norm_num

include c

theorem even_size : 33/17 ≤ d o s (2*m) m := by
  apply le_of_mul_le_mul_right _ (omega₀_pos (s+o.toNat) m)
  rw [even_id]
  linarith [omega_small (s+o.toNat) m (by have := c.hs; omega) c.hm]

theorem even_size' (hm : 2 ≤ m) : 100/39 ≤ d o s (2*m) m := by
  apply le_of_mul_le_mul_right _ (omega₀_pos (s+o.toNat) m)
  rw [even_id]
  linarith [omega_smaller (s+o.toNat) m (by have := c.big; omega) hm]

omit c in
theorem odd_id (hh : h=2*m+1) :
    d o s h m = d o s (2*m) m * (2*(s:ℚ)+2*m+o.toNat+1)/(2*m+1) := by
  rw [hh,d,d,B_succ]
  push_cast
  ring

theorem odd_size (hh : h=2*m+1) : 22 ≤ d o s h m := by
  rw [odd_id o hh,le_div_iff₀ (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (even_size c o) (by positivity))
  have h1 : (1:ℚ) ≤ m := by exact_mod_cast c.hm
  have h2 : 16*(m:ℚ) ≤ s := by exact_mod_cast c.big
  linarith [Nat.cast_nonneg (α := ℚ) o.toNat]

theorem odd_l (hh : h=2*m+1) : l o s h m ≤ 41/100 * d o s h m := by
  rw [odd_id o hh,l,show h-m=m+1 by omega,B_succ]
  have hv := Vpos o s m
  change V o s m * _ / _ / V o s m ≤ _
  rw [show V o s m * ((m:ℚ)+↑(s+o.toNat)+1) / (m+1) / V o s m =
      ((m:ℚ)+↑(s+o.toNat)+1) / (m+1) by field_simp]
  push_cast
  rw [← mul_div_assoc,← mul_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : (1:ℚ) ≤ m := by exact_mod_cast c.hm
  have h2 : (29:ℚ) ≤ s := by exact_mod_cast c.hs
  have h3 : (o.toNat:ℚ) ≤ 1 := by cases o <;> norm_num
  have e : ((m:ℚ)+(s+o.toNat)+1) ≤ 32/61 * (2*s+2*m+o.toNat+1) := by
    linarith [Nat.cast_nonneg (α := ℚ) o.toNat]
  have ex : 32/61 * (2*(m:ℚ)+1) ≤ 41/100 * d o s (2*m) m * (m+1) := by
    rcases eq_or_lt_of_le c.hm with he|he
    · have : (m:ℚ)=1 := by exact_mod_cast he.symm
      have t := even_size c o
      rw [this]
      linarith
    · have := mul_le_mul_of_nonneg_right (even_size' c o he) (show 0 ≤ (m:ℚ)+1 by positivity)
      linarith
  linarith only [mul_le_mul_of_nonneg_right e (show 0 ≤ 2*(m:ℚ)+1 by positivity),
    mul_le_mul_of_nonneg_right ex (show 0 ≤ 2*(s:ℚ)+2*m+o.toNat+1 by positivity)]

omit c in
theorem even_l (hh : h=2*m) : l o s h m = 1 := by
  rw [l,show h-m=m by omega,div_self (Vpos o s m).ne']

end Myers.K7.Spr
