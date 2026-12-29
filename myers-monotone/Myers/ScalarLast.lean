module

public import Myers.ScalarTail

@[expose] public section

namespace Myers.K7
open Rect Finset
variable (o : Bool) (s h : ℕ)

theorem last_step {x : ℚ} (hx : (R s (h-1) : ℚ) ≤ x) (hm : x < R s h) :
    Step s h x h := by
  refine ⟨by omega,fun p hp => ?_,fun p hp hp' => ?_⟩
  · exact le_trans (by exact_mod_cast R_mono s (show p ≤ h-1 by omega)) hx
  · rwa [show p = h by omega]

theorem last_T {x : ℚ} (hx : (R s (h-1) : ℚ) ≤ x) (hx' : 0 ≤ x) : T s h x ≤ 1 := by
  obtain ⟨i,hi⟩ := step_exists s h x
  rw [(formula false s h).T_step x i hx' hi]
  split
  next he =>
    have hi' : h ≤ i := le_of_not_gt fun hn =>
      (hi.2.2 (h-1) (by omega) (by omega)).not_ge hx
    simp [Nat.sub_eq_zero_of_le hi',R,w_choose]
  · norm_num

theorem f_last {x : ℚ} (hx : (R s (h-1) : ℚ) ≤ x) (hm : x < R s h) :
    f o s h x = R s h - x := by
  have hw (m : ℕ) : w m 0 = 1 := by
    cases m with
    | zero => rfl
    | succ m => simp [w_choose]
  rw [f,U_step o s h (last_step s h hx hm),I,sum_range_succ]
  simp only [Q,le_refl,↓reduceIte,Nat.sub_self,R,hw,mul_one,Nat.cast_add,Nat.cast_one,I]
  ring

theorem last_diag {b : ℕ} (hb : 1 ≤ b) (hl : R s (h-1) ≤ b) (_hm : b < R s h)
    (hc : slope o s h (b-1) ≤ f o s h b) : Good o s h b b := by
  have hb' : (1:ℚ) ≤ b := by exact_mod_cast hb
  have hs := A_sat o s h (by norm_num : (0:ℚ) ≤ 1) (by positivity : (0:ℚ) ≤ b)
    (last_T s h (by exact_mod_cast hl) (by positivity))
  have ht := (props o s h).U_tan (b-1) b (by linarith) (by positivity)
  refine ⟨b-1,by linarith,by linarith,by linarith,?_⟩
  rw [F,show (b:ℚ)-(b-1)=1 by ring,hs]
  have hn := f_nonneg o s h ((b:ℚ)+b)
  unfold f at hc hn ⊢
  linarith

theorem diag_equal {b : ℕ} (hs : 1 ≤ s) (hh : 1 ≤ h) (hb : 1 ≤ b)
    (hl : b = R s (h-1)) (hm : b < R s h) (hc : R (s+o.toNat) 1 ≤ w s h) :
    Good o s h b b := by
  apply last_diag o s h hb hl.ge hm
  rw [f_last o s h (by exact_mod_cast hl.ge) (by exact_mod_cast hm)]
  obtain ⟨i,hi⟩ := step_exists s h (b-1)
  have hi' : i ≤ h-1 := by
    by_contra! he
    have hx := hi.2.1 (h-1) he
    rw [← hl] at hx
    linarith
  have hi'' : h-1 ≤ i := by
    by_contra! he
    have hx : (R s i : ℚ) < b := by
      rw [hl]
      apply Nat.cast_lt.mpr
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show s ≠ 0 by omega)
      apply lt_of_lt_of_le _ (R_mono _ (show i+1 ≤ h-1 by omega))
      rw [R_sub,w_choose]
      exact Nat.lt_add_of_pos_right (Nat.choose_pos (by omega))
    have ht := hi.2.2 i le_rfl (by omega)
    have hn : R s i < b := by exact_mod_cast hx
    have hk : (R s i : ℚ)+1 ≤ b := by exact_mod_cast hn
    linarith
  rw [slope_step o s h hi,Q,ite_eq_left (by omega),show h-i=1 by omega]
  have he : R s h = b + w s h := by
    rw [hl]
    simpa [Nat.sub_add_cancel hh] using R_sub s (h-1)
  rw [he,Nat.cast_add]
  linarith [show (R (s+o.toNat) 1 : ℚ) ≤ w s h by exact_mod_cast hc]

theorem diag_above {b : ℕ} (hb : 1 ≤ b)
    (hl : R s (h-1) < b) (hm : b < R s h) : Good o s h b b := by
  apply last_diag o s h hb hl.le hm
  have he : (R s (h-1) : ℚ)+1 ≤ b := by exact_mod_cast Nat.succ_le_of_lt hl
  have he' : (b : ℚ)+1 ≤ R s h := by exact_mod_cast Nat.succ_le_of_lt hm
  rw [f_last o s h (by linarith) (by linarith),
    slope_step o s h (last_step s h (by linarith : (R s (h-1) : ℚ) ≤ b-1) (by linarith))]
  simp [Q,R,w_choose] at *
  linarith

theorem win_last {u b : ℕ} (hb : 1 ≤ b) (hl : R s (h-1) ≤ b) (hm : u+b ≤ R s h)
    (hc : R (s+o.toNat) 1 ≤ w s h) (hs : 1 ≤ s) (hh : 1 ≤ h) :
    Good o s h ((u:ℚ)+b) b := by
  have hb' : (1:ℚ) ≤ b := by exact_mod_cast hb
  by_cases hu : u = 0
  · subst u
    rw [Nat.cast_zero,zero_add]
    by_cases he : b = R s h
    · subst b
      have ht : T s h (R s h) = 0 := by
        rw [(formula o s h).T_step _ _ (by positivity) (top_step s h),ite_eq_right (by omega)]
      simpa using win_zero o s h (u:=0) le_rfl (by positivity : (0:ℚ) ≤ R s h) (.inr ht.le)
    rcases hl.eq_or_lt with he'|he'
    · exact diag_equal o s h hs hh hb he'.symm (by omega) hc
    · exact diag_above o s h hb he' (by omega)
  apply win_zero o s h (by positivity) (by positivity)
  exact .inr ((last_T s h (by exact_mod_cast hl) (by positivity)).trans
    (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hu))

end Myers.K7
