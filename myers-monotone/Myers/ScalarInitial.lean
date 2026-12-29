module

public import Myers.ScalarLast

@[expose] public section

namespace Myers.K7
open Rect Finset
variable (o : Bool) (s : ℕ)

theorem full_square (h : ℕ) : Good o s h (R s h) (R s h) := by
  have ht : T s h (R s h) = 0 := by
    rw [(formula o s h).T_step _ _ (by positivity) (top_step s h),ite_eq_right (by omega)]
  simpa using win_zero o s h (u:=0) le_rfl (by positivity : (0:ℚ) ≤ R s h) (.inr ht.le)

theorem scalar_zero : Scalar (F o s 0) := by
  apply scalar
  intro a b hb hba ha
  have hm : R s 0 = 1 := by simp [R,w_choose]
  rw [show a = R s 0 by omega,show b = R s 0 by omega]
  exact full_square o s 0

theorem scalar_unit (hs : 2 ≤ s) (hs' : o = true → 3 ≤ s) :
    Good o s 1 1 1 := by
  have hr : R s 0 = 1 := by simp [R,w_choose]
  have hr' : R s 1 = s+1 := by simp [R,w_choose,add_comm]
  have hel : (2:ℚ) ≤ R s 1 := by exact_mod_cast (show 2 ≤ R s 1 by omega)
  have hu (x : ℚ) (hx : 1 ≤ x) (hx' : x ≤ 2) :
      U o s 1 x = (s : ℚ) + x + o.toNat := by
    have he : x < R s 1 := by
      have hh : (3:ℚ) ≤ R s 1 := by exact_mod_cast (show 3 ≤ R s 1 by omega)
      linarith
    have hx0 : (R s (1-1) : ℚ) ≤ x := by simpa [hr] using hx
    rw [U_step o s 1 (last_step s 1 hx0 he)]
    have hw : w (s+o.toNat) 1 = s+o.toNat := by
      obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show s+o.toNat ≠ 0 by omega)
      rw [hk,w_choose,add_comm 1,Nat.choose_succ_self_right]
    simp [I,Q,hw,R,w_choose]
    ring
  have hz : Z o s 1 1 1 = 1 + (o.toNat : ℚ) := by
    cases o <;> simp [Z,Zo,Ze,sum_range_succ,dl,hr,min_eq_left
      (show (1:ℚ) ≤ R s 1 by linarith)]
  refine ⟨0,le_rfl,by norm_num,by norm_num,?_⟩
  rw [F,sub_zero,A,(props o s 1).U_zero,hu 1 le_rfl (by norm_num),
    hu (1+1) (by norm_num) (by norm_num),hz]
  cases o
  · simp; linarith [show (2:ℚ) ≤ s by exact_mod_cast hs]
  · simp; linarith [show (3:ℚ) ≤ s by exact_mod_cast hs' rfl]

theorem scalar_one (hs : 2 ≤ s) (hs' : o = true → 3 ≤ s) : Scalar (F o s 1) := by
  apply scalar
  intro a b hb hba hm
  have hl : R s (1-1) < 2 := by simp [R,w_choose]
  rcases hba.eq_or_lt with he|he
  · subst a
    by_cases ht : b = R s 1
    · rw [ht]; exact full_square o s 1
    by_cases h1 : b = 1
    · subst b; simpa using scalar_unit o s hs hs'
    exact diag_above o s 1 hb (by omega) (by omega)
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le' hba
  rw [hu,Nat.cast_add]
  apply win_zero o s 1 (by positivity) (by positivity)
  have h1 : (R s (1-1) : ℚ) ≤ b := by exact_mod_cast (show R s (1-1) ≤ b by omega)
  exact .inr ((last_T s 1 h1 (by positivity)).trans
    (by exact_mod_cast (show 1 ≤ u by omega)))

end Myers.K7
