module

public import Myers.ScalarLast
public import Myers.ScalarOrigin

@[expose] public section

namespace Myers.K7
open Rect
variable (o : Bool) (s h : ℕ)

theorem tail_bound {j : ℕ} (ht : Rect.Tail o s h j) {x : ℚ}
    (hx : (R s (j-1) : ℚ) ≤ x) (hm : x < R s (h-1)) :
    5*T s h x*slope o s h x ≤ 2*f o s h x := by
  obtain ⟨i,hi⟩ := step_exists s h x
  have hj := ht.1
  have hle := ht.2.1
  have hij : j ≤ i := le_of_not_gt fun he =>
    (hi.2.2 (j-1) (by omega) (by omega)).not_ge hx
  have hih : i < h := lt_of_not_ge fun he => hm.not_ge (hi.2.1 (h-1) (by omega))
  have hiR := (hi.2.2 i le_rfl hih.le).le
  have hx0 : 0 ≤ x := le_trans (by positivity) hx
  rw [(formula o s h).T_step x i hx0 hi,ite_eq_left hih.le,
    slope_step o s h hi,f,U_step o s h hi]
  have hd : 5*(R s (h-i):ℚ)*Q o s h i + 2*(I o s h i + (R s i:ℚ)*Q o s h i)
      ≤ 2*(I o s h (h+1):ℚ) := by exact_mod_cast ht.2.2.2 i hij hih
  linarith [mul_le_mul_of_nonneg_right hiR (Nat.cast_nonneg (α:=ℚ) (Q o s h i))]

theorem tail_win {j : ℕ} (hs : 1 ≤ s) (ht : Rect.Tail o s h j)
    {u b : ℕ} (hb : 1 ≤ b) (hm : u+b ≤ R s h)
    (he : R s (j-1) ≤ u ∨ (R s (j-1) : ℚ)+T s h (R s (j-1)) ≤ b ∨
      T s h b ≤ u ∨ T s h u ≤ b) : Good o s h ((u:ℚ)+b) b := by
  have hu0 : (0:ℚ) ≤ u := by positivity
  have hb' : (1:ℚ) ≤ b := by exact_mod_cast hb
  have hb0 : (0:ℚ) < b := by linarith
  have ht0 := ht.1.trans ht.2.1
  by_cases hl : R s (h-1) ≤ b
  · exact win_last o s h hb hl hm ht.2.2.1 hs ht0
  by_cases hz : T s h b ≤ u ∨ T s h u ≤ b
  · exact win_zero o s h hu0 hb0.le hz.symm
  obtain ⟨hu,hbT⟩ := not_or.mp hz
  rcases he with hcase|hcase|hcase
  · have hx : (u:ℚ) < R s (h-1) := lt_of_not_ge fun h' =>
      hbT ((last_T s h h' hu0).trans hb')
    have hf := tail_bound o s h ht (by exact_mod_cast hcase) hx
    apply win_far o s h hu0 hb0
    linarith [f_nonneg o s h u]
  · let r : ℚ := R s (j-1)
    let e : ℚ := T s h b - u
    have hp := formula o s h
    have hr : 0 ≤ r := by unfold r; positivity
    have ht' : 0 ≤ T s h r := by
      obtain ⟨i,hi⟩ := step_exists s h r
      rw [hp.T_step r i hr hi]
      split <;> positivity
    change r + T s h r ≤ b at hcase
    have hrb : r ≤ b := by linarith
    have htb := hp.T_anti r b hr hrb
    have he0 : 0 < e := sub_pos.mpr (lt_of_not_ge hu)
    have hbe : r ≤ b-e := by unfold e; linarith
    have hl' : (b:ℚ) < R s (h-1) := by exact_mod_cast lt_of_not_ge hl
    have hf := tail_bound o s h ht hbe (by linarith)
    have hh := hp.T_anti (b-e) b (hr.trans hbe) (by linarith)
    have hl0 : 0 ≤ slope o s h (b-e) := by
      obtain ⟨i,hi⟩ := step_exists s h (b-e)
      rw [slope_step o s h hi]
      positivity
    refine win_close o s h hu0 hb0.le he0 (by linarith) (by unfold e; ring) ?_
      (tail_bound o s h ht hrb hl')
    linarith [mul_le_mul_of_nonneg_right hh hl0]
  · exact (hz hcase).elim

theorem covered_bounded (hs : 1 ≤ s)
    (hc : Covered o s h (U o s h) (A o s h) (T s h)) : Bounded o s h := by
  obtain ⟨i,j,hi,hj,hmid⟩ := hc
  intro a b hb hab hm
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le' hab
  rw [Nat.cast_add]
  by_cases hl : u+b < R s i
  · apply small_win o s h hi (by positivity) (by linarith)
    · exact_mod_cast hb.trans hab
    · exact_mod_cast hl
  by_cases ht : R s (j-1) ≤ u ∨ (R s (j-1) : ℚ)+T s h (R s (j-1)) ≤ b ∨
      T s h b ≤ u ∨ T s h u ≤ b
  · exact tail_win o s h hs hj hb hm ht
  push Not at ht
  obtain ⟨t,ht0,htb,hf⟩ := hmid u b (not_lt.mp hl) ht.1 hb ht.2.1 ht.2.2.1 ht.2.2.2
  exact ⟨t,ht0,htb,by linarith,hf⟩

theorem covered_scalar (hs : 1 ≤ s)
    (hc : Covered o s h (U o s h) (A o s h) (T s h)) : Scalar (F o s h) :=
  scalar o s h (covered_bounded o s h hs hc)

end Myers.K7
