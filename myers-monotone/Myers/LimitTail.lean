module

public import Myers.LimitL3

@[expose] public section

namespace Myers.K7.Limit
open Rect

theorem last_slope (o : Bool) (s h : ℕ) (hs : 2 ≤ s) (hs' : s ≤ 28)
    (hh : cutoff o s - s ≤ h) : R (s+o.toNat) 1 ≤ w s h := by
  have hhmin := (checks s hs hs').1.trans (start_le o s h hh)
  have he : w 2 h ≤ w s h := by
    clear hh hhmin hs'
    induction hs with
    | refl => exact le_rfl
    | @step s _ ih =>
      apply ih.trans
      rw [w_succ,P]
      exact Finset.single_le_sum (f:=w s) (fun i _ => Nat.zero_le _) (by simp)
  have hw : w 2 h = h+1 := by rw [w_choose 1,Nat.choose_one_right]
  have hr : R (s+o.toNat) 1 = s+o.toNat+1 := by rw [R,w_choose,add_comm,Nat.choose_succ_self_right]
  have ho : o.toNat ≤ 1 := by cases o <;> decide
  omega

theorem tail (o : Bool) (s h : ℕ) (hs : 2 ≤ s) (hs' : s ≤ 28)
    (hh : cutoff o s - s ≤ h) {u b : ℕ} (hb : 1 ≤ b) (hm : u+b ≤ R s h)
    (he : 3*X o s h ≤ u ∨ 3*X o s h + T s h (3*X o s h) ≤ b ∨
      T s h b ≤ u ∨ T s h u ≤ b) : Good o s h ((u:ℚ)+b) b := by
  have hu0 : (0:ℚ) ≤ u := by positivity
  have hb' : (1:ℚ) ≤ b := by exact_mod_cast hb
  have hb0 : (0:ℚ) < b := by linarith
  have ht0 := (checks s hs hs').1.trans (start_le o s h hh)
  by_cases hl : R s (h-1) ≤ b
  · exact win_last o s h hb hl hm (last_slope o s h hs hs' hh) (by omega) (by omega)
  by_cases hz : T s h b ≤ u ∨ T s h u ≤ b
  · exact win_zero o s h hu0 hb0.le hz.symm
  obtain ⟨hu,hbT⟩ := not_or.mp hz
  rcases he with hcase|hcase|hcase
  · have hx : (u:ℚ) < R s (h-1) := lt_of_not_ge fun h' =>
      hbT ((last_T s h h' hu0).trans hb')
    have hf := fivehalves o s h hs hs' hh hcase hx
    apply win_far o s h hu0 hb0
    linarith [f_nonneg o s h u]
  · let r : ℚ := 3*X o s h
    let e : ℚ := T s h b - u
    have hp := formula o s h
    have hr : 0 ≤ r := by unfold r X N; positivity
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
    have hf := fivehalves o s h hs hs' hh hbe (by linarith)
    have hmono := hp.T_anti (b-e) b (hr.trans hbe) (by linarith)
    have hl0 : 0 ≤ slope o s h (b-e) := by
      obtain ⟨i,hi⟩ := step_exists s h (b-e)
      rw [slope_step o s h hi]
      positivity
    refine win_close o s h hu0 hb0.le he0 (by linarith) (by unfold e; ring) ?_
      (fivehalves o s h hs hs' hh hrb hl')
    linarith [mul_le_mul_of_nonneg_right hmono hl0]
  · exact (hz hcase).elim
end Myers.K7.Limit
