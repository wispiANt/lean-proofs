module

public import Myers.LimitWeights
public import Myers.LimitRadius
public import Myers.LimitPower
public import Myers.ScalarLast

@[expose] public section

namespace Myers.K7.Limit
open Rect

theorem l3_excess (o : Bool) (s h i l : ℕ) (hs : 2 ≤ s) (hs' : s ≤ 28)
    (hh : cutoff o s - s ≤ h) (hl : 1 ≤ l) (hi : i+l=h) (hx : 3 * X o s h < B s i) :
    5 * B s l * B (s+o.toNat) l ≤ 2*(excess o s h l:ℚ) := by
  obtain ⟨hil,hn⟩ := l3_numeric hs hs' hh hl hi (rank_root hs hs' hx)
  have hw : (((i:ℚ)+s)/(l+s:ℚ))^(s-1) * w s (l+1) ≤ w s (i+1) := by
    have he := w_ratio (s-1) i l hil
    rw [Nat.sub_add_cancel (by omega : 1 ≤ s)] at he
    rw [Nat.cast_sub (by omega : 1 ≤ s),Nat.cast_one] at he
    convert he using 2
    ring_nf
  have hw' := mul_le_mul_of_nonneg_right hw (show 0 ≤ (l:ℚ)+1 by positivity)
  rw [mul_assoc,w_shift] at hw'
  have hl' : 0 ≤ (l:ℚ) := by positivity
  have hn' : 5*((s:ℚ)+o.toNat+1)*B s l ≤ 2*l*w s (i+1) := by
    have he : (o.toNat:ℚ) ≤ 1 := by cases o <;> norm_num
    apply le_of_mul_le_mul_right _ (show 0 < (l:ℚ)+1 by positivity)
    linarith only [mul_le_mul_of_nonneg_right hn (Bpos s l).le,
      mul_le_mul_of_nonneg_left hw' hl',
      mul_le_mul_of_nonneg_right he (mul_nonneg (Bpos s l).le (add_nonneg hl' zero_le_one))]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (excess_lower o s h i l (by omega) hi)
    (show (0:ℚ) ≤ 2 by norm_num))
  rw [← mul_div_assoc,← mul_div_assoc,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hn' (Bpos (s+o.toNat) l).le]

theorem fivehalves (o : Bool) (s h : ℕ) (hs : 2 ≤ s) (hs' : s ≤ 28)
    (hh : cutoff o s - s ≤ h) {x : ℚ} (hx : 3*X o s h ≤ x) (hm : x < R s (h-1)) :
    5*T s h x*slope o s h x ≤ 2*f o s h x := by
  have hx0 : 0 ≤ x := le_trans (by unfold X N; positivity) hx
  obtain ⟨i,hi⟩ := step_exists s h x
  have hhmin := (checks s hs hs').1.trans (start_le o s h hh)
  have hih : i < h := lt_of_not_ge fun he => hm.not_ge (hi.2.1 (h-1) (by omega))
  have hiR := hi.2.2 i le_rfl hih.le
  have hd := l3_excess o s h i (h-i) hs hs' hh (by omega) (by omega) (hx.trans_lt hiR)
  have he := I_excess o s h (h-i) (by omega)
  rw [show h-(h-i)=i by omega] at he
  rw [(formula o s h).T_step x i hx0 hi,ite_eq_left hih.le,slope_step o s h hi,
    f,U_step o s h hi,Q,ite_eq_left hih.le,he]
  push_cast
  unfold B at hd
  linarith only [hd,mul_le_mul_of_nonneg_right hiR.le (Nat.cast_nonneg (α:=ℚ) (R (s+o.toNat) (h-i)))]
end Myers.K7.Limit
