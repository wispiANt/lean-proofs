module

public import Myers.SparseSlope
public import Myers.SparseZ

@[expose] public section

namespace Myers.K7.Spr
open Rect
variable {s h m : ℕ} (c : Conditions s h m) (o : Bool)

abbrev Win (o : Bool) (s h m : ℕ) (a b : ℚ) :=
  Good o s h (a*W s m) (b*W s m)

theorem half {a b : ℚ} (hb : 0 ≤ b) (ha : b ≤ a)
    (he : u o s h m (a+b) + z o s h m (a-b/2) b + z o s h m (b/2) a ≤
      2*u o s h m (b/2) + u o s h m (a-b/2)) : Win o s h m a b := by
  have hw := Wpos s m
  have hv := Vpos o s m
  refine ⟨(b/2)*W s m,by positivity,mul_le_mul_of_nonneg_right (by linarith) hw.le,
    mul_le_mul_of_nonneg_right (by linarith) hw.le,?_⟩
  rw [F,A,A,← sub_mul,← sub_mul,← add_mul,show b-b/2=b/2 by ring]
  unfold u z at he
  simp only [← add_div,← mul_div_assoc,div_le_div_iff_of_pos_right (area_pos o s m)] at he
  linarith

include c

theorem reference {a b r : ℚ} (hb : 0 < b) (ha : b ≤ a) (ha' : a ≤ 2)
    (hr : b ≤ r) (hr' : r ≤ 1)
    (he : r * sl o s h m a ≤ u o s h m r - 2*z o s h m a r) : Win o s h m a b := by
  have hw := Wpos s m
  have hv := Vpos o s m
  have h2 : 2*(a*W s m) ≤ R s (h-m+1) := by
    change _ ≤ B s (h-m+1)
    linarith [next_R c,mul_le_mul_of_nonneg_right ha' hw.le]
  refine small_test o s h c.hm c.sm h2 (by positivity) (mul_le_mul_of_nonneg_right ha hw.le)
    (mul_le_mul_of_nonneg_right hr hw.le) (mul_le_of_le_one_left hw.le hr')
      (mul_pos (hb.trans_le hr) hw) ?_
  unfold sl u z at he
  rw [← mul_div_assoc,← mul_div_assoc,← sub_div,div_le_div_iff₀ hv (area_pos _ _ _)] at he
  apply le_of_mul_le_mul_right _ hv
  linarith

theorem line {x : ℚ} (hx : 1/17 ≤ x) (hx' : x ≤ 1) :
    u o s h m x = u o s h m 1 - (1-x)*l o s h m := by
  have hw := Wpos s m
  exact u_middle c o ((prev c).trans (by linarith [mul_le_mul_of_nonneg_right hx hw.le])) hx'

theorem high_win {a b δ : ℚ} (hb : 1 ≤ b) (ha : b ≤ a) (hd : 0 < δ) (hd' : δ ≤ 1/2)
    (ht : (if h=2*m then 1/17 else 1 : ℚ) ≤ 2*δ)
    (he : u o s h m (a+b) + (u o s h m a + u o s h m b)/2 ≤
      u o s h m (b-δ) + d o s h m) : Win o s h m a b := by
  have hw := Wpos s m
  have hv := Vpos o s m
  have hb1 : W s m ≤ b*W s m := le_mul_of_one_le_left hw.le hb
  have hδ : 0 < δ * W s m := mul_pos hd hw
  have hδ2 : 0 < 2 * (δ*W s m) := by positivity
  have e (x : ℚ) (hx : W s m ≤ x) : f o s h x ≤ 2*A o s h (δ*W s m) x := by
    have ht' := ((formula o s h).T_anti _ _ hw.le hx).trans (T_top c)
    have hh : T s h x ≤ 2*(δ*W s m) := by linarith [mul_le_mul_of_nonneg_right ht hw.le]
    have hs := A_scale o s h hδ.le (hw.le.trans hx) (by linarith) hδ2 hh
    apply le_of_mul_le_mul_left _ hδ
    linarith
  have hba := mul_le_mul_of_nonneg_right ha hw.le
  have ha1 := hb1.trans hba
  have ea := e _ ha1
  have eb := e _ hb1
  have hm := (props o s h).A_mono _ (a*W s m - (b-δ)*W s m) (b*W s m)
    hδ.le (by linarith) (hw.le.trans hb1)
  rw [f,I_top_R] at ea eb
  refine ⟨(b-δ)*W s m,mul_nonneg (by linarith) hw.le,
    mul_le_mul_of_nonneg_right (by linarith) hw.le,
    mul_le_mul_of_nonneg_right (by linarith) hw.le,?_⟩
  rw [F,show b*W s m-(b-δ)*W s m=δ*W s m by ring,← add_mul]
  unfold u d at he
  rw [← add_div _ _ (W s m*V o s m),div_right_comm _ (W s m*V o s m) 2,
    ← add_div,← add_div,div_le_div_iff_of_pos_right (area_pos o s m)] at he
  rw [show B (2*s+o.toNat) h = (R (2*s+o.toNat) h : ℚ) from rfl] at he
  linarith

end Myers.K7.Spr
