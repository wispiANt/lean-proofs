module

public import Myers.SparseWin

@[expose] public section

namespace Myers.K7.Spr

private theorem geometry {a b : ℚ} (hb : 0 ≤ b) (hb' : b ≤ 1) (ha : b ≤ a) :
    2*(1-b/2) + (1-min (a-b/2) 1) - max (1-a-b) 0 +
      min (a-b/2) 1*b + b/2*min a 1 ≤ 5/2 := by
  rcases le_total 1 a with hx|hx
  · have hm : 1-b/2 ≤ min (a-b/2) 1 := le_min (by linarith) (by linarith)
    rw [min_eq_right hx,max_eq_right (by linarith)]
    linarith [mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr hb'),sq_nonneg (1-b)]
  rw [min_eq_left hx,min_eq_left (by linarith : a-b/2 ≤ 1)]
  rcases le_total (a+b) 1 with ht|ht
  · rw [max_eq_left (by linarith)]
    linarith [mul_le_mul_of_nonneg_right (by linarith : a ≤ 1-b) hb,sq_nonneg (1-2*b)]
  rw [max_eq_right (by linarith)]
  rcases le_total 2 (3*b) with h|h
  · linarith [mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr h),sq_nonneg (1-b)]
  rcases le_total b (1/2) with h'|h'
  · linarith [mul_le_mul_of_nonneg_right (by linarith : 1-b ≤ a) (sub_nonneg.mpr h),
      sq_nonneg (1-2*b)]
  linarith [mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr h),
    mul_nonneg (sub_nonneg.mpr h') (sub_nonneg.mpr hb')]

variable {s h m : ℕ} (c : Conditions s h m) (o : Bool)
include c

theorem even_win (hh : h=2*m) {a b : ℚ} (hb : 0 < b) (hb' : b ≤ 1) (ha : b ≤ a)
    (ha' : a ≤ b+1) (ha0 : B s (m-1) ≤ a*W s m) : Win o s h m a b := by
  have h1 := (central c o).1
  have h2 : 33/17 ≤ d o s h m := by rw [hh]; exact even_size c o
  have h3 := even_l (s:=s) o hh
  have ha1 : 0 ≤ a := by linarith
  rcases le_total b (1/8) with he|he
  · apply reference c o hb ha (by linarith) he (by norm_num)
    have h4 := sl_middle c o ha0
    have h5 := line (x:=1/8) c o (by norm_num) (by norm_num)
    have hz := z_bound c o ha1 (by norm_num : (0:ℚ) ≤ 1/8)
    rw [ite_eq_left hh,min_eq_left (by norm_num : (1:ℚ)/8 ≤ 1)] at hz
    linarith [min_le_right a (1:ℚ)]
  apply half o hb.le ha
  have hu : u o s h m (a+b) ≤ u o s h m 1 - max (1-a-b) 0 + 2/17 := by
    rcases le_total (a+b) 1 with h|h
    · rw [max_eq_left (by linarith),line c o (by linarith) h,h3]
      linarith
    have e := u_top c o (by linarith : 0 ≤ a+b) (by norm_num : (1:ℚ) ≤ 3) (by linarith)
    rw [ite_eq_left hh] at e
    rw [max_eq_right (by linarith)]
    linarith
  have h4 := line (x:=b/2) c o (by linarith) (by linarith)
  have h5 := u_min (x:=a-b/2) c o (by linarith)
  have hz := z_bound c o (by linarith : 0 ≤ a-b/2) hb.le
  have hz' := z_bound c o (by linarith : 0 ≤ b/2) ha1
  rw [ite_eq_left hh,min_eq_left hb'] at hz
  rw [ite_eq_left hh,min_eq_left (by linarith : b/2 ≤ 1)] at hz'
  rw [h3] at h4 h5
  linarith [geometry hb.le hb' ha]

end Myers.K7.Spr
