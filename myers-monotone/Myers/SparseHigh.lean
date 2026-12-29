module

public import Myers.SparseWin

@[expose] public section

namespace Myers.K7.Spr
variable {s h m : ℕ} (c : Conditions s h m) (o : Bool)
include c

theorem high {a b : ℚ} (hb : 1 ≤ b) (hb' : b ≤ 2) (ha : b ≤ a) (ha' : a ≤ b+1) :
    Win o s h m a b := by
  let k : ℚ := if h=2*m then 1/17 else 1
  let δ : ℚ := k/2
  have hk : 0 < k := by unfold k; split <;> norm_num
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ ≤ 1/2 := by unfold δ k; split <;> norm_num
  apply high_win c o hb ha hd hd' (by change k ≤ 2*(k/2); linarith)
  have hu : u o s h m (a+b) ≤ u o s h m 1 + k*4 := by
    have e := u_top c o (by linarith : 0 ≤ a+b) (by norm_num : (1:ℚ) ≤ 5) (by linarith)
    rwa [show (5:ℚ)-1=4 by norm_num] at e
  have ha1 : u o s h m a ≤ u o s h m b + k := by
    have e := utangent (s:=s) (h:=h) (m:=m) o (by linarith : 0 ≤ b) (by linarith : 0 ≤ a)
    have e' : sl o s h m b ≤ k := sl_top c o hb
    linarith [mul_le_mul_of_nonneg_right e' (sub_nonneg.mpr ha),
      mul_le_of_le_one_right hk.le (by linarith : a-b ≤ 1)]
  have hb1 : u o s h m b ≤ u o s h m (b-δ) + l o s h m * δ := by
    have e := utangent (s:=s) (h:=h) (m:=m) o
      (by linarith : 0 ≤ b-δ) (by linarith : 0 ≤ b)
    have e' := sl_middle (x:=b-δ) c o ((prev c).trans (by
      linarith [mul_le_mul_of_nonneg_right (by linarith : (1:ℚ)/17 ≤ b-δ) (Wpos s m).le]))
    linarith [mul_le_mul_of_nonneg_right e' hd.le]
  suffices u o s h m 1 + 9/2*k + l o s h m * δ ≤ d o s h m by linarith
  have hc := (central c o).2
  unfold δ k
  split
  next he =>
    rw [ite_eq_left he] at hc
    have h0 : 33/17 ≤ d o s h m := by rw [he]; exact even_size c o
    rw [even_l o he]
    linarith
  next he =>
    rw [ite_eq_right he] at hc
    have hh : h=2*m+1 := by have := c.lo; have := c.hi; omega
    linarith [odd_size c o hh,odd_l c o hh]

end Myers.K7.Spr
