module

public import Myers.SparseWin

@[expose] public section

namespace Myers.K7.Spr
variable {s h m : ℕ} (c : Conditions s h m) (o : Bool)
include c

theorem odd_win (hh : h=2*m+1) {a b : ℚ} (hb : 0 < b) (hb' : b ≤ 1) (ha : b ≤ a)
    (ha' : a ≤ b+1) (ha0 : B s (m-1) ≤ a*W s m) : Win o s h m a b := by
  have hn : h ≠ 2*m := by omega
  have h1 := (central c o).1
  have h2 := odd_size c o hh
  have h3 := odd_l c o hh
  have ha1 : 0 ≤ a := by linarith
  rcases le_total 1 a with hx|hx
  · apply reference c o hb ha (by linarith) hb' le_rfl
    have hz := z_bound c o ha1 (by norm_num : (0:ℚ) ≤ 1)
    have he := sl_top c o hx
    rw [ite_eq_right hn] at hz he
    linarith
  rcases le_total b (1/2) with he|he
  · apply reference c o hb ha (by linarith) he (by norm_num)
    have hz := z_bound c o ha1 (by norm_num : (0:ℚ) ≤ 1/2)
    rw [ite_eq_right hn] at hz
    have h4 := sl_middle c o ha0
    have h5 := line (x:=1/2) c o (by norm_num) (by norm_num)
    linarith
  apply half o hb.le ha
  have h4 := line (x:=b/2) c o (by linarith) (by linarith)
  have h5 := line (x:=a-b/2) c o (by linarith) (by linarith)
  have hz := z_bound c o (by linarith : 0 ≤ a-b/2) hb.le
  have hz' := z_bound c o (by linarith : 0 ≤ b/2) ha1
  have hu := u_top c o (by linarith : 0 ≤ a+b) (by norm_num : (1:ℚ) ≤ 2) (by linarith)
  rw [ite_eq_right hn] at hz hz' hu
  have hl : (3-a-b/2)*l o s h m + 35/16*a ≤ d o s h m := by
    have hp : 0 ≤ 1-41/100*(3-a-b/2) := by linarith
    linarith [mul_le_mul_of_nonneg_right h3 (by linarith : 0 ≤ 3-a-b/2),
      mul_le_mul_of_nonneg_right h2 hp]
  linarith [mul_nonneg (sub_nonneg.mpr ha) (by linarith : 0 ≤ 2*a-b),
    mul_le_of_le_one_right ha1 hx]

end Myers.K7.Spr
