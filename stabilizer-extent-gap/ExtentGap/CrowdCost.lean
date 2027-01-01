module
public import ExtentGap.Common

noncomputable section
public section
namespace ExtentGap
variable {k j m r p d N A : ℕ}

private theorem width_exp (hk' : k ≤ r^2) : k+1 ≤ 2^(2*r) := by
  rw [mul_comm 2 r,pow_mul]
  have h : r+1 ≤ 2^r := Nat.lt_two_pow_self
  exact le_trans (by nlinarith : k+1 ≤ (r+1)^2) (Nat.pow_le_pow_left h _)

theorem width_cost (hr : 1 ≤ r) (hk' : k ≤ r^2) : 4*(k+1) ≤ 2^(5*r) := by
  apply (Nat.mul_le_mul_left 4 (width_exp hk')).trans
  change 2^2 * 2^(2*r) ≤ _
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem crowd_rows (hr : 1 ≤ r) (hk' : k ≤ r^2) (hm : m = (k+1)*r) :
    2*m ≤ 2^(4*r) := by
  have h : r ≤ 2^r := Nat.lt_two_pow_self.le
  rw [hm,← mul_assoc]
  apply (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (width_exp hk')) h).trans
  rw [← pow_succ',← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem crowd_exponent (hr : 1 ≤ r) (hk : 10^80*r ≤ k)
    (hm : m = (k+1)*r) (hj : j ≤ k) (hp : p = m/10^9) (hd : d = m/(10^9*(k+1))) :
    5*r + (j*d + 4*r*(2*p) + (k+1)*p) ≤ (k+10^80*r)*p := by
  have hk' : k+1 ≤ m := hm.symm ▸ Nat.le_mul_of_pos_right _ hr
  have hp' : 1 ≤ p := by omega
  have hjd : j*d ≤ p := by
    rw [hp]
    apply (Nat.le_div_iff_mul_le (by decide)).mpr
    calc
      j*d*10^9 ≤ (k+1)*d*10^9 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right d (by omega))
      _ = d*(10^9*(k+1)) := by ring
      _ ≤ m := by rw [hd]; exact Nat.div_mul_le_self _ _
  have he : 5*r ≤ 5*r*p := Nat.le_mul_of_pos_right _ hp'
  calc
    _ ≤ 5*r*p + (p + 4*r*(2*p) + (k+1)*p) := by omega
    _ = (k+13*r+2)*p := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

theorem crowd_cost (hr : 1 ≤ r) (hk : 10^80*r ≤ k) (hk' : k ≤ r^2)
    (hm : m = (k+1)*r) (hj : j ≤ k) (hp : p = m/10^9) (hd : d = m/(10^9*(k+1)))
    (hn : 2^((k+10^80*r)*m) ≤ N)
    (ha : A^m ≤ (2^(j*d) * (2*m)^(2*p) * 2^((k+1)*p))^m * N^(m-p)) :
    2^(5*r)*A ≤ N := by
  have hrow := crowd_rows hr hk' hm
  have he := crowd_exponent hr hk hm hj hp hd
  have hcost : 2^(5*r) * (2^(j*d) * (2*m)^(2*p) * 2^((k+1)*p)) ≤
      2^((k+10^80*r)*p) := by
    apply le_trans _ (Nat.pow_le_pow_right (by decide) he)
    rw [pow_add,pow_add,pow_add,pow_mul 2 (4*r)]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hrow _)))
  have hm' : 0 < m := hm.symm ▸ Nat.mul_pos (Nat.succ_pos _) hr
  apply (Nat.pow_le_pow_iff_left hm'.ne').mp
  rw [mul_pow]
  apply (Nat.mul_le_mul_left _ ha).trans
  rw [← mul_assoc,← mul_pow]
  apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hcost m)).trans
  rw [← pow_mul,mul_right_comm _ p m,pow_mul _ (_ * m) p]
  apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hn p)).trans
  rw [← pow_add,Nat.add_sub_of_le (by omega : p ≤ m)]

end ExtentGap
