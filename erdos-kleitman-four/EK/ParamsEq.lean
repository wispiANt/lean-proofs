module

public import EK.Params
public import EK.Scalar

@[expose] public section


namespace EK.Large.Symbolic
open EK.Finite Scalar

private lemma third (k t : ℚ) : 1/3*t/k = t/(3*k) := by ring
private lemma fourth (k t : ℚ) : 1/4*t/k = t/(4*k) := by ring
private lemma invkap (k : ℚ) (hk : 64 ≤ k) :
    4*(4*k+1)/(3*k+1) = 1/(k*(4*k+1-k)/((4*k+1)*(4*k+1-1))) := by
  have h : 0 < k := by linarith
  rw [show 4*k+1-k = 3*k+1 by ring, add_sub_cancel_right]
  field_simp
private lemma nextkap (k : ℚ) (hk : 64 ≤ k) :
    3/4*(k+1)/(4*k+1) = (k+1)*(4*k+1-k-1)/((4*k+1)*(4*k+1-1)) := by
  have h : 0 < k := by linarith
  rw [show 4*k+1-k-1 = 3*k by ring, add_sub_cancel_right]
  field_simp

private lemma invu (k : ℚ) (hk : 64 ≤ k) :
    3*k*(3*k-1)/(8*k^2-2) = 1/(1-(k-1)/(3*k)*(k-2)/(3*k-1)) := by
  have h : 0 < k := by linarith
  have h' : 0 < 3*k-1 := by linarith
  rw [show 1-(k-1)/(3*k)*(k-2)/(3*k-1) = (8*k^2-2)/(3*k*(3*k-1)) by
      apply (eq_div_iff (mul_pos (by positivity) h').ne').mpr
      rw [sub_mul, one_mul, mul_comm (3*k) (3*k-1), ← mul_assoc _ (3*k-1), div_mul_cancel₀ _ h'.ne',
        mul_right_comm _ (k-2), div_mul_cancel₀ _ (by positivity)]
      ring, one_div, inv_div]

private lemma invd (k : ℚ) (hk : 64 ≤ k) :
    3*k/(4*k-1) = 1/(1- -( (k-1)/(3*k))) := by
  have h : 0 < k := by linarith
  rw [show 1- -((k-1)/(3*k)) = (4*k-1)/(3*k) by field_simp; ring, one_div, inv_div]

set_option maxHeartbeats 2000000 in
theorem params_eq (k x : ℚ) (hk : 64 ≤ k) (v : Row) :
    (params x v).map (Scalar.val k) = atRank k x v := by
  simp only [params, Params.map, atRank, moments, moment, n, gamma, EK.Finite.E,
    val_add,val_sub,val_neg,val_mul,val,Nat.cast_ofNat,Nat.cast_one]
  have var : 2/3*k/(3*k-1) = 2*k/(9*k-3) := by
    rw [show 9*k-3=3*(3*k-1) by ring]
    rw [div_mul_eq_div_div, div_mul_eq_mul_div]
  have h1 : 4*k+1-2 = 4*k-1 := by ring
  have h2 : 4*k+1-3 = 4*k-2 := by ring
  have h3 : 1/3/k = 1/(3*k) := by ring
  have h4 : (1:ℚ)/(515/1000)/(4*k+1) = 1/((4*k+1)*(515/1000)) := by rw [mul_comm (4*k+1), div_mul_eq_div_div]
  simp only [A,n,neg_one_mul,neg_neg,third,fourth, invkap k hk,nextkap k hk,
    invu k hk, invd k hk,var,h1,h2,h3,h4, add_sub_cancel_right]
  have aux (a b : ℚ) : 1/a*b = b/a := by ring
  simp only [aux]
  set D := (k-1)/(3*k)
  set I := k*(4*k+1-k)/((4*k+1)*(4*k))
  set J := (k+1)*(4*k+1-k-1)/((4*k+1)*(4*k))
  set gam := (3*k+1)/k*((3*k+1)/k-1)
  set q := -2*v.M/(1+v.M*v.M)
  set sig := (1-v.M*v.M)/(1+v.M*v.M)
  set R := (1-q)*(v.l+2*v.B*v.tau)+sig*v.J
  set a2 := 3/5*(1-q)*v.B
  set z2 := a2*(1/9-2*k/(9*k-3)*(1/(k+1)+1/(3*k)))
  set z1 := (-(R*k/(k+1)-2*v.tau*a2)/3)
  set pol := v.r^2-v.U*v.r+v.F
  set H := (z1-2*v.r*z2)/(2*pol*(v.U-2*v.r))
  set D0 := v.J^2/(2*v.B)-D
  set U := (v.C-(1-q)*(v.W-v.B*v.tau^2)-q*D0)/sig
  set a := k/(4*k+1)
  set b := a*(k-1)/(4*k)
  set c := b*(k-2)/(4*k-1)
  set e := c*(k-3)/(4*k-2)
  set f := (k+1)/(4*k+1)
  set g := f*k/(4*k)
  set i := g*(k+1-2)/(4*k-1)
  set j := i*(k+1-3)/(4*k-2)
  set quartic := v.B^2*(a-7*b+12*c-6*e)+2*gam*H*(f-7*g+12*i-6*j)
  set shift := 1/((4*k+1)*(515/1000))
  set Z := 515/1000-13/5*x
  set L := 3*k/(4*k+1)+shift
  clear_value L Z shift quartic j i g f e c b a U D0 H pol z1 z2 a2 R sig q gam J I D
  congr 1
  all_goals ring
end EK.Large.Symbolic
