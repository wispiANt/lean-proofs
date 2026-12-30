module

public import Spanning.EulerStep
public import Spanning.EulerPair

@[expose] public section
namespace Spanning.Euler.Short
variable {n a k x m p q : Nat}

private theorem binom_le (i : Nat) (ha : a ≤ n) (pq : p ≤ q) (bound : q*a+p*n ≤ q*n) :
    p^i * binom (n+i) a ≤ q^i * binom n a := by
  induction i with
  | zero => simp
  | succ i ih =>
    have le : p * (n+i+1) ≤ q * (n+i+1-a) := by
      have inc := Nat.mul_le_mul_right (i+1) pq
      rw [Nat.mul_sub,show n+i+1 = n+(i+1) by omega,Nat.mul_add p n,Nat.mul_add q n]
      omega
    have step : p * binom (n+i+1) a ≤ q * binom (n+i) a := by
      apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < n+i+1-a)
      calc
        _ = p * ((n+i+1-a)*binom (n+i+1) a) := by ac_rfl
        _ = p * (n+i+1) * binom (n+i) a := by rw [binom_succ,Nat.mul_assoc]
        _ ≤ q * (n+i+1-a) * binom (n+i) a := Nat.mul_le_mul_right _ le
        _ = _ := by ac_rfl
    rw [← Nat.add_assoc n i 1,Nat.pow_succ,Nat.pow_succ,Nat.mul_assoc]
    calc
      _ ≤ p^i * (q * binom (n+i) a) := Nat.mul_le_mul_left _ step
      _ = q * (p^i * binom (n+i) a) := by ac_rfl
      _ ≤ q * (q^i * binom n a) := Nat.mul_le_mul_left _ ih
      _ = _ := by ac_rfl

private theorem middle_le (i : Nat) (pq : p ≤ q) (bound : q*m+p*(2*x+1) ≤ q*(2*x+1)) :
    p^i * ((4^(x+i))^m * central x^m) ≤ q^i * ((4^x)^m * central (x+i)^m) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have step := central_step (p := p) (q := q) (x := x+i) (m := m) (by
      have inc := Nat.mul_le_mul_right (2*i) pq
      rw [Nat.mul_sub,show 2*(x+i)+1 = 2*x+1+2*i by omega,Nat.mul_add p (2*x+1),
        Nat.mul_add q (2*x+1)]
      omega)
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (central_pos (x+i)) (n := m))
    rw [← Nat.add_assoc x i 1,Nat.pow_succ p,Nat.pow_succ q]
    calc
      _ = (p * ((4^(x+i+1))^m * central (x+i)^m)) * (p^i * central x^m) := by ac_rfl
      _ ≤ (q * ((4^(x+i))^m * central (x+i+1)^m)) * (p^i * central x^m) :=
        Nat.mul_le_mul_right _ step
      _ = q * central (x+i+1)^m * (p^i * ((4^(x+i))^m * central x^m)) := by ac_rfl
      _ ≤ q * central (x+i+1)^m * (q^i * ((4^x)^m * central (x+i)^m)) :=
        Nat.mul_le_mul_left _ ih
      _ = _ := by ac_rfl

theorem bn_small (bound : 9*a ≤ n) : binom (n+10) a ≤ 2^2 * binom n a := by
  have h := binom_le (n := n) (a := a) (p := 8) (q := 9) 10 (by omega) (by decide) (by omega)
  omega

theorem bn_large (bound : 3*a ≤ n) : binom (n+10) a ≤ 2^6 * binom n a := by
  have h := binom_le (n := n) (a := a) (p := 2) (q := 3) 10 (by omega) (by decide) (by omega)
  omega

theorem mid_small (bound : 9*m ≤ 2*x+1) :
    (4^(x+5))^m * central x^m ≤ 2^2 * ((4^x)^m * central (x+5)^m) := by
  have h := middle_le (x := x) (m := m) (p := 8) (q := 9) 5 (by decide) (by omega)
  omega

theorem mid_large (bound : m ≤ x) :
    (4^(x+5))^m * central x^m ≤ 2^5 * ((4^x)^m * central (x+5)^m) := by
  have h := middle_le (x := x) (m := m) (p := 1) (q := 2) 5 (by decide) (by omega)
  simpa using h
private theorem diag_central (x : Nat) : 4^x ≤ (2*x+1)*central x := by
  induction x with
  | zero => decide
  | succ x ih =>
    rw [Nat.pow_succ]
    calc
      _ ≤ (2*x+1)*central x*4 := Nat.mul_le_mul_right _ ih
      _ = 2*(2*(2*x+1)*central x) := by rw [show 4 = 2*2 from rfl]; ac_rfl
      _ = (2*(x+1))*central (x+1) := by rw [← central_succ,Nat.mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

private theorem shift (hn : n ≤ 5*a) : binom n (a+1) ≤ 5 * binom n a := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos a)
  calc
    _ ≤ (a+1)*binom (n+1) (a+1) := Nat.mul_le_mul_left _ (binom_mono (by omega) _)
    _ = (n+1)*binom n a := binom_succ_succ _ _
    _ ≤ (a+1)*5 * binom n a := Nat.mul_le_mul_right _ (by omega)
    _ = _ := Nat.mul_assoc _ _ _

theorem bn_diag (bound : 3*a ≤ n) (hn : n+10 ≤ 5*a) :
    binom (n+10) (a+3) ≤ 2^13 * binom n a := by
  have b := bn_large bound
  have h := shift hn
  have h' := shift (n := n+10) (a := a+1) (by omega)
  have h'' := shift (n := n+10) (a := a+2) (by omega)
  rw [show a+1+1 = a+2 from rfl] at h'
  rw [show a+2+1 = a+3 from rfl] at h''
  omega

private theorem cube (hk : 26 ≤ k) : (3*k)^3 ≤ 2^(k-4) := by
  induction hk with
  | refl => decide
  | @step k hk ih =>
    change 26 ≤ k at hk
    have h := Nat.pow_le_pow_left (by omega : 4*(3*(k+1)) ≤ 5*(3*k)) 3
    rw [Nat.mul_pow,Nat.mul_pow 5] at h
    rw [Nat.succ_eq_add_one k]
    rw [show k.succ-4 = (k-4)+1 by omega,Nat.pow_succ 2]
    omega

theorem mid_diag (hk : 26 ≤ k) (bound : m ≤ x) (hx : 2*(x+5)+1 ≤ 3*k) :
    (4^(x+5))^(m+3) * central x^m ≤ 2^(k+1) * ((4^x)^m * central (x+5)^(m+3)) := by
  have extra := Nat.pow_le_pow_left (diag_central (x+5)) 3
  rw [Nat.mul_pow] at extra
  have t := Nat.le_trans extra (Nat.mul_le_mul_right _ (Nat.le_trans (Nat.pow_le_pow_left hx 3) (cube hk)))
  rw [Nat.pow_add _ m,Nat.pow_add _ m,show k+1 = 5+(k-4) by omega,Nat.pow_add 2]
  calc
    _ = ((4^(x+5))^m * central x^m) * (4^(x+5))^3 := by ac_rfl
    _ ≤ (2^5 * ((4^x)^m * central (x+5)^m)) * (2^(k-4) * central (x+5)^3) :=
      Nat.mul_le_mul (mid_large bound) t
    _ = _ := by ac_rfl

end Spanning.Euler.Short
