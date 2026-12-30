module

public import Spanning.EulerStep

@[expose] public section
namespace Spanning.Euler

private theorem diag_binom {a : Nat} (ha : 10 ≤ a) :
    binom (3*(2*(a+1)-1)) (a+1) ≤ 24 * binom (3*(2*a-1)) a := by
  let k := 2*a-1
  have h1 := binom_step (k := k) (a := a) (by unfold k; omega) (by unfold k; omega)
  have h2 := binom_step (k := k+1) (a := a) (by unfold k; omega) (by unfold k; omega)
  have h3 : binom (3*(k+1+1)) a ≤ 4 * binom (3*k) a := by omega
  let n := 3*(k+1+1)-1
  have hn : n+1 = 3*(k+1+1) := by unfold n; omega
  have h4 : binom n a ≤ 4 * binom (3*k) a :=
    Nat.le_trans (binom_mono (by omega : n ≤ 3*(k+1+1)) a) h3
  rw [show 3*(2*(a+1)-1) = n+1 by unfold k at *; omega]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < a+1 by omega)
  rw [binom_succ_succ]
  calc
    _ ≤ 6*(a+1) * (4 * binom (3*k) a) :=
      Nat.mul_le_mul (by unfold k at *; omega) h4
    _ = _ := by rw [show 24 = 6*4 from rfl]; unfold k; ac_rfl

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

private theorem diag_ratio {x m : Nat} (hx : m ≤ x) (i : Nat) :
    (4^(x+i))^m * central x^m ≤ 2^i * ((4^x)^m * central (x+i)^m) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have inc := central_step (p := 1) (q := 2) (x := x+i) (m := m) (by omega)
    rw [Nat.one_mul] at inc
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (central_pos (x+i)) (n := m))
    rw [← Nat.add_assoc x i 1,Nat.pow_succ 2]
    calc
      _ = ((4^(x+i+1))^m * central (x+i)^m) * central x^m := by ac_rfl
      _ ≤ 2 * ((4^(x+i))^m * central (x+i+1)^m) * central x^m := Nat.mul_le_mul_right _ inc
      _ = 2 * central (x+i+1)^m * ((4^(x+i))^m * central x^m) := by ac_rfl
      _ ≤ 2 * central (x+i+1)^m * (2^i * ((4^x)^m * central (x+i)^m)) :=
        Nat.mul_le_mul_left _ ih
      _ = _ := by ac_rfl

private theorem diag_num {a : Nat} (ha : 10 ≤ a) :
    24*8*(6*a+3)*8 ≤ 2^(2*a) := by
  induction ha with
  | refl => decide
  | @step a ha ih =>
    rw [Nat.mul_succ 2 a,Nat.pow_add,show 2^2 = 4 from rfl]
    apply Nat.le_trans _ (Nat.mul_le_mul_right 4 ih)
    calc
      _ ≤ 24*8*((6*a+3)*4)*8 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      _ = _ := by ac_rfl

private theorem diag_combine {a x u v p q : Nat} (ha : 10 ≤ a) (hx : x+2 = 3*a)
    (h : v ≤ 24*u) :
    2 * (v * (2^(p+3) * (4^(x+3))^a)) * (2^q * central x^(a-1)) ≤
      u * (2^p * (4^x)^(a-1)) * (2^(q+(2*a+1)) * central (x+3)^a) := by
  have ratio := diag_ratio (x := x) (m := a-1) (by omega) 3
  have extra : 4^(x+3) ≤ (6*a+3)*central (x+3) := by
    rw [show 6*a+3 = 2*(x+3)+1 by omega]
    exact diag_central _
  have cut (z : Nat) : z^a = z^(a-1)*z := by
    rw [← Nat.pow_succ,show (a-1).succ = a by omega]
  rw [cut (4^(x+3)),cut (central (x+3)),Nat.pow_add 2 p,Nat.pow_add 2 q,
    Nat.pow_succ 2 (2*a),show 2^3 = 8 from rfl]
  calc
    _ = (2*2^p*2^q*8) * (v * (4^(x+3) * ((4^(x+3))^(a-1) * central x^(a-1)))) := by ac_rfl
    _ ≤ (2*2^p*2^q*8) * (24*u * ((6*a+3)*central (x+3) *
        (8 * ((4^x)^(a-1) * central (x+3)^(a-1))))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul h (Nat.mul_le_mul extra ratio))
    _ = 24*8*(6*a+3)*8 * (u * (2^p * (4^x)^(a-1)) *
        (2^q*2 * (central (x+3)^(a-1)*central (x+3)))) := by ac_rfl
    _ ≤ 2^(2*a) * (u * (2^p * (4^x)^(a-1)) *
        (2^q*2 * (central (x+3)^(a-1)*central (x+3)))) := Nat.mul_le_mul_right _ (diag_num ha)
    _ = _ := by ac_rfl

theorem budget_diagonal {a : Nat} (ha : 10 ≤ a) :
    2 * top (2*(a+1)-1) (a+1) * bottom (2*a-1) a ≤
      top (2*a-1) a * bottom (2*(a+1)-1) (a+1) := by
  have save : saving (2*(a+1)-1) (a+1) = saving (2*a-1) a + (2*a+1) := by
    simp only [saving,ite_eq_right (show a+1 ≠ 3 by omega),ite_eq_right (show a ≠ 3 by omega)]
    rw [show 2*(a+1)-1-(a+1) = a by omega,show 2*a-1-a = a-1 by omega,
      Nat.add_mul,Nat.one_mul,Nat.mul_sub,Nat.mul_one]
    have := Nat.mul_le_mul_left a (show 1 ≤ a by omega)
    rw [Nat.mul_one] at this
    omega
  have los : loss (2*(a+1)-1) (a+1) = loss (2*a-1) a + 3 := by
    unfold loss
    split <;> split <;> omega
  unfold top bottom
  rw [save,los,show 2*(a+1)-1+(a+1)-1 = 2*a-1+a-1+3 by omega,
    show a+1-1 = a by omega]
  exact diag_combine ha (by omega) (diag_binom ha)

end Spanning.Euler
