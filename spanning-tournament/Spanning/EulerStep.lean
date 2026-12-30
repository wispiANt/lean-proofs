module

public import Spanning.EulerBudget

@[expose] public section
namespace Spanning.Euler
variable {k a n x m p q : Nat}

private theorem binom_once (hn : 0 < n) (ha : 11*a ≤ 2*(n+1)) :
    9 * binom (n+1) a ≤ 11 * binom n a := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < n+1-a by omega)
  calc
    _ = 9 * ((n+1-a)*binom (n+1) a) := by ac_rfl
    _ = (9*(n+1))*binom n a := by rw [binom_succ,Nat.mul_assoc]
    _ ≤ (11*(n+1-a))*binom n a := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ac_rfl

theorem binom_step (hk : 18 ≤ k) (ha : a ≤ (k+1)/2) :
    729 * binom (3*(k+1)) a ≤ 1331 * binom (3*k) a := by
  have h0 := binom_once (n := 3*k) (a := a) (by omega) (by omega)
  have h1 := binom_once (n := 3*k+1) (a := a) (by omega) (by omega)
  have h2 := binom_once (n := 3*k+2) (a := a) (by omega) (by omega)
  rw [show 3*(k+1) = 3*k+2+1 by omega]
  rw [show 3*k+1+1 = 3*k+2 by omega] at h1
  omega

private theorem one_plus (x m : Nat) : (x-m)*(x+1)^m ≤ x*x^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.pow_succ,Nat.pow_succ]
    have step : (x-(m+1))*(x+1) ≤ (x-m)*x := by
      rw [Nat.mul_succ]
      by_cases lt : m < x
      · rw [show x-m = x-(m+1)+1 by omega,Nat.succ_mul]
        omega
      rw [show x-(m+1) = 0 by omega,Nat.zero_mul]
      omega
    calc
      _ = (x-(m+1))*(x+1)*(x+1)^m := by ac_rfl
      _ ≤ (x-m)*x*(x+1)^m := Nat.mul_le_mul_right _ step
      _ = ((x-m)*(x+1)^m)*x := by ac_rfl
      _ ≤ (x*x^m)*x := Nat.mul_le_mul_right _ ih
      _ = _ := by ac_rfl

theorem central_step (bound : p*(2*x+1) ≤ q*(2*x+1-m)) :
    p * ((4^(x+1))^m * central x^m) ≤ q * ((4^x)^m * central (x+1)^m) := by
  have h : p*(2*x+1+1)^m ≤ q*(2*x+1)^m := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*x+1 by omega)
    calc
      _ = p*(2*x+1)*(2*x+1+1)^m := by ac_rfl
      _ ≤ q*(2*x+1-m)*(2*x+1+1)^m := Nat.mul_le_mul_right _ bound
      _ = q*((2*x+1-m)*(2*x+1+1)^m) := by ac_rfl
      _ ≤ q*((2*x+1)*(2*x+1)^m) := Nat.mul_le_mul_left _ (one_plus _ _)
      _ = _ := by ac_rfl
  have e : (2*x+1+1)*(4^x*central (x+1)) = (2*x+1)*(4^(x+1)*central x) := by
    rw [show 2*x+1+1 = 2*(x+1) by omega,Nat.pow_succ]
    calc
      _ = 2 * 4^x * ((x+1)*central (x+1)) := by ac_rfl
      _ = _ := by rw [central_succ,show 4 = 2*2 from rfl]; ac_rfl
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (show 0 < 2*x+1 by omega) (n := m))
  rw [← Nat.mul_pow,← Nat.mul_pow]
  calc
    _ = p * ((2*x+1)*(4^(x+1)*central x))^m := by rw [Nat.mul_pow (2*x+1)]; ac_rfl
    _ = p*(2*x+1+1)^m*(4^x*central (x+1))^m := by rw [← e,Nat.mul_pow,Nat.mul_assoc]
    _ ≤ q*(2*x+1)^m*(4^x*central (x+1))^m := Nat.mul_le_mul_right _ h
    _ = _ := by ac_rfl

private theorem step_aux {d : Nat} (hk : 18 ≤ k) (ha : a ≤ (k+1)/2)
    (bound : p*(2*(k+a-1)+1) ≤ q*(2*(k+a-1)+1-(a-1))) (hp : 0 < p)
    (gap : d + (loss (k+1) a + saving k a) ≤ loss k a + saving (k+1) a)
    (fits : 1331*q ≤ 729*p*2^d) :
    top (k+1) a * bottom k a ≤ top k a * bottom (k+1) a := by
  have ratio := central_step bound
  rw [show k+a-1+1 = k+1+a-1 by omega] at ratio
  have b := binom_step hk ha
  let A := (4^(k+1+a-1))^(a-1) * central (k+a-1)^(a-1)
  let B := (4^(k+a-1))^(a-1) * central (k+1+a-1)^(a-1)
  have joint : binom (3*(k+1)) a * A ≤ 2^d * (binom (3*k) a * B) := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0 < 729) hp)
    calc
      _ = (729 * binom (3*(k+1)) a) * (p * A) := by ac_rfl
      _ ≤ (1331 * binom (3*k) a) * (q * B) := Nat.mul_le_mul b ratio
      _ = 1331*q*(binom (3*k) a * B) := by ac_rfl
      _ ≤ 729*p*2^d*(binom (3*k) a * B) := Nat.mul_le_mul_right _ fits
      _ = _ := by ac_rfl
  have pow : 2^d * (2^loss (k+1) a * 2^saving k a) ≤ 2^loss k a * 2^saving (k+1) a := by
    rw [← Nat.pow_add,← Nat.pow_add,← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) gap
  unfold top bottom
  calc
    _ = (binom (3*(k+1)) a * A) * (2^loss (k+1) a * 2^saving k a) := by unfold A; ac_rfl
    _ ≤ (2^d * (binom (3*k) a * B)) * (2^loss (k+1) a * 2^saving k a) :=
      Nat.mul_le_mul_right _ joint
    _ = (binom (3*k) a * B) * (2^d * (2^loss (k+1) a * 2^saving k a)) := by ac_rfl
    _ ≤ (binom (3*k) a * B) * (2^loss k a * 2^saving (k+1) a) :=
      Nat.mul_le_mul_left _ pow
    _ = _ := by unfold B; ac_rfl

theorem budget_step (hk : 18 ≤ k) (lo : 3 ≤ a) (ha : a ≤ (k+1)/2) :
    top (k+1) a * bottom k a ≤ top k a * bottom (k+1) a := by
  by_cases three : a = 3
  · subst a
    apply step_aux (p := 11) (q := 12) (d := 1) hk ha (by omega) (by decide) _ (by decide)
    simp only [loss,saving,ite_true]
    omega
  apply step_aux (p := 1) (q := 2) (d := 2) hk ha (by omega) (by decide) _ (by decide)
  simp only [loss,saving,ite_eq_right three]
  rw [show k+1-a = (k-a)+1 by omega,Nat.mul_succ a]
  omega

end Spanning.Euler
