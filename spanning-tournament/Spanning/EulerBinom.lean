module

public import Init

@[expose] public section
namespace Spanning.Euler

/-- Number of sublists of fixed size, counted by positions. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, a+1 => binom n (a+1) + binom n a

theorem binom_zero (n : Nat) : binom n 0 = 1 := by rw [binom]

theorem binom_pascal (n a : Nat) :
    binom (n+1) (a+1) = binom n (a+1) + binom n a := by rw [binom]

theorem binom_mono {n N : Nat} (le : n ≤ N) (a : Nat) : binom n a ≤ binom N a := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    cases a with
    | zero => simp [binom_zero]
    | succ a => rw [binom_pascal]; omega

theorem binom_pos {n a : Nat} (le : a ≤ n) : 0 < binom n a := by
  induction n generalizing a with
  | zero => rw [show a = 0 by omega,binom_zero]; decide
  | succ n ih =>
    cases a with
    | zero => rw [binom_zero]; decide
    | succ a => rw [binom_pascal]; have := ih (a := a) (by omega); omega

theorem binom_succ_succ (n a : Nat) :
    (a+1)*binom (n+1) (a+1) = (n+1)*binom n a := by
  induction n generalizing a with
  | zero => cases a <;> simp [binom]
  | succ n ih =>
    rw [binom_pascal,Nat.mul_add,ih a,Nat.succ_mul a]
    cases a with
    | zero => simp [binom_zero,Nat.succ_mul]
    | succ a =>
      rw [ih a,binom_pascal n a,Nat.succ_mul (n+1),Nat.mul_add (n+1)]
      omega

theorem binom_succ (n a : Nat) :
    (n+1-a)*binom (n+1) a = (n+1)*binom n a := by
  cases a with
  | zero => simp [binom_zero]
  | succ a =>
    rw [Nat.sub_mul,binom_succ_succ,binom_pascal,Nat.mul_add]
    omega

end Spanning.Euler
