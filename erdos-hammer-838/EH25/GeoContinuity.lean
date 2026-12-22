module

public import EH25.GeoAveraging

/-!
An exact Shannon modulus, expressed as inequalities on likelihoods.
A and B share a coupling and may also have a common conditioning
observation. The proof compares with a noisy-copy predictor.
-/

@[expose] public section
namespace EH25.Geo
open Erdos838.Core

variable {X A H : Type}

theorem pow_exp (a : Rat) (n m : Nat) : a^(n*m) = (a^n)^m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ,pow_add,ih,Rat.pow_succ]

theorem bernoulli (n : Nat) (x : Rat) (p : 0 ≤ 1-x) :
    1-(n:Rat)*x ≤ (1-x)^n := by
  induction n with
  | zero => simp; grind
  | succ n ih =>
    have a := Rat.mul_le_mul_of_nonneg_right ih p
    have b := Rat.mul_nonneg (Rat.natCast_nonneg (a:=n)) (sq_nn x)
    rw [Rat.natCast_add,Rat.pow_succ]
    grind

end EH25.Geo
