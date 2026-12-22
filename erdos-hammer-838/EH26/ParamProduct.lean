module

public import EH26.ParamGrid

/-! Rational estimate for products of likelihood ratios. The mean of
max(0,1−1/r) under the numerator law is the one-sided discrepancy. -/

@[expose] public section
namespace EH26.Param
open Erdos838.Core EH25.Geo

theorem power_rise (W : Nat) {x : Rat} (p : 0 ≤ x) :
    1+(W:Rat)*x ≤ (1+x)^W := by
  have t := bernoulli W (-x) (by grind)
  rw [show 1- -x = 1+x by grind] at t
  apply Rat.le_trans _ t
  grind

theorem power_ceiling {M : Nat} (p : 0 < M) :
    (1+1/(2*(M:Rat)))^M ≤ 2 := by
  let x := 1/(2*(M:Rat))
  have h := Rat.mul_pos (show (0:Rat) < 2 by decide) (Rat.natCast_pos.mpr p)
  have v : x*(2*(M:Rat)) = 1 := Rat.div_mul_cancel (Rat.ne_of_gt h)
  have b : 1 ≤ (M:Rat) := Rat.natCast_le_natCast.mpr p
  have q : 0 < x := quotient_pos (by decide) h
  have u := Rat.mul_le_mul_of_nonneg_right b (Rat.le_of_lt q)
  have t : 0 ≤ 1-x := by grind
  have w := bernoulli M x t
  have a : 0 ≤ 1+x := by grind
  have e := pow_mono (Rat.mul_nonneg a t) (show (1+x)*(1-x) ≤ 1 by
    have := sq_nn x
    grind) M
  rw [pow_mul,one_pow] at e
  have ww := Rat.mul_le_mul_of_nonneg_left w (show (0:Rat) ≤ 2 by decide)
  have ee := Rat.mul_le_mul_of_nonneg_left e (show (0:Rat) ≤ 2 by decide)
  have j := Rat.mul_le_mul_of_nonneg_left
    (show 1 ≤ 2*(1-x)^M by grind) (Rat.pow_nonneg (n:=M) a)
  rw [Rat.mul_one,← Rat.mul_assoc,Rat.mul_comm _ 2,Rat.mul_assoc] at j
  rw [Rat.mul_one] at ee
  exact Rat.le_trans j ee

theorem product_additive {X : Type} (xs : List X) (f : X → Rat)
    (nn : ∀ x ∈ xs, 0 ≤ f x) {W : Nat}
    (cost : 2*total xs f ≤ W) : prod xs (fun x => 1+f x) ≤ (2:Rat)^W := by
  by_cases h : 0 < xs.length
  · let y := 1/(2*(xs.length:Rat))
    have p : 0 < y := quotient_pos (by decide)
      (Rat.mul_pos (by decide) (Rat.natCast_pos.mpr h))
    have b := Rat.mul_nonneg (Rat.natCast_nonneg (a:=W)) (Rat.le_of_lt p)
    have v : total xs (fun x => 1+f x) ≤ (xs.length:Rat)*(1+W*y) := by
      rw [total_add,total_const]
      have z : y*(2*(xs.length:Rat)) = 1 := Rat.div_mul_cancel
        (Rat.ne_of_gt (Rat.mul_pos (by decide) (Rat.natCast_pos.mpr h)))
      have := congrArg (fun u : Rat => W*u) z
      grind
    apply Rat.le_trans (amgm xs _ _ (by grind) (fun x hx => by have := nn x hx; grind) v)
    have g := pow_mono (show 0 ≤ 1+(W:Rat)*y by grind) (power_rise W (Rat.le_of_lt p)) xs.length
    rw [← pow_exp,Nat.mul_comm,pow_exp] at g
    exact Rat.le_trans g (pow_mono (Rat.pow_nonneg (by grind)) (power_ceiling h) W)
  · have e := List.eq_nil_of_length_eq_zero (show xs.length = 0 by omega)
    rw [e,prod,← Rat.pow_zero (2:Rat)]
    exact pow_inc (by decide) (Nat.zero_le _)

def discrepancy (r : Rat) : Rat := max 0 (1-r⁻¹)

theorem disc_nn (r : Rat) : 0 ≤ discrepancy r := by
  change 0 ≤ if (0:Rat) ≤ 1-r⁻¹ then 1-r⁻¹ else 0
  split <;> grind

theorem disc_lower (r : Rat) : 1-r⁻¹ ≤ discrepancy r := by
  change _ ≤ if (0:Rat) ≤ 1-r⁻¹ then 1-r⁻¹ else 0
  split <;> grind

theorem dichotomy {r : Rat} (p : 0 < r) : r ≤ 1+2*discrepancy r ∨ 1 ≤ 2*discrepancy r := by
  have a := Rat.mul_le_mul_of_nonneg_left (disc_lower r) (Rat.le_of_lt p)
  have b := Rat.mul_inv_cancel _ (Rat.ne_of_gt p)
  by_cases u : r ≤ 2
  · left
    have := Rat.mul_le_mul_of_nonneg_right u (disc_nn r)
    grind
  right
  apply Rat.le_of_mul_le_mul_left _ p
  grind

end EH26.Param
