module

public import EH26.ObserveForce
public import EH26.ParamSelect

/-! A flag probability of order h/v³ suffices for the ordinary
protocol, uniformly in the alphabet of public ordinates. -/

@[expose] public section
namespace EH26.Param
open Cells.Grid EH25.Geo Observe
open EH25.Opt (cap)

theorem mesh_tail (d : Nat) :
    (1/2:Rat)^(8*loglog d) * (loglog d:Rat)^2 ≤ density d/4 := by
  let v := loglog d
  have u := Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_of_lt (Geo.power_growth v)) 2)
    (Nat.mul_le_mul_left (2^2) (Nat.pow_le_pow_left (u_bound d) 4))
  rw [← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_add,← Nat.pow_add] at u
  have e : v^2*lowerDiv d ≤ 2^(8*v) := Nat.le_trans u
    (Nat.pow_le_pow_right (by decide) (by unfold v loglog; omega))
  have t := Rat.natCast_le_natCast.mpr e
  rw [Rat.natCast_mul,Rat.natCast_pow,Rat.natCast_pow,Rat.natCast_ofNat] at t
  have p := Rat.natCast_pos.mpr (show 0 < lowerDiv d from
    Nat.mul_pos (by decide) (Nat.pow_pos (by unfold logL; omega)))
  apply Rat.le_of_mul_le_mul_right _ p
  rw [lower_eq,Rat.mul_assoc]
  apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_left t
    (Rat.pow_nonneg (by decide +kernel : (0:Rat) ≤ 1/2)))
  rw [← pow_mul,show (1/2:Rat)*2=1 by decide +kernel,one_pow]
  exact Rat.le_refl

variable {k d C t i : Nat} {F : Band.Frame k d} {P : Band.Posterior F}

def flagBudget (k C : Nat) := 9*C+(cap k+1)

end EH26.Param
