module

public import EH26.DenseHeavy

/-! Minimum exit target and the rate paid for rare high posteriors. -/

@[expose] public section
namespace EH26.Dense
open Erdos838.Core Erdos838.Extraction Registers Laws Geo.Words.Game.Marker EH25.Geo
open EH25.Opt (cap mBase)
open Extract (unit)
open Cells.Grid (logL)
variable {k d Z : Nat}

theorem mass_floor (I : Extract.Intervals k) (hk : 8 ≤ k) : unit k ≤ I.mass := by
  have p : 0 < (mBase k:Rat) := (Extract.unit_base hk).1
  have b : 256 ≤ (mBase k:Rat) := Rat.natCast_le_natCast.mpr (Nat.le_max_left ..)
  have t : 4*(2/(mBase k:Rat)) ≤ 1 := by
    apply Rat.le_of_mul_le_mul_right _ p
    rw [Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt p)]
    grind
  have := I.lower
  have := (Extract.unit_bounds hk).2
  grind

theorem last_target (S : Band.Source k d) (hk : 8 ≤ k) (hz : 0 < Z) :
    (d:Rat)*unit k ≤ Laws.Clock.target S hz ((k-1)*Z) := by
  let I := Laws.Clock.I S hz
  have e : ((k-1)*Z:Nat) * I.width = (1:Rat) - unit k := by
    have u : I.width * Z = unit k :=
      Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr hz))
    have v : unit k * k = 1 := Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr (by omega)))
    have a := congrArg (fun n : Nat => (n:Rat)) (show k-1+1 = k by omega)
    rw [Rat.natCast_add,Rat.natCast_ofNat] at a
    rw [Rat.natCast_mul,Rat.mul_assoc,Rat.mul_comm (Z:Rat),u,
      show ((k-1:Nat):Rat) = (k:Rat)-1 by grind]
    grind
  apply Rat.mul_le_mul_of_nonneg_left _ Rat.natCast_nonneg
  change unit k ≤ I.mass - (if 0 ≤ I.mass - 1 + (((k-1)*Z:Nat):Rat)*I.width
    then I.mass - 1 + (((k-1)*Z:Nat):Rat)*I.width else 0)
  have := mass_floor I hk
  rw [e]
  split <;> grind

def ceiling (B C d : Nat) :=
  48*(logL d:Rat) + 2*(Param.peak B d:Rat) + (10*Param.allowance B C d + 2) + 16

theorem small (B C : Nat) : Param.Sublinear (ceiling B C) := by
  open Param.Sublinear in
    have h := (((((logarithm.scale 48).add ((logarithm.add (constant B)).scale 2)).add
      (((Param.allowance_small B C).scale 10).add (constant 2)))).add (constant 16))
    change Param.Sublinear (fun d => ceiling B C d)
    simpa only [ceiling,Param.peak,Rat.natCast_add,Rat.natCast_ofNat] using h

theorem light_limit (n : Nat) {ε : Rat} (h : 0 < ε) :
    Param.Eventually fun d => (n:Rat)*loss d ≤ ε := by
  obtain ⟨r,_,_,hr⟩ := EH25.Opt.Log.huge ε ((n:Rat)*16) h 1
  apply (Param.grows (r+1)).map
  intro d e
  have p : 0 < d := Nat.lt_of_lt_of_le (Nat.succ_pos _) e.1
  have t : r ≤ d^22 := Nat.le_trans (Nat.le_trans (Nat.le_succ r) e.1)
    (by simpa using Nat.pow_le_pow_right p (show 1 ≤ 22 by decide))
  have w := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr t) (Rat.le_of_lt h)
  have u := Rat.mul_le_mul_of_nonneg_left (loss_bound d p) (Rat.natCast_nonneg (a:=n))
  apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr (Nat.pow_pos (n:=22) p))
  rw [Rat.mul_assoc,Rat.mul_comm ε]
  exact Rat.le_trans u (Rat.le_trans (Rat.le_of_lt hr) w)

end EH26.Dense
