module

public import EH26.DenseRays
public import EH26.JointFlexible
public import EH26.NoiseBudget
public import EH26.NoiseFinish

/-! Explicit whole-tree bound, applied to the same simulation plan
as the end-to-end reduction. -/

@[expose] public section
noncomputable section
namespace EH26.Dense
open Erdos838.Core Erdos838.Extraction Registers Laws Laws.Source EH25.Geo
open Geo.Words.Game.Marker (error_bound maxAtom)
open scoped Classical
variable {k d G Z : Nat} {ρ : Rat} {hz : 0 < Z} {S : Band.Source k d}

def lineRate (k N d : Nat) (ρ : Rat) :=
  (N:Rat)*((Album.price k N:Rat)*(((d^5:Nat):Rat)*Geo.Words.Game.Marker.error d)/ρ)

theorem nonneg (d : Nat) (hd : 0 < d) : 0 ≤ Geo.Words.Game.Marker.error d := by
  have h : 0 < maxAtom d := Rat.inv_pos.mpr (Rat.natCast_pos.mpr (Nat.pow_pos hd))
  have e := Rat.mul_nonneg (Rat.le_of_lt h)
    (Rat.natCast_nonneg (a:=d^38+(d+d+1)))
  unfold Geo.Words.Game.Marker.error
  grind

theorem decay (k N : Nat) (p : 0 < ρ) {ε : Rat} (h : 0 < ε) :
    Param.Eventually fun d => lineRate k N d ρ ≤ ε := by
  obtain ⟨r,_,_,hr⟩ := EH25.Opt.Log.huge (ε*ρ) ((N:Rat)*Album.price k N*18)
    (Rat.mul_pos h p) 1
  apply (Param.grows (r+1)).map
  intro d e
  have hd : 0 < d := Nat.lt_of_lt_of_le (Nat.succ_pos _) e.1
  have t : r ≤ d^5 := Nat.le_trans (Nat.le_trans (Nat.le_succ r) e.1)
    (by simpa using Nat.pow_le_pow_right hd (show 1 ≤ 5 by decide))
  have w := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr t)
    (Rat.le_of_lt (Rat.mul_pos h p))
  have u := error_bound d hd
  rw [show 10 = 5+5 from rfl, Nat.pow_add, Rat.natCast_mul] at u
  have m := Rat.mul_le_mul_of_nonneg_left u
    (Rat.mul_nonneg (Rat.natCast_nonneg (a:=N)) (Rat.natCast_nonneg (a:=Album.price k N)))
  apply Rat.le_of_mul_le_mul_right _ p
  unfold lineRate
  rw [Rat.mul_assoc,Rat.div_mul_cancel (Rat.ne_of_gt p)]
  apply Rat.le_of_mul_le_mul_right _ (Rat.natCast_pos.mpr (Nat.pow_pos (n:=5) hd))
  grind

end EH26.Dense
