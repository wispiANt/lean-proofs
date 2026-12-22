module

public import EH26.CellsLimit

/-! A uniform small-loss statement for all passive slots together.
The only inputs specific to change of law are the actual marked
histories, their traces, and domination of the old total. -/

@[expose] public section
namespace EH26.Cells
open Geo.Words.Game Geo.Words.Game.Marker EH25.Geo
open Erdos838.Core (total)

theorem small_precision (c ε : Rat) (p : 0 < ε) :
    ∃ t, c * precision t ≤ ε := by
  obtain ⟨t,h⟩ := Sweep.Scalar.Field.Uni.R.arch (c/ε)
  have u : (t:Rat) ≤ Scale.dyad t :=
    Rat.natCast_le_natCast.mpr (Nat.le_of_lt (Geo.power_growth t))
  have v : c/ε < Scale.dyad t := by grind
  have w := Rat.mul_le_mul_of_nonneg_right
    (Rat.le_of_lt ((Rat.div_lt_iff p).mp v)) (precision_range t).1
  rw [Rat.mul_comm (Scale.dyad t) ε,Rat.mul_assoc,Scale.pay,Rat.mul_one] at w
  exact ⟨t,w⟩

end EH26.Cells
