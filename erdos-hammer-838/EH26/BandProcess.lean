module

public import EH26.BandSparse

/-! Expected number of sparse tests in any finite protocol. All
other steps may make arbitrary empirical draws and restrictions. -/

@[expose] public section
namespace EH26.Band
open Erdos838.Geometry Erdos838.Core
open EH25.Opt (cap)
open EH25.Geo (empirical empirical_mono)

variable {k d : Nat} {F : Frame k d} {s γ τ : Rat} {P : Posterior F} {n : Rat}

theorem restrict_potential {ys xs : List Point} (h : ys.Sublist xs) :
    F.potential ys ≤ F.potential xs :=
  total_le _ _ _ (fun i _ => Rat.natCast_le_natCast.mpr (F.restricting h i))

end EH26.Band
