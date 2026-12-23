module
public import FourHoles.Sharp.DiffTables
public import FourHoles.Sharp.DiffPart0
public import FourHoles.Sharp.Fidelity
@[expose] public section
namespace Corner.Diff
open FourHoles.CornerGeometry
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
theorem mapping : checkRows db symbols tags (combined .different 10) 0 138 = true := by decide +kernel
theorem exclude (d : Drawing 10) (lo : Bottom d) (hi : Top d .different) : False :=
  conclusion (checked d .different (combinedSound d .different lo hi (by decide)) mapping
    (fun j hj => False.elim (Nat.not_lt_zero j hj)))
end Corner.Diff
