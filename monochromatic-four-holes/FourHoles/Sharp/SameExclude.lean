module
public import FourHoles.Sharp.SameTables
public import FourHoles.Sharp.SamePart0
public import FourHoles.Sharp.Fidelity
@[expose] public section
namespace Corner.Same
open FourHoles.CornerGeometry
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
theorem mapping : checkRows db symbols tags (combined .same 10) 0 434 = true := by decide +kernel
theorem exclude (d : Drawing 10) (lo : Bottom d) (hi : Top d .same) : False :=
  conclusion (checked d .same (combinedSound d .same lo hi (by decide)) mapping
    (fun j hj => False.elim (Nat.not_lt_zero j hj)))
end Corner.Same
