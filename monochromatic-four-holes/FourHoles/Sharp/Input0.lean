module
public import FourHoles.Sharp.Tables
public import FourHoles.Sharp.Side
@[expose] public section
namespace Corner.Frozen
open FourHoles.CornerGeometry
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
theorem mapping0 : checkRows db symbols tags (angled .corner 22) 0 250 = true := by decide +kernel
theorem inputs250 (d : Drawing 22) (lo : Bottom d) (hi : Side d .corner) :
    Prefix (assignment d .corner symbols) db 250 :=
  checked d .corner (angledSound d .corner lo hi) mapping0 (fun j hj => False.elim (Nat.not_lt_zero j hj))
end Corner.Frozen
