module
public import FourHoles.Sharp.FirstTables
public import FourHoles.Sharp.Side
@[expose] public section
namespace Corner.First
open FourHoles.CornerGeometry
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
theorem mapping0 : checkRows db symbols tags (angled .first 9) 0 502 = true := by decide +kernel
theorem inputs502 (d : Drawing 9) (lo : Bottom d) (hi : Side d .first) :
    Prefix (assignment d .first symbols) db 502 :=
  checked d .first (angledSound d .first lo hi) mapping0 (fun j hj => False.elim (Nat.not_lt_zero j hj))
end Corner.First
