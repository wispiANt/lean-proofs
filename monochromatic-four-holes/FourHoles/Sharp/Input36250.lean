module
public import FourHoles.Sharp.Input36000
public import FourHoles.Sharp.Side
@[expose] public section
namespace Corner.Frozen
open FourHoles.CornerGeometry
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
theorem mapping36250 : checkRows db symbols tags (angled .corner 22) 36250 218 = true := by decide +kernel
theorem inputs36468 (d : Drawing 22) (lo : Bottom d) (hi : Side d .corner) :
    Prefix (assignment d .corner symbols) db 36468 :=
  checked d .corner (angledSound d .corner lo hi) mapping36250 (inputs36250 d lo hi)
end Corner.Frozen
