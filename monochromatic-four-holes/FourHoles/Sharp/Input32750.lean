module
public import FourHoles.Sharp.Input32500
public import FourHoles.Sharp.Side
@[expose] public section
namespace Corner.Frozen
open FourHoles.CornerGeometry
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
theorem mapping32750 : checkRows db symbols tags (angled .corner 22) 32750 250 = true := by decide +kernel
theorem inputs33000 (d : Drawing 22) (lo : Bottom d) (hi : Side d .corner) :
    Prefix (assignment d .corner symbols) db 33000 :=
  checked d .corner (angledSound d .corner lo hi) mapping32750 (inputs32750 d lo hi)
end Corner.Frozen
