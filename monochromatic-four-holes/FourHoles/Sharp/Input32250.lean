module
public import FourHoles.Sharp.Input32000
public import FourHoles.Sharp.Side
@[expose] public section
namespace Corner.Frozen
open FourHoles.CornerGeometry
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
theorem mapping32250 : checkRows db symbols tags (angled .corner 22) 32250 250 = true := by decide +kernel
theorem inputs32500 (d : Drawing 22) (lo : Bottom d) (hi : Side d .corner) :
    Prefix (assignment d .corner symbols) db 32500 :=
  checked d .corner (angledSound d .corner lo hi) mapping32250 (inputs32250 d lo hi)
end Corner.Frozen
