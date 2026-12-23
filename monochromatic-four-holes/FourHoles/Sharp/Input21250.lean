module
public import FourHoles.Sharp.Input21000
public import FourHoles.Sharp.Side
@[expose] public section
namespace Corner.Frozen
open FourHoles.CornerGeometry
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
theorem mapping21250 : checkRows db symbols tags (angled .corner 22) 21250 250 = true := by decide +kernel
theorem inputs21500 (d : Drawing 22) (lo : Bottom d) (hi : Side d .corner) :
    Prefix (assignment d .corner symbols) db 21500 :=
  checked d .corner (angledSound d .corner lo hi) mapping21250 (inputs21250 d lo hi)
end Corner.Frozen
