module
public import FourHoles.Sharp.Input2250
public import FourHoles.Sharp.Side
@[expose] public section
namespace Corner.Frozen
open FourHoles.CornerGeometry
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
theorem mapping2500 : checkRows db symbols tags (angled .corner 22) 2500 250 = true := by decide +kernel
theorem inputs2750 (d : Drawing 22) (lo : Bottom d) (hi : Side d .corner) :
    Prefix (assignment d .corner symbols) db 2750 :=
  checked d .corner (angledSound d .corner lo hi) mapping2500 (inputs2500 d lo hi)
end Corner.Frozen
