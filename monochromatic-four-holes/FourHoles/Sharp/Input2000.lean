module
public import FourHoles.Sharp.Input1750
public import FourHoles.Sharp.Side
@[expose] public section
namespace Corner.Frozen
open FourHoles.CornerGeometry
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
theorem mapping2000 : checkRows db symbols tags (angled .corner 22) 2000 250 = true := by decide +kernel
theorem inputs2250 (d : Drawing 22) (lo : Bottom d) (hi : Side d .corner) :
    Prefix (assignment d .corner symbols) db 2250 :=
  checked d .corner (angledSound d .corner lo hi) mapping2000 (inputs2000 d lo hi)
end Corner.Frozen
