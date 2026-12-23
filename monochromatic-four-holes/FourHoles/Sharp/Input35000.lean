module
public import FourHoles.Sharp.Input34750
public import FourHoles.Sharp.Side
@[expose] public section
namespace Corner.Frozen
open FourHoles.CornerGeometry
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
theorem mapping35000 : checkRows db symbols tags (angled .corner 22) 35000 250 = true := by decide +kernel
theorem inputs35250 (d : Drawing 22) (lo : Bottom d) (hi : Side d .corner) :
    Prefix (assignment d .corner symbols) db 35250 :=
  checked d .corner (angledSound d .corner lo hi) mapping35000 (inputs35000 d lo hi)
end Corner.Frozen
