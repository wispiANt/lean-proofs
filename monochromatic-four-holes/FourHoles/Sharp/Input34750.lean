module
public import FourHoles.Sharp.Input34500
public import FourHoles.Sharp.Side
@[expose] public section
namespace Corner.Frozen
open FourHoles.CornerGeometry
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
theorem mapping34750 : checkRows db symbols tags (angled .corner 22) 34750 250 = true := by decide +kernel
theorem inputs35000 (d : Drawing 22) (lo : Bottom d) (hi : Side d .corner) :
    Prefix (assignment d .corner symbols) db 35000 :=
  checked d .corner (angledSound d .corner lo hi) mapping34750 (inputs34750 d lo hi)
end Corner.Frozen
