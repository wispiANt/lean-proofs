module
public import FourHoles.Sharp.Input13250
public import FourHoles.Sharp.Side
@[expose] public section
namespace Corner.Frozen
open FourHoles.CornerGeometry
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
theorem mapping13500 : checkRows db symbols tags (angled .corner 22) 13500 250 = true := by decide +kernel
theorem inputs13750 (d : Drawing 22) (lo : Bottom d) (hi : Side d .corner) :
    Prefix (assignment d .corner symbols) db 13750 :=
  checked d .corner (angledSound d .corner lo hi) mapping13500 (inputs13500 d lo hi)
end Corner.Frozen
