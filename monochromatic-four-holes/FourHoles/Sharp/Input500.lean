module
public import FourHoles.Sharp.Input250
public import FourHoles.Sharp.Side
@[expose] public section
namespace Corner.Frozen
open FourHoles.CornerGeometry
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
theorem mapping500 : checkRows db symbols tags (angled .corner 22) 500 250 = true := by decide +kernel
theorem inputs750 (d : Drawing 22) (lo : Bottom d) (hi : Side d .corner) :
    Prefix (assignment d .corner symbols) db 750 :=
  checked d .corner (angledSound d .corner lo hi) mapping500 (inputs500 d lo hi)
end Corner.Frozen
