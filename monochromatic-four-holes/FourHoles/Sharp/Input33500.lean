module
public import FourHoles.Sharp.Input33250
public import FourHoles.Sharp.Side
@[expose] public section
namespace Corner.Frozen
open FourHoles.CornerGeometry
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
theorem mapping33500 : checkRows db symbols tags (angled .corner 22) 33500 250 = true := by decide +kernel
theorem inputs33750 (d : Drawing 22) (lo : Bottom d) (hi : Side d .corner) :
    Prefix (assignment d .corner symbols) db 33750 :=
  checked d .corner (angledSound d .corner lo hi) mapping33500 (inputs33500 d lo hi)
end Corner.Frozen
