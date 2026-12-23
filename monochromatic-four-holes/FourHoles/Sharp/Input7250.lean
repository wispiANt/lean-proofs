module
public import FourHoles.Sharp.Input7000
public import FourHoles.Sharp.Side
@[expose] public section
namespace Corner.Frozen
open FourHoles.CornerGeometry
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
theorem mapping7250 : checkRows db symbols tags (angled .corner 22) 7250 250 = true := by decide +kernel
theorem inputs7500 (d : Drawing 22) (lo : Bottom d) (hi : Side d .corner) :
    Prefix (assignment d .corner symbols) db 7500 :=
  checked d .corner (angledSound d .corner lo hi) mapping7250 (inputs7250 d lo hi)
end Corner.Frozen
