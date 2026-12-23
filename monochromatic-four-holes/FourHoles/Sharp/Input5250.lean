module
public import FourHoles.Sharp.Input5000
public import FourHoles.Sharp.Side
@[expose] public section
namespace Corner.Frozen
open FourHoles.CornerGeometry
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
theorem mapping5250 : checkRows db symbols tags (angled .corner 22) 5250 250 = true := by decide +kernel
theorem inputs5500 (d : Drawing 22) (lo : Bottom d) (hi : Side d .corner) :
    Prefix (assignment d .corner symbols) db 5500 :=
  checked d .corner (angledSound d .corner lo hi) mapping5250 (inputs5250 d lo hi)
end Corner.Frozen
