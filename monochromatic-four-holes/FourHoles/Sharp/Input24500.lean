module
public import FourHoles.Sharp.Input24250
public import FourHoles.Sharp.Side
@[expose] public section
namespace Corner.Frozen
open FourHoles.CornerGeometry
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
theorem mapping24500 : checkRows db symbols tags (angled .corner 22) 24500 250 = true := by decide +kernel
theorem inputs24750 (d : Drawing 22) (lo : Bottom d) (hi : Side d .corner) :
    Prefix (assignment d .corner symbols) db 24750 :=
  checked d .corner (angledSound d .corner lo hi) mapping24500 (inputs24500 d lo hi)
end Corner.Frozen
