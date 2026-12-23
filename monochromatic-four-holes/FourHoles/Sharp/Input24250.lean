module
public import FourHoles.Sharp.Input24000
public import FourHoles.Sharp.Side
@[expose] public section
namespace Corner.Frozen
open FourHoles.CornerGeometry
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
theorem mapping24250 : checkRows db symbols tags (angled .corner 22) 24250 250 = true := by decide +kernel
theorem inputs24500 (d : Drawing 22) (lo : Bottom d) (hi : Side d .corner) :
    Prefix (assignment d .corner symbols) db 24500 :=
  checked d .corner (angledSound d .corner lo hi) mapping24250 (inputs24250 d lo hi)
end Corner.Frozen
