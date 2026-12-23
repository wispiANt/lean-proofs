module
public import FourHoles.Sharp.Input24500
public import FourHoles.Sharp.Side
@[expose] public section
namespace Corner.Frozen
open FourHoles.CornerGeometry
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
theorem mapping24750 : checkRows db symbols tags (angled .corner 22) 24750 250 = true := by decide +kernel
theorem inputs25000 (d : Drawing 22) (lo : Bottom d) (hi : Side d .corner) :
    Prefix (assignment d .corner symbols) db 25000 :=
  checked d .corner (angledSound d .corner lo hi) mapping24750 (inputs24750 d lo hi)
end Corner.Frozen
