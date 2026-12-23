module
public import FourHoles.Sharp.Input23500
public import FourHoles.Sharp.Side
@[expose] public section
namespace Corner.Frozen
open FourHoles.CornerGeometry
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
theorem mapping23750 : checkRows db symbols tags (angled .corner 22) 23750 250 = true := by decide +kernel
theorem inputs24000 (d : Drawing 22) (lo : Bottom d) (hi : Side d .corner) :
    Prefix (assignment d .corner symbols) db 24000 :=
  checked d .corner (angledSound d .corner lo hi) mapping23750 (inputs23750 d lo hi)
end Corner.Frozen
