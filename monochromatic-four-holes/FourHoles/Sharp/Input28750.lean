module
public import FourHoles.Sharp.Input28500
public import FourHoles.Sharp.Side
@[expose] public section
namespace Corner.Frozen
open FourHoles.CornerGeometry
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
theorem mapping28750 : checkRows db symbols tags (angled .corner 22) 28750 250 = true := by decide +kernel
theorem inputs29000 (d : Drawing 22) (lo : Bottom d) (hi : Side d .corner) :
    Prefix (assignment d .corner symbols) db 29000 :=
  checked d .corner (angledSound d .corner lo hi) mapping28750 (inputs28750 d lo hi)
end Corner.Frozen
