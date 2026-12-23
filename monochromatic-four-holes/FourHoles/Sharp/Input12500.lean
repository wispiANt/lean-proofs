module
public import FourHoles.Sharp.Input12250
public import FourHoles.Sharp.Side
@[expose] public section
namespace Corner.Frozen
open FourHoles.CornerGeometry
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
theorem mapping12500 : checkRows db symbols tags (angled .corner 22) 12500 250 = true := by decide +kernel
theorem inputs12750 (d : Drawing 22) (lo : Bottom d) (hi : Side d .corner) :
    Prefix (assignment d .corner symbols) db 12750 :=
  checked d .corner (angledSound d .corner lo hi) mapping12500 (inputs12500 d lo hi)
end Corner.Frozen
