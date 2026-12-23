module
public import FourHoles.Sharp.Input12750
public import FourHoles.Sharp.Side
@[expose] public section
namespace Corner.Frozen
open FourHoles.CornerGeometry
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
theorem mapping13000 : checkRows db symbols tags (angled .corner 22) 13000 250 = true := by decide +kernel
theorem inputs13250 (d : Drawing 22) (lo : Bottom d) (hi : Side d .corner) :
    Prefix (assignment d .corner symbols) db 13250 :=
  checked d .corner (angledSound d .corner lo hi) mapping13000 (inputs13000 d lo hi)
end Corner.Frozen
