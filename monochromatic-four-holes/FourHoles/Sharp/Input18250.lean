module
public import FourHoles.Sharp.Input18000
public import FourHoles.Sharp.Side
@[expose] public section
namespace Corner.Frozen
open FourHoles.CornerGeometry
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
theorem mapping18250 : checkRows db symbols tags (angled .corner 22) 18250 250 = true := by decide +kernel
theorem inputs18500 (d : Drawing 22) (lo : Bottom d) (hi : Side d .corner) :
    Prefix (assignment d .corner symbols) db 18500 :=
  checked d .corner (angledSound d .corner lo hi) mapping18250 (inputs18250 d lo hi)
end Corner.Frozen
