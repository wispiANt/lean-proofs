module
public import FourHoles.Sharp.Input32750
public import FourHoles.Sharp.Side
@[expose] public section
namespace Corner.Frozen
open FourHoles.CornerGeometry
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
theorem mapping33000 : checkRows db symbols tags (angled .corner 22) 33000 250 = true := by decide +kernel
theorem inputs33250 (d : Drawing 22) (lo : Bottom d) (hi : Side d .corner) :
    Prefix (assignment d .corner symbols) db 33250 :=
  checked d .corner (angledSound d .corner lo hi) mapping33000 (inputs33000 d lo hi)
end Corner.Frozen
