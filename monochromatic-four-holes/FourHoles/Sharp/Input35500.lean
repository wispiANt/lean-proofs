module
public import FourHoles.Sharp.Input35250
public import FourHoles.Sharp.Side
@[expose] public section
namespace Corner.Frozen
open FourHoles.CornerGeometry
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
theorem mapping35500 : checkRows db symbols tags (angled .corner 22) 35500 250 = true := by decide +kernel
theorem inputs35750 (d : Drawing 22) (lo : Bottom d) (hi : Side d .corner) :
    Prefix (assignment d .corner symbols) db 35750 :=
  checked d .corner (angledSound d .corner lo hi) mapping35500 (inputs35500 d lo hi)
end Corner.Frozen
