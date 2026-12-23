module
public import FourHoles.Sharp.Input8250
public import FourHoles.Sharp.Side
@[expose] public section
namespace Corner.Frozen
open FourHoles.CornerGeometry
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
theorem mapping8500 : checkRows db symbols tags (angled .corner 22) 8500 250 = true := by decide +kernel
theorem inputs8750 (d : Drawing 22) (lo : Bottom d) (hi : Side d .corner) :
    Prefix (assignment d .corner symbols) db 8750 :=
  checked d .corner (angledSound d .corner lo hi) mapping8500 (inputs8500 d lo hi)
end Corner.Frozen
