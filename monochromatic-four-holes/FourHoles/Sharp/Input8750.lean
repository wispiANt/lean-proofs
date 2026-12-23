module
public import FourHoles.Sharp.Input8500
public import FourHoles.Sharp.Side
@[expose] public section
namespace Corner.Frozen
open FourHoles.CornerGeometry
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
theorem mapping8750 : checkRows db symbols tags (angled .corner 22) 8750 250 = true := by decide +kernel
theorem inputs9000 (d : Drawing 22) (lo : Bottom d) (hi : Side d .corner) :
    Prefix (assignment d .corner symbols) db 9000 :=
  checked d .corner (angledSound d .corner lo hi) mapping8750 (inputs8750 d lo hi)
end Corner.Frozen
