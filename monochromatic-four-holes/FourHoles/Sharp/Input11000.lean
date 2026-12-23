module
public import FourHoles.Sharp.Input10750
public import FourHoles.Sharp.Side
@[expose] public section
namespace Corner.Frozen
open FourHoles.CornerGeometry
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
theorem mapping11000 : checkRows db symbols tags (angled .corner 22) 11000 250 = true := by decide +kernel
theorem inputs11250 (d : Drawing 22) (lo : Bottom d) (hi : Side d .corner) :
    Prefix (assignment d .corner symbols) db 11250 :=
  checked d .corner (angledSound d .corner lo hi) mapping11000 (inputs11000 d lo hi)
end Corner.Frozen
