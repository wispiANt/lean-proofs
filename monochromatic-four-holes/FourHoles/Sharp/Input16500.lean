module
public import FourHoles.Sharp.Input16250
public import FourHoles.Sharp.Side
@[expose] public section
namespace Corner.Frozen
open FourHoles.CornerGeometry
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
theorem mapping16500 : checkRows db symbols tags (angled .corner 22) 16500 250 = true := by decide +kernel
theorem inputs16750 (d : Drawing 22) (lo : Bottom d) (hi : Side d .corner) :
    Prefix (assignment d .corner symbols) db 16750 :=
  checked d .corner (angledSound d .corner lo hi) mapping16500 (inputs16500 d lo hi)
end Corner.Frozen
