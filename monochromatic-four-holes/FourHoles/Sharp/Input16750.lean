module
public import FourHoles.Sharp.Input16500
public import FourHoles.Sharp.Side
@[expose] public section
namespace Corner.Frozen
open FourHoles.CornerGeometry
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
theorem mapping16750 : checkRows db symbols tags (angled .corner 22) 16750 250 = true := by decide +kernel
theorem inputs17000 (d : Drawing 22) (lo : Bottom d) (hi : Side d .corner) :
    Prefix (assignment d .corner symbols) db 17000 :=
  checked d .corner (angledSound d .corner lo hi) mapping16750 (inputs16750 d lo hi)
end Corner.Frozen
