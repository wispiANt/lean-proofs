module
public import FourHoles.Sharp.Input14000
public import FourHoles.Sharp.Side
@[expose] public section
namespace Corner.Frozen
open FourHoles.CornerGeometry
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
theorem mapping14250 : checkRows db symbols tags (angled .corner 22) 14250 250 = true := by decide +kernel
theorem inputs14500 (d : Drawing 22) (lo : Bottom d) (hi : Side d .corner) :
    Prefix (assignment d .corner symbols) db 14500 :=
  checked d .corner (angledSound d .corner lo hi) mapping14250 (inputs14250 d lo hi)
end Corner.Frozen
