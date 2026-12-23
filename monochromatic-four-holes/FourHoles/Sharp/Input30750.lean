module
public import FourHoles.Sharp.Input30500
public import FourHoles.Sharp.Side
@[expose] public section
namespace Corner.Frozen
open FourHoles.CornerGeometry
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
theorem mapping30750 : checkRows db symbols tags (angled .corner 22) 30750 250 = true := by decide +kernel
theorem inputs31000 (d : Drawing 22) (lo : Bottom d) (hi : Side d .corner) :
    Prefix (assignment d .corner symbols) db 31000 :=
  checked d .corner (angledSound d .corner lo hi) mapping30750 (inputs30750 d lo hi)
end Corner.Frozen
