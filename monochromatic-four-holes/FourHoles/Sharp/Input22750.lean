module
public import FourHoles.Sharp.Input22500
public import FourHoles.Sharp.Side
@[expose] public section
namespace Corner.Frozen
open FourHoles.CornerGeometry
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
theorem mapping22750 : checkRows db symbols tags (angled .corner 22) 22750 250 = true := by decide +kernel
theorem inputs23000 (d : Drawing 22) (lo : Bottom d) (hi : Side d .corner) :
    Prefix (assignment d .corner symbols) db 23000 :=
  checked d .corner (angledSound d .corner lo hi) mapping22750 (inputs22750 d lo hi)
end Corner.Frozen
