module
public import FourHoles.Sharp.Input25000
public import FourHoles.Sharp.Side
@[expose] public section
namespace Corner.Frozen
open FourHoles.CornerGeometry
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
theorem mapping25250 : checkRows db symbols tags (angled .corner 22) 25250 250 = true := by decide +kernel
theorem inputs25500 (d : Drawing 22) (lo : Bottom d) (hi : Side d .corner) :
    Prefix (assignment d .corner symbols) db 25500 :=
  checked d .corner (angledSound d .corner lo hi) mapping25250 (inputs25250 d lo hi)
end Corner.Frozen
