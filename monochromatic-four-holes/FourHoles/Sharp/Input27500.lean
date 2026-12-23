module
public import FourHoles.Sharp.Input27250
public import FourHoles.Sharp.Side
@[expose] public section
namespace Corner.Frozen
open FourHoles.CornerGeometry
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
theorem mapping27500 : checkRows db symbols tags (angled .corner 22) 27500 250 = true := by decide +kernel
theorem inputs27750 (d : Drawing 22) (lo : Bottom d) (hi : Side d .corner) :
    Prefix (assignment d .corner symbols) db 27750 :=
  checked d .corner (angledSound d .corner lo hi) mapping27500 (inputs27500 d lo hi)
end Corner.Frozen
