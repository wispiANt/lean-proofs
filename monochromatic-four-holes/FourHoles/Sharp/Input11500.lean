module
public import FourHoles.Sharp.Input11250
public import FourHoles.Sharp.Side
@[expose] public section
namespace Corner.Frozen
open FourHoles.CornerGeometry
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000
theorem mapping11500 : checkRows db symbols tags (angled .corner 22) 11500 250 = true := by decide +kernel
theorem inputs11750 (d : Drawing 22) (lo : Bottom d) (hi : Side d .corner) :
    Prefix (assignment d .corner symbols) db 11750 :=
  checked d .corner (angledSound d .corner lo hi) mapping11500 (inputs11500 d lo hi)
end Corner.Frozen
