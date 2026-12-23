module
public import FourHoles.Sharp.Input36250
public import FourHoles.Sharp.Part348
@[expose] public section
namespace Corner.Frozen
open FourHoles.CornerGeometry
theorem exclude (d : Drawing 22) (lo : Bottom d) (hi : Side d .corner) : False :=
  conclusion (inputs36468 d lo hi)
end Corner.Frozen
