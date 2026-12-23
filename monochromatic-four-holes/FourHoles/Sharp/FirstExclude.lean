module
public import FourHoles.Sharp.FirstInput0
public import FourHoles.Sharp.FirstPart0
@[expose] public section
namespace Corner.First
open FourHoles.CornerGeometry
theorem exclude (d : Drawing 9) (lo : Bottom d) (hi : Side d .first) : False :=
  conclusion (inputs502 d lo hi)
end Corner.First
