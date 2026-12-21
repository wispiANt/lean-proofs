module

public import TreeSwitchZero.FormsPaired

@[expose] public section


/-! Ordered top wedges in a fixed enumeration of the chart directions. -/
namespace TreeSwitchZero.Residue.Forms
open Matrix
noncomputable section
variable {J ι R : Type} [Fintype J]

def wedgeMatrix [Zero R] (w : ι → J → R) (l : List ι) : Matrix J J R :=
  Matrix.of fun i j => ((l.map w)[(Fintype.equivFin J i).val]?.getD 0) j

variable [DecidableEq J] [CommRing R]

def wedge (w : ι → J → R) (l : List ι) := (wedgeMatrix w l).det

end
end TreeSwitchZero.Residue.Forms
