module

public import EH26.JointBisection
public import EH26.JointConvention
public import EH26.JointSupply

/-! End-to-end estimates. The runtime argument is the positive Boolean
stream t. Its proof of Access is erased. Geometry and soundness enter
only correctness, including the identification of the three versions
of the planar count. -/

@[expose] public section
namespace EH26.Joint
open EH26.Geo.RealPlane (rawF)
open EH26.Tail EH26.Original EH26.Cofinal

def Count (f : Nat → Nat) :=
  f = includingEmpty ∨ f = rawF ∨ f = polygonMin ∨ f = Geo.g

theorem Count.eq {f : Nat → Nat} (h : Count f) :
    Geo.cuts (normalized f) = Geo.tests := by
  rcases h with rfl|rfl|rfl|rfl
  · exact including_eq
  · exact nonempty_eq
  · exact polygon_eq
  · rfl

variable (t : Test) (a : Access t)

def estimate := center (box t a)

end EH26.Joint
