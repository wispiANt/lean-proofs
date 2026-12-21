module

public import DebSokal.Forward.Coefficients
public import DebSokal.Forward.Checks.Increment
public import DebSokal.Forward.Checks.Offset
public import DebSokal.Forward.Checks.MixedAndIncrementSquare
public import DebSokal.Forward.Checks.OffsetSquareAndCubics
public import DebSokal.Forward.Checks.CubicsAndQuartics
public import DebSokal.Forward.Checks.HigherDegrees

/-!
# The forward triangle through order four

Collect all twenty-one coefficient inequalities from the six groups of checks. The
polynomial expansion gives the local assertion, and the normalized-row and rescaling
results give the forward determinant signs for arbitrary increasing row and column
selectors.
-/

@[expose] public section

noncomputable section
namespace DebSokal.Four
open Triangles Join Fwd

theorem all_signs (l : List ℝ) (hl : ∀ a ∈ l, 0 < a) : Signs l :=
  ⟨good01 l hl,
    good02 l hl,
    good03 l hl,
    good10 l hl,
    good11 l hl,
    good12 l hl,
    good13 l hl,
    good20 l hl,
    good21 l hl,
    good22 l hl,
    good23 l hl,
    good30 l hl,
    good31 l hl,
    good32 l hl,
    good33 l hl,
    good40 l hl,
    good41 l hl,
    good42 l hl,
    good50 l hl,
    good51 l hl,
    good60 l hl⟩

theorem forward_local : LocalForward := local_from_signs all_signs

theorem forward {u : ℝ} (hu : 1 ≤ u) {m : ℕ} (hm : m ≤ 4) :
    Supported (Deb.E u) m := forward_four forward_local hu hm

end DebSokal.Four
