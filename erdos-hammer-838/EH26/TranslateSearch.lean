module

public import EH26.TranslatePresentation

/-! Separate finite table enumeration and the executable stage from
the ordered-field data in the semantic presentation. -/

@[expose] public section
namespace EH26.Geo.Words.Game.Translate
open EH25.Opt EH25.SweepOrder EH25.SweepCodes EH26.Sweep.Scalar
open Field.Uni (R)
open Render (Schedule)
variable {u : Family}

open EH26.Trajectory

abbrev OptionTable (u : Family) := Table (Node u) (Slot u) (Label u)

def alternatives (u : Family) : List (OptionTable u) :=
  let as := nodes u
  let ds := List.finRange u.types.length
  (EH25.SweepCodes.tables as ds (labels u)).filter
    (EH25.SweepCodes.test as ds (diagonal (precedence u)))

theorem alternatives_eq (u : Family) : alternatives u = (presentation u).tables := rfl

end EH26.Geo.Words.Game.Translate
