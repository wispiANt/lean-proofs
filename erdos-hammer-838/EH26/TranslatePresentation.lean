module

public import EH26.TranslateProject

/-! The concrete presentation for chronological markedness. The only
remaining input to the trajectory search is a total certificate decoder
and its adequacy over the specified profile model. -/

@[expose] public section
namespace EH26.Geo.Words.Game.Translate
open EH25.Opt EH25.SweepOrder EH25.SweepCodes EH26.Sweep.Scalar
open Field.Uni (R)
open Render (Schedule)
variable {u : Family}

open EH26.Trajectory

theorem marked_iff (u : Family) : Marked u ↔ (spec u).marked :=
  ⟨to_marked,of_marked⟩

noncomputable def presentation (u : Family) : Presentation u where
  Name := Node u
  Copy := Slot u
  Label := Label u
  Move := Move u R
  Reply := Bit u
  Record := Record u
  Saved := Saved u R
  Common := Point2 R
  Private := Bands u R
  Symbolic := Saved u Term
  spec := spec u
  scalar := rendering u
  names := nodes u
  copies := List.finRange u.types.length
  nameEq := inferInstanceAs (DecidableEq (Node u))
  copyEq := inferInstanceAs (DecidableEq (Slot u))
  filler := ⟨fun _ _ => 0⟩
  unique := (Render.distinct _).1
  allNames := all_nodes
  allCopies := Sweep.Pivot.fin_mem
  correct := marked_iff u

theorem criterion {v : Ultra Trials} (h : Fine v) (u : Family) :
    Marked u ↔ ∃ t ∈ (presentation u).tables, (presentation u).admits v t :=
  (presentation u).criterion h

end EH26.Geo.Words.Game.Translate
