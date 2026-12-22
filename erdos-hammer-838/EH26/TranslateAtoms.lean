module

public import EH26.TranslateCandidates

/-! Once a terminal answer sheet is fixed, every terminal constraint
is a single polynomial sign on one or two colors. No query on group
values is used by an initial sheet. -/

@[expose] public section
namespace EH26.Geo.Words.Game.Translate.Script
open EH26.Trajectory EH26.Sweep EH26.Sweep.Scalar
open EH25.SweepOrder EH25.SweepCodes EH25.Opt
open Trajectory.VisitTree (node paths cells)
open Field.Uni (R)
variable {u : Family}

open Frame Frame.Linear Valued Valued.Menu Std
open Field (Sign)
variable {L : Type}


theorem no_rows (p : Sentence) : (Valued.Formula.pure p).menu.rows = [] := by
  have h (ts : List Term) (q : Field.Tree Bool) :
      (ofTest ts (Valued.Test.ofTree q)).rows = [] := by
    induction q with
    | leaf => rfl
    | ask t f ih => simp only [Valued.Test.ofTree,ofTest,Valued.Menu.rows,ih,List.append_nil]
  exact h _ _

end EH26.Geo.Words.Game.Translate.Script
