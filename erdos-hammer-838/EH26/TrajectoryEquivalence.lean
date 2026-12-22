module

public import EH26.SweepSearch
public import EH26.TrajectorySound

/-! Equivalence with the actual abstract markedness predicate. The field
and initial symbolic rendering are the only inputs to the trajectory
criterion. A finite positive search still needs a complete decoder. -/

@[expose] public section
noncomputable section
namespace EH26.Trajectory.VisitTree
open EH25.SweepCodes EH26.Sweep.Scalar
open EH26.Sweep.Scalar.Field.Uni
open Std

variable {A D U Z B C S W V T F L E : Type} [Lean.Grind.Field F] [LT F]
  {p : Spec A D U Z B C S W V} {a : Render p (ops F) T}
  (as : List A) (t : Table A D U)

namespace Board
variable (d : Board a L)

def sentences : List L → List Sentence
  | [x] => [d.single t x]
  | [x,y] => [d.pair t x y]
  | _ => []

def checklist : Checklist (d.Test t) where
  checks := d.sentences t
  covers w q := by
    constructor
    · intro h
      unfold sentences at h
      split at h
      · obtain rfl := List.mem_singleton.mp h
        exact .one _
      · obtain rfl := List.mem_singleton.mp h
        exact .two _ _
      contradiction
    intro h
    cases h <;> simp [sentences]

end Board

variable [Inhabited Z] [DecidableEq A]

theorem arbitrary_model [Lean.Grind.Field E] [LT E] [LE E] [LawfulOrderLT E]
    [IsLinearOrder E] [Lean.Grind.OrderedRing E] (ivt : P.IVT E)
    (a : Render p (ops R) T)
    (c : Index → (compile a as t).Color) (v : Index → Tape E)
    (dense : Index.painted c)
    (h : Profile (compile a as t).schedule ((compile a as t).board.Test t) c v) :
    p.sweepWin as t := by
  intro n _
  exact (compile_iff a as t n).mp
    (h.sound ((compile a as t).board.checklist t) dense R.ivt ivt n)

end EH26.Trajectory.VisitTree
end
