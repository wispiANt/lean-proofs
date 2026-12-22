module

public import EH26.TrajectoryLast

/-! Convert the actual sweep game of EH25, including the two terminal
witness sorts, to the ordered-field trajectory game. -/

@[expose] public section
noncomputable section
namespace EH26.Trajectory.VisitTree
open EH25.SweepOrder EH25.SweepCodes EH26.Sweep.Scalar
open EH26.Sweep.Scalar.Field.Uni
variable {A D U Z B C S W V T F L : Type} [Lean.Grind.Field F] [LT F]
  {p : Spec A D U Z B C S W V} (a : Render p (ops F) T) [DecidableEq A]
  (as : List A) (t : Table A D U)

structure Target where
  Color : Type
  board : Board a Color

namespace Target
variable {a}
def schedule (g : Target a) := Schedule.play g.board.sched g.board.last
def atCount (g : Target a) (n : Nat) :=
  Wins (F:=F) (List.range n) g.schedule (terminal (g.board.Test t) (List.range n))

end Target

namespace Board
variable {a}

def finish : {L : Type} → Board a L → List Nat → Target a
  | L, d, [] => ⟨L,d⟩
  | _, d, k::ks => finish (d.step t as k) ks

theorem finish_iff [Inhabited Z] (n : Nat) (d : Board a L) (ks : List Nat) :
    (d.finish as t ks).atCount t n ↔ Wins (List.range n) d.sched (d.position t as n ks) := by
  induction ks generalizing L with
  | nil =>
    change Wins (F:=F) (List.range n) (.play d.sched d.last)
      (terminal (d.Test t) (List.range n)) ↔ _
    rw [Wins]
    have e : d.position t as n [] = d.last.predecessor (F:=F) (List.range n)
        (terminal (d.Test t) (List.range n)) := by
      funext r v
      exact propext (d.end_eq t n r v)
    rw [e]
  | cons k ks ih => rw [finish,ih,d.prepend t as n k ks]

end Board

def compile := (first a t.1.1).finish as t (List.range as.length)

theorem compile_iff [Inhabited Z] (n : Nat) :
    (compile a as t).atCount t n ↔
      (p.moves.many (expand t)).batch (runs as (chrono t) n)
        (p.tests.goal n (expand t)) (p.initialC (expand t)) (p.initialS (expand t)) := by
  rw [compile,Board.finish_iff,← Game.play_batch]
  rfl

end EH26.Trajectory.VisitTree
