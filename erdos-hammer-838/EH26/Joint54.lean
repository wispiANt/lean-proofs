module

public import EH26.Bounded54
public import EH26.Initial54Point
public import EH26.Matrix54Span

@[expose] public section
noncomputable section
namespace EH26.Frame.Joint54
open Std Trajectory Gap45 Min47 Cell48 Cells Place49 Sweep49 Natural
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Cert50 Linear Sweep51 Option50 Sweep50 Lead52 Dominance53
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
variable {A B F : Type} [Lean.Grind.Field F] [LT F] [LE F]
  [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
variable {K : Type} [Lean.Grind.Field K] [LT K] [LE K]
  [LawfulOrderLT K] [IsLinearOrder K] [Lean.Grind.OrderedRing K]

theorem both (p q : Word53.Source B) (c : Index → B) (v : Index → Tape K)
    (a : Entries (Group K)) (xs : List Index) :
    Word53.holds (.both p q) c v a xs ↔ Word53.holds p c v a xs ∧ Word53.holds q c v a xs := by
  simp only [Word53.holds,Valued.Indexed.Source.holds,forall_and]

variable [DecidableEq B]
  {s : Schedule A} {l : Round A B} {c : Index → B} {v : Index → Tape F}
  {iv : P.IVT F} {J : Window} {deg : Nat} {P : Placed s l c v iv J deg}
  {D : Ready P} (w : Witnesses D) (ps : Polys P)

def source (m : Nat) : Word53.Source B :=
  .both (Sweep53.source w) (.both (Matrix54.source w ps)
    (.both (Matrix54Span.source w) (Initial54.source w ps m)))

theorem checked (nz : Nonzero (Group F)) (a : Entries (Group (w.U.Power P.N.F))) :
    let p := source w ps a.common.length
    Checked (Word53.lower p) (Profile50.colors D) w.lifted ((scheme w ps).store l.back a)
      (Word53.word p) := by
  intro p xs _
  apply (Word53.word_iff (Sweep53.laws w nz) _ _ _ _ _).mpr
  unfold p source
  rw [both,both,both]
  exact ⟨Sweep53.holds w _ xs,Matrix54.holds w ps _ xs,Matrix54Span.holds w _ xs,
    Initial54.holds w ps a xs⟩

end EH26.Frame.Joint54
