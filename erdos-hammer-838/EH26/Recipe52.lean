module

public import EH26.Row52

/-! Collect the finite test arities before choosing the shared polynomial list.
Report offsets can then be chosen for any width of the old entries. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Lead52
open Std Trajectory Gap45 Min47 Cell48 Cells Place49 Sweep49 Natural
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Lean.Grind.Preorder (lt_trans)
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
variable {A B F : Type} [DecidableEq B] [Lean.Grind.Field F] [LT F] [LE F]
  [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  {s : Schedule A} {l : Round A B} {c : Index → B} {v : Index → Tape F}
  {iv : P.IVT F} {J : Window} {deg : Nat} {P : Placed s l c v iv J deg}
  {D : Ready P} (w : Sweep50.Witnesses D) (cs : List B)
open Cert50 Linear Sweep51 Option50

def Computes (tests : Tests) (ps : Polys P) (a : Entries (Group (w.U.Power P.N.F))) (r : Recipe B) :=
  ∀ xs, Increasing xs →
      let b := (scheme w ps).store l.back a
      r.fill (Natural.divisible w.ivK) b.common
        (xs.map (fun i => (Profile50.colors D i,b.site i))) = Cert50.actual tests (priorTape w) xs

end EH26.Frame.Lead52
