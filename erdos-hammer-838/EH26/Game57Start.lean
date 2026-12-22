module

public import EH26.Game57

@[expose] public section
set_option maxHeartbeats 1000000
set_option Elab.async false
noncomputable section
set_option linter.unusedSectionVars false
namespace EH26.Frame.Game57
open Std Trajectory Gap45 Min47 Cell48 Cells Place49 Sweep49 Natural
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Cert50 Linear Sweep51 Option50 Sweep50 Seed48 Rank54
open Valued.Indexed hiding Index Source
open Matrix54 Matrix54Span Initial54 Support56 AtlasVisit56
open scoped Classical
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
variable {A B F : Type} [DecidableEq B] [Lean.Grind.Field F] [LT F] [LE F]
  [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  {s : Schedule A} {l : Round A B} {c : Index → B} {v : Index → Tape F}
  {iv : P.IVT F} {J : Window} {deg : Nat} {P : Placed s l c v iv J deg}
  {D : Ready P} (w : Witnesses D) (ps : Polys P)
  {a : Entries (Group (w.U.Power P.N.F))} {m : Nat} (tab : Coeff55.Table w ps a m)
  {I : Type} (U : Ultra I)

open Erdos838.Sweep
variable (base : Fin P.m → Scalar U) (tp : Nat → Tape (Scalar U))

theorem pin {G : Type} [Zero G] (x y q : List G) (n : Nat)
    (len : q.length = x.length - n)
    (h : ∀ i (hi : i < (List.range' n (x.length - n)).length),
      (x ++ y).getD (List.range' n (x.length - n))[i] 0 = q.getD i 0) :
    x.drop n = q := by
  rw [← suffix x y]
  apply List.ext_getElem (by simp [len])
  intro i hi hj
  rw [List.getElem_map,h i]
  simp [List.getD_eq_getElem?_getD,hj]

end EH26.Frame.Game57
