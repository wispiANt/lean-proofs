module

public import EH26.Cert50Pivot
public import EH26.Option50Pivots

/-! Read observations in physical order on the deterministic profile.
The result is precisely the observation argument of the pivot clause,
independent of the other group entries in the ledger. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Option50
open Std Trajectory Gap45 Min47 Cell48 Cells Place49 Sweep49
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Lean.Grind.Preorder
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
variable {A B F : Type} [DecidableEq B] [Lean.Grind.Field F] [LT F] [LE F]
  [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  {s : Schedule A} {l : Round A B} {T : EndTest B} {c : Index → B} {v : Index → Tape F}
  {iv : P.IVT F} {J : Window} {deg : Nat} {P : Placed s l c v iv J deg}

variable {K : Type} [Lean.Grind.Field K] [LT K] [LE K] [LawfulOrderLT K]
  [IsLinearOrder K] [Lean.Grind.OrderedRing K]

open Natural
variable (D : Ready P) (f : Map P.N.F K)

theorem lower_eq {C A' Z Y : Type} (S : Cert50.Scheme K A' C (Group K) Z Y)
    (samples : List Index) (fixed : List (Nat × Nat)) (T : Cert50.Tests)
    (a : Cert50.Entries (Group K)) :
    Cert50.lower S l.back T
      (Cert50.copyTape f ∘ Profile50.tape D (Profile50.packet D samples fixed)) a =
    lower D f samples fixed T l.back := by
  funext xs
  simp only [Cert50.lower,Cert50.viewed,Cert50.selected,Cert50.turn,Cert50.parts_map,
    List.flatMap_map,lower,marks]
  apply congrArg (fun z => List.flatMap z (Cert50.parts (EH25.SweepOnline.orient l.back xs)))
  funext ys
  simp only [Cert50.actual,Profile50.tape,List.map_map,
    List.length_map,Function.comp_def,Profile50.involution]

end EH26.Frame.Option50
