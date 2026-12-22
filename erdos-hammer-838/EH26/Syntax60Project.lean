module

public import EH26.Syntax60

@[expose] public section
set_option maxHeartbeats 1000000
noncomputable section
set_option linter.unusedSectionVars false
namespace EH26.Frame.Syntax60

open Erdos838.Sweep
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
variable (T : Tests) (slots : Slots B) (rules : Rules B)

def project : Cert A B where
  s := s
  l := l
  n := width (.play s l) deg
  m := P.m
  d := P.N.vs.length
  k := (Profile50.coeffs D).length
  layout := P.layout
  ref b z j := (w.auxiliary.ref b z j).choose
  matrix := w.auxiliary.matrix
  basis := basisName w
  region := w.auxiliary.cell
  terms := D.V.es.map (Initial54.expr (Profile50.coeffs D) P.m P.N.vs.length)
  polys := ps
  target p := Field.Uni.sign (poly D p)
  program := Round55.full w ps a m
  priorTests := T
  slots := slots
  rules := rules
  recipe := Coeff55.recipe tab
  names cs := (tab cs).map Coeff55.Line.term
  races cs := (tab cs).map fun r =>
    Coeff55.races _ (List.finRange cs.length) (Coeff55.width w ps a) r.choice

local notation "C" => project w ps tab T slots rules

variable (base : Fin P.m → Scalar U)

theorem project_check (r : Report B) :
    (C).check r ↔ Coeff55.check tab r := by
  simp only [Cert.check,project,List.forall_mem_map,Coeff55.check,Coeff55.Line.passes,
    Coeff55.accept]

end EH26.Frame.Syntax60
