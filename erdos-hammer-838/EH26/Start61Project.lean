module

public import EH26.Start61
public import EH26.Syntax60Project

@[expose] public section
set_option maxHeartbeats 1000000
noncomputable section
set_option linter.unusedSectionVars false
namespace EH26.Frame.Start61
open Syntax60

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

local notation "C" => Syntax60.project w ps tab T slots rules

theorem project_specs : specs C (Sweep53.specs w).width = Sweep53.specs w := by
  have eq : (List.finRange (Profile50.coeffs D).length).map (basisName w) =
      (Profile50.coeffs D).attach.map w.auxiliary.basis := by
    apply List.ext_getElem
    · simp
    intro i hi hj
    simp [basisName]
  unfold specs Sweep53.specs
  dsimp only [Syntax60.project]
  rw [eq]

end EH26.Frame.Start61
