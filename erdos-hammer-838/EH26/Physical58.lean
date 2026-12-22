module

public import EH26.AssembleVisit
public import EH26.Game57Start
public import EH26.Pivot57
public import EH26.Project57
public import EH26.Terminal57

/-! Physical interpretation of a recovered sweep. -/

@[expose] public section
set_option maxHeartbeats 1000000
noncomputable section
set_option linter.unusedSectionVars false
namespace EH26.Frame.Physical58
open Game57 EH25.SweepOnline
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

local notation "K" => Scalar U
local notation "V" => valuation U

variable (base : Fin P.m → Scalar U)

open Erdos838.Sweep

open Erdos838.Sweep Terminal57

variable (T : Tests) (ix : Index → Nat)

variable (r : Nat → A) (v0 : Nat → Tape (Scalar U))

theorem selected_eq (c d : Index → B) (u t : Index → Tape K) (g : Entries (Gamma U))
    (xs : List Index) (agree : ∀ x ∈ xs, c x = d x ∧ u x = t x) :
    Value55.selected V T c u g xs = Value55.selected V T d t g xs := by
  unfold Value55.selected
  congr 1
  · exact List.map_congr_left fun x hx => by rw [(agree x hx).1]
  · rw [List.flatMap_def,List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro ys hy
    have eq : ys.map u = ys.map t := List.map_congr_left fun x hx =>
      (agree x ((parts_mem.mp hy).subset hx)).2
    rw [Value55.actual,Value55.actual,eq]

end EH26.Frame.Physical58
