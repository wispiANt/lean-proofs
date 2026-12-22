module

public import EH26.Boundary60

/-! Physical interpretation of a recovered sweep. -/

@[expose] public section
set_option maxHeartbeats 1000000
noncomputable section
set_option linter.unusedSectionVars false
namespace EH26.Frame.Boundary60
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
variable (ix : Index → Nat)

def State {G : Type} [Lean.Grind.IntModule G] [LT G] (s : Schedule A)
    (T : Tests) (xs : List Index) (pos : Index → Nat) (color : Index → A)
    (marks : Marks G) : Goal A K := fun r t =>
  (∀ x ∈ xs, ∀ y ∈ xs, pos x = pos y → x = y) ∧
  (∀ x ∈ xs, r (pos x) = color x) ∧
  (∀ x ∈ xs, Typed s (t (pos x))) ∧
  Agree ((parts xs).flatMap (Value55.actual V T (t ∘ pos))) marks

def lower (T : Tests) : Tests := T.map fun a => (a.1,Subst.term Subst.shift a.2)

theorem lower_eq (T : Tests) (t : Index → Tape K) (xs : List Index) :
    Value55.actual V (lower T) t xs =
      Value55.actual V T (Trajectory.push (fun _ => 0) ∘ t) xs := by
  simp only [Value55.actual,lower,List.filter_map,List.map_map,Function.comp_def]
  have h := Subst.shift_ok (xs.map t)
  rw [List.map_map] at h
  exact List.map_congr_left fun p _ => by simp only [Subst.eval h,Function.comp_def]

end EH26.Frame.Boundary60
