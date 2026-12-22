module

public import EH26.Forward56
public import EH26.Support56Maps
public import EH26.Transition56Base
public import EH26.Visit56

/-! A passing ranked
transition test and a passing incoming point give, in the concrete
atlas of Atlas56 and before the answer is chosen:

* the incoming frame and its coefficient record,
* one move,
* for every compatible label an outgoing frame whose option column is
  valid with the values stored in the report, and
* the protection condition of every requested earlier position, stated
  for the atlas change of frame.

The protection condition preserves every protected earlier column
and its values. All group data are read from the given entries `g`;
nothing is re-lifted. -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false
namespace EH26.Frame.AtlasVisit56
open Std Trajectory Gap45 Min47 Cell48 Cells Place49 Sweep49 Natural
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Cert50 Linear Sweep51 Option50 Sweep50 Rank54 Dispatch55
open Valued.Indexed hiding Index Source
open Matrix54 Matrix54Span Initial54 Support56
open scoped Classical
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
variable {A B F : Type} [DecidableEq B] [Lean.Grind.Field F] [LT F] [LE F]
  [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  {s : Schedule A} {l : Round A B} {c : Index → B} {v : Index → Tape F}
  {iv : P.IVT F} {J : Window} {deg : Nat} {P : Placed s l c v iv J deg}
  {D : Ready P} (w : Witnesses D) (ps : Polys P)
open Response55
variable (a : Entries (Group (w.U.Power P.N.F)))
  {K G : Type} [Lean.Grind.Field K] [LT K] [LE K]
  [LawfulOrderLT K] [IsLinearOrder K] [Lean.Grind.OrderedRing K]
  [Lean.Grind.IntModule G] [LE G] [LT G] [LawfulOrderLT G] [IsLinearOrder G]
  [Lean.Grind.OrderedAdd G] (ν : Valuation K G)
  (paint : Index → B) (tape : Index → Tape K) (g : Entries G) (xs : List Index)

local notation "W" => world (Value55.data xs tape g)

/-- The entries of site `k` as a group environment. -/
def site (k : Fin xs.length) : Nat → G :=
  Valued.coordinate (g.common ++ g.site (xs.get k))

/-- A column read at a fixed offset. -/
def colAt (u : Nat → G) (off n : Nat) : Col G n := fun r => u (off + r.val)

/-- A record read at a fixed offset. -/
def listAt (u : Nat → G) (off n : Nat) : List G := List.ofFn fun k : Fin n => u (off + k.val)

theorem listAt_slots (u : Nat → G) (off n : Nat) : atSlots u off (listAt u off n) := by
  intro i
  exact List.getElem_ofFn ..

theorem world_base (k : Fin xs.length) :
    W (.base ()) [k] = (read [tape (xs.get k)], site g xs k) := by
  simp [world,Value55.data,site]

end EH26.Frame.AtlasVisit56
