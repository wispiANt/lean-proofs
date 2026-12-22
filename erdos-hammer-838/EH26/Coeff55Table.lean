module

public import EH26.Coeff55Actual

/-! Use one table for the entire recipe and all strict comparisons. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Coeff55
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
open Lead52 Dominance53

variable (ps : Polys P) (a : Entries (Group (w.U.Power P.N.F))) (m : Nat)

structure Line where
  term : Term
  code : Roles P cs → Code P
  valid : Model56.Valid P cs.get term code
  start : Roles P cs
  expand : ∀ y, obs (tapes D cs.get) term y =
    evaluation (U D cs.get y) (List.finRange cs.length)
      (enumerate (List.finRange cs.length) start) (poly D ∘ code)
  idx : Roles P cs → Nat
  cover : ∀ j, ps[idx j]? = some (code j)
  choice : Choice (chart w cs ps a m code start idx)

variable {w cs ps a m}

def Line.recipe (r : Line w cs ps a m) :=
  entry _ (List.finRange cs.length) (width w ps a) r.choice

def Line.passes (r : Line w cs ps a m) :=
  accept (B:=B) _ (List.finRange cs.length) (width w ps a) r.choice

variable (w cs ps a m)

def Correct (ts : List Term) (rows : List (Line w cs ps a m)) :=
  rows.map Line.term = ts ∧ ∀ x : Selection D cs,
    (∀ tests, ∀ r ∈ rows, r.passes (selectedAt w cs ps a x tests).report) ∧
    (rows.map Line.recipe).map (decode w cs ps a x) = ts.map (fun t => mark w cs t x)

abbrev Table := ∀ colors : List B, List (Line w colors ps a m)

variable {w ps a m}

def recipe (tab : Table w ps a m) : Recipe B :=
  ⟨a.common.length,m,fun colors => (tab colors).map Line.recipe⟩

def check (tab : Table w ps a m) (s : Report B) :=
  ∀ colors, colors = s.colors → ∀ r ∈ tab colors, r.passes s

variable (w)

variable {w}

theorem both {ts : Tests} {tab : Table w ps a m}
    (h : ∀ colors, Correct w colors ps a m (termsAt ts colors.length) (tab colors)) :
    Computes w ts ps a (recipe tab) ∧ ∀ tests,
      Checked tests (Profile50.colors D) w.lifted ((scheme w ps).store l.back a) (check tab) := by
  constructor
  · intro xs inc
    let colors := xs.map (Profile50.colors D)
    let x : Selection D colors := ⟨xs,inc,rfl⟩
    have eq := ((h colors).2 x).2.trans (actual_eq w colors ts x)
    simpa only [Recipe.fill,recipe,List.map_map,Function.comp_def,List.flatMap_map,Lead52.decode,
      Lead52.packed,x,colors] using eq
  intro tests xs inc colors eq r mem
  have label : xs.map (Profile50.colors D) = colors := by
    simpa only [Slate.report,Cert50.selected,List.map_map,Function.comp_def] using eq.symm
  exact ((h colors).2 ⟨xs,inc,label⟩).1 tests r mem

end EH26.Frame.Coeff55
