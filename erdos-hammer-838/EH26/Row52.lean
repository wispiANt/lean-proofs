module

public import EH26.Stored52

/-! One constant sign and one integer row suffice for a test on
every selection of the same color pattern. Include nonzero coefficient
codes for that pattern before choosing the report offsets. -/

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

open EH26.Sweep.Scalar.Field (Sign)
abbrev RowTest := Sign × Threshold

def mark (t : Term) (x : Selection D cs) :=
  let z := t.eval (ops P.N.F) (Trajectory.read (x.val.map (active D)))
  (sign z,(embedded (diagonal w.U)).apply (Valued.value (Natural.value P.N.F) z))

def decode (ps : Polys P) (a : Entries (Group (w.U.Power P.N.F))) (x : Selection D cs)
    (r : RowTest) :=
  (r.1,Linear.root (Natural.divisible w.ivK) (packed w cs ps a x) r.2)

def termsAt (tests : Tests) (n : Nat) :=
  (tests.filter (fun p => p.1 == n)).map Prod.snd

theorem actual_eq (tests : Tests) (x : Selection D cs) :
    (termsAt tests cs.length).map (fun t => mark w cs t x) =
      Cert50.actual tests (priorTape w) x.val := by
  rw [priorTape,actual_map]
  simp only [termsAt,remap,Cert50.actual,List.map_map,len cs x]
  rfl

def patterns (bs : List B) : Nat → List (List B)
  | 0 => [[]]
  | n+1 => bs.flatMap fun b => (patterns bs n).map (b::·)

omit [DecidableEq B] in
theorem listed (bs : List B) (full : ∀ b, b ∈ bs) :
    cs ∈ patterns bs cs.length := by
  induction cs with
  | nil => exact .head _
  | cons b cs ih => exact List.mem_flatMap.mpr ⟨b,full b,List.mem_map.mpr ⟨_,ih,rfl⟩⟩

end EH26.Frame.Lead52
