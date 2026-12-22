module

public import EH26.Local55
public import EH26.Move55

/-! Instantiate the legal-rank translation with the actual matrix
and valuation atoms at the addresses of the stored scheme. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Response55
open Std Trajectory Gap45 Min47 Cell48 Cells Place49 Sweep49 Natural
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Cert50 Linear Sweep51 Option50 Sweep50 Rank54 Dispatch55
open Valued.Indexed hiding Index Source
open scoped Classical
attribute [local instance] Model.field Model.le Model.lt Model.law Model.linear Model.ordered
variable {A B F : Type} [DecidableEq B] [Lean.Grind.Field F] [LT F] [LE F]
  [LawfulOrderLT F] [IsLinearOrder F] [Lean.Grind.OrderedRing F]
  {s : Schedule A} {l : Round A B} {c : Index → B} {v : Index → Tape F}
  {iv : P.IVT F} {J : Window} {deg : Nat} {P : Placed s l c v iv J deg}
  {D : Ready P} (w : Witnesses D) (ps : Polys P)
local notation "K" => w.U.Power P.N.F

local notation "M" => Sweep51.scheme w ps
local notation "ν" => Natural.value K
variable (a : Entries (Group (w.U.Power P.N.F)))
local notation "E" => Cert50.Scheme.store M l.back a
local notation "emb55" => diagonal w.U (F:=P.N.F)

def atoms (m : Nat) : Atoms B where
  offer c b := Move55.optionTest w ps b (Slots55.alt M a m c b)
  protect b := Move55.safeTest w b (Slots55.offset M a m)

def move (m : Nat) := program w ps a (atoms w ps a m)

def transitions (m : Nat) := programs M l.back (move w ps a m)

variable {m : Nat} (size : ∀ x, (a.site x).length = m)
include size

theorem correct : Correct w ps a (atoms w ps a m) := by
  have lengths (i : Index) (b : B) : ((M).optionQ i b).length = (M).q.length := by
    change (qValues D ps (w.φ i b)).length = (qValues D ps emb55).length
    simp [qValues]
  constructor
  · intro x y z out b len len'
    obtain ⟨u,q⟩ := Slots55.option M l.back a size lengths x b
    simp only [evalAt,fieldsAt,Sweep53.physical_eq]
    exact Move55.optionTest_iff w ps (direction l.back x) y len z out len' _ _ b u q
  · intro x y z out len len' hy hout
    simp only [evalAt,fieldsAt,Sweep53.physical_eq]
    exact Move55.safeTest_iff w ps (direction l.back x) y len z out len' _ _
      (Slots55.current M l.back a size x) hy hout

theorem translated : Rank54.Local M l.back w.lifted E (move w ps a m) :=
  local_iff w ps a (correct w ps a size)

theorem bounded (nz : Nonzero (Group F)) (T : Tests) (sub : Word53.lower (transitions w ps a m) ⊆ T) :
    Checked T (Profile50.colors D) w.lifted E (Rank54.word T (transitions w ps a m)) ↔
      (M).Bounded ν :=
  Rank54.bounded_iff M l.back w.lifted E _ (Sweep53.laws w nz) (translated w ps a size) T sub

end EH26.Frame.Response55
