module

public import EH26.Cert64

/-! Interpret finite pass data on the actual alphabets supplied by the
translation. Build the chain from the end so adjacent test lists agree. -/

@[expose] public section
noncomputable section
namespace EH26.Frame.Cert64
open Trajectory Cert50 Linear
open Sweep.Scalar Sweep.Scalar.Field.Uni
open Geo.Words.Game.Translate Geo.Words.Game.Translate.Script EH25.Opt
open scoped Classical
variable {A B : Type} (s : Schedule A) (l : Round A B)

def ordinal (b : B) := l.new.idxOf b

def bounded (n i : Nat) : Fin (n+1) := ⟨i % (n+1),Nat.mod_lt _ (by omega)⟩

namespace Answer
variable (a : Answer)

def color (b : B) := a.colors[ordinal l b]?.getD ({} : Color)

end Answer

def Fixed.plan (d : Fixed) : Det53.Plan B :=
  ⟨d.shared,d.common,l.new.map fun b =>
    (b,l.width,d.sites[ordinal l b]?.getD (.pure (.truth false)))⟩

def Fixed.recipe (d : Fixed) (p : Step) : Recipe B :=
  ⟨p.oldCommon,p.oldLocal,fun cs => readAt d.rows (cs.map (ordinal l)) []⟩

/-- The tree keeps typed alphabets and both ends of each test boundary. -/
inductive Chain : Type → Type 1 where
  | start (tests : Tests) : Chain Unit
  | answer {A B : _} (prev : Chain A) (step : Step) (cert : Syntax60.Cert A B) : Chain B
  | fixed {A B : _} (prev : Chain A) (step : Step) (round : Round A B) (plan : Det53.Plan B)
      (recipe : Recipe B) (tests : Tests) : Chain B

def Chain.schedule : {L : Type} → Chain L → Schedule L
  | _, .start _ => .start
  | _, .answer prev _ c => .play prev.schedule c.l
  | _, .fixed prev _ r _ _ _ => .play prev.schedule r

def Chain.tests : {L : Type} → Chain L → Tests
  | _, .start T | _, .fixed _ _ _ _ _ T => T
  | _, .answer _ _ c => c.priorTests

def Chain.linked : {L : Type} → Chain L → Prop
  | _, .start _ => True
  | _, .answer prev _ c => prev.linked ∧ prev.schedule = c.s ∧
      prev.tests = Boundary60.lower c.tests
  | _, .fixed prev _ _ plan _ _ => prev.linked ∧ prev.tests = Word53.lower plan.source

variable {u : Family} (a : OptionTable u) (c : Cert)

def depth : {L : Type} → Schedule L → Nat
  | _, .start => 0
  | _, .play t _ => depth t + 1

end EH26.Frame.Cert64
