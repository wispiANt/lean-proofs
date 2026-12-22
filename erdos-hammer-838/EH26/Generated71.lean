module

public import EH26.Pass71
public import EH26.Seed71Answer

/-! Generate the order, pivot menu, truth job and finite race tests from
the same rows. Acceptance supplies the scalar facts for every length. -/

@[expose] public section
namespace EH26.Frame.Generated71
open Linear Std Trajectory Cert50 Describe60 Pass62 Symbols61
open Sweep Sweep.Flags Sweep.Scalar Sweep.Scalar.Field.Uni R.Enum Test69
open Chain65 (Prescription word)
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option quotPrecheck false
variable {A B : Type} [DecidableEq A] [DecidableEq B] {n a : Nat}
  (O : Sweep.Pivot.OrderTable (Order69.Label a)) (ord : Truth70.Valid O)
  (s : Schedule A) (z : Round A B) (ans : Cert64.Answer)
  (step : Cert64.Step) (T : Tests)
  (base : Cert64.Base) (l : Block base.rows base.cols)
  (ts : List Cert64.Step) (endTests : Tests)
  (jobs : List (Truth65.Job base.alphabet))
  (rows : Slots68.Rows z.new.length a)
  (observations : List (List B × Term × Field.Sign × Truth67.Expr a))
def build (raw : Syntax60.Cert A B) :=
  let u := Slots68.menu raw (code z) rows observations
  let m := Pivot69.menu l u raw.tests z.back (decode z) rows (legal z)
  Pass71.assemble O s z ans step T base l ts endTests jobs rows observations m
    (Fit70.order z.back O) (Table66.pass s z ans step T)

def record := build O s z ans step T base l ts endTests jobs rows observations
  (Table66.pass s z ans step T)

noncomputable section
open scoped Classical
variable (U : Ultra Trials) (hn : 0 < n) (x : base.pattern.Data)
  (mem : l ∈ base.lists) (P : Prescription A (Formal Nat R))
local notation "C" => Table65.pass s z ans step T
local notation "u" => Slots68.menu C (code z) rows observations
local notation "obs" => Marks68.observe l u (C).tests (C).l.back (decode z) n
local notation "b" => Slots68.blocks l n (C).l.back rows obs
local notation "t" => Fit70.keysFor (C).l.back O n
local notation "m" => Pivot69.menu l u (C).tests z.back (decode z) rows (legal z)
local notation "recordFor" => record O s z ans step T base l ts endTests jobs rows observations
local notation "runtime" => Table66.pass s z ans step T
local notation "flags" => Pass69.localOK s z ans step T base rows observations
variable (h : Independent x l)
local notation "β" => basis x l h
local notation "pr" => Order71.pre O l x h n C (code z) rows
local notation "es" => Chain68.entries C pr t b β (code z)

include ord mem in
theorem answer (div : Divisible (Formal Nat R)) {prev : Cert64.Chain A}
    (before : Chain65.Checks U hn div prev P)
    (made : Support71.Local prev)
    (ok : flags runtime prev = true)
    (acc : (recordFor).description.Accepts x)
    (initial : ∀ old, Cert50.nonzero (
      (Order71.marks O l x h u (C).tests (C).l.back n (seed C n old))) =
      Cert50.nonzero (P (word n old))) :
    Chain65.Checks U hn div (.answer prev step C) (Chain65.afterAnswer div C es n) := by
  have parts := ok
  simp only [Pass69.localOK,Bool.and_eq_true] at parts
  have nd := ((Table66.checked_iff _ _ _ _ _).mp parts.1.1.1).1
  have eq := Table66.pass_eq s z ans step T nd
  unfold record at acc
  rw [eq] at parts acc
  have align := Support71.aligned z C u rows prev rfl nd parts.1.2 made parts.2
  exact Pass71.answer O ord s z ans step T base l ts endTests jobs rows observations m U hn x mem
    P h div before made ok acc rfl
    (Pivot69.nd l z.back u (C).tests (decode z) rows (legal z))
    (Pivot69.z l z.back u (C).tests (decode z) rows (legal z))
    (Order71.matched O l u (C).tests z.back (decode z) rows (legal z) n align) initial

variable {X : Type} {c : Nat} (D : Syntax60.Cert X A)
  (read : Fin c → A) (write : A → Fin c) (rs : Slots68.Rows c a)
  (os : List (List A × Term × Field.Sign × Truth67.Expr a))
local notation "v" => Slots68.menu D write rs os
local notation "priorObs" => Marks68.observe l v D.tests D.l.back read n
local notation "priorBlocks" => Slots68.blocks l n D.l.back rs priorObs
local notation "oldEntries" => Chain68.entries D (Order71.pre O l x h n D write rs)
  (Fit70.keysFor D.l.back O n) priorBlocks β write

include ord mem in
theorem adjacent (div : Divisible (Formal Nat R))
    {prev : Cert64.Chain X} {p : Cert64.Step}
    (before : Chain65.Checks U hn div (.answer prev p D) (Chain65.afterAnswer div D oldEntries n))
    (made : Support71.Local (.answer prev p D))
    (ok : flags runtime (.answer prev p D) = true)
    (acc : (recordFor).description.Accepts x)
    (seedOK : Seed69.checkRows runtime l (Slots68.menu runtime (code z) rows observations)
      v D.recipe (D.priorTests.map Prod.fst) = true) :
    Chain65.Checks U hn div (.answer (.answer prev p D) step C) (Chain65.afterAnswer div C es n) := by
  have parts := ok
  simp only [Pass69.localOK,Bool.and_eq_true] at parts
  rw [Table66.pass_eq s z ans step T ((Table66.checked_iff _ _ _ _ _).mp parts.1.1.1).1] at seedOK
  exact answer O ord s z ans step T base l ts endTests jobs rows observations U hn x mem
    _ h div before made ok acc
    (Seed71.afterAnswer O ord C D l x h u read write rs os div made seedOK)

end
end EH26.Frame.Generated71
