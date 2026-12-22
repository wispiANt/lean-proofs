module

public import EH26.Answer71

@[expose] public section
noncomputable section
namespace EH26.Frame.Answer71
open Linear Std Lean.Grind Trajectory Cert50 Syntax60 Describe60 Pass62 Symbols61
open Sweep Sweep.Flags Sweep.Scalar Sweep.Scalar.Field.Uni R.Enum
open Chain65 (Prescription word)
open scoped Classical
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
variable {A B D : Type} [DecidableEq A] [DecidableEq B] [DecidableEq D] {n a c r : Nat}
  (q : Pivot.OrderTable (Order69.Label a)) (ord : Truth70.Valid q)
  (s : Schedule A) (z : Round A B) (ans : Cert64.Answer)
  (step : Cert64.Step) (T : Tests) (U : Ultra Trials) (hn : 0 < n)
  (base : Cert64.Base) (l : Block base.rows base.cols)
  (x : base.pattern.Data) (ts : List Cert64.Step) (endTests : Tests)
  (jobs : List (Truth65.Job base.alphabet))
  (accepted : (Truth65.assemble base ts endTests jobs).description.Accepts x)
  (mem : l ∈ base.lists)
  (P : Prescription A (Formal Nat R))
  (decode : Fin c → B) (code : B → Fin c)
  (rows : Slots68.Rows c a)
  (observations : List (List B × Term × Field.Sign × Truth67.Expr a))
  (m : Pivot57.Menu c r D (Fin a ⊕ Fin a) (Fin l.length))
  (legal : Fin c → Fin c → Bool) (o : Pivot.OrderTable (Fin a ⊕ Fin a))
set_option quotPrecheck false
local notation "C" => Table65.pass s z ans step T
local notation "h" => (accepted).1.2.1 l mem
local notation "u" => Slots68.menu C code rows observations
local notation "obs" => Marks68.observe l u (C).tests (C).l.back decode n
local notation "b" => Slots68.blocks l n (C).l.back rows obs
local notation "t" => Fit70.keysFor (C).l.back q n
local notation "β" => basis x l h
local notation "pr" => Order71.pre q l x h n C code rows
local notation "es" => Chain68.entries C pr t b β code

include ord in
theorem answer (div : Divisible (Formal Nat R)) {prev : Cert64.Chain A}
    (before : Chain65.Checks U hn div prev P)
    (inverse : ∀ y, decode (code y) = y)
    (dir : m.back = (C).l.back)
    (compat : ∀ y z, (C).l.prior y = (C).l.prior z → legal (code y) (code z) = true)
    (shape : Shape68.check C code rows = true)
    (fit : Fits m t (β).directions o n)
    (matched : Pivot67.Matches legal m t b n)
    (passed : Pivot.test m.table m.cat (β).directions o r = true)
    (made : Support71.Local prev)
    (signCheck : Marks68.check C u prev = true)
    (initial : ∀ old, Cert50.nonzero ((Order71.marks q l x h u (C).tests (C).l.back n (seed C n old))) =
      Cert50.nonzero (P (word n old)))
    (races : ∀ f : Nat → B, Race68.holds x (Race71.allTests (n:=n) q l u
      (fun i => f (pos (C).l.back n i.val)) (C).races))
    (check : Table66.checked s z ans step T = true)
    (size : step.alphabet ≤ base.alphabet)
    (included : Truth70.job q s z ans step T base l u ∈ jobs) :
    Chain65.Checks U hn div (.answer prev step C) (Chain65.afterAnswer div C es n) := by
  exact Answer71.extend q ord C U hn l x h P decode code rows observations m legal o div step
    before inverse dir compat (Shape68.sound C code rows shape) fit matched passed
    (fun _ => rfl) made signCheck initial races
    (Join71.verified q ord u s z ans step T base l x ts endTests jobs check size accepted included mem)

end EH26.Frame.Answer71
