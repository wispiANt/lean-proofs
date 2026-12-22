module

public import EH26.Answer71Step

/-! The accepted description contains the actual job and both scalar tests.
The existing suffix of jobs and extra scalar conditions may be arbitrary. -/

@[expose] public section
namespace EH26.Frame.Pass71
open Linear Std Trajectory Cert50 Describe60 Pass62 Symbols61
open Sweep Sweep.Flags Sweep.Scalar Sweep.Scalar.Field.Uni R.Enum Test69
open Chain65 (Prescription word)
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option quotPrecheck false
variable {A B D : Type} [DecidableEq A] [DecidableEq B] [DecidableEq D] {n a r : Nat}
  (O : Sweep.Pivot.OrderTable (Order69.Label a)) (ord : Truth70.Valid O)
  (s : Schedule A) (z : Round A B) (ans : Cert64.Answer)
  (step : Cert64.Step) (T : Tests)
  (base : Cert64.Base) (l : Block base.rows base.cols)
  (ts : List Cert64.Step) (endTests : Tests)
  (jobs : List (Truth65.Job base.alphabet))
  (rows : Slots68.Rows z.new.length a)
  (observations : List (List B × Term × Field.Sign × Truth67.Expr a))
  (m : Pivot57.Menu z.new.length r D (Fin a ⊕ Fin a) (Fin l.length))
  (o : Pivot.OrderTable (Fin a ⊕ Fin a))

def clauses (C : Syntax60.Cert A B) :=
  [Test69.scalar l m o,Race71.scalar O l (Slots68.menu C (code z) rows observations) C]

def assemble (C : Syntax60.Cert A B) :=
  let u := Slots68.menu C (code z) rows observations
  Truth65.assemble (attach base (clauses O z base l rows observations m o C)) ts endTests
    (Truth70.job O s z ans step T base l u :: jobs)

noncomputable section
open scoped Classical
variable (U : Ultra Trials) (hn : 0 < n) (x : base.pattern.Data)
  (mem : l ∈ base.lists) (P : Prescription A (Formal Nat R))
local notation "C" => Table65.pass s z ans step T
local notation "u" => Slots68.menu C (code z) rows observations
local notation "obs" => Marks68.observe l u (C).tests (C).l.back (decode z) n
local notation "b" => Slots68.blocks l n (C).l.back rows obs
local notation "t" => Fit70.keysFor (C).l.back O n
local notation "recordFor" => assemble O s z ans step T base l ts endTests jobs rows observations m (Fit70.order z.back O)
local notation "runtime" => Table66.pass s z ans step T



local notation "flags" => Pass69.localOK s z ans step T base rows observations
local notation "tests" => clauses O z base l rows observations m (Fit70.order z.back O) C
variable (h : Independent x l)
local notation "β" => basis x l h
local notation "pr" => Order71.pre O l x h n C (code z) rows
local notation "es" => Chain68.entries C pr t b β (code z)

include ord mem in
theorem answer (div : Divisible (Formal Nat R)) {prev : Cert64.Chain A}
    (before : Chain65.Checks U hn div prev P)
    (made : Support71.Local prev)
    (ok : flags runtime prev = true)
    (acc : (recordFor runtime).description.Accepts x)
    (dir : m.back = z.back)
    (nd : m.labels.list.Nodup)
    (zero : ∀ i side j k v, k < m.arity i → m.entry i side (.inl j) k v = 0)
    (matched : Pivot67.Matches (legal z) m t b n)
    (initial : ∀ old, Cert50.nonzero (
      (Order71.marks O l x h u (C).tests (C).l.back n (seed C n old))) =
      Cert50.nonzero (P (word n old))) :
    Chain65.Checks U hn div (.answer prev step C) (Chain65.afterAnswer div C es n) := by
  simp only [Pass69.localOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨check,size⟩,shape⟩,signs⟩ := ok
  have e := Table66.pass_eq s z ans step T ((Table66.checked_iff _ _ _ _ _).mp check).1
  rw [e] at shape signs acc
  have cond := (Test69.checked base tests x acc.1).2
  have pass := (Test69.scalar_iff l x h m (Fit70.order z.back O)).mp
    (cond _ List.mem_cons_self)
  have race := Race71.sound O ord l x h u s z ans step T
    (cond _ (List.mem_cons_of_mem _ List.mem_cons_self))
  exact Answer71.answer O ord s z ans step T U hn (attach base tests) l x ts endTests
    (Truth70.job O s z ans step T base l u :: jobs) acc mem P (decode z) (code z) rows observations
    m (legal z) (Fit70.order z.back O) div before (inverse z) dir (compatible z) shape
    (Fit70.fits z.back O m _ n ⟨ord.irr,ord.total,ord.trans⟩ nd zero) matched pass made signs initial (race n)
    check size List.mem_cons_self

end
end EH26.Frame.Pass71
