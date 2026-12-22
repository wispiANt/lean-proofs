module

public import EH26.Alphabet75
public import EH26.Records75
public import EH26.Step81

/-! Every pass of a schedule on one line. A public pass is answered. The
deterministic private row after it is answered as well, which gives its
recipe and frames, and then only the older passes are kept. This is the
continuation past a private sweep: the next public pass starts from the
tape, the entries and the profile that remain. -/

@[expose] public section
set_option maxHeartbeats 2000000
noncomputable section
namespace EH26.Frame.Plan81
open Std Trajectory Cert50 Natural Linear Free80 Cert64
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Records75 (Embeds)
open Geo.Words.Game.Translate.Script (DistinctAll)

/-- The finite answers of one stage: public pass and private sweep. -/
structure Code where
  ans : Answer
  step : Step
  width : Nat
  dans : Answer
  dstep : Step

variable {A B C : Type}

namespace Code
variable (q : Code) (s : Schedule A) (z : Round A B) (T : Tests)

/-- The public pass. -/
def pass [DecidableEq B] : Syntax60.Cert A B := Table66.pass s z q.ans q.step T
/-- The private row, wide enough for the reads of the answer. -/
def sweep [DecidableEq B] : Round A A := Aux71.sweep (q.pass s z T) z.back q.width
/-- The private sweep. -/
def rest [DecidableEq A] [DecidableEq B] : Syntax60.Cert A A :=
  Table66.raw s (q.sweep s z T) q.dans q.dstep (q.pass s z T).tests
/-- The tests which are left for the older passes. -/
def lower [DecidableEq A] [DecidableEq B] : Tests :=
  Word53.lower (Fixed67.plan (q.rest s z T)).source
end Code

/-- A pass D of the schedule is the supply S on this line. -/
structure Fit {X Y : Type} {L : Line C} (up : Y → C) (down : C → Y) (T : Tests)
    (D : Syntax60.Cert X Y) (S : Supply L.iv L.c) : Prop where
  recipe : S.recipe = D.recipe.pull down
  tests : S.tests = T
  canonical : S.κ = up ∘ down
  common : S.new.common.length = D.recipe.oldCommon + D.size
  width : S.width = Fill62.block D
  stored : Menu76.Stored (c:=down ∘ L.c) D.layout.dim D.l.new D.recipe.oldLocal D.size S.new.site

theorem Fit.move {X Y : Type} {L M : Line C} {up : Y → C} {down : C → Y} {T : Tests}
    {D : Syntax60.Cert X Y} {S : Supply L.iv L.c} (h : Fit up down T D S) (m : Move L M) :
    Fit up down T D (moved m S) := by
  refine ⟨h.recipe,h.tests,h.canonical,(moved_common m S).trans h.common,h.width,?_⟩
  have k := Stage77.stored_moved h.stored m.ix (embedded m.f).apply (embedded m.f).zero
  have e : down ∘ M.c = (down ∘ L.c) ∘ m.ix := by rw [m.col]; rfl
  rw [e]
  exact k

theorem sweep_det [DecidableEq B] (s : Schedule A) (z : Round A B) (ans : Answer) (p : Step)
    (T : Tests) (k : Nat) :
    Aux71.sweep (Table66.pass s z ans p T) z.back k = Profile50.det z k := rfl

/-- An answered pass is a supply on the new line. -/
theorem Answered81.supply [DecidableEq B] {s : Schedule A} {l : Round A B} {T : Tests} {m : Nat}
    {L M : Line C} {«recall» : C → B} {v : Index → Tape L.F} {old : Entries (Group L.F)} {u : Rules C}
    {mv : Move L M} {ans : Answer} {p : Step} {k : Nat} {new : Entries (Group M.F)}
    {w : Index → Tape M.F} (one : Answered81 s l «recall» T m v old u M mv ans p k new w)
    (h : Complete (.play s l) «recall» L.iv T L.c v old u) (up : B → C) (left : ∀ b, «recall» (up b) = b) :
    ∃ S : Supply M.iv M.c, Fit up «recall» T (Table66.pass s l ans p T) S ∧ S.tape = mv.tape v ∧
      S.old = mv.entries old ∧ S.new = new :=
  ⟨{ B := B, s := .play s l, «recall» := «recall», sec := up, left := left, tests := T
     tape := mv.tape v, old := mv.entries old, new := new
     recipe := (Table66.pass s l ans p T).recipe.pull «recall»
     width := Fill62.block (Table66.pass s l ans p T), size := one.size
     profile := mv.profile h.profile, exact := one.exact.pull «recall» },
    ⟨rfl,rfl,rfl,one.common,rfl,one.stored⟩,rfl,rfl,rfl⟩

/-- One stage on a line: its finite answers, accepted by the static checks,
its two passes, and what they satisfy on every selection. -/
structure Head (L : Line C) [DecidableEq A] [DecidableEq B] (s : Schedule A) (z : Round A B)
    (e : Embeds C B) (T : Tests) where
  code : Code
  pub : Supply L.iv L.c
  priv : Supply L.iv L.c
  checked : Table66.checked s z code.ans code.step T = true
  fixed : Fixed67.checked s (code.sweep s z T) code.dans code.dstep (code.pass s z T).tests = true
  body : code.step.body = .inl code.ans
  dbody : code.dstep.body = .inl code.dans
  public_fit : Fit e.up e.down T (code.pass s z T) pub
  private_fit : Fit (e.before z).up (e.before z).down (code.pass s z T).tests (code.rest s z T) priv
  /-- The private sweep starts from the entries which the public pass left. -/
  linked : priv.old = pub.new
  /-- The public word program and winners hold on the private tape. -/
  words : Checked (code.pass s z T).tests (e.down ∘ L.c) priv.tape priv.old
    (fun r => Rank54.word (code.pass s z T).tests (code.pass s z T).program r ∧
      (code.pass s z T).check r)

/-- A stage moves with its line. The finite answers do not change. -/
def Head.move {L M : Line C} [DecidableEq A] [DecidableEq B] {s : Schedule A} {z : Round A B}
    {e : Embeds C B} {T : Tests} (h : Head L s z e T) (m : Move L M) : Head M s z e T where
  code := h.code
  pub := moved m h.pub
  priv := moved m h.priv
  checked := h.checked
  fixed := h.fixed
  body := h.body
  dbody := h.dbody
  public_fit := h.public_fit.move m
  private_fit := h.private_fit.move m
  linked := congrArg m.entries h.linked
  words := m.checked e.down h.words

theorem Embeds.onto {F Y : Type} (e : Embeds F Y) : Function.Surjective e.down :=
  fun y => ⟨e.up y,e.legal y⟩

/-- All stages of a schedule on one line, from the last public pass down to
the start. The tests of a stage are those which the stage above it leaves. -/
inductive Chain (L : Line C) : {Y : Type} → [DecidableEq Y] → Schedule Y → Embeds C Y → Tests →
    Type 1
  | start [DecidableEq Unit] {e : Embeds C Unit} {T : Tests} : Chain L .start e T
  | play {A B : Type} [DecidableEq B] {s : Schedule A} {z : Round A B} {e : Embeds C B} {T : Tests}
      (h : letI := Table66.priorEq z; Head L s z e T)
      (rest : letI := Table66.priorEq z; Chain L s (e.before z) (h.code.lower s z T)) :
      Chain L (.play s z) e T

def Move.refl (L : Line C) : Move L L where
  f := ⟨id,fun _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩
  ix := id
  mono _ _ h := h
  col := rfl

end EH26.Frame.Plan81
