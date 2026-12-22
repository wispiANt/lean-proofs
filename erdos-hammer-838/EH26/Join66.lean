module

public import EH26.End66All
public import EH26.Join65
public import EH26.Table66Chain
public import EH26.Truth66Local

/-! Generate an answered job directly from the typed schedule, step data
and charts. The same generated program supplies the lower test list and
the ranked checks. -/

@[expose] public section
namespace EH26.Frame.Join66
open Std Trajectory Cert50 Search57 Cert64 Sweep.Flags Describe60
open Sweep.Scalar Sweep.Scalar.Field.Uni
open Valued.Indexed Valued.Indexed.Flat
set_option maxHeartbeats 2000000
variable {A B J : Type} [da : DecidableEq A] [db : DecidableEq B]
  (s : Schedule A) (l : Round A B) (a : Answer) (p : Step) (T : Tests)
  (b : Base) (block : R.Enum.Block b.rows b.cols)
  (charts : (z : Pattern B) → Truth66.Chart block J z)
local notation "C" => Table65.pass s l a p T

def job : Truth65.Job b.alphabet :=
  let P := Table66.pass s l a p T
  let packets := Truth66.packets block P.tests charts
  ⟨Guard B,Rank65.pull (Join65.decode l b) (oracle (Truth64.lookups block packets)),
    Table66.program s l a p T⟩

theorem job_eq (nd : l.new.Nodup) :
    job s l a p T b block charts =
      Join65.job s l a p T b block (Truth66.packets block (C).tests charts) := by
  cases Subsingleton.elim da (Classical.typeDecidableEq A)
  cases Subsingleton.elim db (Classical.typeDecidableEq B)
  classical
  unfold job
  erw [Table66.pass_eq _ _ _ _ _ nd,Table66.program_eq _ _ _ _ _ nd]
  rfl

variable (x : b.pattern.Data) (ts : List Step) (endTests : Tests) (jobs : List (Truth65.Job b.alphabet))
  (w : Slate B (Formal Nat R)) (ms : Word53.Label w.report.colors.length → Field.Sign × Formal Nat R)

theorem validate
    (check : Table66.checked s l a p T = true) (size : p.alphabet ≤ b.alphabet)
    (ok : (Truth65.assemble b ts endTests jobs).description.Accepts x)
    (included : job s l a p T b block charts ∈ jobs)
    (mem : block ∈ b.lists)
    (test : w.tests = (Word53.labels (C).tests w.report.colors.length).map ms)
    (zero : ∀ q, (ms q).1 = .zero → (ms q).2 = 0)
    (aligned : Uses (fun _ n _ => ∀ z ∈ patterns (Join65.alphabet l) n,
      ∀ f : Fin z.r → Fin w.report.colors.length,
      (∀ i j, i < j → f i < f j) →
      (∀ i, z.colors[i.val]? = some (w.report.colors.get (f i))) →
      Truth66.Realizes block x (ok.1.2.1 block mem) (C).tests charts w ms z f)
        (Join65.ranked s l a p T)) :
    Round62.Generated (C) a.width ∧ Rank54.word (C).tests (C).program w.report := by
  obtain ⟨nd,len,_⟩ := (Table66.checked_iff s l a p T).mp check
  rw [job_eq s l a p T b block charts nd] at included
  rw [len] at size
  exact Join65.validated s l a p T b block _ size x ts endTests jobs ok included mem w
    (Truth66.localized block x _ _ charts w ms test zero _ _ aligned)

end EH26.Frame.Join66
