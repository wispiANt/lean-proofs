module

public import EH26.Truth67Menu

/-! Compile both branches of the typed schedule from finite data.
The caller has no field for supplying queries, terminal tests or truth tables. -/

@[expose] public section
namespace EH26.Frame.Payload67
open Std Trajectory Cert50 Search57 Cert64 Sweep.Flags Describe60
open Sweep.Scalar Sweep.Scalar.Field.Uni Valued.Indexed Valued.Indexed.Flat
open Geo.Words.Game.Translate Geo.Words.Game.Translate.Script EH25.Opt
set_option maxHeartbeats 2000000
variable {A B : Type} [DecidableEq B]

def clauses : List (B × Nat × Valued.Formula) → Search58.Raw B
  | [] => .literal true
  | (b,n,f)::rest =>
    .both (.neg (.both (.guard (.paint fun cs => decide (cs = [b])) [0])
      (.neg (Search58.fields n (.atom () [0] f))))) (clauses rest)

def raw (p : Det53.Plan B) : Search58.Raw B :=
  Search58.fields p.shared (.both (.atom () [] p.common) (.neg (.block 1 (.neg (clauses p.sites)))))

omit [DecidableEq B] in
theorem fields (n : Nat) (x : Search58.Raw B) (y : Word53.Source B)
    (h : Search58.forget x = Combined55.ranked y) :
    Search58.forget (Search58.fields n x) = Combined55.ranked (Det53.bindF n y) := by
  induction n <;> simp_all only [Search58.fields,Search58.forget,Combined55.ranked,Det53.bindF]

theorem clauses_eq (xs : List (B × Nat × Valued.Formula)) :
    Search58.forget (clauses xs) = Combined55.ranked (Det53.clauses xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨b,n,f⟩
    have e := fields (B:=B) n (.atom () [0] f) (.atom () [0] f) rfl
    simp only [clauses,Det53.clauses,Search58.forget,Combined55.ranked,Guard.meaning,
      decide_eq_true_eq,ih,e]

theorem raw_eq (p : Det53.Plan B) :
    erase ((raw p).compile ()) = (Combined55.ranked p.source).compile () := by
  rw [Search58.compile_eq]
  apply congrArg (fun q : Rank54.Program B => q.compile ())
  apply fields
  simp only [Search58.forget,Combined55.ranked,clauses_eq]

end EH26.Frame.Payload67
