module

public import EH26.End66
public import EH26.Table66

/-! The last move admits a deterministic plan. Also allow the general
answered encoding, reading its signs from generated coefficient rows. -/

@[expose] public section
namespace EH26.Frame.End66
open Std Trajectory Linear Cert50
open Sweep.Scalar Sweep.Scalar.Field.Uni
open Geo.Words.Game.Translate Geo.Words.Game.Translate.Script EH25.Opt
open Cert64 (Cert Step Answer)
open Field (Sign)
variable {u : Family} {B : Type} (m : Machine u B) (a : OptionTable u)
  (b : Answer) (p : Step) (T : Tests)

def answerCheck [DecidableEq B] : Bool :=
  decide m.last.new.Nodup &&
    let q := Table66.raw m.sched m.last b p T
    (m.exams a).all fun z =>
      let ts := Lead52.termsAt T z.1.length
      let ss := (q.recipe.table z.1).map Prod.fst
      (m.checks a z.1).all (evaluate ts ss)

theorem answerSize (cs : List B) :
    (((Table65.raw m.sched m.last b p T).recipe.table cs).map Prod.fst).length =
      (Lead52.termsAt T cs.length).length := by
  rw [List.length_map]
  exact List.length_map _

theorem answerCheck_ok [DecidableEq B] (ok : answerCheck m a b p T = true)
    (cs : List B) (q : Sentence) (hq : q ∈ m.checks a cs) :
    evaluate (Lead52.termsAt T cs.length)
      (((Table65.raw m.sched m.last b p T).recipe.table cs).map Prod.fst) q = true := by
  have he := (m.exams_iff a cs (.pure q)).mpr ⟨q,((m.checklist a).covers cs q).mp hq,rfl⟩
  simp only [answerCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  have h := ok.2 _ he q hq
  rw [Table66.raw_eq _ _ _ _ _ ok.1] at h
  exact h

end EH26.Frame.End66
