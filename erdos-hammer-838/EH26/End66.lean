module

public import EH26.Chain65End

/-! Executable terminal tests. The deterministic last round has the same
alphabet as the preceding machine. Iterate over *indices* of that alphabet,
so the executable path needs no equality oracle on machine colors. -/

@[expose] public section
namespace EH26.Frame.End66
open Std Trajectory Linear Cert50
open Sweep.Scalar Sweep.Scalar.Field.Uni
open Geo.Words.Game.Translate Geo.Words.Game.Translate.Script EH25.Opt
open Cert64 (Cert readAt)
open Field (Sign)

def obs (p : Sentence) := (Valued.Formula.pure p).observations

/-- Reject incomplete sign tables even if the fallback sign would make
the Boolean evaluation succeed. -/
def evaluate (ts : List Term) (ss : List Sign) (p : Sentence) : Bool :=
  (obs p).all (fun t => ts.any (Field.Tree.same t)) &&
  judge (.pure p) ⟨(obs p).map (fun t => lookup Field.Tree.same .zero t ts ss),[]⟩

variable (U : Ultra Trials)

theorem evaluate_iff (ts : List Term) (p : Sentence) (e : Env (Scalar U)) :
    evaluate ts (ts.map (Valued.Menu.signs e)) p = true ↔
      obs p ⊆ ts ∧ p.holds (ops (Scalar U)) e := by
  have coverage : ((obs p).all (fun t => ts.any (Field.Tree.same t))) = true ↔ obs p ⊆ ts := by
    simp only [List.all_eq_true,List.any_eq_true,Field.Tree.same_iff,List.subset_def]
    simp
  simp only [evaluate,Bool.and_eq_true,coverage]
  apply and_congr_right
  intro subset
  have rows : (obs p).map (fun t =>
      lookup Field.Tree.same .zero t ts (ts.map (Valued.Menu.signs e))) =
      (obs p).map (Valued.Menu.signs e) :=
    List.map_congr_left fun t h => lookup_map _ Field.Tree.same_iff _ t ts (subset h) _
  have answers : answersFor (valuation U) e [] (.pure p) =
      ⟨(obs p).map (Valued.Menu.signs e),[]⟩ := by
    simp only [answersFor,no_rows,List.map_nil]; rfl
  rw [rows,← answers,judge_eq,← Valued.pure_iff (valuation U) (Linear.ivt U) e (Valued.coordinate []) p]
  exact iff_of_eq (congrArg (· = true)
    (Valued.Menu.run_eq (valuation U) e [] (obs p) (Valued.Formula.pure p).reduce
      (List.Subset.refl _)))

theorem evaluate_ok (ts : List Term) (ss : List Sign) (p : Sentence)
    (e : Env (Scalar U)) (eq : ts.map (Valued.Menu.signs e) = ss)
    (ok : evaluate ts ss p = true) : p.holds (ops (Scalar U)) e := by
  subst ss
  exact ((evaluate_iff U ts p e).mp ok).2

def signs (d : Cert64.Fixed) (ks : List Nat) := (readAt d.rows ks []).map Prod.fst

variable {u : Family} {B : Type} (m : Machine u B) (a : OptionTable u)
  (T : Tests) (d : Cert64.Fixed)

/-- A canonical list for a certificate writer. The length tag keeps unary
and binary observations separate. -/
def tests : Tests :=
  (m.exams a).flatMap fun z => z.2.observations.map fun t => (z.1.length,t)

theorem covers {cs : List B} {p : Sentence} (h : p ∈ m.checks a cs) :
    obs p ⊆ Lead52.termsAt (tests m a) cs.length := by
  have he := (m.exams_iff a cs (.pure p)).mpr ⟨p,((m.checklist a).covers cs p).mp h,rfl⟩
  intro t ht
  have mem : (cs.length,t) ∈ tests m a :=
    List.mem_flatMap.mpr ⟨_,he,List.mem_map.mpr ⟨_,ht,rfl⟩⟩
  exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨mem,by simp⟩,rfl⟩

theorem canonical {cs : List B} {p : Sentence} (h : p ∈ m.checks a cs)
    (e : Env (Scalar U)) :
    let ts := Lead52.termsAt (tests m a) cs.length
    evaluate ts (ts.map (Valued.Menu.signs e)) p = true ↔ p.holds (ops (Scalar U)) e :=
  (evaluate_iff U _ _ e).trans (and_iff_right (covers m a h))

end EH26.Frame.End66
