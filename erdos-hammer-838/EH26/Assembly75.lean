module

public import EH26.Coverage72
public import EH26.Pass73
public import EH26.Sweep74

@[expose] public section
namespace EH26.Round72.Assembly
open Std EH26.Frame EH26.Trajectory Cert50 Cert64 Run70 Wire72 Describe60
open Sweep.Scalar Sweep.Scalar.Field.Uni
open Linear (Scalar)
open Geo.Words.Game.Translate Geo.Words.Game.Translate.Script EH25.Opt

/-! ### 3. The terminal check -/
section terminal
variable {u : Family} {B : Type} (m : Machine u B) (t : OptionTable u)
  (T : Tests) (σ : List B → List Field.Sign)

/-- One winning coherent profile has these signs on every tuple. -/
def Realized : Prop :=
  ∃ (U : Ultra Trials) (c : Index → B) (v : Index → Tape (Scalar U)),
    Index.painted c ∧ Profile m.schedule (m.Test t) c v ∧
    ∀ xs, Increasing xs →
      (Lead52.termsAt T xs.length).map (Valued.Menu.signs (read (xs.map v))) = σ (xs.map c)

variable [DecidableEq B] (a : Answer) (p : Step)

/-- The sign rows proposed by the last public answer. -/
def lastSigns (cs : List B) :=
  ((Table66.raw m.sched m.last a p T).recipe.table cs).map Prod.fst

/-- Last rows read from one winning profile pass the terminal check. -/
theorem terminal_of_realized (real : Realized m t (End66.tests m t) σ)
    (nodup : m.last.new.Nodup)
    (rows : ∀ z ∈ m.exams t, lastSigns m (End66.tests m t) a p z.1 = σ z.1) :
    End66.answerCheck m t a p (End66.tests m t) = true := by
  obtain ⟨U,c,v,dense,prof,sig⟩ := real
  simp only [End66.answerCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  refine ⟨nodup,fun z hz q hq => ?_⟩
  obtain ⟨xs,inc,col⟩ := Index.word dense z.1
  have e := sig xs inc
  have len : xs.length = z.1.length := by rw [← col,List.length_map]
  rw [col,len,← rows z hz] at e
  change End66.evaluate _ (lastSigns m (End66.tests m t) a p z.1) q = true
  rw [← e]
  refine (End66.canonical U m t hq _).mpr (prof.tests xs inc q ?_)
  rw [col]
  exact ((m.checklist t).covers z.1 q).mp hq

end terminal

/-! ### 4. Assembled certificates and decoder completeness -/
section complete
open R.Enum
variable {u : Family} (t : OptionTable u)

/-- The last public answer proposes the sign rows of one winning profile. -/
def FromProfile (a : Answer) (p : Step) : Prop :=
  letI := (interpreter t).eq
  let m := (Script.compile t).machine
  ∃ σ, Realized m t (Parser70.terminal t) σ ∧
    ∀ z ∈ m.exams t, lastSigns m (Parser70.terminal t) a p z.1 = σ z.1

end complete
end EH26.Round72.Assembly
