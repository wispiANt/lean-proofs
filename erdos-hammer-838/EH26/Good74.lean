module

public import EH26.Build74
public import EH26.Pass73
public import EH26.Sweep74

/-! The parts of a packet which builds are good exactly when each stage
satisfies pivot, race and word conditions on actual lists of records.
Together with `witness` no compiled job, seed or sign test is left. -/

@[expose] public section
namespace EH26.Frame.Records74
open Std Trajectory Cert50 Cert64 Describe60 Sweep Sweep.Flags Run70 Wire72 Test69
open Sweep.Scalar Sweep.Scalar.Field.Uni R.Enum Erdos838.Group
open scoped Pivot
set_option maxHeartbeats 3000000
variable {a : Nat} (O : Pivot.OrderTable (Order69.Label a)) (ord : Truth70.Valid O)
  (b : Base) (l : Block b.rows b.cols) (x : b.pattern.Data) (h : Independent x l)

section stage
variable {A B : Type} [DecidableEq A] [DecidableEq B] (s : Schedule A) (z : Round A B)

/-- The three conditions for a public answer. -/
def Answered (v : Input a) (ans : Answer) (T : Tests) : Prop :=
  let C := Table65.pass s z ans v.step T
  let u := Slots68.menu C (code z) (v.rows z.new.length) (v.obs z)
  let m := Pivot69.menu l u C.tests z.back (decode z) (v.rows z.new.length) (legal z)
  (∀ w, ¬Fails (Pivot.weighted m.table)
    (Pivot.reader (direction l x h) (Fit70.order z.back O)) (Pivot69.cap C.tests) w) ∧
  Race71.Tested O l x u C ∧
  ∀ cs : List B, Rank54.word C.tests C.program (Truth70.slate O l x h u cs C.tests).report

/-- The two conditions for a private sweep. -/
def Swept (W : Round A A) (w : Input a) (d : Answer) (T : Tests) : Prop :=
  let D := Table66.raw s W d w.step T
  let u := Last70.menu W w
  Race71.Tested O l x u D ∧
  ∀ cs : List A, Word53.word (Fixed67.plan D).source
    (Truth70.slate O l x h u cs (Word53.lower (Fixed67.plan D).source)).report

def Holds (v : Stage a) (T : Tests) : Prop :=
  let C := Table66.pass s z v.ans v.row.step T
  Answered O b l x h s z v.row v.ans T ∧
  ∀ w, v.aux = some w → Swept O b l x h s (Aux71.sweep C w.back w.width) w.row w.ans C.tests

include ord in
theorem push_good (v : Stage a) (T : Tests) (q : Output b.alphabet a A) (out : Output b.alphabet a B)
    (ok : Run72.push O b l s z v T q = some out) :
    (∀ p ∈ out.parts, Local72.Good b x p) ↔
      Holds O b l x h s z v T ∧ ∀ p ∈ q.parts, Local72.Good b x p := by
  obtain ⟨row,ans,aux⟩ := v
  cases aux with
  | none =>
    simp only [Run72.push,Run71.push] at ok
    split at ok
    · rename_i flags
      cases Option.some.inj ok
      simp only [Pass69.localOK,Bool.and_eq_true,decide_eq_true_eq] at flags
      rw [List.forall_mem_cons,
        Pass73.good_iff O ord s z ans row.step T b l x h _ _ flags.1.1.1.1 flags.1.1.1.2]
      simp only [Holds,Answered,reduceCtorEq,false_implies,implies_true,and_true]
    · contradiction
  | some w =>
    simp only [Run72.push,Pair72.push] at ok
    split at ok
    · rename_i flags
      cases Option.some.inj ok
      simp only [Pass69.localOK,Fixed72.localOK,Bool.and_eq_true,decide_eq_true_eq] at flags
      rw [List.forall_mem_cons,List.forall_mem_cons,
        Pass73.good_iff O ord s z ans row.step T b l x h _ _ flags.1.2.1.1.1 flags.1.2.1.1.2,
        Sweep74.good_iff O ord s _ _ _ _ b l _ x h flags.1.1.1.1.1.2]
      simp only [Holds,Answered,Swept,Option.some.injEq,forall_eq',and_assoc]
    · contradiction
end stage

/-- Each stage of a packet satisfies its own conditions. -/
def HoldsAll : {Y : Type} → [DecidableEq Y] → Schedule Y → List (Stage a) → Tests → Prop
  | _, _, .play s z, v::vs, T =>
    letI := Table66.priorEq z
    Holds O b l x h s z v T ∧ HoldsAll s vs (Run72.lower s z v T)
  | _, _, _, _, _ => True

include ord in
theorem build_good {Y : Type} [inst : DecidableEq Y] (s : Schedule Y) (vs : List (Stage a))
    (T : Tests) (out : Output b.alphabet a Y) (ok : Run72.build O b l s vs T = some out) :
    (∀ p ∈ out.parts, Local72.Good b x p) ↔ HoldsAll O b l x h s vs T := by
  revert inst out
  induction s generalizing vs T with
  | start =>
    intro inst out ok
    cases vs with
    | nil => cases Option.some.inj ok; simp [HoldsAll]
    | cons => cases ok
  | play s z ih =>
    intro inst out ok
    letI := Table66.priorEq z
    cases vs with
    | nil => cases ok
    | cons v vs =>
      simp only [Run72.build] at ok
      obtain ⟨q,made,last⟩ := Option.bind_eq_some_iff.mp ok
      rw [push_good O ord b l x h s z v T q out last,ih vs _ q made]
      rfl

section witness
open Geo.Words.Game.Translate Geo.Words.Game.Translate.Script EH25.Opt
variable {u : Family} (t : OptionTable u)

theorem independent (p : Packet) (y : (base p).pattern.Data) (ok : (base p).pattern.Valid y) :
    Independent y (block p) := ok.2.1 _ (by simp [Wire72.block,Wire72.base,Wire70.base,Base.pattern]; exact List.mem_singleton.mpr rfl)

/-- Fill any static packet. It is a witness as soon as its last answer
passes the terminal check and one matrix satisfies each stage. -/
theorem coverage (p : Packet) (O : Pivot.OrderTable (Order69.Label (p.2.1+1)))
    (valid : Truth70.Valid O) :
    letI := (interpreter t).eq
    let m := (Script.compile t).machine
    let T := Parser70.terminal t
    ∀ (V : Free (p.2.1+1) m.schedule), StaticAll (base p) m.schedule (inputs p) T →
    (∃ v vs, inputs p = v::vs ∧ End66.answerCheck m t v.ans v.row.step T = true) →
    ∃ (us : List (Stage (p.2.1+1))) (out : Output (base p).alphabet (p.2.1+1) _),
      fillAll O (base p) (block p) m.schedule V (inputs p) T = some (us,out) ∧
      ((∃ (y : (base p).pattern.Data) (ok : (base p).pattern.Valid y),
          HoldsAll O (base p) (block p) y (independent p y ok) m.schedule us T) →
        Decoder72.Mixed t) := by
  letI := (interpreter t).eq
  dsimp only
  intro V static last
  obtain ⟨us,out,made,built,_,_⟩ := build_ok O (base p) (block p) _ V (inputs p) _ static
  obtain ⟨rs,out',made',wit⟩ := witness t p O valid V static
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (made.symm.trans made'))
  refine ⟨_,_,made,?_⟩
  rintro ⟨y,ok,holds⟩
  refine (Local72.mixed_iff t).mpr ⟨(p.1,⟨p.2.1,rs⟩),O,wit last ⟨y,ok,?_⟩⟩
  exact (build_good O valid _ _ y (independent p y ok) _ _ _ _ built).mpr holds

end witness
end EH26.Frame.Records74
