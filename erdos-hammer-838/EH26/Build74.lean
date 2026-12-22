module

public import EH26.Coverage72
public import EH26.Push74

/-! Sign and seed tests never obstruct a packet. Choose the columns of
every stage, freely at records which are not canonical extensions, and
let the observations be generated. The whole schedule then builds, and a
witness needs only the terminal check and one matrix good for each part. -/

@[expose] public section
namespace EH26.Frame.Records74
open Std Trajectory Cert50 Truth67 Linear Run70 Cert64 Test69 Wire72
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni R.Enum
variable {a : Nat}

/-- Columns of each stage at the records of the next one. -/
def Free (a : Nat) : {Y : Type} → Schedule Y → Type
  | _, .start => Unit
  | Y, .play s _ => Free a s × (Y → List (Expr a))

variable (O : EH26.Sweep.Pivot.OrderTable (Order69.Label a)) (b : Base) (l : Block b.rows b.cols)

def StaticAll : {Y : Type} → [DecidableEq Y] → Schedule Y → List (Stage a) → Tests → Prop
  | _, _, .start, [], _ => True
  | _, _, .start, _::_, _ => False
  | _, _, .play _ _, [], _ => False
  | _, _, .play s z, v::vs, T =>
    letI := Table66.priorEq z
    Static b s z v T ∧ StaticAll s vs (Run72.lower s z v T)

/-- Fill from the first stage on. Each stage reads the one before it. -/
def fillAll : {Y : Type} → [DecidableEq Y] → (s : Schedule Y) → Free a s → List (Stage a) →
    Tests → Option (List (Stage a) × Output b.alphabet a Y)
  | _, _, .start, _, _, T => some ([],⟨.start T,[]⟩)
  | _, _, .play _ _, _, [], _ => none
  | _, _, .play s z, V, v::vs, T =>
    letI := Table66.priorEq z
    (fillAll s V.1 vs (Run72.lower s z v T)).bind fun r =>
      let w := fill s z v T r.2.top V.2
      (Run72.push O b l s z w T r.2).map fun o => (w::r.1,o)

/-- The filled packet differs only in its observations. -/
def Kept (v w : Stage a) : Prop :=
  ∃ os : Observations Nat a, ∃ f : Private a → Observations Nat a,
    w = { row := { v.row with observations := os }, ans := v.ans,
          aux := v.aux.map fun p => { p with row := { p.row with observations := f p } } }

inductive KeptAll : List (Stage a) → List (Stage a) → Prop
  | nil : KeptAll [] []
  | cons {v w vs ws} : Kept v w → KeptAll vs ws → KeptAll (v::vs) (w::ws)

theorem kept {A B : Type} [DecidableEq A] [DecidableEq B] (s : Schedule A) (z : Round A B)
    (v : Stage a) (T : Tests) (q : Top a A) (V : B → List (Expr a)) :
    Kept v (fill s z v T q V) := ⟨_,fun p => (before s z v T q p).row.observations,rfl⟩

theorem packed {v w : Stage (a+1)} (h : Kept v w) (r : Raw a) (e : Wire72.stage r = v) :
    ∃ r', Wire72.stage r' = w := by
  obtain ⟨os,f,rfl⟩ := h
  subst v
  obtain ⟨⟨x,y,_⟩,aux⟩ := r
  cases aux with
  | none => exact ⟨((x,y,os),none),rfl⟩
  | some p =>
    obtain ⟨back,width,x',y',o⟩ := p
    exact ⟨((x,y,os),some (back,width,x',y',f ⟨back,width,Wire70.input a (x',y',o),x'.1.2.2⟩)),rfl⟩

theorem build_ok {Y : Type} [inst : DecidableEq Y] (s : Schedule Y) (V : Free a s)
    (vs : List (Stage a)) (T : Tests) (ok : StaticAll b s vs T) :
    ∃ us out, fillAll O b l s V vs T = some (us,out) ∧
      Run72.build O b l s us T = some out ∧ Ready out.top T ∧ KeptAll vs us := by
  revert inst
  induction s generalizing vs T with
  | start =>
    intro inst ok
    cases vs with
    | nil => exact ⟨[],_,rfl,rfl,rfl,.nil⟩
    | cons => exact ok.elim
  | play s z ih =>
    intro inst ok
    letI := Table66.priorEq z
    cases vs with
    | nil => exact ok.elim
    | cons v vs =>
      obtain ⟨here,rest⟩ := ok
      obtain ⟨us,q,made,built,ready,same⟩ := ih V.1 vs (Run72.lower s z v T) rest
      obtain ⟨out,run,next⟩ := push_ok b s z v T O l q ready here V.2
      refine ⟨fill s z v T q.top V.2::us,out,?_,?_,next,.cons (kept ..) same⟩
      · simp only [fillAll]
        rw [made]
        simp only [Option.bind_some]
        rw [run]
        rfl
      · simp only [Run72.build]
        rw [fill_lower,built]
        exact run

section witness
open Geo.Words.Game.Translate Geo.Words.Game.Translate.Script EH25.Opt
variable {u : Family} (t : OptionTable u)

/-- Lists of raw stages which decode to a given filled list. -/
theorem raws {a : Nat} (rs : List (Raw a)) (us : List (Stage (a+1)))
    (h : KeptAll (rs.map Wire72.stage) us) : ∃ rs' : List (Raw a), rs'.map Wire72.stage = us := by
  induction rs generalizing us with
  | nil => cases h; exact ⟨[],rfl⟩
  | cons r rs ih =>
    cases h with
    | cons k h =>
      obtain ⟨r',e⟩ := packed k r rfl
      obtain ⟨rs',f⟩ := ih _ h
      exact ⟨r'::rs',by rw [List.map_cons,e,f]⟩

/-- What remains for coverage by the mixed reader. No seed or sign test
appears, and every part may be checked separately under one matrix. -/
theorem witness (p : Packet)
    (O : EH26.Sweep.Pivot.OrderTable (Order69.Label (p.2.1+1))) (valid : Truth70.Valid O) :
    letI := (interpreter t).eq
    let m := (Script.compile t).machine
    let T := Parser70.terminal t
    ∀ (V : Free (p.2.1+1) m.schedule), StaticAll (base p) m.schedule (inputs p) T →
    ∃ (rs : List (Raw p.2.1)) (out : Output (base p).alphabet (p.2.1+1) _),
      fillAll O (base p) (block p) m.schedule V (inputs p) T =
        some (inputs (p.1,⟨p.2.1,rs⟩),out) ∧
      ((∃ v vs, inputs p = v::vs ∧ End66.answerCheck m t v.ans v.row.step T = true) →
        (∃ y, (base p).pattern.Valid y ∧ ∀ part ∈ out.parts, Local72.Good (base p) y part) →
        Local72.Witness t (p.1,⟨p.2.1,rs⟩) O) := by
  letI := (interpreter t).eq
  dsimp only
  intro V static
  obtain ⟨us,out,made,built,_,same⟩ := build_ok O (base p) (block p) _ V (inputs p) _ static
  obtain ⟨rs,rfl⟩ := raws p.2.2 us same
  refine ⟨rs,out,made,?_⟩
  rintro ⟨v,vs,eq,last⟩ good
  change KeptAll (inputs p) _ at same
  rw [eq] at same
  generalize e : rs.map Wire72.stage = us at same
  cases same with
  | cons k _ =>
    obtain ⟨os,f,rfl⟩ := k
    rw [e] at built
    exact ⟨valid,_,_,e,out,built,last,good⟩

end witness
end EH26.Frame.Records74
