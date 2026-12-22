module

public import EH26.Chart83
public import EH26.Fixed80
public import EH26.Supplied81

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section

/-! ### The actual passes -/
namespace EH26.Frame.Plan81
open Std Trajectory Cert50 Natural Linear Free80 Cert64
open EH26.Sweep.Scalar EH26.Sweep.Scalar.Field.Uni
open Records75 (Embeds)

section head
variable {A B C : Type} [DecidableEq A] [DecidableEq B] {L : Line C} {s : Schedule A}
  {z : Round A B} {e : Embeds C B} {T : Tests}

/-- What the two passes of a stage satisfy on their tapes. The public word
program and winners are already `Head.words`. -/
structure Head.Facts (H : Head L s z e T) : Prop where
  /-- The pivot rule of the public pass, on the private tape. -/
  rule : Pivot83.Ruled (H.code.pass s z T) (e.down ∘ L.c) H.priv.tape H.priv.old
  /-- The program and the winners of the private sweep, on the older tape. -/
  sweep : Checked (H.code.lower s z T) ((e.before z).down ∘ L.c) (fun i => tail (H.priv.tape i))
    H.priv.new fun r => Word53.word (Fixed67.plan (H.code.rest s z T)).source r ∧
      (H.code.rest s z T).check r
end head

/-- All stages have these properties, and each public pass is played on the
tape which the private sweep above it leaves. -/
def Chain.Facts {C : Type} {L : Line C} : {Y : Type} → [DecidableEq Y] → {s : Schedule Y} →
    {e : Embeds C Y} → {T : Tests} → Chain L s e T → (Index → Tape L.F) → Prop
  | _, _, .start, _, _, _, v => ∀ i, Typed .start (v i)
  | _, _, _, _, _, @Chain.play _ _ _ _ _ _ z _ _ H rest, v =>
    letI := Table66.priorEq z
    H.pub.tape = v ∧ H.Facts ∧ rest.Facts fun i => tail (H.priv.tape i)

section game
open Geo.Words.Game.Translate Geo.Words.Game.Translate.Script EH25.Opt Wire72
open EH26.Round72.Assembly Witness75
open R.Enum (Block)
open Records74 (StaticAll fillAll KeptAll Ready)
variable {u : Family} (t : OptionTable u)

/-- Packet supply together with the facts of its chain. -/
def SuppliedFacts : Prop :=
  letI := (interpreter t).eq
  let m := (Script.compile t).machine
  let T := Parser70.terminal t
  ∃ (L : Line (Script.compile t).Color) (ch : Chain L m.schedule .full T) (v : Index → Tape L.F),
    ch.Facts v ∧
    ∀ a, ch.labels m.last.new ≤ a+1 →
    ∃ (o : EH26.Sweep.Pivot.OrderTable (Order69.Label (a+1))) (d : Nat) (x : Matrix R 1 (d+1))
      (l : Block 1 (d+1)) (h : R.Enum.Independent x l) (σ : Slot m.schedule → Src _ (a+1)),
      Truth70.Valid o ∧
      (∀ j, (σ j).graph = (ch.supply j).graph ∧
        Free80.Fits (σ j).menu (ch.supply j).new.common.length (ch.supply j).width) ∧
      MixedSigns o l x h L.c (ownSides ch.supply) (fun j => (σ j).menu) ∧
      ∀ N, letters m.schedule ≤ N →
        let q : Packet := pack 0 d N l (ch.stages σ)
        StaticAll (base q) m.schedule (inputs q) T ∧
        Loads m.schedule .full (inputs q) (ch.srcs m.last.new m.last.allB σ) T ∧
        (∃ v vs, inputs q = v::vs ∧ FromProfile t v.ans v.row.step) ∧
        ∃ V us out, fillAll o (base q) (block q) m.schedule V (inputs q) T = some (us,out) ∧
          Run72.build o (base q) (block q) m.schedule us T = some out ∧ Ready out.top T ∧
          KeptAll (inputs q) us ∧ AllCarry o l x h m.schedule .full us (ch.own σ) T
end game
end EH26.Frame.Plan81

/-! ### Reading a stage of the packet on the chart -/
namespace EH26.Frame.Chart83
open Std Lean.Grind Linear Trajectory Describe60 Free80 Cert50
open Sweep.Scalar Sweep.Scalar.Field.Uni
open Sweep.Scalar.Field (Sign)
open R.Enum (Block)
open Truth67 (Expr Menu)
open Order69 (Label)
open Natural (Group)

variable {F B C J : Type} [Lean.Grind.Field F] [LT F] [LE F] [LawfulOrderLT F]
  [IsLinearOrder F] [Lean.Grind.OrderedRing F] [DecidableEq B] [DecidableEq C] {a : Nat}

/-- The mark of one term at a tuple. `Cert50.actual` is the list of them. -/
def markOf (τ : Index → Tape F) (xs : List Index) (t : Term) : Sign × Group F :=
  let w := t.eval (ops F) (read (xs.map τ))
  (sign w,Valued.value (Natural.value F) w)

theorem actual_marks (T : Tests) (τ : Index → Tape F) (xs : List Index) :
    actual T τ xs = (T.filter fun p => p.1 == xs.length).map fun p => markOf τ xs p.2 := rfl

/-- The observations contain every test at every word of its length. -/
def Told (T : Tests) (os : Run70.Observations B a) : Prop :=
  ∀ (cs : List B) (t : Term), (cs.length,t) ∈ T → ∃ p ∈ os, p.1 = cs ∧ p.2.1 = t

variable (o : Sweep.Pivot.OrderTable (Label a)) {k d : Nat} (l : Block k d) (x : Matrix R k d)
  (h : R.Enum.Independent x l) (c : Index → C) (S : J → Side (Group F)) (m : J → Menu C a)

/-- The observations of u are the marks of the tests T on the tape τ. -/
def Observes (up : B → C) (u : Menu B a) (T : Tests) (τ : Index → Tape F) : Prop :=
  ∀ (N : Nat) (cs : Fin N → B) (is : List (Fin N)), is.Pairwise (· < ·) →
    ∀ t, (is.length,t) ∈ T →
      Mark (Fv o l x h m (up ∘ cs)) (Av c S (up ∘ cs))
        ((Truth67.observe u (is.map cs) t).1,
          Truth70.eval o l x h N (is.map Fin.val) (Truth67.observe u (is.map cs) t).2)
        fun g => markOf τ (is.map g.1) t

/-- The entries of u are the stored entries A. -/
structure Columns (up : B → C) (u : Menu B a) (A : Entries (Group F)) : Prop where
  common : ∀ (N : Nat) (cs : Fin N → B), Links (Fv o l x h m (up ∘ cs)) (Av c S (up ∘ cs))
    (u.common.map (Truth70.eval o l x h N [])) fun _ => A.common
  site : ∀ (N : Nat) (cs : Fin N → B) (i : Fin N),
    Links (Fv o l x h m (up ∘ cs)) (Av c S (up ∘ cs))
      ((Truth67.slots u (some (cs i))).map (Truth70.eval o l x h N [i.val])) fun g => A.site (g.1 i)
end EH26.Frame.Chart83
