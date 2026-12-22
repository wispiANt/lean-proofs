module

public import EH25.SweepMenu
public import EH26.TrajectoryTransfer

/-! Sweep games with an arbitrary number of changes of direction. The
entire local record is the letter. Legal extensions are exactly the
fibres of the previous-record map. Entry 0 in a history is the latest
sweep, and 1 is the sweep before it. -/

@[expose] public section
noncomputable section
namespace EH26.Trajectory
open EH25.SweepPhysical EH25.SweepOnline EH26.Sweep.Scalar
open EH26.Sweep.Scalar.Field.Uni
open scoped Classical

structure Round (A B : Type) where
  old : List A
  new : List B
  allA : ∀ a, a ∈ old
  allB : ∀ b, b ∈ new
  prior : B → A
  extend : A → B
  legal : ∀ a, prior (extend a) = a
  dummy : B
  back : Bool
  width : Nat

inductive Schedule : Type → Type 1 where
  | start : Schedule Unit
  | play {A B} (s : Schedule A) (l : Round A B) : Schedule B

abbrev Tape (F : Type) := Nat → Nat → F
abbrev EndTest (A : Type) := List A → Sentence → Prop
abbrev LogEntry (A F : Type) := A × Tape F
abbrev Goal (A F : Type) := (Nat → A) → (Nat → Tape F) → Prop

variable {A B F : Type} [Lean.Grind.Field F] [LT F]

def push (v : Nat → F) (h : Tape F) : Tape F
  | 0 => v
  | i+1 => h i

def tail (h : Tape F) : Tape F := fun i => h (i+1)
def hide (h : Tape F) : Tape F := push (fun _ => 0) (tail h)

def pad {d : Nat} (x : Vec F d) (j : Nat) := if h : j < d then x ⟨j,h⟩ else 0

def read (xs : List (Tape F)) : Env F :=
  fun d i j => match xs[i]? with
    | none => 0
    | some v => v d j

def Accept (T : EndTest A) (entries : List (LogEntry A F)) :=
  ∀ xs : List (LogEntry A F), xs.Sublist entries → ∀ p, T (xs.map Prod.fst) p →
    p.holds (ops F) (read (xs.map Prod.snd))

def logged {I : Type} (r : I → A) (v : I → Tape F) (i : I) := (r i,v i)

def terminal (T : EndTest A) (ps : List Nat) : Goal A F :=
  fun r v => Accept T (ps.map (logged r v))

namespace Round
variable (l : Round A B)

abbrev Trace (F : Type) := List (Visit Nat (Vec F l.width) B)

structure Policy (F : Type) where
  start : l.Trace F
  propose : l.Trace F → Nat → Vec F l.width
  save : l.Trace F → Nat → Vec F l.width → B → l.Trace F

def field (r : Nat → A) (pol : l.Policy F) :
    EH25.SweepPhysical.Field Nat (l.Trace F) (Vec F l.width) A B where
  propose := pol.propose
  save := pol.save
  record := r
  prior := l.prior
  filler := fun p => l.extend (r p)
  legal := fun p => l.legal (r p)

def records : l.Trace F → Nat → B
  | [], _ => l.dummy
  | t::vs, i => if i = t.pos then t.reply else records vs i

def moves : l.Trace F → Nat → Vec F l.width
  | [], _ => fun _ => 0
  | t::vs, i => if i = t.pos then t.move else moves vs i

def update (v : Nat → Tape F) (ts : l.Trace F) (i : Nat) :=
  push (pad (l.moves ts i)) (v i)

def predecessor (ps : List Nat) (goal : Goal B F) : Goal A F :=
  fun r v => ∃ pol : l.Policy F, ∀ ts,
    (l.field r pol).Played pol.start (orient l.back ps) ts →
    goal (l.records ts) (l.update v ts)

def lower (x : LogEntry B F) : LogEntry A F := (l.prior x.1,tail x.2)
end Round

/-- Each continuation may choose its policy as a function of the
entire earlier play. The current policy sees only past answers. -/
def Wins (ps : List Nat) : {A : Type} → Schedule A → Goal A F → Prop
  | _, .start, goal => goal (fun _ => ()) (fun _ _ _ => 0)
  | _, .play s l, goal => Wins ps s (l.predecessor ps goal)

def Unbounded (s : Schedule A) (F : Type) [Lean.Grind.Field F] [LT F] (T : EndTest A) :=
  ∀ m : Nat, ∃ n ≥ m, Wins (F := F) (List.range n) s (terminal T (List.range n))

/-- Bounded fragments for finite games. Arbitrary ordered-ring formulas
are tested directly, so latest-variable assignment is unnecessary. -/
structure Fragment where
  arity : Nat
  formulas : List Sentence

/-- Traverse in the direction of this pass. The move at the distinguished
position is visible. Future roles read only completed sweeps. -/
def snapshot (ps : List (LogEntry B F)) (a : LogEntry B F) (fs : List (LogEntry B F)) :=
  read (ps.map Prod.snd ++ a.2 :: fs.map (fun x => hide x.2))

def Match (l : Round A B) (ps : List (LogEntry B F)) (a : LogEntry B F)
    (fs qs : List (LogEntry B F)) (b : LogEntry B F) (gs : List (LogEntry B F)) :=
  ps.map Prod.fst = qs.map Prod.fst ∧ l.prior a.1 = l.prior b.1 ∧
    fs.map (fun x => l.prior x.1) = gs.map (fun x => l.prior x.1)

def Current (D : Fragment) (l : Round A B) (xs : List (LogEntry B F)) :=
  ∀ ps a fs qs b gs, (ps ++ a::fs).Sublist (orient l.back xs) →
    (qs ++ b::gs).Sublist (orient l.back xs) →
    ps.length ≤ D.arity → fs.length ≤ D.arity → Match l ps a fs qs b gs →
    ∀ p ∈ D.formulas, p.holds (ops F) (snapshot ps a fs) ↔ p.holds (ops F) (snapshot qs b gs)

def Coherent (D : Fragment) : {A : Type} → Schedule A → List (LogEntry A F) → Prop
  | _, .start, _ => True
  | _, .play s l, xs => Coherent D s (xs.map l.lower) ∧ Current D l xs

theorem Coherent.restrict {D : Fragment} {s : Schedule A} {xs ys : List (LogEntry A F)}
    (h : Coherent D s xs) (sub : ys.Sublist xs) : Coherent D s ys := by
  induction s with
  | start => trivial
  | play s l ih =>
    obtain ⟨old,k⟩ := h
    have t := (orient_iff (back := l.back)).mpr sub
    exact ⟨ih old (sub.map _),fun _ _ _ _ _ _ u v => k _ _ _ _ _ _ (u.trans t) (v.trans t)⟩

end EH26.Trajectory
