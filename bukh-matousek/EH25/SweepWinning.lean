module

public import EH25.SweepFinite

@[expose] public section

/-! Specialize the multi-sweep construction to a fixed winning strategy.
Terminal predicates can depend on the full trace via the continuations. -/
namespace EH25.SweepPhysical

/-- The menu may depend on the older play. The finite index sets and
bounds are fixed by the game before the starting length is chosen. -/
inductive Tree (P : Type) : {A : Type} → Game P A → Type → Type 1 where
  | finish {A Y : Type} {w : List A} (goal : Prop) : Tree P (.finish w) Y
  | sweep {A Y : Type} {l : Stage P A} {rest : Game P l.Letter}
      (pol : l.Policy) (test : l.Tests Y) (arity : ∀ j, (test.later j).length ≤ l.d)
      (next : l.Trace → Tree P rest (l.Out Y)) : Tree P (.sweep l rest) Y

namespace Tree
variable {P A Y : Type} [DecidableEq P]

def Wins : {A Y : Type} → {p : Game P A} → Tree P p Y → (P → A) → List P → Prop
  | _, _, _, .finish goal, _, _ => goal
  | _, _, .sweep l _, .sweep pol _ _ next, r, ps =>
      ∀ vs, (l.field r pol).Played pol.start (SweepOnline.orient l.back ps) vs →
        Wins (next vs) (l.records vs) ps

/-- At the target all the recursively retained projection conditions must
hold, and the terminal test of this actual strategy path must also pass. -/
def Success : {A Y : Type} → {p : Game P A} → Tree P p Y → Input Y P A →
    (P → A) → List P → (List Y → Prop) → Prop
  | _, _, .finish w, .finish goal, i, r, ps, old =>
      goal ∧ ∃ ys, (ys.map i.point).Sublist ps ∧
        (ys.map i.point).map r = w ∧ ys.map i.label = w ∧ old ys
  | _, _, .sweep l _, .sweep pol test _ next, i, r, ps, old =>
      ∃ vs, (l.field r pol).Played pol.start (SweepOnline.orient l.back ps) vs ∧
        Success (next vs) (l.nextInput i r pol) (l.records vs) ps
          (l.retained i r pol test old vs)

theorem extract {p : Game P A} (s : Tree P p Y) (i : Input Y P A) (r : P → A)
    (ps : List P) (bs : List (List Y)) (old : List Y → Prop)
    (h : p.Realized i r ps bs old) (win : s.Wins r ps) :
    s.Success i r ps old := by
  induction s with
  | finish goal =>
    obtain ⟨ys,_,sub,eq,letters,prior⟩ := h
    exact ⟨win,ys,sub,eq,letters,prior⟩
  | sweep pol t arity next ih =>
    obtain ⟨vs,cs,play,g⟩ := h pol t arity
    exact ⟨vs,play,ih vs _ _ cs _ g (win vs play)⟩

end Tree

/-- Given a winning strategy at this length, extract a legal successful
play realizing all the finite-menu agreements on the prescribed word. -/
theorem winning_profile {p : Game Nat Unit} (n : Nat) (long : p.program.size ≤ n)
    (s : Tree Nat p Nat) (win : s.Wins (fun _ => ()) (List.range n)) :
    s.Success ⟨id,fun _ => (),0⟩ (fun _ => ()) (List.range n)
      (fun xs => xs.Pairwise (· < ·)) :=
  s.extract _ _ _ _ _ (finite_profile p n long) win

end EH25.SweepPhysical
