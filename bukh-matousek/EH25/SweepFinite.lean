module

public import EH25.SweepLink

@[expose] public section

/-! Finite multi-sweep trajectory on physical positions, with all fillers
played and every table evaluated on actual pre-answer tuples. -/
namespace EH25.SweepPhysical
open SweepOnline

inductive Game (P : Type) : Type → Type 1 where
  | finish {A : Type} (w : List A) : Game P A
  | sweep {A : Type} (l : Stage P A) (rest : Game P l.Letter) : Game P A

namespace Game
variable {P A Y : Type}

def program : {A : Type} → Game P A → Program A
  | _, .finish w => .finish w
  | _, .sweep l rest => .sweep l.level rest.program

variable [DecidableEq P]

/-- A new strategy and menu can be supplied after seeing the full trace
of every earlier sweep. Each existential trace records an entire legal
play in traversal order. The terminal word uses increasing physical order. -/
def Realized : {A : Type} → Game P A → {Y : Type} → Input Y P A →
    (P → A) → List P → List (List Y) → (List Y → Prop) → Prop
  | _, .finish w, _, i, r, ps, bs, old =>
    ∃ ys, Picks ys bs ∧ (ys.map i.point).Sublist ps ∧
      (ys.map i.point).map r = w ∧ ys.map i.label = w ∧ old ys
  | _, .sweep l rest, Y, i, r, ps, _, old =>
    ∀ (pol : l.Policy) (t : l.Tests Y), (∀ j, (t.later j).length ≤ l.d) →
      ∃ (vs : l.Trace) (cs : List (List (l.Out Y))),
        (l.field r pol).Played pol.start (orient l.back ps) vs ∧
        rest.Realized (l.nextInput i r pol) (l.records vs) ps cs (l.retained i r pol t old vs)

theorem realize (p : Game P A) (i : Input Y P A) (r : P → A) (ps : List P)
    (bs : List (List Y)) (old : List Y → Prop)
    (nd : ps.Nodup) (ready : i.Ready r ps bs) (inv : Invariant i.label old bs)
    (long : p.program.size ≤ bs.length) : p.Realized i r ps bs old := by
  induction p generalizing Y with
  | finish w =>
    obtain ⟨ys,pick,letters⟩ := inv.complete.finish w long
    refine ⟨ys,pick,ready.positions ys pick,?_,letters,inv.holds ys pick⟩
    rw [List.map_map,← letters]
    apply List.map_congr_left
    intro y hy
    obtain ⟨b,hb,m⟩ := List.mem_flatten.mp (pick.flatten.subset hy)
    exact (ready.records b hb y m).symm
  | sweep l rest ih =>
    intro pol t arity
    obtain ⟨vs,cs,play,len,rd,inv'⟩ :=
      l.propagate i r pol t arity ps bs old rest.program.size nd ready inv long
    exact ⟨vs,cs,play,ih _ _ cs _ rd inv' (Nat.le_of_eq len.symm)⟩

end Game

/-- The actual initial positions are 0,...,n−1 with unit records.
The bound is computed entirely from the finite stage data and target. -/
theorem finite_profile (p : Game Nat Unit) (n : Nat) (long : p.program.size ≤ n) :
    p.Realized ⟨id,fun _ => (),0⟩ (fun _ => ()) (List.range n)
      (Program.initial n) (fun xs => xs.Pairwise (· < ·)) := by
  have positions (ys : List Nat) (pick : Picks ys (Program.initial n)) :
      ys.Sublist (List.range n) := by
    have sub := pick.flatten
    have eq (xs : List Nat) : (xs.map (fun i => [i])).flatten = xs := by
      induction xs with
      | nil => rfl
      | cons x xs ih => simp [ih]
    rwa [Program.initial,eq] at sub
  have complete : Complete (fun _ : Nat => ()) (Program.initial n) := by
    intro b hb a
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
    exact ⟨i,by simp,Subsingleton.elim _ _⟩
  exact p.realize _ _ _ _ _ List.nodup_range
    ⟨complete,fun ys pick => by simpa using positions ys pick,fun _ _ _ _ => rfl⟩
    ⟨complete,fun ys pick => List.pairwise_lt_range.sublist (positions ys pick)⟩
    (by simpa [Program.initial] using long)

end EH25.SweepPhysical
