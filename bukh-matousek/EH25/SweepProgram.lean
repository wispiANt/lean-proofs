module

public import EH25.SweepLevel

@[expose] public section

/-! Multi-sweep finite trajectory with changing alphabets and directions.
The next simulator is universally quantified after the preceding complete
play, so its data may use that play. -/
namespace EH25.SweepOnline

inductive Program : Type → Type 1 where
  | finish {A : Type} (target : List A) : Program A
  | sweep {A : Type} (l : Level A) (rest : Program l.Letter) : Program A

namespace Program
variable {A Y : Type}

/-- Compose the size bounds backwards from the target word. -/
def size : {A : Type} → Program A → Nat
  | _, .finish w => w.length
  | _, .sweep l rest => l.quota rest.size

def filler {l : Level A} (s : l.State) : l.Out Y :=
  (⟨(s,[]),fun _ _ => l.padding⟩,l.dummy)

/-- Each stage first fixes its simulator and initial state. The retained
representatives, the complete play including all fillers, and every earlier
invariant are available before asking for the next simulator. -/
def Can : {A : Type} → Program A → {Y : Type} →
    Y → (Y → A) → (List Y → Prop) → List (List Y) → Prop
  | _, .finish w, _, _, label, old, bs =>
    ∃ ys, Picks ys bs ∧ ys.map label = w ∧ old ys
  | _, .sweep l rest, Y, fallback, label, old, bs =>
    ∀ (g : l.Move Y) (s : l.State), ∃ ts cs,
      l.Result fallback label old g s bs rest.size ts cs ∧
      Can rest (filler (l := l) s) Prod.snd (l.nextInv fallback label old g) cs

theorem realize (p : Program A) (fallback : Y) (label : Y → A) (old : List Y → Prop)
    (bs : List (List Y)) (inv : Invariant label old bs) (long : p.size ≤ bs.length) :
    p.Can fallback label old bs := by
  induction p generalizing Y with
  | finish w =>
    obtain ⟨ys,sub,h⟩ := inv.complete.finish w long
    exact ⟨ys,sub,h,inv.holds ys sub⟩
  | sweep l rest ih =>
    intro g s
    obtain ⟨ts,cs,h⟩ := l.advance fallback label old g s bs rest.size inv long
    exact ⟨ts,cs,h,ih _ _ _ cs h.invariant (Nat.le_of_eq h.length.symm)⟩

def initial (n : Nat) := (List.range n).map fun i => [i]

/-- Start with a single empty record per position. The bottom invariant
ensures that the final projection uses distinct positions in order. -/
theorem from_singletons (p : Program Unit) (n : Nat) (long : p.size ≤ n) :
    p.Can 0 (fun _ : Nat => ()) (fun xs => xs.Pairwise (· < ·)) (initial n) := by
  refine p.realize _ _ _ _ ⟨?_,?_⟩ (by simpa [initial] using long)
  · intro b hb a
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
    exact ⟨i,by simp,Subsingleton.elim _ _⟩
  · intro ys hy
    have sub := hy.flatten
    have eq (xs : List Nat) : (xs.map (fun i => [i])).flatten = xs := by
      induction xs with
      | nil => rfl
      | cons x xs ih => simp [ih]
    rw [initial,eq] at sub
    exact List.pairwise_lt_range.sublist sub

end Program
end EH25.SweepOnline
