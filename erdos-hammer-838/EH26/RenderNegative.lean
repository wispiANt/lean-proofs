module

public import EH26.RenderOrders
public import EH26.RenderShape

/-! At a given repetition count the whole marked product problem
reduces to a finite list of scalar sentences. The executable negative
stream has no oracle arguments. Its correctness needs the scalar facts
on the quotient of the Cauchy names. -/

@[expose] public section
namespace EH26.Geo.Words.Game.Render
open EH26.Sweep.Scalar EH25.Opt

def alternatives (k : Nat) (xs : List Code) (n : Nat) : List Sentence :=
  (orders xs n).flatMap fun l => (arenas k l.length (readCode l)).map sentence

theorem alternatives_iff (k : Nat) (xs : List Code) (n : Nat) :
    (∃ p ∈ alternatives k xs n, p.holds reals (empty reals)) ↔ feasible k (List.replicate n xs).flatten := by
  rw [feasible_iff]
  constructor
  · rintro ⟨p,h,v⟩
    obtain ⟨l,m,u⟩ := List.mem_flatMap.mp h
    obtain ⟨a,t,rfl⟩ := List.mem_map.mp u
    exact ⟨l,m,a,t,(sentence_iff a).mp v⟩
  · rintro ⟨l,m,a,t,v⟩
    exact ⟨_,List.mem_flatMap.mpr ⟨l,m,List.mem_map.mpr ⟨a,t,rfl⟩⟩,(sentence_iff a).mpr v⟩

def problems (u : Family) (n : Nat) :=
  alternatives u.k u.types n

theorem realization (u : Family) :
    Marked u ↔ ∀ n : Nat, 0 < n → ∃ p ∈ problems u n, p.holds reals (empty reals) := by
  simp only [problems,alternatives_iff]
  rfl

def lose (check : Sentence → Bool) (u : Family) (i : Nat) :=
  !((problems u (i+1)).any check)

theorem losing (D : Decider reals) (u : Family) :
    ¬Marked u ↔ ∃ i, lose D.check u i = true := by
  rw [realization]
  simp only [lose,Bool.not_eq_true',← Bool.not_eq_true,List.any_eq_true,D.correct]
  constructor
  · intro bad
    apply Classical.byContradiction
    intro h
    apply bad
    intro n hn
    cases n with
    | zero => omega
    | succ i => exact Classical.byContradiction (fun v => h ⟨i,v⟩)
  · exact fun ⟨i,h⟩ m => h (m (i+1) (Nat.succ_pos _))

def no := lose Field.check

end EH26.Geo.Words.Game.Render
