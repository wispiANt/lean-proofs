module

public import EH26.SweepMachine

/-! Finite witness bounds for nonempty words. -/

@[expose] public section
namespace EH26.Sweep.DFA
variable {X : Type} (d : DFA X)

/-- The states along a minimal path all differ. Remove the first state
from the list available for the remainder of the path. -/
theorem minimal_bound (q : d.Q) (xs : List X) (states : List d.Q)
    (all : ∀ u v, xs = u ++ v → d.read q u ∈ states)
    (minim : ∀ zs, zs.length < xs.length → d.read q zs ≠ d.read q xs) :
    xs.length < states.length := by
  classical
  have mem : q ∈ states := all [] xs rfl
  induction xs generalizing q states with
  | nil => exact List.length_pos_of_mem mem
  | cons x xs ih =>
    have hp (u v : List X) (e : xs = u ++ v) :
        d.read (d.step q x) u ∈ states.erase q := by
      refine (List.mem_erase_of_ne ?_).mpr ?_
      · intro h
        apply minim v (by simp [e]; omega)
        rw [e,read_cons,read_append,h]
      · exact all (x::u) v (by simp [e])
    have hs := ih (d.step q x) (states.erase q) hp (by
      intro zs h e
      exact minim (x::zs) (by simpa using h) e) (hp [] xs rfl)
    rw [List.length_erase_of_mem mem] at hs
    simp only [List.length_cons]
    omega

theorem shorten (q : d.Q) (xs : List X) :
    ∃ zs : List X, zs.length < d.size ∧ d.read q zs = d.read q xs := by
  by_cases h : ∃ ys : List X, ys.length < xs.length ∧ d.read q ys = d.read q xs
  · obtain ⟨ys,hlt,he⟩ := h
    obtain ⟨zs,hz,eq⟩ := shorten q ys
    exact ⟨zs,hz,eq.trans he⟩
  obtain ⟨l,hl,all⟩ := d.cover
  exact ⟨xs,Nat.lt_of_lt_of_le (d.minimal_bound q xs l (fun _ _ _ => all _)
    (fun ys hlt he => h ⟨ys,hlt,he⟩)) hl,rfl⟩
termination_by xs.length

def testWords (alphabet : List X) (q : d.Q) : Nat → Bool
  | 0 => true
  | n+1 => alphabet.all fun x =>
    d.final (d.step q x) && testWords alphabet (d.step q x) n

theorem testWords_iff (alphabet : List X) (full : ∀ x, x ∈ alphabet) (q : d.Q) (n : Nat) :
    d.testWords alphabet q n = true ↔
      ∀ xs : List X, 0 < xs.length → xs.length ≤ n → d.fromState q xs = true := by
  induction n generalizing q with
  | zero => exact ⟨fun _ xs hp hl => by omega,fun _ => rfl⟩
  | succ n ih =>
    simp only [testWords,List.all_eq_true,full,true_implies,Bool.and_eq_true,ih]
    constructor
    · intro h xs hpos hlen
      cases xs with
      | nil => simp at hpos
      | cons x xs =>
        cases xs with
        | nil => exact (h x).1
        | cons y ys => exact (h x).2 (y::ys) (by simp) (by simpa using hlen)
    · intro h x
      exact ⟨h [x] (by simp) (by simp),fun xs _ hl => h (x::xs) (by simp) (by simpa using hl)⟩

/-- The all-word test used after assigning finite local truth tables. -/
def universal (alphabet : List X) := d.testWords alphabet d.start d.size

theorem universal_iff (alphabet : List X) (full : ∀ x, x ∈ alphabet) :
    d.universal alphabet = true ↔ ∀ xs : List X, 0 < xs.length → d.accepts xs = true := by
  rw [universal,testWords_iff _ _ full]
  refine ⟨fun h xs hp => ?_,fun h xs hp _ => h xs hp⟩
  cases xs with
  | nil => simp at hp
  | cons x xs =>
    obtain ⟨zs,hz,e⟩ := d.shorten (d.step d.start x) xs
    have ok := h (x::zs) (by simp) (by simpa using! hz)
    unfold accepts fromState at *
    rwa [read_cons,← e]

end EH26.Sweep.DFA
