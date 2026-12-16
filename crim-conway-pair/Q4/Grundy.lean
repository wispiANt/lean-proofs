module

public import Crim

@[expose] public section

namespace Crim

def Mex (X : Nat → Prop) (n : Nat) := ¬ X n ∧ ∀ m, m < n → X m

theorem leastGap (X : Nat → Prop) (n : Nat) (h : ¬ X n) : ∃ m, Mex X m := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    refine Classical.byCases (p := ∃ i, i < n ∧ ¬ X i) (fun e => ?_) (fun e => ?_)
    · obtain ⟨i,l,p⟩ := e
      exact ih i l p
    exact ⟨n,h,fun i l => Classical.byContradiction fun p => e ⟨i,l,p⟩⟩

theorem rowBound (p : Shape) (f : Shape → Nat) :
    ∃ n, ∀ q, Row p q → f q < n := by
  induction p generalizing f with
  | nil => exact ⟨0,fun _ h => by cases h⟩
  | cons i p ih =>
    obtain ⟨n,h⟩ := ih (fun q => f (i::q))
    refine ⟨n + f p + 1,?_⟩
    intro q r
    cases r with
    | first => exact Nat.lt_succ_of_le (Nat.le_add_left (f p) n)
    | later _ m =>
      exact Nat.lt_of_lt_of_le (h _ m) (Nat.le_trans (Nat.le_add_right n (f p)) (Nat.le_succ _))

theorem colBound (n) (f : Nat → Nat) : ∃ m, ∀ k < n, f k < m := by
  induction n with
  | zero => exact ⟨0,fun k l => absurd l (Nat.not_lt_zero k)⟩
  | succ n ih =>
    obtain ⟨m,h⟩ := ih
    refine ⟨m + f n + 1,?_⟩
    intro k l
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with l' | e
    · exact Nat.lt_of_lt_of_le (h k l') (Nat.le_trans (Nat.le_add_right m (f n)) (Nat.le_succ _))
    · rw [e]
      exact Nat.lt_succ_of_le (Nat.le_add_left (f n) m)

theorem gap (p : Shape) (f : ∀ q, Move p q → Nat) :
    ∃ m, Mex (fun i => ∃ q h, f q h = i) m := by
  classical
  let g := fun q => if h : Move p q then f q h else 0
  obtain ⟨n,r⟩ := rowBound p g
  obtain ⟨m,c⟩ := colBound (width p) (fun k => g (col k p))
  apply leastGap _ (n+m)
  rintro ⟨q,h,e⟩
  have z : g q = n+m := (dif_pos h).trans e
  rcases h with h|⟨k,l,rfl⟩
  · exact Nat.lt_irrefl n
      (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right n m) (Nat.le_of_eq z.symm)) (r _ h))
  exact Nat.lt_irrefl m
    (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left m n) (Nat.le_of_eq z.symm)) (c k l))

/-- Both conventions use ordinary mex at every nonempty partition. -/
noncomputable def grundy (t : Nat) (p : Shape) : Nat :=
  if p = [] then t else (gap p (fun q _ => grundy t q)).choose
termination_by size p
decreasing_by all_goals apply smaller; assumption

@[simp] theorem terminal (t) : grundy t [] = t := by rw [grundy,if_pos rfl]

theorem recurrence (t) {p} (h : p ≠ []) :
    Mex (fun i => ∃ q, Move p q ∧ grundy t q = i) (grundy t p) := by
  rw [grundy,if_neg h]
  simpa only [exists_prop] using (gap p (fun q _ => grundy t q)).choose_spec


theorem zero_iff (t) {p} (h : p ≠ []) :
    grundy t p = 0 ↔ ¬ ∃ q, Move p q ∧ grundy t q = 0 := by
  have m := recurrence t h
  constructor
  · intro e; rw [← e]; exact m.1
  intro e
  exact Nat.eq_zero_of_not_pos fun l => e (m.2 _ l)

theorem normal_zero (p) : grundy 0 p = 0 ↔ Losing p := by
  by_cases e : p = []
  · subst p; exact iff_of_true (terminal 0) empty
  rw [zero_iff _ e,Losing]
  constructor
  · exact fun h q m z => h ⟨q,m,(normal_zero q).2 z⟩
  · rintro h ⟨q,m,z⟩
    exact h q m ((normal_zero q).1 z)
termination_by size p
decreasing_by all_goals exact smaller m

theorem live_ne {w} (l : Live w) : rows w ≠ [] := by
  intro e
  have z := decode (.inr l)
  rw [e] at z
  obtain ⟨u,rfl⟩ := l
  contradiction

/-- Delete a letter and discard an arbitrary leading run of b and trailing run
of a. Requiring a valid target makes this the canonical trimmed move. -/
def Next (w v : Word) := ∃ i j, Cut w (B i ++ v ++ A j)

theorem shorter {w v} (h : Next w v) : v.length < w.length := by
  obtain ⟨i,j,x,c,y,rfl,e⟩ := h
  have := congrArg List.length e
  simp [A,B] at this
  simp; omega

theorem direct {w v} (h : Cut w v) : Next w v :=
  ⟨0,0,by simpa [A,B] using h⟩

theorem option {w v} (l : Live w) (h : Next w v) : Move (rows w) (rows v) := by
  obtain ⟨i,j,c⟩ := h
  exact (moves l).2 ⟨_,c,by rw [trimR,trimL]⟩

theorem options {w q} (l : Live w) (m : Move (rows w) q) :
    ∃ v, Valid v ∧ Next w v ∧ rows v = q := by
  obtain ⟨s,c,rfl⟩ := (moves l).1 m
  obtain ⟨i,u,j,v,rfl⟩ := normalize s
  exact ⟨u,v,⟨i,j,c⟩,by rw [trimR,trimL]⟩

def One (w) := grundy 0 (rows w) = 1

theorem excludes {w v} (l : Live w) (m : Next w v) (p : One w) : ¬ One v := by
  intro e
  exact (recurrence 0 (live_ne l)).1 ⟨_,option l m,e.trans p.symm⟩

theorem makeOne {w} (l : Live w) (z : ¬ P w)
    (h : ∀ v, Live v → Next w v → ¬ One v) : One w := by
  have p : grundy 0 (rows w) ≠ 0 := fun e => z ((normal_zero _).1 e)
  unfold One
  apply Classical.byContradiction; intro e
  obtain ⟨q,m,a⟩ := (recurrence 0 (live_ne l)).2 1 (by omega)
  obtain ⟨v,rfl|u,c,rfl⟩ := options l m
  · simp [rows] at a
  exact h v u c a
