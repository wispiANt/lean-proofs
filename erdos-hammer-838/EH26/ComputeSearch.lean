module

public import EH26.ComputeMachine

/-! Unbounded search as one program.

A test with a budget, `f x n : Option β`, is tried at `n = 0, 1, 2, ...`
until it succeeds. The search is a fixed program in the model. It halts on
`x` exactly when some budget succeeds, and then returns the first value. -/

@[expose] public section
namespace EH26.ComputeSearch
open ComputeMachine
variable {α β γ : Type} [Data α] [Data β] [Data γ]

theorem first {p : Nat → Prop} (d : ∃ n, p n) : ∃ n, p n ∧ ∀ m < n, ¬ p m := by
  obtain ⟨n,hn⟩ := d
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases k : ∃ m < n, p m
    · obtain ⟨m,lt,hm⟩ := k; exact ih m lt hm
    · exact ⟨n,hn,fun m lt hm => k ⟨m,lt,hm⟩⟩

/-- `c` computes `f` in every environment, by application. -/
def Calls (c : Code) (f : α → β → γ) : Prop :=
  ∀ e a b x y, Ev e a (Data.code x) → Ev e b (Data.code y) →
    Ev e (.app (.app c a) b) (Data.code (f x y))

/-- One round: run the test, then return its value or continue at `n+1`. -/
def round (c : Code) : Code :=
  .cse (.app (.app c (.var 2)) (.var 0)) .leaf
    (.cse (.var 0) (.app (.var 3) (.node (.var 2) .leaf)) (.cse (.var 3) .leaf (.var 0)))
def find (c : Code) : Code := .app (.lam (round c)) .leaf

/-- The environment of round `n`. -/
def env (c : Code) (x : α) (n : Nat) : Val :=
  let e := Val.node (Data.code x) .leaf
  .node (num n) (.node (.clo e (round c)) e)

variable {f : α → Nat → Option β} {c : Code} (h : Calls c f)
include h

theorem test (x : α) (n : Nat) :
    Ev (env c x n) (.app (.app c (.var 2)) (.var 0)) (Data.code (f x n)) :=
  h _ _ _ x n (.var 2) (.var 0)

theorem stop {x : α} {n : Nat} {y : β} (ok : f x n = some y) :
    Ev (env c x n) (round c) (Data.code y) := by
  have t := test h x n
  rw [ok] at t
  exact .onNode t (.onNode (.var 0) (.onNode (.var 3) (.var 0)))

theorem next {x : α} {n : Nat} {w : Val} (no : f x n = none)
    (k : Ev (env c x (n+1)) (round c) w) : Ev (env c x n) (round c) w := by
  have t := test h x n
  rw [no] at t
  exact .onNode t (.onLeaf (.var 0) (.app (.var 3) (.node (.var 2) .leaf) k))

theorem reach {x : α} {n : Nat} {y : β} (j : Nat) (ok : f x (n+j) = some y)
    (no : ∀ i < j, f x (n+i) = none) : Ev (env c x n) (round c) (Data.code y) := by
  induction j generalizing n with
  | zero => exact stop h ok
  | succ j ih =>
    refine next h (no 0 (Nat.zero_lt_succ j)) (ih ?_ fun i hi => ?_)
    · rw [show n+1+j = n+(j+1) by omega]; exact ok
    · rw [show n+1+i = n+(i+1) by omega]; exact no _ (by omega)

/-- A halting search has found a value. -/
theorem found (N : Nat) {x : α} {n : Nat} {w : Val}
    (k : exec N (env c x n) (round c) = some w) : ∃ m y, f x m = some y := by
  induction N using Nat.strongRecOn generalizing n with
  | _ N ih =>
    cases hf : f x n with
    | some y => exact ⟨n,y,hf⟩
    | none =>
      have t := test h x n
      rw [hf] at t
      match N, k with
      | N+1, k =>
        simp only [round,exec] at k
        split at k
        · rename_i q; cases Ev.unique t (exec_sound q)
        · rename_i a b q
          cases Ev.unique t (exec_sound q)
          match N, k with
          | N+1, k =>
            simp only [exec] at k
            split at k
            · match N, k with
              | N+1, k =>
                simp only [exec] at k
                split at k
                · rename_i d b v p q
                  match N, p, q with
                  | N+1, p, q =>
                    simp only [exec,Option.some.injEq] at p
                    have p' : Val.clo d b = Val.clo (.node (Data.code x) .leaf) (round c) := p.symm
                    have q' := Ev.unique (exec_sound q) (.node (.var 2) .leaf)
                    cases p'
                    subst q'
                    exact ih (N+1) (by omega) (n:=n+1) k
                · cases k
            · rename_i r; cases Ev.unique (exec_sound r) (.var 0)
            · cases k
        · cases k

theorem first_value {x : α} (d : ∃ n y, f x n = some y) :
    ∃ n y, f x n = some y ∧ ∀ m < n, f x m = none := by
  obtain ⟨n,⟨y,hy⟩,no⟩ := first (p:=fun n => ∃ y, f x n = some y) d
  refine ⟨n,y,hy,fun m lt => ?_⟩
  cases e : f x m with
  | none => rfl
  | some z => exact absurd ⟨z,e⟩ (no m lt)

theorem find_eval {x : α} {n : Nat} {y : β} (ok : f x n = some y)
    (no : ∀ m < n, f x m = none) : Eval (find c) x (Data.code y) := by
  refine .app .lam .leaf (reach h (n:=0) n ?_ fun i hi => ?_)
  · rw [Nat.zero_add]; exact ok
  · rw [Nat.zero_add]; exact no i hi

/-- The search halts exactly when some budget succeeds. -/
theorem halts_iff (x : α) : Halts (find c) x ↔ ∃ n y, f x n = some y := by
  constructor
  · rintro ⟨w,k⟩
    cases k with
    | app kf ka kb =>
      cases kf
      cases ka
      obtain ⟨N,k⟩ := kb.exec
      exact found h N (n:=0) k
  · intro d
    obtain ⟨n,y,ok,no⟩ := first_value h d
    exact ⟨_,find_eval h ok no⟩

/-- It returns only values of the test. -/
theorem value {x : α} {w : Val} (k : Eval (find c) x w) :
    ∃ n y, f x n = some y ∧ (∀ m < n, f x m = none) ∧ w = Data.code y := by
  obtain ⟨n,y,ok,no⟩ := first_value h ((halts_iff h x).mp ⟨w,k⟩)
  exact ⟨n,y,ok,no,Ev.unique k (find_eval h ok no)⟩

end EH26.ComputeSearch
