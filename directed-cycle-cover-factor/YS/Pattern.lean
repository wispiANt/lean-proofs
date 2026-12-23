module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.List.Count
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

@[expose] public section

/-! # Patterns

A pattern is a finite set of states with relations `R t`, `t : Fin (n + 1)`, in which no walk spells
a closed word. Letters have value `t`, and a word of `m` letters is closed if its value is at least
`K`. The alphabet size `n + 1` and threshold `K` may vary. -/

namespace YusterSharp

open Finset
open scoped Classical

variable {n : ℕ} {S : Type*}

/-- A word of `m` letters is closed if its letters have sum at least `K`. -/
def Closed (m K : ℕ) (u : List (Fin (n + 1))) : Prop := u.length = m ∧ K ≤ (u.map Fin.val).sum

/-- `Walk R w s s'`: some walk from `s` to `s'` spells the word `w`. -/
def Walk (R : Fin (n + 1) → S → S → Prop) : List (Fin (n + 1)) → S → S → Prop
  | [], s, s' => s = s'
  | t :: w, s, s' => ∃ u, R t s u ∧ Walk R w u s'

/-- No walk spells a closed word. -/
def NoClosed (m K : ℕ) (R : Fin (n + 1) → S → S → Prop) : Prop :=
  ∀ w s s', Closed m K w → ¬ Walk R w s s'

lemma Walk.append {R : Fin (n + 1) → S → S → Prop} {w w' : List (Fin (n + 1))} : ∀ {s s' s'' : S},
    Walk R w s s' → Walk R w' s' s'' → Walk R (w ++ w') s s'' := by
  induction w with
  | nil => intro s s' s'' h h'; cases h; exact h'
  | cons t w ih => rintro s s' s'' ⟨u, hu, h⟩ h'; exact ⟨u, hu, ih h h'⟩

/-- Indicator of a proposition. -/
noncomputable def ind (P : Prop) : ℝ := if P then 1 else 0

lemma ind_nonneg (P : Prop) : 0 ≤ ind P := by unfold ind; split_ifs <;> norm_num
lemma ind_le_one (P : Prop) : ind P ≤ 1 := by unfold ind; split_ifs <;> norm_num
lemma ind_of {P : Prop} (h : P) : ind P = 1 := by simp [ind, h]
lemma ind_not {P : Prop} (h : ¬ P) : ind P = 0 := by simp [ind, h]

/-- The density of a relation under a probability vector. -/
noncomputable def dens [Fintype S] (R : S → S → Prop) (p : S → ℝ) : ℝ :=
  ∑ s, ∑ s', ind (R s s') * (p s * p s')

end YusterSharp
