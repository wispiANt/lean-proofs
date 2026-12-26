module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace KS
open Finset
variable {L R : Type}

structure Matching (E : L → R → Prop) (M : Finset (L × R)) : Prop where
  edge : ∀ e ∈ M, E e.1 e.2
  left : ∀ e ∈ M, ∀ f ∈ M, e.1 = f.1 → e = f
  right : ∀ e ∈ M, ∀ f ∈ M, e.2 = f.2 → e = f

def cut (E : L → R → Prop) (u : L) (v : R) (i : L) (j : R) :=
  E i j ∧ i ≠ u ∧ j ≠ v

def Leaf (E : L → R → Prop) (u : L) (v : R) :=
  E u v ∧ ((∀ j, E u j → j = v) ∨ (∀ i, E i v → i = u))

inductive Peels : (L → R → Prop) → (L → R → Prop) → ℕ → Prop
  | refl (E) : Peels E E 0
  | step {E H u v k} (h : Leaf E u v) (p : Peels (cut E u v) H k) : Peels E H (k+1)

def Terminal (H : L → R → Prop) := ∀ u v, ¬ Leaf H u v

noncomputable section
variable [Fintype L] [Fintype R]
open scoped Classical in
def candidates (E : L → R → Prop) :=
  (univ : Finset (L × R)).powerset.filter (Matching E)

@[simp] theorem mem_candidates {E : L → R → Prop} {M : Finset (L × R)} :
    M ∈ candidates E ↔ Matching E M := by classical simp [candidates]

def nu (E : L → R → Prop) : ℕ := (candidates E).sup Finset.card

theorem Matching.le_nu {E : L → R → Prop} {M : Finset (L × R)} (h : Matching E M) :
    M.card ≤ nu E := le_sup (f := Finset.card) (mem_candidates.mpr h)

theorem maximum (E : L → R → Prop) : ∃ M, Matching E M ∧ M.card = nu E := by
  have h : (candidates E).Nonempty :=
    ⟨∅, mem_candidates.mpr ⟨by simp, by simp, by simp⟩⟩
  obtain ⟨M, hm, eq⟩ := exists_mem_eq_sup (candidates E) h Finset.card
  exact ⟨M, mem_candidates.mp hm, eq.symm⟩

def Exposed (E : L → R → Prop) (u : L) :=
  ∃ M, Matching E M ∧ M.card = nu E ∧ ∀ e ∈ M, e.1 ≠ u

open scoped Classical in
def D (E : L → R → Prop) := univ.filter (Exposed E)

@[simp] theorem mem_D {E : L → R → Prop} {u : L} :
    u ∈ D E ↔ Exposed E u := by classical simp [D]

open scoped Classical in
def nbr (E : L → R → Prop) (S : Finset L) :=
  univ.filter fun v => ∃ u ∈ S, E u v

omit [Fintype L] in
@[simp] theorem mem_nbr {E : L → R → Prop} {S : Finset L} {v : R} :
    v ∈ nbr E S ↔ ∃ u ∈ S, E u v := by classical simp [nbr]
end
end KS
