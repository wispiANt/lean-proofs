module
public import Clique.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
open Finset
namespace Clique
variable {E : Type} [DecidableEq E] {n k N : ℕ}

def chi (S T : Finset E) : ℝ := (-1 : ℝ) ^ (S ∩ T).card

def walsh [Fintype E] (f : Finset E → ℝ) (T : Finset E) : ℝ :=
  ∑ S, f S * chi T S

def small {I : Type} (C : I → Finset E) (S : Finset E) : Prop :=
  ∃ i, S ⊆ C i

def blocks (n k t : ℕ) (A : Edge n t) : Graph n k := block k A.val

def quotGraph (c : Fin n → Fin N) (S : Graph n k) : Graph N k :=
  univ.filter fun e => ∃ d ∈ S, d.val.image c = e.val

def avg {α : Type} [Fintype α] (f : α → ℝ) : ℝ :=
  (∑ a, f a) / Fintype.card α

def value (m r : ℕ) : ℝ := if r = 0 then 2 ^ m - 1 else -(-1 : ℝ) ^ r
end Clique
