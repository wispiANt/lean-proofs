module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Tactic.Linarith
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Fintype.Pi

@[expose] public section

open Finset
open scoped BigOperators
namespace Dispersion
variable {n m : ℕ}

abbrev Row (n m : ℕ) := Fin m → Fin n

def hits (a : Row n m) (v : Fin n) : ℕ :=
  ∑ i, if a i = v then 1 else 0

def singles (b : Fin n → ℕ) : ℕ :=
  ∑ v, if b v = 1 then 1 else 0

def unhappy (a : Row n m) : ℕ := m - singles (hits a)

def step (a d : Row n m) : Row n m :=
  fun i => if hits a (a i) = 1 then a i else d i

def run : (s : ℕ) → Row n m → (Fin s → Row n m) → Row n m
  | 0, a, _ => a
  | s+1, a, d => run s (step a (d 0)) (fun i => d i.succ)

/-- Site zero represents vertex 1. For positive t, absorption lets us
test for a collision at time t-1 on a uniform table of fresh draws. -/
noncomputable def tail (n : ℕ) (hn : 0 < n) (m : ℕ) : ℕ → ℚ
  | 0 => 1
  | s+1 => 𝔼 d : Fin s → Row n m,
      if 0 < unhappy (run s (fun _ => ⟨0, hn⟩) d) then (1 : ℚ) else 0

end Dispersion
