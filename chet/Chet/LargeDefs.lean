module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section
noncomputable section
namespace Chet.Large
variable {R : Type} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

def β (x : R) := (5+13*x)/20
open Finset
def F (L : ℕ → R) (i : ℕ) := ∑ j ∈ range (i-1), L (j+1)
def B (h : R) (L : ℕ → R) (i : ℕ) := ∑ j ∈ range (i-1), (↑j+1)*h*L (j+1)

structure Box (m : ℕ) (h : R) (L : ℕ → R) : Prop where
  pos : 0 < h
  small : h ≤ 1/128
  scale : m*h = 1
  last : L m = 0
  step : ∀ i : ℕ, 0 < i → i < m →
    (i:R)*((1-i*h+2*h)*L i - (1-i*h-h)*L (i+1)) = h

variable {h : R} {m : ℕ} {L : ℕ → R}
def InBox (L U : ℕ → R) (i : ℕ) : Prop :=
  ∀ j : ℕ, 0 < j → j ≤ i → 0 ≤ U j ∧ U j ≤ 21/20 * L j

def LogDeriv (U w : ℕ → R) (i : ℕ) : Prop :=
  ∀ j : ℕ, 0 < j → j ≤ i →
    w j = j*U j + ∑ k ∈ range (j-1), U (k+1)*w (j-(k+1))

def cross (g w : ℕ → R) (i : ℕ) :=
  ∑ j ∈ range (i-1), g (j+1)*(1-w (i-(j+1)))

def RootStep (h : R) (g w : ℕ → R) (i : ℕ) : Prop :=
  ∀ j : ℕ, 0 < j → j ≤ i → j*(-g j) = h*(1-w j+cross g w j)
