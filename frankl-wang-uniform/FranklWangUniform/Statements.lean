module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic

@[expose] public section

namespace FranklWangUniform

open Finset

abbrev Family (n : ℕ) := Finset (Finset (Fin n))

variable {n : ℕ}

/-- The size-`k` layer of the Boolean lattice on `Fin n`. -/
def layer (n k : ℕ) : Family n := (univ : Finset (Fin n)).powersetCard k

def Uniform (k : ℕ) (F : Family n) : Prop := F ⊆ layer n k

/-- Repetitions are allowed in all three positions. -/
def ThreeWise (F : Family n) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, 2 ≤ (A ∩ B ∩ C).card

def star (k : ℕ) (W : Finset (Fin n)) : Family n :=
  (layer n k).filter fun A => W ⊆ A

def fourOfFive (k : ℕ) (W : Finset (Fin n)) : Family n :=
  (layer n k).filter fun A => 4 ≤ (A ∩ W).card

def starSize (n k : ℕ) : ℕ := (n - 2).choose (k - 2)

/-- For `n ≥ 5` and `k ≥ 4`, count sets taking four or five fixed points. At `k = 4` the all-five term vanishes. -/
def fourOfFiveSize (n k : ℕ) : ℕ :=
  5 * (n - 5).choose (k - 4) + if 5 ≤ k then (n - 5).choose (k - 5) else 0

def InRange (n k : ℕ) : Prop :=
  2 ≤ k ∧ k ≤ n ∧ k - 2 < 2 * (n - k) ∧ (4 ≤ k → fourOfFiveSize n k ≤ starSize n k)

def IsExtremalModel (k : ℕ) (F : Family n) : Prop :=
  (∃ W : Finset (Fin n), W.card = 2 ∧ F = star k W) ∨
    (4 ≤ k ∧ fourOfFiveSize n k = starSize n k ∧
      ∃ W : Finset (Fin n), W.card = 5 ∧ F = fourOfFive k W)

/-- The bound: a pair star has maximum size. -/
def MainBound : Prop :=
  ∀ {n k : ℕ}, InRange n k → ∀ {F : Family n}, Uniform k F → ThreeWise F →
    F.card ≤ starSize n k

/-- Classification and attainment of the extremal families. -/
def MainEquality : Prop :=
  ∀ {n k : ℕ}, InRange n k → ∀ {F : Family n},
    (Uniform k F ∧ ThreeWise F ∧ F.card = starSize n k) ↔ IsExtremalModel k F

example : InRange 6 4 ∧ fourOfFiveSize 6 4 = 5 ∧ starSize 6 4 = 6 := by
  unfold InRange
  decide

example : InRange 12 8 ∧ fourOfFiveSize 12 8 = 210 ∧ starSize 12 8 = 210 := by
  unfold InRange
  decide

end FranklWangUniform
