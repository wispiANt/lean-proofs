module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Fin

@[expose] public section

open Finset

namespace CrossUniform

abbrev Family (n : ℕ) := Finset (Finset (Fin n))

def layer (n k : ℕ) : Family n := univ.powersetCard k

variable {n : ℕ}

def model (k t j : ℕ) (S : Finset (Fin n)) : Family n :=
  (layer n k).filter fun F => t + j ≤ (F ∩ S).card

def C (n k t : ℕ) : ℕ :=
  (range (k - t + 1)).sup fun j =>
    (layer n (t + 2*j)).sup fun S => (model k t j S).card

def admissible (k t : ℕ) (A B : Family n) : Prop :=
  A ⊆ layer n k ∧ B ⊆ layer n k ∧ ∀ F ∈ A, ∀ G ∈ B, t ≤ (F ∩ G).card

def optimal (n k t j : ℕ) : Prop :=
  let u := n + t - 2*k
  let p := (t-1)*(k-t+1)
  let q := t+u-2
  j ≤ k-t ∧ j*q ≤ p ∧ p ≤ (j+1)*q

def extremal (k t : ℕ) (A B : Family n) : Prop :=
  if n + t ≤ 2*k then A = layer n k ∧ B = layer n k
  else if t = 1 ∧ n = 2*k then
    A ⊆ layer n k ∧ 2*A.card = n.choose k ∧
      B = (layer n k).filter fun G => (univ \ G) ∉ A
  else ∃ (j : ℕ) (S : Finset (Fin n)), optimal n k t j ∧ S.card = t + 2*j ∧
    A = model k t j S ∧ B = model k t j S

/-- The two-family product theorem, including attainment and the converse for every listed pair. -/
def TheoremOne : Prop :=
  ∀ n k t : ℕ, 1 ≤ t → t ≤ k → k ≤ n →
    (∃ A B : Family n, admissible k t A B ∧ A.card * B.card = C n k t ^ 2) ∧
    (∀ A B : Family n, admissible k t A B → A.card * B.card ≤ C n k t ^ 2) ∧
    (∀ A B : Family n, (admissible k t A B ∧ A.card * B.card = C n k t ^ 2) ↔
      extremal k t A B)

theorem theoremOne : TheoremOne := by
  sorry

end CrossUniform
