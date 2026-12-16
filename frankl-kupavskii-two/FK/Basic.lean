module

public import EMC.Basic

@[expose] public section

open Finset
namespace FK

variable {n : ℕ}

/-- Matching number two and covering number strictly greater than two. -/
structure Admissible (k : ℕ) (F : Finset (Finset (Fin n))) : Prop where
  uniform : ∀ X ∈ F, X.card = k
  noThree : EMC.NoThree F
  two : ∃ X ∈ F, ∃ Y ∈ F, Disjoint X Y
  escape : ∀ T : Finset (Fin n), T.card ≤ 2 → ∃ X ∈ F, Disjoint X T

def threshold (k i : ℕ) (S : Finset (Fin n)) :=
  (univ.powersetCard k).filter fun X => i ≤ (X ∩ S).card

def hm (k : ℕ) (a b : Fin n) (B : Finset (Fin n)) :=
  insert B ((univ.powersetCard k).filter fun X => a ∈ X ∨ (b ∈ X ∧ ¬ Disjoint X B))

def hmSize (n k : ℕ) :=
  n.choose k - (n - 2).choose k + 1 - (n - 2 - k).choose (k - 1)

end FK
