module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Ring.Parity

@[expose] public section

namespace TripartiteNW

abbrev Graph (r n : ℕ) := SimpleGraph (Fin r × Fin n)

variable {r n : ℕ}

def Partite (H : Graph r n) : Prop :=
  ∀ ⦃u v⦄, H.Adj u v → u.1 ≠ v.1

open scoped Classical in
noncomputable def partDeg (H : Graph r n) (v : Fin r × Fin n) (j : Fin r) : ℕ :=
  ∑ y : Fin n, if H.Adj v (j, y) then 1 else 0

def Divisible (H : Graph r n) : Prop :=
  ∀ v i j, i ≠ v.1 → j ≠ v.1 → partDeg H v i = partDeg H v j

/-- In an r-partite graph an r-clique has exactly one vertex in each part.
The function t lists these vertices as (i, t i). -/
def Decomposable (H : Graph r n) : Prop :=
  ∃ T : Finset (Fin r → Fin n),
    (∀ t ∈ T, ∀ i j, i ≠ j → H.Adj (i, t i) (j, t j)) ∧
    ∀ i j x y, H.Adj (i, x) (j, y) → ∃! t, t ∈ T ∧ t i = x ∧ t j = y

def Conj (r : ℕ) : Prop :=
  ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ H : Graph r n, Partite H → Divisible H →
    (∀ v j, j ≠ v.1 → r * n ≤ (r + 1) * partDeg H v j) → Decomposable H

theorem family (q : ℕ) (hq : Odd q) :
    ∃ H : Graph 3 (4 * q), Partite H ∧ Divisible H ∧
      (∀ v j, j ≠ v.1 → partDeg H v j = 3 * q) ∧ ¬ Decomposable H := by
  sorry

theorem disproof : ¬ Conj 3 := by
  sorry

end TripartiteNW
