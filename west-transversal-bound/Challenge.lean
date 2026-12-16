module

public import Mathlib.Data.Set.Card
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Lattice.Nat

/-! # Transversals in uniform hypergraphs of maximum degree three

Each index in I is one edge occurrence. Equal edges at different indices
count separately in the degree and in the number of edges. The infimum
is the minimum cardinality of a vertex set meeting every edge.
-/

public section
namespace West

/-- Henning and Yeo, Conjecture 12. -/
theorem conjecture12 {V I : Type*} [Finite V] [Finite I]
    (edge : I → Finset V) {k : ℕ} (hk : 2 ≤ k)
    (uniform : ∀ i, (edge i).card = k)
    (degree : ∀ v, {i | v ∈ edge i}.ncard ≤ 3) :
    ((sInf {t : ℕ | ∃ T : Finset V, (∀ i, ∃ v ∈ T, v ∈ edge i) ∧ T.card = t} : ℕ) : ℝ)
      ≤ (Nat.card V : ℝ) / k + (Nat.card I : ℝ) / 6 := by
  sorry

end West
