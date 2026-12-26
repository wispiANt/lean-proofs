module

public import CrossUniform.Statement

@[expose] public section

namespace CrossUniform.Orders

/- Ranks are encoded by the number of successful prefixes, including
the empty prefix. Thus the empty downset has cutoff zero. Positions p
are one-based. The two child cutoffs are x (omitting) and y (including).
Before insertion the prefix of rank i tests i < x. At and after insertion
it tests i-1 < y. -/
def cutoff (x y p : ℕ) := if x = y ∧ p ≤ x then x+1 else x

theorem insertion {x y p i : ℕ} (hp : 1 ≤ p) (h₁ : y ≤ x) (h₂ : x ≤ y+1) :
    (if i < p then i < x else i-1 < y) ↔ i < cutoff x y p := by
  unfold cutoff
  split <;> split <;> omega

/-- The order on the remaining labels enters through a nested sequence
of prefix sets. For the first label z, shifting a later point to z
turns any successful nonempty prefix into an including-section witness. -/
theorem section_bounds {n m x y : ℕ} (hxm : x ≤ m) (hym : y ≤ m) (D : Family n) (z : Fin n)
    (U : ℕ → Finset (Fin n))
    (down : ∀ F ∈ D, ∀ G ⊆ F, G ∈ D)
    (swap : ∀ i, i+1 < m → U (i+1) ∈ D → insert z (U i) ∈ D)
    (hx : ∀ i, i < m → (U i ∈ D ↔ i < x))
    (hy : ∀ i, i < m → (insert z (U i) ∈ D ↔ i < y)) :
    y ≤ x ∧ x ≤ y+1 := by
  constructor
  · by_contra! h
    have := (hx x (by omega)).mp (down _ ((hy x (by omega)).mpr h) _ (Finset.subset_insert _ _))
    omega
  · by_contra! h
    have := (hy y (by omega)).mp (swap y (by omega) ((hx _ (by omega)).mpr h))
    omega

theorem truncation {x y b i : ℕ} :
    (i < y ∨ i < x ∧ i < b) ↔ i < max y (min x b) := by omega

end CrossUniform.Orders
