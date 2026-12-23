module

public import NCK

@[expose] public section

/-! The definitions are in `NCK/Statement.lean`. -/

namespace NecklaceCuts

/-- The rows `0, …, m` defined by two enumerations are exactly the sequences in which each step
exchanges one bead of part `A` with one bead of part `B`, and every bead changes sides in exactly
one step. -/
theorem flipping_iff {n m : ℕ} (r : ℕ → Fin n → Bool) :
    (∃ a b : Fin m → Fin n, Function.Bijective (Sum.elim a b) ∧ ∀ t ≤ m, r t = flipRow a b t) ↔
      (∀ t < m, ∃ x y, r t x = true ∧ r t y = false ∧ r (t + 1) x = false ∧ r (t + 1) y = true ∧
        ∀ z, z ≠ x → z ≠ y → r (t + 1) z = r t z) ∧
      ∀ x, ∃! t, t < m ∧ r t x ≠ r (t + 1) x := by
  exact rows_iff r

/-- The last row is the complement of the first. -/
theorem flipping_last {n m : ℕ} {a b : Fin m → Fin n} (h : Function.Bijective (Sum.elim a b))
    (x : Fin n) : flipRow a b m x = !flipRow a b 0 x := by
  exact flipRow_last h x

/-- `cut N` is well defined: some flipping sequence of fair bisections exists, the value `cut N`
is attained, and no smaller bound works. -/
theorem cut_isLeast.{u} {α : Type u} [DecidableEq α] {N : List α} (h : IsNecklace N) :
    HasFlipping N (cut N) ∧ ∀ r, HasFlipping N r → cut N ≤ r := by
  exact cut_spec h

/-- The explicit family: `N_d` has `k_d = (9 ^ (d + 1) - 1) / 4` colours and
`cut(N_d) ≥ k_d + d + 2`. -/
theorem family_bound (d : ℕ) : IsNecklace (family d 0) ∧
    (family d 0).toFinset.card = (9 ^ (d + 1) - 1) / 4 ∧
    (9 ^ (d + 1) - 1) / 4 + d + 2 ≤ cut (family d 0) := by
  exact ⟨family_necklace d 0, (family_colours d 0).trans (numColours_eq d),
    numColours_eq d ▸ family_cut d 0⟩

/-- For every `C` some necklace with exactly `k` colours has `cut(N) > k + C`. -/
theorem overhead_unbounded (C : ℕ) : ∃ (k : ℕ) (N : List ℕ),
    IsNecklace N ∧ N.toFinset.card = k ∧ k + C < cut N := by
  exact ⟨_, family C 0, (family_bound C).1, (family_bound C).2.1, by have := (family_bound C).2.2; omega⟩

/-- **Second half of Question 4.11: no.** There is no constant `C` with `cut(N) ≤ k + C` for every
necklace `N` with `k` colours. -/
theorem no_absolute_constant :
    ¬ ∃ C : ℕ, ∀ N : List ℕ, IsNecklace N → cut N ≤ N.toFinset.card + C := by
  exact fun ⟨C, h⟩ => by
    obtain ⟨k, N, h1, rfl, h3⟩ := overhead_unbounded C
    exact absurd (h N h1) (by omega)

end NecklaceCuts
