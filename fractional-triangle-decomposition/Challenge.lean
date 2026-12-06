module

public import Mathlib

@[expose] public section

/-!
# Fractional triangle decompositions of tournaments with many transitive triples

A fractional triangle decomposition of a tournament `T` on `n ≥ 3` vertices puts a weight
`w ≥ 0` on each 3-element vertex set so that every arc (every pair of distinct vertices) has
load exactly `1`: the 3-sets containing both of its ends carry total weight `1`.
The theorem below: every tournament on `n ≥ 3` vertices has a fractional triangle
decomposition whose transitive 3-sets carry total weight at least `n(n-3)/6`.
Equivalently the cyclic 3-sets carry total weight at most `n/3`. The bound is attained when
`3 ∣ n` (three equal parts oriented cyclically between parts).

By Yuster (*Vector clique decompositions*, arXiv:1902.00682, Theorem 1, tournament case;
not formalized) this gives his Conjecture 1: every tournament on `n ≡ 1, 3 (mod 6)` vertices
has a triangle decomposition with only `o(n^2)` cyclic triangles.

Encoding. A tournament on `Fin n` is an irreflexive relation `adj` (`adj u v` means the arc
`u → v`) with exactly one arc between any two distinct vertices. A weighting is a function
`w : Finset (Fin n) → ℝ` that vanishes off 3-element sets. A 3-set is transitive
(`IsTT adj s`) when it is `{a, b, c}` with arcs `a → b`, `b → c` and `a → c`.
-/

namespace FracDec

variable {n : ℕ}

/-- The vertex set `s` spans a transitive triple: `s = {a, b, c}` with `a → b`, `b → c`,
`a → c`. -/
def IsTT (adj : Fin n → Fin n → Prop) (s : Finset (Fin n)) : Prop :=
  ∃ a b c, s = {a, b, c} ∧ adj a b ∧ adj b c ∧ adj a c

open Classical in
/-- **Fractional decomposition bound.** Every tournament on `n ≥ 3` vertices has a fractional
triangle decomposition (weights `w ≥ 0` on 3-sets, load exactly `1` on every pair of distinct
vertices) whose transitive 3-sets carry total weight at least `n(n-3)/6`. -/
theorem fractional_decomposition (hn : 3 ≤ n) (adj : Fin n → Fin n → Prop)
    (hirr : ∀ u, ¬ adj u u)
    (htour : ∀ u v, u ≠ v → (adj u v ↔ ¬ adj v u)) :
    ∃ w : Finset (Fin n) → ℝ,
      (∀ s, 0 ≤ w s) ∧ (∀ s, s.card ≠ 3 → w s = 0) ∧
      (∀ u v, u ≠ v → ∑ s ∈ Finset.univ.filter (fun s => u ∈ s ∧ v ∈ s), w s = 1) ∧
      (n : ℝ) * (n - 3) / 6 ≤ ∑ s ∈ Finset.univ.filter (fun s => IsTT adj s), w s := by
  sorry

end FracDec
