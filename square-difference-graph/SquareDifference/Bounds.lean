module

public import Mathlib
public import SquareDifference.InducedSubgraph

@[expose] public section

/-!
# The graph and the bounds against the paper's wording

Conjecture 6.4 of R. Alweiss, arXiv:2307.08901v6 (p.14): "Let G be the square-difference graph on Z,
i.e. the graph in which x and x + d^2 are adjacent for all x, d ∈ Z with d ≠ 0. Then G has induced
subgraphs of arbitrarily large girth and arbitrarily large chromatic number."

`squareGraph_step_iff`: the adjacency `|x - y| = d^2, d ≠ 0` of `squareGraph` is the paper's step
relation in both orientations, with one nonzero `d` scoped over both disjuncts.

`witness_bounds`: the two conclusions of `of_density_majority` for a finite `X` give, for the same
induced graph, `k < chromaticNumber` and `g < egirth` in `ℕ∞`. `egirth` is Mathlib's extended girth
(`⊤` for an acyclic graph), so an acyclic induced graph is handled with no case split.
-/

namespace Alweiss

open Finset

/-- The adjacency of `squareGraph` is the paper's step relation: `y = x + d^2` or `x = y + d^2` for one `d ≠ 0`. -/
theorem squareGraph_step_iff (x y : ℤ) :
    squareGraph.Adj x y ↔ ∃ d : ℤ, d ≠ 0 ∧ (y = x + d ^ 2 ∨ x = y + d ^ 2) := by
  rw [squareGraph_adj]
  constructor
  · rintro ⟨d, hd, h⟩
    refine ⟨d, hd, ?_⟩
    rcases abs_cases (x - y) with ⟨h1, _⟩ | ⟨h1, _⟩
    · rw [h1] at h
      right; linarith
    · rw [h1] at h
      left; linarith
  · rintro ⟨d, hd, h | h⟩
    · refine ⟨d, hd, ?_⟩
      rw [h, show x - (x + d ^ 2) = -(d ^ 2) by ring, abs_neg, abs_of_nonneg (sq_nonneg d)]
    · refine ⟨d, hd, ?_⟩
      rw [h, show y + d ^ 2 - y = d ^ 2 by ring, abs_of_nonneg (sq_nonneg d)]

/-- **Bounds.** The two conclusions of `of_density_majority` for `X` give chromatic number above `k` and extended
girth above `g` for the very same induced graph `squareGraph.induce ↑X`. -/
theorem witness_bounds (k g : ℕ) (_hk : 3 ≤ k) (_hg : 3 ≤ g) (X : Finset ℤ)
    (hcol : ¬ (squareGraph.induce (↑X : Set ℤ)).Colorable k)
    (hcyc : ∀ (v : (↑X : Set ℤ)) (c : (squareGraph.induce (↑X : Set ℤ)).Walk v v),
      c.IsCycle → g < c.length) :
    (k : ℕ∞) < (squareGraph.induce (↑X : Set ℤ)).chromaticNumber ∧
      (g : ℕ∞) < (squareGraph.induce (↑X : Set ℤ)).egirth := by
  refine ⟨not_le.mp fun h => hcol (SimpleGraph.chromaticNumber_le_iff_colorable.mp h), ?_⟩
  have h1 : (((g + 1 : ℕ)) : ℕ∞) ≤ (squareGraph.induce (↑X : Set ℤ)).egirth :=
    SimpleGraph.le_egirth.mpr fun a w hw => by exact_mod_cast (hcyc a w hw : g < w.length)
  exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self g) h1

end Alweiss
