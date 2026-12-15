module

public import Mathlib

@[expose] public section

/-!
# Conjecture 6.4 of Alweiss

R. Alweiss, arXiv:2307.08901v6, Conjecture 6.4 (p.14): "Let G be the square-difference graph on
Z, i.e. the graph in which x and x + d^2 are adjacent for all x, d ∈ Z with d ≠ 0. Then G has
induced subgraphs of arbitrarily large girth and arbitrarily large chromatic number."

`squareGraph` is that graph: `x` and `y` are adjacent when `|x - y| = d ^ 2` for some `d ≠ 0`,
which is `y = x + d ^ 2` or `x = y + d ^ 2` (the proof shows this equivalence as
`Alweiss.squareGraph_step_iff`). There are no loops, since `d ≠ 0`.

The statement asks, for every `k` and `g`, for one induced subgraph with chromatic number above `k`
and girth above `g`; it is moreover taken finite, induced on a `Finset ℤ`. `chromaticNumber` and
`egirth` take values in `ℕ∞`; `egirth` is Mathlib's extended girth, the length of a shortest cycle,
and `⊤` for a graph with no cycle.
-/

namespace Alweiss

/-- The square-difference graph on `ℤ`: `x` and `y` are adjacent when `|x - y| = d ^ 2` for some
integer `d ≠ 0`, that is, when `y = x + d ^ 2` or `x = y + d ^ 2`. -/
def squareGraph : SimpleGraph ℤ where
  Adj x y := ∃ d : ℤ, d ≠ 0 ∧ |x - y| = d ^ 2
  symm := ⟨fun x y ⟨d, hd, h⟩ => ⟨d, hd, by rw [abs_sub_comm]; exact h⟩⟩
  loopless := ⟨fun x ⟨d, hd, h⟩ => by
    simp only [sub_self, abs_zero] at h
    exact hd ((pow_eq_zero_iff two_ne_zero).1 h.symm)⟩

/-- **Conjecture 6.4.** For all `k` and `g` there is a finite set `X ⊆ ℤ` whose induced subgraph
of the square-difference graph has chromatic number greater than `k` and girth greater than `g`. -/
theorem conjecture_6_4 (k g : ℕ) :
    ∃ X : Finset ℤ,
      (k : ℕ∞) < (squareGraph.induce (↑X : Set ℤ)).chromaticNumber ∧
      (g : ℕ∞) < (squareGraph.induce (↑X : Set ℤ)).egirth := by
  sorry

end Alweiss
