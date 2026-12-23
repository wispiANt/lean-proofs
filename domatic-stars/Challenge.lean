module

/-
Sufficiency half of Conjecture 3 of Q. Chuet, S. Djelloul, H. La, F. Pirot, H. Zaredehabadi,
arXiv:2606.02030v1: for every finite tree `H` of diameter at most 3, the graphs with no induced copy
of `H` are DOM-bounded. The necessity half is proved in that paper and is not formalized here.

Credit. Z. He's note on the split-graph case (doi 10.5281/zenodo.24700575, ideas credited via
the DataCite abstract) contributed the ideas of ordering vertices by neighbourhood size, near-nesting of
neighbourhoods along edges, and handling the exceptions by the local lemma.
-/
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-! # Definitions: double stars, dominating sets, domatic number, DOM-bounded classes

Source: Q. Chuet, S. Djelloul, H. La, F. Pirot, H. Zaredehabadi, arXiv:2606.02030v1. -/

namespace DomaticStars
open Finset

universe u

/-- The double star `S(r,r)`. The vertex `(b, none)` is the centre on side `b`, and `(b, some i)` is
its `i`-th leaf. The two centres are adjacent and each centre is adjacent to its own leaves. -/
def doubleStar (r : ℕ) : SimpleGraph (Bool × Option (Fin r)) where
  Adj x y := (x.1 ≠ y.1 ∧ x.2 = none ∧ y.2 = none) ∨
    (x.1 = y.1 ∧ ((x.2 = none ∧ y.2 ≠ none) ∨ (x.2 ≠ none ∧ y.2 = none)))
  symm := ⟨fun x y h => by
    rcases h with ⟨h, a, b⟩ | ⟨h, ⟨a, b⟩ | ⟨a, b⟩⟩
    · exact Or.inl ⟨h.symm, b, a⟩
    · exact Or.inr ⟨h.symm, Or.inr ⟨b, a⟩⟩
    · exact Or.inr ⟨h.symm, Or.inl ⟨b, a⟩⟩⟩
  loopless := ⟨fun x h => by
    rcases h with ⟨h, -, -⟩ | ⟨-, ⟨a, b⟩ | ⟨a, b⟩⟩
    · exact h rfl
    · exact b a
    · exact a b⟩

variable {V : Type*}

/-- `G` has no induced copy of `H`. -/
def InducedFree {W : Type*} (H : SimpleGraph W) (G : SimpleGraph V) : Prop := IsEmpty (H ↪g G)

/-- Every vertex is in `X` or has a neighbour in `X`. -/
def IsDominating (G : SimpleGraph V) (X : Finset V) : Prop := ∀ v, v ∈ X ∨ ∃ u ∈ X, G.Adj v u

/-- Every vertex has a neighbour in `X`. -/
def IsTotalDominating (G : SimpleGraph V) (X : Finset V) : Prop := ∀ v, ∃ u ∈ X, G.Adj v u

/-- `G` has `k` pairwise disjoint dominating sets. -/
def HasDisjointDominating (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ X : Fin k → Finset V, (∀ i j, i ≠ j → Disjoint (X i) (X j)) ∧ ∀ i, IsDominating G (X i)

/-- `G` has `k` pairwise disjoint total dominating sets. -/
def HasDisjointTotalDominating (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ X : Fin k → Finset V, (∀ i j, i ≠ j → Disjoint (X i) (X j)) ∧ ∀ i, IsTotalDominating G (X i)

/-- The natural supremum of feasible counts of disjoint dominating sets. On finite nonempty graphs
this maximum exists and is at most `δ(G) + 1`. -/
noncomputable def domaticNumber (G : SimpleGraph V) : ℕ := sSup {k | HasDisjointDominating G k}

/-- A class `P` of nonempty finite graphs (on vertex types in universe `u`) is DOM-bounded if
`DOM(G) ≥ f(δ(G))` on the class for some positive unbounded function `f`. -/
def DOMBounded (P : ∀ V : Type u, SimpleGraph V → Prop) : Prop :=
  ∃ f : ℕ → ℕ, (∀ d, 0 < f d) ∧ (∀ m, ∃ d, m < f d) ∧
    ∀ (V : Type u) [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj],
      P V G → f G.minDegree ≤ domaticNumber G

/-- **Theorem 1.** Let `r, k ≥ 1` and let `G` be a finite graph with no induced `S(r,r)` and minimum
degree at least `4k · max(r, 15 + 6 ln k + 2 ln r)`. Then `G` has `k` pairwise disjoint total
dominating sets. -/
theorem theorem_one {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {r k : ℕ}
    (hr : 1 ≤ r) (hk : 1 ≤ k) (hfree : InducedFree (doubleStar r) G)
    (hδ : 4 * (k : ℝ) * max (r : ℝ) (15 + 6 * Real.log k + 2 * Real.log r) ≤ G.minDegree) :
    HasDisjointTotalDominating G k := by
  sorry

/-- **Corollary 2.** For `r ≥ 1`, every finite `G` with no induced `S(r,r)` and minimum degree `δ ≥ 1` has
domatic number at least `⌊δ / (32 ln δ + 4r + 60)⌋`. -/
theorem corollary_two {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ}
    (hr : 1 ≤ r) (hfree : InducedFree (doubleStar r) G) (hδ : 1 ≤ G.minDegree) :
    ⌊(G.minDegree : ℝ) / (32 * Real.log G.minDegree + 4 * r + 60)⌋₊ ≤ domaticNumber G := by
  sorry

/-- For every `r ≥ 1`, the domatic number of graphs with no induced `S(r,r)` tends to infinity with the
minimum degree. -/
theorem domaticNumber_tendsto (r m : ℕ) (hr : 1 ≤ r) :
    ∃ d₀ : ℕ, ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      InducedFree (doubleStar r) G → d₀ ≤ G.minDegree → m ≤ domaticNumber G := by
  sorry

/-- **Conjecture 3, sufficiency half.** For every finite tree `H` of diameter at most 3, the class of
graphs with no induced copy of `H` is DOM-bounded. -/
theorem conjecture_three_sufficiency {W : Type*} [Fintype W] (H : SimpleGraph W) (hH : H.IsTree)
    (hdiam : H.diam ≤ 3) : DOMBounded.{u} fun _ G => InducedFree H G := by
  sorry

end DomaticStars
