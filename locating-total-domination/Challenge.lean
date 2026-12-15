module

public import Mathlib

@[expose] public section

/-!
# Conjecture 1 of Foucaud and Henning

F. Foucaud and M. A. Henning, arXiv:1503.02950, Conjecture 1 (restated by Chakraborty et al.,
arXiv:2211.14178): every twin-free graph of order `n` without isolated vertices has a
locating-total dominating set of size at most `2n/3`.

The paper's definitions, for a finite simple graph `G` on vertex set `V`, are written here directly
in Mathlib's `SimpleGraph` language, with `N(x) = G.neighborSet x` the open neighbourhood:

* no isolated vertices: every vertex `x` has a neighbour `y`;
* twin-free: no two distinct vertices have the same open neighbourhood `N(x)` (no open twins) or
  the same closed neighbourhood `N[x] = N(x) ∪ {x}` (no closed twins); that is, both neighbourhood
  maps are injective;
* `D` is a total dominating set: every vertex (in `D` or not) has a neighbour in `D`;
* `D` is locating: distinct vertices `x, y` outside `D` have distinct traces `N(x) ∩ D ≠ N(y) ∩ D`;
  the statement uses the contrapositive, equal traces force `x = y`.

The size bound `|D| ≤ 2n/3` is written `3 * |D| ≤ 2 * n` in natural numbers, with
`n = Fintype.card V`.
-/

namespace FoucaudHenning

/-- **Conjecture 1 (Foucaud–Henning).** Every finite twin-free graph without isolated vertices has
a locating-total dominating set `D` with `3 |D| ≤ 2 |V|`. -/
theorem conjecture_1 {V : Type*} [Fintype V] (G : SimpleGraph V)
    (noIso : ∀ x, ∃ y, G.Adj x y)
    (openTwinFree : Function.Injective G.neighborSet)
    (closedTwinFree : Function.Injective (fun x => insert x (G.neighborSet x))) :
    ∃ D : Finset V, (∀ x, ∃ y ∈ D, G.Adj x y) ∧
      (∀ x ∉ D, ∀ y ∉ D, G.neighborSet x ∩ (D : Set V) =
        G.neighborSet y ∩ (D : Set V) → x = y) ∧
      3 * D.card ≤ 2 * Fintype.card V := by
  sorry

end FoucaudHenning
