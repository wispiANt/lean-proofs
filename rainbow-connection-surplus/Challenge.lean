module

public import Mathlib

@[expose] public section

/-!
# Two-colour rainbow connection above half the order

J. Barát, S. Boyadzhiyska and A. Freschi, *Rainbow connecting 2-colorings of super-Dirac
graphs*, arXiv:2609.11437 (v1, 10 Sep 2026), Conjecture 6.1:

> There exists a universal constant `C > 0` such that, if `G` is a graph with
> `δ(G) ≥ v(G)/2 + C`, then `rc(G) ≤ 2`.

The paper's definitions. Graphs are finite and simple. An edge-coloured graph is rainbow
connected if any two vertices are joined by a rainbow path, a path using no colour twice;
`rc(G)` is the least number of colours in an edge colouring making `G` rainbow connected
(`rc(G) = ∞` for disconnected `G`). For nonempty `G`, by the paper's Remark 1.2, `rc(G) ≤ 2` holds exactly when
the edges of `G` have a red/blue colouring in which every pair of nonadjacent vertices is joined
by a path of exactly two edges of opposite colours: an edge is itself a rainbow path, and a
rainbow path uses at most two colours, so it has at most two edges.

The formal definitions.

* `TwoRainbow G`: there is a colouring `c : Sym2 V → Bool` of the unordered pairs such that for
  all distinct nonadjacent `x`, `y` some common neighbour `w` has `c s(x, w) ≠ c s(y, w)`. Only
  the values of `c` on edges matter, so this is a two-colouring of the edges of `G`; the path
  `x w y` has three distinct vertices since `G` is loopless and `x ≠ y`. For nonempty `G`, this is Remark 1.2's
  form of `rc(G) ≤ 2` (adjacent pairs use their own edge).
* `G.minDegree` is Mathlib's minimum degree `δ(G)` (`0` for the empty vertex type), and the
  condition `δ(G) ≥ v(G)/2 + C` is read in `ℚ`, so `v(G)/2` is exact for odd order.

Three theorems are stated.

* `Rainbow.conjecture_6_1`: Conjecture 6.1, with a natural-number constant chosen before the
  vertex type and graph, for every finite graph with at least two vertices. (Any real `C` that
  works can be rounded up, and the proof uses `C = 512`.)
* `Rainbow.minimum_degree_surplus_512`: minimum degree at least `n/2 + 512` suffices.
* `Rainbow.ore_surplus_1024`: the Ore-type strengthening. If every pair of distinct nonadjacent
  vertices has degree sum at least `n + 1024`, then `TwoRainbow G`. (The paper's Question 6.3
  asks for degree sum `n`, with no surplus; that question is not addressed here.)
-/

namespace Rainbow

section
variable {V : Type*} (G : SimpleGraph V)

/-- A two-colouring of unordered pairs with a rainbow two-edge path for each nonedge. -/
def TwoRainbow : Prop :=
  ∃ c : Sym2 V → Bool, ∀ x y, x ≠ y → ¬G.Adj x y →
    ∃ w, G.Adj x w ∧ G.Adj y w ∧ c s(x,w) ≠ c s(y,w)

end

universe u
variable {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Every nonedge has degree sum at least the order plus 1024. -/
theorem ore_surplus_1024
    (h : ∀ x y, x ≠ y → ¬G.Adj x y →
      Fintype.card V + 1024 ≤ G.degree x + G.degree y) :
    TwoRainbow G := by
  sorry

/-- The minimum-degree hypothesis uses rational division, including for odd order. -/
theorem minimum_degree_surplus_512
    (h : (Fintype.card V : ℚ)/2 + 512 ≤ G.minDegree) :
    TwoRainbow G := by
  sorry

/-- Conjecture 6.1, with a constant independent of both the order and the graph. -/
theorem conjecture_6_1 :
    ∃ C : ℕ, ∀ {W : Type u} [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      2 ≤ Fintype.card W → (Fintype.card W : ℚ)/2 + C ≤ H.minDegree → TwoRainbow H := by
  sorry

end Rainbow
