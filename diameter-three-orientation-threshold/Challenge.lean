module

public import Mathlib

@[expose] public section

/-!
# Orientations of diameter at most three: the size threshold

S. Boriboon and T. Kittipassorn, *A Size Condition for Small Diameter Orientable Graphs*,
arXiv:2508.17569v1 (2025). For `2 ≤ d ≤ n - 2` let `m(n, d)` be the minimum number `m` such
that every bridgeless graph of order `n` and size at least `m` has an orientation of diameter at
most `d`. Their Conjecture 4 predicts `m(n, d) = C(n-d, 2) + n + 2`. For `d = 3` that is
`C(n-3, 2) + n + 2`. The theorem below gives one edge fewer for every `n ≥ 10000`:

  `m(n, 3) = C(n-2, 2) + 4 = C(n-3, 2) + n + 1`.

So Conjecture 4 fails for `d = 3` at every such `n`, every bridgeless graph of that order and size
`C(n-3, 2) + n + 1` has an orientation of diameter at most three (so no bridgeless graph of the
kind asked for in the paper's Problem 7 exists; its wording says only "a graph"), and the bound of
Problem 8 for `d = 3` holds with one edge to spare. The second theorem is the lower bound, for
every `n ≥ 5`.

Encoding.

* A graph on `Fin n` is a symmetric loopless relation `adj` (`Graph n`).
* `size G` is the number of edges: half the sum of the degrees.
* `Sturdy G`: every nontrivial cut has a crossing edge `i - j` (`i` on the chosen side) other than
  any one prescribed ordered pair `(c, d)`. That is, every cut has at least two crossing edges:
  for `n ≥ 2`, `G` is connected and has no bridge (bridgeless in the paper's sense).
* `Orients G D`: the arc relation `D` has an arc in exactly one direction on each edge of `G`
  and no others.
* `Three D a b`: there is a walk of at most three arcs from `a` to `b`. `Wins G`:
  some orientation has diameter at most three.
* `SizeForces n m`: every sturdy graph on `n` vertices with at least `m` edges has such an
  orientation. Since this is monotone in `m`, the least such `m` is `m(n, 3)`.
-/

open Finset
open scoped Classical
noncomputable section
namespace BK
variable {n : ℕ}
abbrev V (n : ℕ) := Fin n
abbrev Reln (n : ℕ) := V n → V n → Prop

structure Graph (n : ℕ) where
  adj : Reln n
  sym : ∀ {u v}, adj u v → adj v u
  loop : ∀ u, ¬ adj u u

variable (G : Graph n) (S : Finset (V n)) (u v : V n)
def nb := S.filter (G.adj u)
/-- The number of undirected edges, counted by summing degrees and halving. -/
def size := (∑ a, (nb G univ a).card) / 2

/-- Every nontrivial cut has at least two edges (connected and bridgeless). -/
def Sturdy : Prop := ∀ P : V n → Prop, ∀ a b, P a → ¬ P b →
  ∀ c d, ∃ i j, P i ∧ ¬ P j ∧ G.adj i j ∧ (i ≠ c ∨ j ≠ d)

def Orients (D : Reln n) := (∀ a b, G.adj a b ↔ D a b ∨ D b a) ∧
  ∀ a b, D a b → ¬ D b a

def Two (D : Reln n) (a b : V n) := a = b ∨ D a b ∨ ∃ c, D a c ∧ D c b
def Three (D : Reln n) (a b : V n) := Two D a b ∨ ∃ c, D a c ∧ Two D c b
def Wins := ∃ D, Orients G D ∧ ∀ a b, Three D a b
/-- The diameter-three forcing property at edge threshold m on the labelled vertex set Fin n. -/
def SizeForces (n m : ℕ) := ∀ G : Graph n, Sturdy G → m ≤ size G → Wins G

/-- **The diameter-three threshold.** For every `n ≥ 10000`, the least `m` such that every
connected bridgeless graph on `n` vertices with at least `m` edges has an orientation of diameter
at most three is `C(n-2, 2) + 4`. -/
theorem diameter_three (n : ℕ) (hn : 10000 ≤ n) :
    IsLeast {m : ℕ | SizeForces n m} ((n-2).choose 2 + 4) := by
  sorry

/-- **Sharpness**, for every `n ≥ 5`: a connected bridgeless graph with `C(n-2, 2) + 3` edges
(a clique on `n - 2` vertices plus a path `a - x - y - b` through the two other vertices, with
distinct clique ends `a`, `b`) has no orientation of diameter at most three. -/
theorem sharpness (hn : 5 ≤ n) : ∃ G : Graph n, Sturdy G ∧
    size G = (n-2).choose 2 + 3 ∧ ¬ Wins G := by
  sorry

end BK
