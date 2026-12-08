module

public import Mathlib

@[expose] public section

/-!
# Packings of directed 4-cycles

Fractional and integral results on packing directed 4-cycles (`C₄`):

* **Eulerian orientations of `K_{r,c}`.** Every Eulerian orientation of the complete bipartite
  graph `K_{r,c}` has fractional `C₄`-packing number exactly `r c / 4` (the fractional form of the
  Brualdi–Shen conjecture). If `r ≤ c`, there is also an arc-disjoint `C₄`-packing with at least
  `(r c / 4) (1 - √(2r/c))` cycles.
* **Regular tournaments.** Every regular tournament on `n` vertices has a fractional
  `C₄`-packing of total weight at least `n (n - 3) / 8`.

Representation of cycles. A directed 4-cycle is indexed by an ordered vertex 4-tuple read along
the cycle. Each cycle therefore has several indices (its rotations: two in the bipartite case,
where the tuple starts at a row; four in a tournament). The load of an arc is the total weight of
all indices that use it, counted with multiplicity, so this is harmless: summing the weights of
the rotations of a cycle turns a packing on indices into a packing on cycles with the same loads
and the same total weight, and conversely a packing on cycles is a packing on indices (put each
cycle's weight on one rotation).
-/

namespace FracC4

/-! ## Eulerian orientations of `K_{r,c}` -/

namespace Bipartite

variable {r c : ℕ}

/-- `A u x = true` means the arc goes from row `u` to column `x`; otherwise from `x` to `u`.
The orientation is Eulerian (in-degree = out-degree at every vertex) iff twice the number of
out-arcs at each row equals `c` and twice the number of in-arcs at each column equals `r`. -/
def IsEulerian (A : Fin r → Fin c → Bool) : Prop :=
  (∀ u, 2 * (Finset.univ.filter (fun x => A u x = true)).card = c) ∧
    ∀ x, 2 * (Finset.univ.filter (fun u => A u x = true)).card = r

/-- The tuple `(u, x, v, y)` (rows `u, v`, columns `x, y`) is the directed 4-cycle
`u → x → v → y → u`. Distinct rows suffice: `x ≠ y` follows from `A u x ≠ A u y`. -/
def IsC4 (A : Fin r → Fin c → Bool) (t : Fin r × Fin c × Fin r × Fin c) : Prop :=
  t.1 ≠ t.2.2.1 ∧ A t.1 t.2.1 = true ∧ A t.2.2.1 t.2.1 = false ∧
    A t.2.2.1 t.2.2.2 = true ∧ A t.1 t.2.2.2 = false

/-- Number of times the edge `p = (row, column)` is one of the four edges `ux, vx, vy, uy` of
`t = (u, x, v, y)`. Each edge of `K_{r,c}` carries exactly one arc, so edges index arcs. -/
def edgeInd (t : Fin r × Fin c × Fin r × Fin c) (p : Fin r × Fin c) : ℝ :=
  (if p = (t.1, t.2.1) then 1 else 0) + (if p = (t.2.2.1, t.2.1) then 1 else 0) +
    (if p = (t.2.2.1, t.2.2.2) then 1 else 0) + (if p = (t.1, t.2.2.2) then 1 else 0)

/-- A fractional `C₄`-packing: nonnegative weights, zero off directed 4-cycles, load at most `1`
on every arc. -/
def IsFracPacking (A : Fin r → Fin c → Bool) (w : Fin r × Fin c × Fin r × Fin c → ℝ) : Prop :=
  (∀ t, 0 ≤ w t) ∧ (∀ t, ¬ IsC4 A t → w t = 0) ∧ ∀ p, ∑ t, w t * edgeInd t p ≤ 1

/-- **Lower bound.** Every Eulerian orientation of `K_{r,c}` has a fractional `C₄`-packing of
total weight `r c / 4`. -/
theorem fractional_c4_eulerian (A : Fin r → Fin c → Bool) (hA : IsEulerian A) :
    ∃ w, IsFracPacking A w ∧ ∑ t, w t = (r : ℝ) * c / 4 := by
  sorry

/-- **Upper bound.** No fractional `C₄`-packing of an orientation of `K_{r,c}` exceeds
`r c / 4` (each cycle uses four of the `r c` arcs). Together with the lower bound, the fractional
packing number of an Eulerian orientation is exactly `r c / 4`. -/
theorem fractional_c4_eulerian_le (A : Fin r → Fin c → Bool)
    (w : Fin r × Fin c × Fin r × Fin c → ℝ) (hw : IsFracPacking A w) :
    ∑ t, w t ≤ (r : ℝ) * c / 4 := by
  sorry

/-! ### Integral packings (Theorem 1(b)) -/

/-- An (integral) `C₄`-packing: a finite set `S` of directed 4-cycles, pairwise arc-disjoint.
Each `t ∈ S` is a directed 4-cycle (`IsC4`), and every edge of `K_{r,c}` (equivalently, its one
arc) lies on at most one cycle of `S`, counted with multiplicity: `∑ t ∈ S, edgeInd t p ≤ 1`.
Rotations: the cycle `u → x → v → y → u` has exactly two indices, `(u, x, v, y)` and
`(v, y, u, x)`, and both use the same four edges; if both were in `S` each of those edges would
have load `2`. So the load condition already forbids counting one cycle twice, and `S.card` is
the number of distinct arc-disjoint cycles. -/
def IsPacking (A : Fin r → Fin c → Bool) (S : Finset (Fin r × Fin c × Fin r × Fin c)) : Prop :=
  (∀ t ∈ S, IsC4 A t) ∧ ∀ p, ∑ t ∈ S, edgeInd t p ≤ 1

/-- **Theorem 1(b).** If `r ≤ c`, every Eulerian orientation of `K_{r,c}` has an arc-disjoint
`C₄`-packing with at least `(r c / 4) (1 - √(2r/c))` cycles. (If `r = 0` or `c = 0` the bound is
`0`; in Lean `2 * r / c = 0` when `c = 0`.) -/
theorem c4_packing_eulerian (A : Fin r → Fin c → Bool) (hA : IsEulerian A) (hrc : r ≤ c) :
    ∃ S, IsPacking A S ∧ (r : ℝ) * c / 4 * (1 - Real.sqrt (2 * r / c)) ≤ S.card := by
  sorry

end Bipartite

/-! ## Regular tournaments -/

namespace Tournament

variable {n : ℕ}

/-- A regular tournament on `Fin n`: `adj u v` is the arc `u → v`; irreflexive, exactly one arc
between distinct vertices, every out-degree `(n - 1) / 2` (so `n` is odd or `0`). -/
def IsRegularTournament (adj : Fin n → Fin n → Prop) [DecidableRel adj] : Prop :=
  (∀ u, ¬ adj u u) ∧ (∀ u v, u ≠ v → (adj u v ↔ ¬ adj v u)) ∧
    ∀ u, 2 * (Finset.univ.filter (adj u)).card + 1 = n

/-- The four cyclic arcs of `(a, b, c, d)` exist and opposite vertices differ. For loopless `adj`,
adjacent vertices also differ, so the tuple represents a directed 4-cycle on four distinct
vertices. -/
def IsC4 (adj : Fin n → Fin n → Prop) (t : Fin n × Fin n × Fin n × Fin n) : Prop :=
  adj t.1 t.2.1 ∧ adj t.2.1 t.2.2.1 ∧ adj t.2.2.1 t.2.2.2 ∧ adj t.2.2.2 t.1 ∧
    t.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2

/-- Number of times the ordered pair `p` is one of the arcs `ab, bc, cd, da` of
`t = (a, b, c, d)`. -/
def arcInd (t : Fin n × Fin n × Fin n × Fin n) (p : Fin n × Fin n) : ℝ :=
  (if p = (t.1, t.2.1) then 1 else 0) + (if p = (t.2.1, t.2.2.1) then 1 else 0) +
    (if p = (t.2.2.1, t.2.2.2) then 1 else 0) + (if p = (t.2.2.2, t.1) then 1 else 0)

/-- For loopless `adj`, a fractional `C₄`-packing: nonnegative weights, zero off directed
4-cycles, load at most `1` on every arc. -/
def IsFracPacking (adj : Fin n → Fin n → Prop) (w : Fin n × Fin n × Fin n × Fin n → ℝ) :
    Prop :=
  (∀ t, 0 ≤ w t) ∧ (∀ t, ¬ IsC4 adj t → w t = 0) ∧
    ∀ u v, adj u v → ∑ t, w t * arcInd t (u, v) ≤ 1

/-- **Regular tournaments.** Every regular tournament on `n` vertices has a fractional
`C₄`-packing of total weight at least `n (n - 3) / 8`. -/
theorem fractional_c4_regular_tournament (adj : Fin n → Fin n → Prop) [DecidableRel adj]
    (hT : IsRegularTournament adj) :
    ∃ w, IsFracPacking adj w ∧ (n : ℝ) * (n - 3) / 8 ≤ ∑ t, w t := by
  sorry

end Tournament

end FracC4
