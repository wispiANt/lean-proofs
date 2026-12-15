module

public import Mathlib

@[expose] public section

/-!
# Lo–Patel–Yıldız, Conjecture 9.2 (edge-disjoint cycle covers of digraphs) is false

A. Lo, V. Patel, M. A. Yıldız, *Cycle Partitions in Dense Regular Digraphs and Oriented
Graphs*, arXiv:2309.11677v3, Section 9.2, p. 30:

> Conjecture 9.2. Let k ∈ N with k ≥ 2. If G is a digraph on n vertices with minimum
> semi-degree at least n/k, then V(G) can be covered by k − 1 edge-disjoint cycles.

The conjecture has no connectivity hypothesis. A vertex with all in-arcs from one clique
and all out-arcs to another, with no route back, lies on no cycle (`counterexample_family`).
A strongly connected example also exists (`strongly_connected_counterexample`), so strong
connectivity alone does not rescue the statement.
-/

namespace LPY

/-- A digraph on the vertex set `Fin n`: at most one arc per ordered pair (opposite arcs are
distinct arcs, so digons are allowed) and no loops. `arc u v = true` is the arc `u → v`. -/
structure Digraph (n : ℕ) where
  arc : Fin n → Fin n → Bool
  loopless : ∀ v, arc v v = false

variable {n : ℕ}

def outDegree (G : Digraph n) (v : Fin n) : ℕ :=
  (List.finRange n).countP (G.arc v)

def inDegree (G : Digraph n) (v : Fin n) : ℕ :=
  (List.finRange n).countP (fun u => G.arc u v)

/-- The semi-degree of `v`: the smaller of its in- and out-degree. -/
def semiDegree (G : Digraph n) (v : Fin n) : ℕ :=
  min (inDegree G v) (outDegree G v)

/-- A directed cycle, as the list of its arcs in cyclic order: the heads are the tails shifted
left by one position. Distinct tails make the cycle simple. Looplessness excludes length one,
so every cycle has at least two vertices. -/
structure Cycle (G : Digraph n) where
  edges : List (Fin n × Fin n)
  valid : ∀ e ∈ edges, G.arc e.1 e.2 = true
  cyclic : ∃ v vs, edges.map Prod.fst = v :: vs ∧ edges.map Prod.snd = vs ++ [v]
  simple : (edges.map Prod.fst).Nodup

/-- All arcs of a family of cycles, with repetition. -/
def arcs {G : Digraph n} (cs : List (Cycle G)) : List (Fin n × Fin n) :=
  cs.flatMap Cycle.edges

/-- The cycles are edge-disjoint (no arc occurs twice across the family) and cover every
vertex (every vertex of a cycle is the tail of one of its arcs). -/
def Covers {G : Digraph n} (cs : List (Cycle G)) : Prop :=
  (arcs cs).Nodup ∧ ∀ x, ∃ y, (x, y) ∈ arcs cs

/-- **Conjecture 9.2** of Lo, Patel and Yıldız (arXiv:2309.11677v3, p. 30): for `k ≥ 2`, a
digraph on `n` vertices with minimum semi-degree at least `n / k` can be covered by at most
`k - 1` edge-disjoint cycles. `n ≤ k * semiDegree G v` is `semiDegree G v ≥ n / k` without
rounding. -/
def Conjecture92 : Prop :=
  ∀ (k : ℕ), 2 ≤ k → ∀ (n : ℕ) (G : Digraph n),
    (∀ v, n ≤ k * semiDegree G v) →
    ∃ cs : List (Cycle G), cs.length ≤ k - 1 ∧ Covers cs

/-- Every vertex reaches every vertex along arcs. -/
def StronglyConnected (G : Digraph n) : Prop :=
  ∀ u v, Relation.ReflTransGen (fun x y => G.arc x y = true) u v

/-- **Conjecture 9.2 is false.** -/
theorem not_conjecture92 : ¬ Conjecture92 := by
  sorry

/-- **A strongly connected counterexample** (`k = 3`, `n = 12`): minimum semi-degree
`4 = 12 / 3`, yet no family of edge-disjoint cycles, of any size, covers the vertices. -/
theorem strongly_connected_counterexample :
    ∃ G : Digraph 12, StronglyConnected G ∧ (∀ v, 12 ≤ 3 * semiDegree G v) ∧
      ∀ cs : List (Cycle G), ¬ Covers cs := by
  sorry

/-- **Counterexamples for every `k ≥ 3` and every `n ≥ 11`:** a digraph on `n` vertices with
minimum semi-degree at least `n / k` that no family of edge-disjoint cycles, of any size,
covers. -/
theorem counterexample_family (k n : ℕ) (hk : 3 ≤ k) (hn : 11 ≤ n) :
    ∃ G : Digraph n, (∀ v, n ≤ k * semiDegree G v) ∧
      ∀ cs : List (Cycle G), ¬ Covers cs := by
  sorry

end LPY
