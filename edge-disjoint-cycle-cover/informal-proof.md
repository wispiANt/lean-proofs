# Counterexamples to Lo–Patel–Yıldız Conjecture 9.2

**Conjecture 9.2** (A. Lo, V. Patel, M. A. Yıldız, *Cycle Partitions in Dense Regular Digraphs
and Oriented Graphs*, Forum Math. Sigma 13 (2025), e79, doi:10.1017/fms.2025.28, Section 9.2,
p. 30; the same wording in arXiv:2309.11677 v1 to v3). Let k ∈ ℕ with k ≥ 2. If G is a digraph on n
vertices with minimum semi-degree at least n/k, then V(G) can be covered by k − 1 edge-disjoint
cycles.

A digraph has no loops and at most one arc per ordered pair; a cycle has at least two vertices,
following the paper's definition (Section 2: a path v₁…v_k plus the arc v_k v₁).

**Cut balance.** For a vertex set S, every cycle uses as many arcs entering S as arcs leaving S.
Summing over a family of cycles, the number of arcs (with multiplicity) entering S equals the
number leaving S.

## 1. Every k ≥ 3 and every n ≥ 11

Let a = ⌊(n − 1)/2⌋. Let A = {0, …, a − 1}, x = a, B = {a + 1, …, n − 1}; give A, x, B levels
0, 1, 2. Put an arc u → v for all u ≠ v with level(u) ≤ level(v).

*Degrees.* A vertex of A has in-degree |A| − 1 = a − 1 (from A) and larger out-degree. A vertex of
B has out-degree |B| − 1 = n − a − 2 and larger in-degree. The vertex x has in-degree a and
out-degree n − a − 1. So the minimum semi-degree is min(a, n − a − 1) − 1 ≥ n/3 for n ≥ 11, hence
≥ n/k for every k ≥ 3. (At n = 10 it is 3 < 10/3.)

*No cover.* No arc leaves B. Every arc out of x enters B. A cover would contain an arc out of x,
so some arc enters B, and by cut balance some arc leaves B: impossible. So x lies on no cycle, and
no family of edge-disjoint cycles, of any size, covers V(G).

## 2. A strongly connected example (k = 3, n = 12)

A = {0, …, 4} and B = {5, …, 9} are complete digraphs. The vertices 10 and 11 receive arcs from
all of A and send arcs to all of B. The only arc from B ∪ {10, 11} to A is 5 → 0.

*Degrees.* Vertices of A have in-degree at least 4 (from A), vertices of B out-degree at least 4
(to B), and 10, 11 have in- and out-degree 5. Vertex 1 has semi-degree exactly 4 = 12/3.

*Strongly connected.* Every vertex reaches 0 (directly, or through 5 → 0), and 0 reaches every
vertex (directly, or through 10).

*No cover.* In a cover, 10 and 11 are tails of two distinct arcs, and every arc out of 10 or 11
enters B. So at least two arcs enter B. The only arc leaving B is 5 → 0, and edge-disjointness
lets it appear at most once. This contradicts cut balance.

Both arguments are checked in Lean (`Solution.lean`).

## 3. Higher connectivity (k = 3; not formalized)

Fix t ≥ 1. Take complete digraphs A and B on t + 4 vertices each and an independent set X of
t + 1 vertices. Add all arcs from A to X and from X to B, and a matching of t arcs b_i → a_i from
B to A (distinct tails, distinct heads). Then n = 3t + 9. Vertices of A have in-degree at least
t + 3 and out-degree 2t + 4; vertices of X have in- and out-degree t + 4; vertices of B have
out-degree at least t + 3 and in-degree 2t + 4. So the minimum semi-degree is t + 3 = n/3.

*Vertex connectivity t.* Delete a set S of fewer than t vertices. Each of A, B and X keeps a
vertex, and since each deleted vertex meets at most one matching arc, some matching arc b → a
survives. In what remains, every vertex reaches every vertex of B (A → X → B, and B is
complete), b reaches a, and a reaches every vertex of A and X. So the rest is strongly connected.
(Deleting the t tails of the matching disconnects it, so the connectivity is exactly t.)

*No cover.* Every vertex of X must be the tail of an arc of a cover, and every arc out of X
enters B, so at least t + 1 arcs of the cover enter B. Only the t matching arcs leave B, and
edge-disjointness lets each appear once. This contradicts cut balance. At t = 1 this is the
example of Section 2. This section is not formalized; the counts were also checked by computer
for t = 1, 2, 3.

## 4. Remarks

*Context.* The conjecture is the digraph analogue of the Enomoto–Kaneko–Tuza conjecture for
graphs (Combinatorics, Eger 1987, North-Holland 1988, 213–220), proved for 2-connected graphs by
Kouider (J. Graph Theory 18 (1994) 757–776) and in general by Kouider and Lonc (Combinatorica
16 (1996) 407–412). For k = 2 the conjecture holds by Ghouila-Houri's theorem (C. R. Acad. Sci.
Paris 251 (1960) 495–497). For each fixed k ≥ 2, the paper's Theorem 1.3 (with α = 1/k) covers
every d-regular digraph on sufficiently many vertices with d ≥ n/k by at most n/(d + 1) < k
vertex-disjoint cycles. Neither is formalized here.

*What the examples show.* They are elementary: the statement has no connectivity hypothesis.
Section 2 shows that strong connectivity alone does not repair it: that example has vertex
connectivity one (deleting 0 or 5 removes the only arc back to A). Section 3 extends it to any
fixed vertex connectivity.

*Convention.* Kouider and Lonc cover with k − 1 "cycles, edges or vertices". If a single vertex
counts as a cycle, the graph of Section 1 is covered by three cycles (a Hamilton cycle of A, one
of B, and the vertex x), so it is then a counterexample only for k = 3. Neither that variant nor
Section 2 under it is formalized.

*Prior work.* An AI literature search found no earlier counterexample; this is not a claim of
priority.
