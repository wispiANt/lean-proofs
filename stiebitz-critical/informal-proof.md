# Two paths detecting a monochromatic edge

Fix k ≥ 4. Let H be a finite simple graph of order n ≥ 1 that is a subgraph
of some finite k-critical graph, called the original host. We prove that H
is an induced subgraph of a k-critical graph of order at most (5k + 13)n.
A k-critical graph has chromatic number k and admits a (k−1)-coloring after
any vertex or edge deletion.

Write q = k−1 ≥ 3. A q-coloring means a proper coloring with colors from
a set of size q. We first derive all the information we need from the
embedding of H into the original host.

## Information from the original host

For an edge ij of H, delete its image in the host and q-color the result.
The deleted edge must have equally colored ends, since otherwise the
whole host would be q-colorable. Restriction gives a coloring of H in
which ij is the only conflict. Injectivity matters here.

If H has no q-coloring, the embedding is onto, since we could otherwise
delete an unused vertex. An extra host edge between images of nonadjacent
vertices would likewise give a q-coloring by deletion and restriction.
Thus the original host already has order n and the embedding is induced.
This covers H itself k-critical.

## Isolated vertices

Suppose H has a q-coloring. Form F on N = n+1 vertices by adjoining a
center joined precisely to all isolated vertices of H. Every original
vertex now has an incident edge. The center can be isolated.

For an old edge use its single-conflict coloring, give the center color 0
and recolor all old isolates 1. For a spoke use a proper coloring of H,
give both ends of the spoke color 0 and all remaining old isolates color 1.
These changes affect no old edge. This works for edgeless H, including
n = 1. Each edge of F therefore has a coloring with just that conflict.

## Detecting one conflict

Build D with independent terminals indexed by F. Add a reference clique
of size q. In any q-coloring the clique uses each color once, so we name
colors by the reference vertices. Enforce a list by joining its vertex
to every reference vertex outside that list.

Use two paths on N positions each, in the terminal order. Let the predicted
sequence alternate 1, 2, starting with 1. At every position allow 0, the
predicted color except at the last position, and the other nonzero color
except at the first position. A zero-free path would follow the predicted
sequence by induction, contradicting the last list. Conversely, to place
a unique zero anywhere, follow the prediction before it and reverse the
two nonzero colors after it. Adjacent colors differ even at the break.

At each position on either path, let y denote the path vertex and h the
shared terminal. For j in {1,2} attach y–uⱼ–pⱼ with both new vertices
restricted to {0,j}. For each nonzero color d add a vertex with list {0,d}
adjacent to h and to p₂ if d = 1, or to p₁ otherwise.

When y has color 0, both intermediates must take their nonzero colors,
both ports must take 0 and every auxiliary must take its nonzero color.
Thus h has color 0, and these choices work whenever h has color 0.
When y has nonzero color, give the intermediates 0 and the ports their
own nonzero colors. Each auxiliary sees a port color outside its list.
Give it d if h has color 0 and 0 otherwise. This handles every possible
color of an unselected terminal, including a terminal selected on the other path.

For every ordered nonedge ij of F, including i = j, join the first port
at position i on the left to the second port at j on the right.
A zero on each path selects an edge, since the corresponding ports
both have color 0. Its terminals both have color 0 as well.

Conversely, given any terminal assignment with a monochromatic edge,
temporarily swap its common color with 0. Use the identity reference
coloring and put the unique path zeros at opposite ends of the edge.
The only possible cross conflict has two zero ports, and the chosen
pair has no cross edge. Undo the swap on every vertex. This extends
the original assignment exactly.

## Extracting the host and counting

Superimpose the edges of F on D to obtain J. A q-coloring is impossible
by detection. Deleting any prescribed edge allows a q-coloring by extending
the corresponding single-conflict assignment. Consequently every
non-q-colorable subgraph retains each such edge, since otherwise the
deletion coloring restricts to it.

Minimize a set of ordered adjacent pairs in J subject to having a conflict
in every q-color assignment. Take the undirected graph of those pairs on
their incident vertices and relabel by a finite initial segment. A proper
coloring would extend arbitrarily to all unused vertices, a contradiction.
Removing both orientations of any edge strictly reduces the chosen set,
so edge deletion admits a q-coloring. Every remaining vertex has an
incident edge. Its deletion also admits a q-coloring by ignoring it in
that edge's deletion coloring. The extracted graph has a vertex, since
an empty graph is q-colorable. Restore a deleted vertex with a fresh color
to obtain a k-coloring. Hence the extracted graph is k-critical.

All original terminals survive by incidence. All required edges survive
by the restriction argument. Since D contributes no terminal edges,
the original terminals induce H. Each position uses one terminal and
two groups of 1 + 4 + (q−1) vertices. Including the reference clique,
the order is at most q + (2q+9)(n+1) ≤ (5q+18)n because n ≥ 1.
Substituting q = k−1 gives the stated bound.
