# Proof outline

For groups of order one and two, use respectively the 12- and 10-vertex
graphs in Figures 1 and 2 of Frucht’s 1949 paper. Their adjacency lists are
in `Frucht/Witness.lean`. Frucht’s Theorems 2.3–2.4 prove that these two graphs
have automorphism groups of orders one and two, respectively; Lean formalizes those
short-cycle-type arguments, rechecking the shortest-cycle triples and propagating
fixed vertices along edges. In the 10-vertex graph this proves
that the stabilizer of one vertex is trivial and that its possible images
are exactly two. The exhibited involution exchanges them.

For a group of order at least three, index all its nonidentity elements as
`s₀, …, sₖ₋₁`, so `k ≥ 2`. In the colored Cayley digraph, color `i` sends
`g` to `g*sᵢ`. Replace each vertex by a ring with two ports per color, in
alternating outgoing and incoming order. For each directed arc of color
`i`, connect its two ports by a path with `i+2` interior vertices. At every
interior vertex attach a fresh rooted graph by a single edge. Each rooted
graph comes from subdividing an edge of the rigid 12-vertex graph; use one
subdivision at the first interior vertex and a different one at the rest.
Smoothing the unique degree-two vertex proves that both rooted graphs are
rigid and that they are not isomorphic. Each port has two ring neighbors and one path neighbor. Each attachment edge gives its
path-interior endpoint and its marker root their third neighbor; all other marker vertices
retain degree three.
The Cayley digraph reaches every other ring in one step, so the resulting
undirected simple graph is connected.

The attachment edges are precisely the bridges. Ring edges can be bypassed
around their rings; path edges can be bypassed by going the other way around
the finite right-`sᵢ` orbit, through paths of that color and through rings.
Every edge of the 12-vertex witness lies on a cycle: the alternate paths are listed in
`Frucht/Witness.lean` (`witness12Bypasses`). Subdividing an edge preserves this property,
so no internal marker edge is a bridge. Deleting bridges leaves
one core incident to many original bridges and one component per marker,
each incident to just one. The bridge endpoints in the core distinguish
path interiors from ring vertices. Inside the induced subgraph on those
interiors each component is one path; its size identifies the color and
its first marker identifies its direction. The two end attachments
identify the tail and head rings.

A graph automorphism therefore induces a permutation `f` on the rings with
`f(g*sᵢ) = f(g)*sᵢ`. Since the list contains every nonidentity element,
`f(g) = f(1)*g`. Left multiplication on the group indices lifts to a graph
automorphism. An automorphism fixing the rings fixes each colored directed
path, then each of its ordered vertices and attached ports, and finally
each vertex of the rigid markers. Thus left multiplication gives the full
automorphism group, with its multiplication preserved. The final step
relabels the finite tagged vertex type as `Fin n`.
