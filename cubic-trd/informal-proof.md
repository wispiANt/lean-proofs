# A protected pair and a half-order bound

**Theorem** ([Henning and Yeo, *Total Domination in Graphs*, p. 155, Conjecture 18.16](https://doi.org/10.1007/978-1-4614-6525-6_18)). In every finite simple connected cubic graph G on n vertices there is a set S of size at most n/2 such that every vertex has a neighbor in S and every vertex outside S has a neighbor outside S.

The key is to **allow an adjacent pair to be exempt from seeing the second color**. When an exemption is needed, we choose a pair with no common neighbor. This lets us remove both vertices together in the only case where the count would exceed the target.

## 1. Assign a distinct neighbor to each vertex

Write N(X) for the union of the open neighborhoods of vertices in X. Counting ordered adjacent pairs from X to N(X) gives 3|X| ≤ 3|N(X)|. Hall’s theorem applied to the family of open neighborhoods gives a permutation f of the vertices with x adjacent to f(x) for all x.

We may arrange that f swaps two vertices. If a cycle of the permutation has even length, pair its consecutive vertices and swap the members of each pair. Otherwise every cycle has odd length. Since 3n is twice the edge count, n is even, so there are at least two cycles. Connectedness gives an edge uv between two different cycles. Swap u and v. Removing u and v from their respective cycles leaves two even paths, which we pair consecutively. Keep f unchanged off the modified cycles. Every new image is still a neighbor.

[Lean — incidence count and Hall](Solution.lean#L36-L115) · [pairing paths and combining orbits](Solution.lean#L394-L587)

## 2. Start with two or four colored vertices

We will color the vertices red and blue. Our requirements are that every vertex see red and every vertex outside a protected set P see blue. We keep P red. It will be empty or consist of adjacent vertices with no common neighbor.

Let f swap u and v. If they have no common neighbor, color both red and put P = {u,v}. Otherwise let w be a common neighbor and let x be the third neighbor of w. Both u and v are already paired. Consequently both the image and the preimage of w must be x, so f swaps w and x. If w and x have no common neighbor use this pair instead.

In the remaining case a common neighbor of w and x is u or v, say u. Color u,v red and w,x blue, and put P = ∅. Every one of the four vertices already sees both colors. In particular v sees u and w, and x sees u and w. This also works if the fourth possible cross edge vx is present.

[Lean — safe pair, diamond and case split](Solution.lean#L295-L392)

## 3. Extend the coloring

Let I consist initially of the two or four starting vertices. The colored set J equals f(I), initially I itself. Keep the invariant that vertices in I have the required neighbors in J. If some vertex z outside I has a neighbor y in J, color f(z) opposite to y and add z to I. Its image was uncolored by injectivity. The new vertex z now sees both colors and earlier witnesses persist.

Choose an admissible I of maximum size containing the starting set, allowing any coloring satisfying the invariant. The extension is then impossible, so N(J) ⊆ I. Since |J| = |I|, the 3|J| ordered incidences from J use up all 3|I| available incidences at I. Thus N(I) ⊆ J as well. The intersection I ∩ J contains the starting vertices and is closed under neighbors, so by connectedness it is all of V(G).

Write R for the red set. We have P ⊆ R, every vertex sees R, and every vertex outside P sees V(G) ∖ R.

[Lean — extension and the stopping argument](Solution.lean#L224-L293)

## 4. Meet the size bound

Choose a smallest total dominating set T satisfying P ⊆ T ⊆ R. Every vertex outside P still sees a vertex outside T. If |T| ≤ n/2 we are done.

Put t = |T| and p = |P|. Let U be the vertices with exactly one neighbor in T. Let E be the set of these unique neighbors. Thus |E| ≤ |U|. Every vertex of T ∖ P belongs to E, since otherwise it could be removed from T without losing total domination. Hence

> t ≤ |E ∪ P| ≤ |E| + p ≤ |U| + p.

Let d(v) count the neighbors of v in T. The sum of d(v) is 3t. For vertices in U the count is one. Only vertices in P can have count three. Adding one at each vertex of U therefore gives

> 3t + |U| ≤ 2n + p.

Together these imply 4t ≤ 2n + 2p ≤ 2n + 4. Since n is even and t > n/2, equality holds throughout. In particular p = 2, t = n/2 + 1 and E ∩ P = ∅.

**Remove both protected vertices.** No vertex sees both of them. If a vertex lost its last neighbor in T, that neighbor would have been unique and in P, contradicting E ∩ P = ∅. Thus S = T ∖ P still totally dominates. Vertices outside T retain their outside neighbor, and the two newly removed vertices see each other outside S. Finally |S| = n/2 − 1. This proves the theorem.

[Lean — minimality, counting and deletion](Solution.lean#L117-L222)

## 5. Sharpness

The [sharpness example](README.md#sharpness) is a separate argument outside the packaged Lean theorem.
