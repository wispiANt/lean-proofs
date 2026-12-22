# Why the single-edge deletion test fails

Let $F=\{123,124,345,356\}$. We prove condition (ii) of [Conjecture 1.8](https://arxiv.org/pdf/2611.40048v1#page=4) and contradict (i). All counts refer to simple triple systems. A copy can have additional edges on its six vertices. The main steps are in [Main.lean](MulticolorTuran/Main.lean).

## Trimming and embedding

While a pair occurs in one to three triples, discard all triples through it. That pair disappears permanently. The number of covered pairs decreases, and at most $3\binom n2$ triples are discarded. In the remaining system each covered pair has at least four distinct choices of a third point. Thus a new point can avoid any three specified vertices.

Suppose the system avoids $F$. If $abc$ and $abd$ survive with $c\ne d$ and some surviving triple contains $c,d$, extend $cd$ by $x$ outside $\{a,b\}$ and then $cx$ by $y$ outside $\{a,b,d\}$. The six distinct vertices in order $a,b,c,d,x,y$ realize $F$. This contradiction proves cancellativity. In a triple system, two distinct edges whose symmetric difference fits inside a third edge must share two points, exactly the configuration just excluded.

Now suppose the system avoids every member of $F(1)$. A surviving triple $abc$ gives $abd$ with $d\ne c$, then $acx$ with $x$ outside $\{b,d\}$, then $cxy$ with $y$ outside $\{a,b,d\}$. The edges $abc,abd,cxy$ give the copy missing $345$. Thus nothing survives and $\operatorname{ex}(n,F(1))\le 3\binom n2$.

## Bounding the cancellative remainder

[Bollobas.lean](MulticolorTuran/Bollobas.lean) proves the numerical consequence of Bollobás's bound used here. On a nonempty vertex set maximize the sum $P$ of products of vertex weights over triples, with nonnegative weights summing to one. Compactness gives a maximizer. If a pair of positive-weight vertices lies in no triple contained in the support, moving weight between them varies $P$ linearly. Terms involving both have a zero third factor. One endpoint of the move preserves the maximum and shrinks the support. Iterate until every pair in the support belongs to a triple within it.

Choose a vertex of maximum weight $m$. Let $L$ be the sum of products of the other two weights in its incident triples. Subtract $t$ from this weight, where $0<t<m$, then divide all weights by $1-t$. Maximality implies
$$P-tL\le (1-t)^3 P,$$
so $L\ge (3-3t)P$. If $L<3P$, then $P>0$ and a sufficiently small positive $t$ contradicts this inequality.

The pairs contributing to $L$ are disjoint. Otherwise two triples would share a pair, and the two remaining vertices would lie together in a support triple, violating cancellativity. Thus their weights sum to at most $1-m$. For each pair of weights $a,b$, use $ab\le m(a+b)/2$ and $ab\le(a+b)^2/4$. Summing, and bounding the sum of squares by the square of the sum, gives
$$L\le\min\{m(1-m)/2,(1-m)^2/4\}\le 1/9.$$
Use the first bound up to $m=1/3$ and the second thereafter. Hence $P\le1/27$. Equal weights give at most $n^3/27$ triples. The empty vertex set has no triples. Restoring the discarded triples gives $\operatorname{ex}(n,F)\le n^3/27+3n^2/2$.

## A rainbow-free collection

Partition the vertices by residue modulo three. Take the triples using all three classes in each of the $k\ge1$ systems. In one distinguished system add all triples lying within a single class.

A rainbow assignment can use the distinguished system at most once. On the six vertices, every edge except possibly one must use all three classes, and the exceptional edge must either use all three or lie in one class.

Lean rules out these assignments by kernel computation in `coloring_check` over all $3^6$ class assignments and all four choices of exceptional edge. The class assignment is the vertex embedding followed by the partition map. If no edge uses the distinguished system, select $123$ as the exceptional edge. The all-transversal case also proves that the ordinary tripartite system avoids $F$.

**Alternative argument (not formalized).** If every edge uses all three, $123$ and $124$ put $3$ and $4$ in the same class, contradicting $345$. If one edge lies in one class, its partner in the pair $123,124$ or $345,356$ shares two vertices and cannot use all three classes.

## Counting and the two conditions

Put $s=\lfloor n/3\rfloor$. In class $i$ take vertices $3a+i$ for $0\le a<s$. One vertex from each class yields $s^3$ distinct triples. Each class contributes another $\binom s3$ distinct internal triples in the distinguished system. Thus the ordinary extremum is at least $s^3$ and the multicolor extremum at least $ks^3+3\binom s3$. These are legitimate lower bounds for the suprema because edge counts are bounded by $\binom n3$ per system.

For $n=0,1$ the cube bound follows directly. For $n\ge2$, cube $s\ge(n-2)/3\ge0$ and expand to obtain $s^3\ge n^3/27-2n^2/9$, since $12n-8\ge0$. Subtracting the deletion bound gives a drop of at least $n^3/27-31n^2/18$, which is at least $n^3/54$ for $n\ge93$. This proves (ii).

For the multicolor bound use $6\binom s3\ge s^3-3s^2$, including $s=0,1,2$, and $s^2\le n^2/9$. Subtracting $k$ times the ordinary upper bound from the construction gives a surplus of at least
$$n^3/54-(31k/18+5/18)n^2\ge n^3/54-2kn^2.$$
For $n\ge216k$ this is at least $n^3/108$. Given a proposed threshold $k_0$ in (i), choose $k=k_0+1$ and then $n=n_0(k)+216k$. The surplus is strictly positive. Thus (i) fails, and this rank-three example refutes the universal equivalence.
