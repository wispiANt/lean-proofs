# Domatic bounds from forbidden double stars

The key difficulty is that minimum degree controls how many random choices can help a vertex, while a single choice might affect arbitrarily many vertices. We first colour enough vertices to limit the second effect, without exhausting the first resource.

## 1. Private neighbours and a weighted order

Fix integers $r,k\ge1$ and a finite simple graph with no induced $S(r,r)$. Assume its minimum degree satisfies
$$
\delta\ge4k\max(r,15+6\ln k+2\ln r).
$$
Thus $\delta>0$ and $4kr\le\delta$. Use $N(u)$ for the neighbours of $u$ and $N[u]$ for these together with $u$. In `FirstFit`, level $i$ consists of vertices of degree in $[2^i\delta,D_i)$, where
$$
D_i=2^{i+1}\delta,\qquad t_i=4rD_i,\qquad s_i=2^{i+1}t_i.
$$
The index is the integer base-two logarithm of the integer degree quotient by $\delta$. All indices are less than the vertex count. Write $N_i(u)$ for the neighbours on that level.

For an edge $uw$, put $A=N_i(u)\setminus N[w]$ and $B=N_j(w)\setminus N[u]$. Then $|A|<t_i$ or $|B|<t_j$ (`lemmaA` in `Structure.lean`). Indeed, assume both lower bounds and interchange ends so $D_i\le D_j$. By counting edges from $A$, at most $2rD_i$ vertices of $B$ have at least $|A|/(2r)$ neighbours in $A$. From the remaining at least $2rD_j$ vertices choose $r$ independent vertices. Each greedy choice removes at most $D_j$ vertices including itself. At least half of $A$ avoids all chosen neighbours, so the same procedure gives $r$ independent vertices there. The two groups with the centres induce the forbidden graph.

Give a level-$i$ vertex weight $1/s_i$, and order vertices by decreasing weight sum $\phi(u)$ on $N[u]$, breaking ties by a fixed rank. If $\phi(u)\le\phi(w)$ on an edge $uw$, then $|N_i(u)\setminus N[w]|<s_i$ (`lemmaB`). Otherwise the private weight at $u$ is at least one, while that at $w$ is bounded above by a finite partial sum of $\sum_{j\ge0}2^{-(j+1)}$, strictly below one. Cancelling the common weight contradicts the order.

## 2. Partial colouring

Call $u\in N(v)$ good for $v$ if $|N_i(u)\cap N(v)|\le4D_i$ for every $i$. At most a quarter of $N(v)$ fails this test (`lemmaC`). Count incidences between $N_i(v)$ and $N(v)$, at most $D_i|N_i(v)|$, and sum the resulting bounds $|N_i(v)|/4$ over levels.

Process vertices in rank order (`exists_partial_colouring`). Give $u$ any of $k$ colours except those already used

1. on an earlier neighbour of $u$, or
2. on at least $r$ earlier neighbours of some $v$ for which $u$ is good.

If every colour is blocked, leave $u$ free. The first rule makes each colour class independent. For each $v$ and colour at most $r$ good neighbours receive it, since otherwise the last would violate the second rule. Thus at least $\deg(v)-\deg(v)/4-kr\ge\deg(v)/2$ neighbours remain free.

Call a vertex pending if it still lacks some colour among its neighbours. For free $u$ and any colour $c$, at most $s_i$ members of $N_i(u)$ lack $c$:

* If a neighbour $p$ already had $c$ when $u$ was processed, these vertices lie outside $N[p]$ or equal $p$. The strict estimate from `lemmaB` leaves room for $p$.
* Otherwise select exactly $r$ earlier neighbours of the blocking $v$ coloured $c$. This independent set $B$ avoids $N[u]$. Members of $N_i(u)$ lacking $c$ have no neighbour in $B$, so exclude $v$. At most $4D_i$ lie in $N(v)$ by goodness. If at least $rD_i$ lay outside, the greedy choice there would give the other $r$ leaves opposite $B$, a contradiction (`lemmaD`). The bound follows from $(r+4)D_i\le s_i$.

Consequently a free vertex has at most $ks_i$ pending neighbours on level $i$.

## 3. A finite local lemma

Write $B(S)$ for the outcomes avoiding events indexed by $S$. In a finite nonempty uniform space suppose each $A_i$ is independent of $B(T)$ whenever $T$ avoids $\Gamma_i$ and $i$. Suppose also
$$
0\le x_i<1,\qquad P(A_i)\le x_i\prod_{j\in\Gamma_i}(1-x_j).
$$
Then some outcome avoids every event (`LocalLemma`, `exists_avoiding`).

Indeed, for $i\notin S$, prove $P(A_i\cap B(S))\le x_i P(B(S))$ by strong induction on $S$. Set $T=S\setminus\Gamma_i$. Enlarging $B(S)$ to $B(T)$ and using independence bounds the left side by $x_i P(B(T))\prod_{j\in S\cap\Gamma_i}(1-x_j)$, dropping factors at most one. Add the omitted indices to $T$ one at a time. Each step retains at least the corresponding factor by induction on a proper subset of $S$ (`prod_mul_avoid_le`). This proves the estimate. Starting from the full space and adding every index now gives strictly positive avoidance probability. The counting argument permits $i\in\Gamma_i$.

## 4. Random completion and the threshold

Choose a uniform function from all vertices to the $k$ colours and use its values only at free vertices. Let $M_v$ be the free neighbours of $v$. If $v$ is pending let $A_v$ mean that the function misses some colour on $M_v$. Otherwise take the empty event. For $d=\deg(v)$, counting functions that omit a given colour and summing over colours gives
$$
P(A_v)\le k(1-1/k)^{|M_v|}\le k e^{-d/(2k)}.
$$
This also covers $k=1$. Take $\Gamma_v$ to consist of pending $w$ with $M_w\cap M_v\ne\varnothing$. Avoidance off this set depends only on coordinates outside $M_v$. Swapping these outside coordinates between two functions gives the product counting identity for independence (`card_inter_mul_card`).

Set $y=\delta/(4k)$ and $x_w=e^{-\deg(w)/(4k)}\le1/3$. For each free vertex the sum of $x_w$ over its pending neighbours is at most
$$
\sum_{i<|V|}ks_i e^{-2^iy}
\le 128k^2ry e^{-y}\le 1/(12k).
$$
Indeed $ks_i=64k^2ry\,4^i$. Since $2^i\ge1+i$ and $4e^{-y}\le1/2$, the geometric sum costs at most two. Also $y\le(1+y/4)^2\le e^{y/2}$ and $e^{y/2}\ge1536k^3r$ by the threshold. For the constant, `exp_half_ge` in `Numeric.lean` squares both sides of $e^{15/2}\ge1536$ and uses $e>2.718$.

Taking a union over at most $d$ free neighbours bounds the weight of $\Gamma_v$ by $d/(12k)$. For $0\le x\le1/3$, $(1-x)(1+3x/2)\ge1$, so $1-x\ge e^{-3x/2}$. Thus the product in the local lemma is at least $e^{-d/(8k)}$. Since $k\le e^{d/(8k)}$,
$$
P(A_v)\le e^{d/(8k)-d/(2k)}=x_v e^{-d/(8k)}.
$$
Avoiding all events supplies every pending vertex with every colour. Earlier witnesses persist at all other vertices, so the colour classes are disjoint total dominating sets (`exists_disjoint_total_dominating`).

## 5. Floor bound and growth

For $\delta\ge1$ put $k=\lfloor\delta/(32\ln\delta+4r+60)\rfloor$. Zero classes are automatic. Otherwise $k,r\le\delta$, so
$$
4k\max(r,15+6\ln k+2\ln r)\le k(4r+60+32\ln\delta)\le\delta.
$$
Total domination implies domination. On a nonempty graph disjoint dominating sets have distinct representatives in the closed neighbourhood of a minimum-degree vertex, hence number at most $\delta+1$. Their supremum is attained. For positive $k$, assigning any leftovers to a class gives the equivalent dominating colouring (`Domatic`).

For fixed $r$ the denominator divided by $\delta$ tends to zero from above because $\ln x=o(x)$. Taking reciprocals and natural floors proves growth. For any prescribed natural $m$ use an eventual threshold increased to at least one (`exists_minDegree_bound`).

## 6. From double stars to trees

A finite tree $H$ of diameter at most three embeds as an induced subgraph of $S(r,r)$ with $r=|V(H)|$. A singleton maps to a centre. Otherwise, if a three-edge path exists, its middle edge dominates. The unique path from any vertex to the nearer end on its side extends by two edges along the given path and has extended length at most three. If no three-edge path exists, take any edge. One end must be a leaf, since extending at both ends would give such a path. Its neighbour is adjacent to every other vertex by connectedness and the same path restriction.

Send the dominating edge to the centres and each remaining vertex to a distinct leaf on its adjacent side. Acyclicity forbids adjacency to both centres or edges between leaves, so the map reflects adjacency (`exists_embedding_doubleStar`). Composition shows that every $H$-free graph excludes this double star. The maximum of one and the floor bound then works at all minimum degrees, including zero, since the whole nonempty vertex set dominates. This function tends to infinity and hence is unbounded (`exists_tendsto_bound_of_tree` and `domBounded_of_tree`).
