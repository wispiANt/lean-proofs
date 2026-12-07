# Rainbow diamonds at maximum degree six

**Theorem.** Every finite simple graph of maximum degree at most six has a proper edge colouring from a palette of 21 colours in which every diamond is rainbow. Here a diamond is a copy of $K_4$ minus one edge, not necessarily induced. The bound is sharp.

For maximum degree six, this is Conjecture 1.4 of R. Wang, [*Proper edge coloring with rainbow diamonds*](https://arxiv.org/abs/2606.06831v2), arXiv:2606.06831v2. Wang proves the conjecture for maximum degree at most five. We found no earlier proof of the degree-six case; this is not a claim of priority.

## Extending a colouring across one vertex

Call two distinct edges conflicting if they meet, or if they are disjoint and at least three of the four cross pairs between their endpoints are edges. In the disjoint case, the two edges and any three present cross edges form a diamond. Conversely, two disjoint edges in a diamond have at least three cross edges. Thus a colouring is proper with rainbow diamonds exactly when conflicting edges have different colours.

Write $q(uv)$ for the number of disjoint edges conflicting with $uv$. After deleting a vertex $u$, exactly $\deg(v)-1+q(uv)$ surviving edges conflict with $uv$. In any colouring of $G-u$ from the 21-colour palette, at least

$$
b_u(v)=21-(\deg(v)-1+q(uv))
$$

colours remain available on $uv$ before any edge at $u$ is coloured. Call $u$ **good** if the sorted bounds $b_{(1)}\le\cdots\le b_{(d)}$, with $d=\deg(u)$, satisfy $b_{(i)}\ge i$ for all $i$; call it **bad** otherwise. At a good vertex, keep the colouring of $G-u$ and colour the edges at $u$ in this order. At most $i-1$ extra colours are forbidden at step $i$, so a colour remains. Conflicts between surviving edges depend only on their endpoints, so induced deletion does not alter them. This is Wang's counting and greedy extension argument. Wang's Lemma 3.1 preserves conflicts between surviving edges under vertex deletion. The paragraph before Lemma 3.2 bounds the number of available colours, and Lemma 3.2 gives the greedy extension criterion.

To bound $q(uv)$, use the common-neighbour count from Wang's proof of Theorem 1.6, retaining the degrees at both ends. Put $Z=N(u)\cap N(v)$, $a=|Z|$, and let $P$ be the vertices other than $u,v$ adjacent to exactly one of them. Then $p=|P|=\deg(u)+\deg(v)-2-2a$. A disjoint edge conflicts with $uv$ precisely when it is inside $Z$ or joins $Z$ to $P$. If these two classes contain $m,n$ edges respectively, the degree budget of $Z$ gives $2m+n\le 4a$, and $n\le ap$. Hence

$$
q(uv)=m+n\le \min\{4a,\lfloor(4a+ap)/2\rfloor\}.
$$

For $a=0,1,2,3,4,5$, substituting $p\le 10-2a$ gives respective upper bounds $0,4,8,12,12,10$. If either endpoint has degree at most five, then $a\le4$ and $p\le9-2a$. The first bound is at most eight for $a\le2$; the second gives ten for $a=3,4$. In particular every vertex $u$ of degree at most five is good, since every $b_u(v)\ge21-5-10=6$.

If there is a counterexample, choose one with the fewest vertices. It is connected: separate components have no conflicts with one another and could reuse the palette. Each induced vertex deletion is colourable by minimality, so every vertex is bad and the graph is 6-regular. We work in such a graph until the final step.

## The possible neighbourhoods of a bad vertex

At a bad vertex $u$ the six bounds are $16-q(uv)$ and are at least four. Failure at position five means that at least five counts $q(uv)$ are 12. Failure at position six means that all six counts are at least 11. We first show that every edge at $u$ lies in three or four triangles, equivalently that every vertex of the link $L=G[N(u)]$ has degree three or four in $L$.

If all six counts are at least 11, the upper bounds for $q$ prove this directly. Otherwise choose one edge $uv$ with $q(uv)=12$ and use the sets $Z,P$ and counts $m,n$ above. Its common-neighbour count $a$ is three or four.

- If $a=3$, then $m+n=12$ and $2m+n\le12$ force $m=0$, $n=12$. The three vertices of $Z$ are independent and adjacent to all four vertices of $P$. In $L$ they are joined to the triple consisting of $v$ and the two neighbours private to $u$. Within that triple only the two private neighbours can be adjacent. All link degrees are therefore three or four.
- If $a=4$, there is one private neighbour at each end. The inequalities $n\le8$ and $2m+n\le16$ force $n=8$, $m=4$. Each vertex of $Z$ is adjacent to both private neighbours and, by equality in the degree sum, exactly two others in $Z$. Thus $G[Z]$ is a four-cycle. In $L$ the cycle is joined to the nonadjacent pair consisting of $v$ and the private neighbour of $u$. Every link degree is four.

Let $M=\overline L$ on the same six vertices, let $d_v=\deg_L(v)$ and $r_v=5-d_v=\deg_M(v)$, and put $O_v=N(v)\setminus N[u]$, with $N[u]=N(u)\cup\{u\}$. Regularity gives $|O_v|=r_v$. Write $e_L(S)$ for the number of link edges on a set $S$. The exact disjoint-conflict count and its upper bound are

$$
\begin{aligned}
I_v &= |E(L)|-d_v-e_L(N_M(v)),\\
q(uv)&=I_v+\sum_{w\in N_L(v)}|O_v\cap O_w|\\
&\le T_v:=I_v+\sum_{w\in N_L(v)}\min(r_v,r_w).
\end{aligned}\tag{1}
$$

Indeed, a link edge avoiding $v$ has both endpoints adjacent to $u$. It conflicts with $uv$ exactly when at least one endpoint is also adjacent to $v$. This yields $I_v$. An edge with one endpoint outside $N[u]$ conflicts with $uv$ exactly when its other endpoint is a link neighbour $w$ of $v$ and its outside endpoint belongs to both $O_v$ and $O_w$. An edge with both endpoints outside $N[u]$ cannot conflict with $uv$.

Every vertex of $M$ has degree one or two, so its components are paths on at least two vertices or cycles on at least three. The component sizes partition six as $6$, $4+2$, $3+3$, or $2+2+2$. The table lists all resulting graphs, where $P_k$ and $C_k$ denote the path and cycle on $k$ vertices, sums denote disjoint unions, and exponents in the middle column denote multiplicities.

| $M$ | Sorted ceilings $T_v$ | All six at least 11 or at least five equal to 12? |
|---|---|---|
| $P_6$ | $10^4,11^2$ | No |
| $C_6$ | $11^6$ | Yes |
| $P_4+P_2$ | $10^2,11^4$ | No |
| $C_4+P_2$ | $10^6$ | No |
| $2P_3$ | $11^6$ | Yes |
| $C_3+P_3$ | $10^2,11^3,12$ | No |
| $2C_3$ | $12^6$ | Yes |
| $3P_2$ | $12^6$ | Yes |

For the calculation, $|E(L)|=15-|E(M)|$. The term $e_L(N_M(v))$ is one if $r_v=2$ and $v$ belongs to no triangle of $M$, and zero otherwise. The sum in $T_v$ contributes one for each link neighbour, cancelling $-d_v$, and one extra for each link neighbour with $r_w=2$ if $r_v=2$. Thus, if $h_v$ counts link neighbours of $v$ with $r_w=2$, each entry is given by

$$
T_v=15-|E(M)|-e_L(N_M(v))+\mathbf{1}_{r_v=2}h_v.
$$

For example, in $C_3+P_3$ the path ends give 10, the triangle vertices give $10+1=11$, and the path centre gives $10-1+3=12$. By (1) and the two possible failures of the extension test, only the four rows marked Yes can occur at a bad vertex.

## Using the neighbouring vertices

**$M=2C_3$ or $3P_2$.** The link is respectively $K_{3,3}$ or $K_{2,2,2}$. The outside sets all have the same size $r$, respectively two or one, and every ceiling is 12. For each link edge $vw$ let $\delta_{vw}=r-|O_v\cap O_w|$. Then (1) gives

$$
12-q(uv)=\sum_{w\in N_L(v)}\delta_{vw}.
$$

A positive loss on $vw$ lowers the counts at both $v$ and $w$. If five counts are 12, there can be no positive loss. Otherwise every count is at least 11, so the edges with positive integer losses form a matching. The zero-loss edges still connect the link: deleting a matching from $K_{3,3}$ leaves minimum degree at least two, so each component needs at least two vertices in each part; deleting a matching from $K_{2,2,2}$ leaves minimum degree at least three, so each component needs at least four vertices. In either case two components are impossible.

Zero loss on $vw$ means $O_v=O_w$, so all outside sets agree, say with a set $X$. Every vertex of $X$ has the six link vertices as neighbours and hence no others. Thus $\{u\}\cup X$ is an independent set joined to the entire link. All vertices of the resulting subgraph have degree six within it, and connectedness makes it the whole graph. Adding the independent part of size $1+r$ gives $K_{3,3,3}$ or $K_{2,2,2,2}$, respectively.

**$M=C_6$.** All ceilings are 11, so badness requires all counts to be 11, with equality in every intersection bound in (1). All outside sets have size two, and $L=\overline{C_6}$ is connected: in cyclic order $0,\ldots,5$ it consists of the two triangles on the even and odd vertices joined by the three opposite pairs. Hence all outside sets coincide in a pair $X$, and $\{u\}\cup X$ is an independent triple joined to the link. The three link neighbours of vertex $0$ are $2,3,4$, with just the edge $24$ among them. The link of vertex $0$ in $G$ is therefore the join of an independent triple and a triple with one edge. Its complement is $C_3+P_3$, an excluded row, contradicting badness at vertex $0$.

**$M=2P_3$.** Again every ceiling is 11 and every intersection bound is tight. Let $p,q$ be the path centres. The four leaves form a clique in $L$, so their singleton outside sets all coincide, say with $\{x\}$. Each centre is joined in $L$ to the leaves of the opposite path, and hence has $x$ in its outside set. The centres are adjacent in $L$, so their two-element outside sets both equal $\{x,y\}$ for some $y\ne x$. The edge $py$ lies in exactly one triangle: besides $y$, the neighbours of $p$ are $u,q,x$ and the two leaves of the opposite path. Of these, only $q$ is adjacent to $y$. The root $u$ is not adjacent to $y$ by the definition of outside sets; $x$ already has six link neighbours; and the two leaves have only $x$ outside $N[u]$. This contradicts the fact that every edge at a bad vertex lies in three or four triangles.

## Colouring the remaining graphs

In either remaining graph all parts have the same size $t$. For each unordered pair of parts, use a separate palette of $t$ colours. Label the vertices in each part by residues modulo $t$; between two fixed parts, give all edges from $i$ to $i+j$ the colour for the shift $j$. For each shift these edges form a matching. Two distinct edges in that matching have exactly two cross edges, so they do not conflict. Across different pairs of parts the colours are already distinct. This gives a valid colouring with $3\cdot3=9$ colours for $K_{3,3,3}$ and $6\cdot2=12$ for $K_{2,2,2,2}$.

Both fit within 21 colours, contradicting the choice of counterexample. Finally, in $K_7$ all pairs of edges conflict, so its 21 edges require 21 colours. This proves sharpness.

## Relation to the Lean proof

The Lean proof follows this argument with one change of route. Instead of the hand argument that all link degrees are three or four and the table of complements, it uses the edge bounds only to show that at least five link vertices have degree three or four. It then checks by kernel computation, over all 32768 labelled six-vertex links, that the ceiling test of (1) leaves exactly the four rows marked Yes (`Diamond6/LinkTable.lean`, `Diamond6/LinkClassification.lean`). The three-or-four-triangle fact is derived from that classification. The two colourings are also checked by exhaustive computation (`Diamond6/Colourings.lean`). Sharpness is not formalized.
