# Colour diversity at equality

A proper edge-colouring gives different colours to edges with a common endpoint. We count distinct colours, ignoring multiplicity. For cycles let $n$ be the number of vertices, with $n\ge3$. For matchings let $n\ge1$ be the number of vertices on each side. Let $D$ be the minimum degree and assume $2D\ge n$.

Fix $1\le t\le n$. We first find a partial structure with $m$ colours for which

$$tD\le (t+1)m+t^2. \tag{1}$$

Completion will cost at most $t$ colours. The two proofs use different partial structures.

## Hamilton cycles

### Orders and repairs

An order lists every vertex exactly once, cyclically. Think of it as a cycle in the complete graph. A gap is a consecutive pair missing from the input graph. Pick a gap and write the order as $u,v,\ldots,u$. Let $\sigma$ be its successor permutation. Both $\sigma(N(u))$ and $N(v)$ avoid $v$. The former avoids it because its only possible preimage is $u$, and the latter by looplessness. Their cardinalities sum to at least $n$, so they intersect. Write a common member as $y=\sigma(x)$. Then $ux$ and $vy$ are genuine edges. The four endpoints are distinct. Indeed $x$ is neither $u$ nor $v$, and $y$ is neither $v$ nor $u$, by looplessness and the gap.

Reverse the segment from $v$ through $x$. The old pairs $uv,xy$ are replaced by $ux,vy$. Every other unordered pair survives. Thus at least one gap disappears, and at most one genuine old edge disappears. This works even if $xy$ was a gap. Equivalently, cut the gap to obtain a path from $u$ to $v$. Among its $n-1$ directed steps, mark a step if its head is adjacent to $u$, and mark it separately if its tail is adjacent to $v$. There are at least $n$ marks, so a doubly marked step supplies the same switch. This is the form used in the formal proof.

If $F$ is any protected set of genuine edges, the number of its edges absent from the order increases by at most one per switch. Starting with $g$ gaps, we therefore obtain a Hamilton cycle missing at most $g$ more edges of $F$ than the initial order did. In particular, starting from any order proves the uncoloured existence needed next.

### A maximizing forest

Cut $t$ distinct edges of a Hamilton cycle. This gives $t$ paths covering the vertices, with singletons allowed. This shows that the family of all spanning linear forests in the graph with exactly $t$ components is nonempty. Among all members of this family choose $F$ maximizing its number $m$ of colours. Orient the paths and enumerate their starts as $u_0,\ldots,u_{t-1}$. Let $U$ be the set of starts. Write $f(x)$ for the colour of the edge entering $x$ for each $x\notin U$.

Let $R_0$ consist of the colours of the graph absent from $F$. Recursively set

$$X_i=\{x\notin U:u_ix\in E(G),\ \chi(u_ix)\in R_i\},\qquad
R_{i+1}=R_i\cup f(X_i).$$

**Rigidity.** For each $x\in X_i$, the entering colour $f(x)$ occurs at no other non-start. This is the maximizing forest argument of Cheng et al. in its formalized form. We include the exchange to explain why it survives the exact degree threshold.

Suppose $i$ is the earliest failure, witnessed by $x_0\in X_i$ and a different non-start $y$ with $f(y)=f(x_0)$. Put $i_0=i$. Given $x_j\in X_{i_j}$, look at $c_j=\chi(u_{i_j}x_j)$. If $c_j\in R_0$, stop. Otherwise choose the first step $i_{j+1}$ that added $c_j$, and a witness $x_{j+1}\in X_{i_{j+1}}$ with $f(x_{j+1})=c_j$. The indices strictly decrease, so this ends at some $k$. The colours entering $x_1,\ldots,x_k$ have distinct first addition times. Each occurs uniquely by the minimality of $i$, so none equals $f(x_0)$. Thus all cut vertices are distinct and avoid $y$.

Remove the edges entering $x_0,\ldots,x_k$. The resulting oriented pieces start at the original starts and the cut vertices, one piece for each such start. Add all the edges $u_{i_j}x_j$. They join disjoint pairs of pieces at their starts, since the $u_{i_j}$ are distinct, the $x_j$ are distinct and the two sets are disjoint. The result consists of exactly $t$ paths. The entering edge at $y$ preserves the colour lost at $x_0$, and each later cut colour is restored by the preceding new edge. The last new edge brings in a colour absent from $F$. This contradicts maximality.

### Counting and closing

Let $d_i=|R_i\setminus R_0|$. These are forest colours, so $d_0=0$ and $d_t\le m$. At most $m-d_i$ colours are unavailable at $u_i$, and properness excludes at most that many neighbours. Removing all starts costs at most $t$ more. Rigidity gives

$$D-m+d_i-t\le |X_i|=|f(X_i)|\le d_{i+1}.$$

This counts the entire next set. Some entering colours may already belong to $R_i$. Summing the inequalities gives $tD\le d_t+t(m+t)$, proving (1).

Concatenate the oriented path lists and close cyclically. Disjointness and coverage give an order. Each of the $n-t$ forest edges is present, leaving at most $t$ gaps. Protect the forest edges during repair. At most $t$ of them are lost. Every missing forest colour requires a different lost edge, so the final colour count $H$ satisfies $m\le H+t$. Colours are always evaluated on genuine edges of the input graph.

## Perfect matchings

Label the parts by two copies of $\{0,\ldots,n-1\}$. A permutation $P$ stands for a bijection from rows to columns. On an active row set $S$ require $xP(x)$ to be a genuine edge for every $x\in S$. Inactive partners are unrestricted. Write $K(P)$ for the set of colours on active rows.

### Completion

To activate $i\notin S$, do nothing to the permutation if $iP(i)$ is an edge. Otherwise put $b=P(i)$. Both $P(N(b))$ and $N(i)$ avoid $b$ and their sizes sum to at least $n$. A common column $P(z)$ gives $z\ne i$ with both $zb$ and $iP(z)$ edges. Swap the partners of $i,z$ and activate $i$. At most one old active edge changed. Hence any valid partial permutation can be completed at a cost of at most one colour per inactive row. Starting from the empty active set gives existence of a perfect matching.

### The exchange invariant

Fix $S=\{t,\ldots,n-1\}$ and choose a valid permutation $P$ maximizing $m=|K(P)|$. A perfect matching restricted to $S$ makes this choice possible. Put $f(x)=\chi(xP(x))$ for $x\in S$.

We construct decreasing blocked sets $B_i\subseteq K(P)$ for $0\le i\le t$, starting at $B_0=K(P)$. At stage $i$ require both properties below.

1. Each active row whose original colour lies outside $B_i$ has a unique original colour among active rows.
2. For each colour $c\notin B_i$ there is a valid permutation $Q$ with $|K(Q)|=m$ omitting $c$. It agrees with $P$ on inactive rows $i,\ldots,t-1$ and on every active row whose original colour lies in $B_i$.

At stage zero the first property is vacuous and $Q=P$ works in the second. At stage $i<t$ consider the column $P(i)$. Let $X$ be the active neighbours $x$ for which $c=\chi(xP(i))\notin B_i$. Put $B_{i+1}=B_i\setminus f(X)$.

Take $x\in X$ with $f(x)\in B_i$. Choose $Q$ as in property 2 for $c$. In $Q$ both $i$ and $x$ retain their original partners. Swap those partners, keeping the active set fixed, to obtain $R$. It is valid because $xP(i)$ is genuine and $i$ remains inactive. The new colour $c$ was absent, and the only colour possibly lost is $f(x)$. Maximality forces $|K(R)|=m$ and $f(x)\notin K(R)$. If another active row had original colour $f(x)$ it would be fixed by $Q$ and unchanged by the swap, a contradiction. Thus this original colour was unique.

For each newly unblocked colour the corresponding $R$ supplies property 2 at the next stage. All rows still blocked are untouched, and only the inactive row $i$ has been used. Old witnesses remain valid as the requirements weaken. This proves both properties by induction.

### Counting

At least $D$ rows are adjacent to $P(i)$. At most $|B_i|$ use blocked colours by properness at that column, and at most $t$ are inactive. Property 1 at the next stage gives an injection $f:X\to K(P)\setminus B_{i+1}$. Consequently

$$D+|B_{i+1}|\le m+t+|B_i|.$$

Summing and using $|B_0|=m$ and $|B_t|\ge0$ gives (1). Completion yields $m\le H+t$. The bijection gives a spanning matching because each row has one partner and each column one preimage. Its colours are exactly the colours of those undirected edges.

## Error bounds

In either proof, (1) and $m\le H+t$ imply

$$tD\le(t+1)H+2t^2+t,\qquad
H\ge D+1-2t-\frac{D+1}{t+1}.$$

Set $s=\sqrt{(D+1)/2}$ and $t=\lfloor s\rfloor$. Since $1\le D\le n$, we have $1\le t\le n$. The difference between $4s$ and the loss in the last bound is

$$4s-2t-\frac{2s^2}{t+1}=2-\frac{2(t+1-s)^2}{t+1}\ge0.$$

Thus $H\ge D+1-\sqrt{8(D+1)}$. For cycles $D+1\le n$, so $n\ge8/\varepsilon^2$ makes the error at most $\varepsilon n$. For matchings $D+1\le2n$, and $4\sqrt n\le4n^{2/3}$. These inequalities give the two asymptotic statements. The same counting proofs work for any integer lower bound $D$ on the degrees with $2D\ge n$.

## Why the full minimum degree fails

We check the Maamoun–Meyniel construction recalled by [Bowtell et al., p. 1](https://arxiv.org/pdf/2608.06369v1#page=1). Take the complete graph on $V=\mathbb F_2^2\times\mathbb F_2^r$, of order $n=4\cdot2^r$. Colour $xy$ by $x+y$. Each vertex sees every nonzero vector exactly once, so this is proper and there are $n-1=\delta(G)$ available colours. The colours along a walk sum to the sum of the endpoints because each intermediate occurrence contributes twice. Hence a closed walk has colour sum zero.

The nonzero vectors also sum to zero. For each fixed last block the four possible first blocks sum to zero and the last block occurs four times. Removing the zero vector changes nothing. If a Hamilton cycle used all $n-1$ colours, its $n$ edge occurrences would consist of those vectors once each and a single extra nonzero vector. Its sum would be that extra vector, a contradiction. The orders are unbounded, so imposing any sufficiently-large condition cannot rescue the suggestion.
