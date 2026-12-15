# The switch graph has the largest diameter in the perfect matching association scheme

**Setting** [1, Definition 2]. Let $n\ge1$. The points are the perfect matchings of the complete graph $K_{2n}$. For a partition $\mu=[\mu_1,\dots,\mu_k]$ of $n$, two perfect matchings $A,B$ are *$\mu$-related* if $A\cup B$ is a set of vertex-disjoint cycles of lengths $2\mu_1,\dots,2\mu_k$; a common edge counts as a cycle of length 2, that is, a part $1$. The relation $[1^n]$ is equality. Every other $\mu$ gives a simple graph $X_\mu$ on the perfect matchings, and $X_{[2,1^{n-2}]}$ is the *switch graph* (two matchings are adjacent when they differ in exactly two edges). Write $D_\mu$ for the diameter of $X_\mu$, and
$$r(\mu)=n-k\quad(\text{the rank}),\qquad q(\mu)=\sum_i\lfloor\mu_i/2\rfloor\quad(\text{the capacity}).$$

**Conjecture 30** of H. Gupta, A. Herman, A. Lacaze-Masmonteil, R. Maleki and K. Meagher [1] (Conjecture 6.2 of arXiv:2510.17135): *The diameter of $X_{[2,1^{n-2}]}$ is the largest diameter of all the graphs in the perfect matching association scheme.*

**Theorem.** Let $n\ge2$ and let $\mu\ne[1^n]$ be a partition of $n$.

- **(A) Conjecture 30.** $X_\mu$ is connected, $D_\mu\le D_{[2,1^{n-2}]}$, and $D_{[2,1^{n-2}]}=n-1$.
- **(B) Uniform bounds.** $\lceil (n-1)/r\rceil\le D_\mu\le\min\bigl(n-1,\;4\lceil\lfloor n/2\rfloor/q\rceil\bigr)$, with $r=r(\mu)$ and $q=q(\mu)$.
- **(C) Strict bound.** If $n\ge5$ and $\mu\ne[2,1^{n-2}]$, then $D_\mu\le n-2$.
- **(D) Maximizers.** $D_\mu=n-1$ exactly when $\mu=[2,1^{n-2}]$, or $n=3$ and $\mu=[3]$, or $n=4$ and $\mu=[2,2]$.

At $n=1$ the only partition is $[1]$, so (A) covers every order at which the scheme has a graph. Since $1\le q\le r\le 2q$ for $\mu\ne[1^n]$, (B) gives $D_\mu=\Theta(n/r)$ uniformly; the library also proves the estimates $n\le 2D_\mu r$, a division-free lower bound, and $D_\mu\le 4\lceil n/r\rceil$ (`diameter_scale`).

**Lean.** The statements are `conjecture30`, `diameter_bounds`, `diameter_strict` and `diameter_maximizers` (`Challenge.lean`, `Solution.lean`). The library proves them as `switch_largest` and `bounds` (`Sharp.lean`), `strict_bound` (`Strict.lean`) and `maximizers` (`Small.lean`). All Lean names below are in the namespace `MatchingDiameter`; module names refer to `MatchingDiameter/`. Permutations compose right to left, $(st)(x)=s(t(x))$.

## 1. Matchings, charts and relations (Basic, Charts, Type, Fidelity)

A perfect matching of the complete graph on a finite set $V$ is recorded by its *partner map*, a fixed-point-free involution $p$ of $V$ (`Matching`); `perfectEquiv` is a bijection with Mathlib's perfect matchings of the complete graph, and `Matching.relabel` transports a matching along a bijection. The points of the scheme are the matchings of $V=[n]\sqcup[n]$, $2n$ labels written $L_i, R_i$ (`Vertex n`); the two halves carry no structure.

For a permutation $s$ of an index set $\alpha$, `cross s` is the matching of $\alpha\sqcup\alpha$ joining $L_x$ with $R_{s(x)}$. A *chart* of a pair $(A,B)$ by $s$ (`Chart A B s`) is a relabelling $e:\alpha\sqcup\alpha\to V$ carrying `cross 1` to $A$ and `cross s` to $B$. In a chart, $A$ has the edges $L_xR_x$ and $B$ the edges $L_xR_{s(x)}$, so each cycle of $s$ of length $m$ traces one alternating cycle of length $2m$ in $A\cup B$, a fixed point being a common edge (`chart_iff_edges`).

**Lemma 1.1** (`chart_exists`). Every pair $(A,B)$ of matchings of a set of size $2n$ has a chart by some permutation of $[n]$.

*Proof.* Put $P=AB$ (partner maps). No $x$ has $P^kx=Ax$: for $k=0,1$ this contradicts that $A$, resp. $B$, has no fixed point, and for $k\ge2$, $P^k x = A x$ gives $P^{k-2}(Px)=A(Px)$, which lowers $k$ by two (`orbit_separate`). So $x$ and $Ax$ lie in different $P$-orbits. Choosing a representative of every $P$-orbit and colouring $x$ according to whether its orbit's representative precedes that of $Ax$ gives a 2-colouring $C$ with $A$ and $B$ both reversing the colour (`coloring`). Label the vertices of one colour $L_1,\dots,L_n$, put $R_i=A(L_i)$, and let $s$ be the permutation induced by $x\mapsto A(B(x))$ on the colour class. This is a chart. $\square$

**Lemma 1.2** (`Chart.product_type`, `Chart.doubled`, `related_iff`). If $(A,B)$ is charted by $s$, the cycle type of $AB$ is two copies of that of $s$, and $A,B$ are $\mu$-related if and only if $s$ has cycle type $\mu$ (fixed points counted as parts 1).

*Proof.* In the chart, $AB$ acts as $s$ on the $L$-labels and as $s^{-1}$ on the $R$-labels, and these are disjoint. The second claim follows by comparing multiplicities. $\square$

The relation $\mu$ is defined in Lean as *some chart of $(A,B)$ has cycle type $\mu$* (`Related`), and `related_iff` shows this is the paper's relation: the cycle type of $AB$, which records the lengths of the alternating cycles of $A\cup B$, is $\mu$ doubled. The graph `X μ` has $A\sim B$ when $A\ne B$ and $A,B$ are $\mu$-related; `Related.symm` (via `chart_cross`, $\operatorname{Chart}(\mathrm{cross}\,a,\mathrm{cross}\,b,a^{-1}b)$) gives symmetry, and for $\mu\ne[1^n]$ the condition $A\ne B$ is automatic (`adj_iff`). The identity type $[1^n]$ is `identityType n`.

## 2. Distances through permutations (Uniform)

For a permutation $s$ of $[n]$ and $k\in\mathbb N$, say that *$s$ costs at most $k$ for $\mu$* (`Cost μ s k`) if every pair charted by $s$ is at distance at most $k$ in $X_\mu$ (extended distance, so this is meaningful before connectivity is known).

**Lemma 2.1.**
1. The identity costs $0$ (`Cost.one`); costs are monotone (`Cost.mono`).
2. If $s$ costs $\le k$ and $t$ costs $\le l$, then $st$ costs $\le k+l$ (`Cost.mul`).
3. Cost depends only on the cycle type: if $s$ and $t$ have the same cycle type, they have the same costs (`Cost.conj`).
4. If $s$ has cycle type $\mu\ne[1^n]$, then $s$ costs $1$ (`Cost.direct`).

*Proof.* (2) If $(A,B)$ is charted by $st$ via $e$, the matching $M=e(\mathrm{cross}\,s)$ makes $(A,M)$ charted by $s$ and $(M,B)$ charted by $s^{-1}st=t$ (`chart_cross`); use the triangle inequality. (3) Conjugating by $c$ relabels both halves by $c$ (`cross_conj`). (4) is Lemma 1.2. $\square$

If every permutation costs at most $k$, every pair of vertices (Lemma 1.1) is at distance at most $k$, so $X_\mu$ has extended diameter at most $k$ (`cost_bound`) and, once $X_\mu$ is connected, $D_\mu\le k$ (`diam_bound`).

## 3. Transposition length (Length)

For a permutation $p$ of a finite set $N$, let $\ell(p)$ be the number of moved points minus the number of nontrivial cycles (`len`). Then $\ell(p)$ plus the number of cycles of $p$ (fixed points included) is $|N|$ (`len_partition`), and $\ell$ is additive on disjoint permutations (`len_mul`).

**Lemma 3.1** (`word`, `len_le_word`, `len_triangle`). $p$ is a product of $\ell(p)$ transpositions, and of no fewer; hence $\ell(st)\le\ell(s)+\ell(t)$.

*Proof.* A $k$-cycle is a product of $k-1$ transpositions, split off one point at a time (`cycle_word`). Conversely, given a word of $L$ transpositions with product $p$, start with all points in distinct colours and, for each transposition, merge the colours of its two points; the final colouring is invariant under $p$ and uses at least $|N|-L$ colours (`word_coloring`). An invariant colouring is constant on each nontrivial cycle (`image_support`), so it uses at most $|N|-\ell(p)$ colours. $\square$

For a permutation of type $\mu$, $\ell=r(\mu)$ (`len_eq`); $r(\mu)>0$ for $\mu\ne[1^n]$ (`rank_pos`), every permutation of $[n]$ has $\ell\le n-1$ (`len_bound`), with equality only for an $n$-cycle (`full_type`), and $\ell(p)\le 2\sum\lfloor\text{cycle length}/2\rfloor$ (`len_capacity`). The sign of $p$ is $(-1)^{\ell(p)}$ (`sign_len`).

## 4. The lower bound (Metric)

For the distance and diameter conclusions below assume $\mu\ne[1^n]$, and $n\ge2$ for Corollary 4.2; they use the connectivity of Theorem 6.3 to take a shortest walk.

**Lemma 4.1** (`Chart.length_eq`, `walk_lower`, `distance_lower`). If $(A,B)$ is charted by $s$, then $\ell(AB)=2\ell(s)$; along a walk $A=M_0,M_1,\dots,M_m=B$ in $X_\mu$, $\ell(AB)\le 2m\,r(\mu)$. Hence $\ell(s)\le d_{X_\mu}(A,B)\cdot r(\mu)$.

*Proof.* The first claim is Lemma 1.2. As partner maps are involutions, $AB=(M_0M_1)(M_1M_2)\cdots(M_{m-1}M_m)$, and each factor is the product of a $\mu$-related pair, so $\ell(M_{i}M_{i+1})=2r(\mu)$; use Lemma 3.1. $\square$

**Corollary 4.2** (`diameter_lower`). $D_\mu\ge\lceil (n-1)/r(\mu)\rceil$: take $A=\mathrm{cross}\,1$ and $B=\mathrm{cross}\,s$ with $s$ an $n$-cycle (`full_exists`), so $\ell(s)=n-1$. Here $\lceil a/b\rceil$ is `ceil a b`, with `ceil_spec`.

## 5. The batch lemma (Slots, Template, Batch)

A *batch of $k$ switches* is a pair of matchings charted by a permutation of cycle type $[2^k,1^{n-2k}]$, $k$ disjoint transpositions (`Batch`, `batch_iff`).

**Lemma 5.1** (`slots_max`, `slots_of_le`). A permutation $s$ of type $\mu$ has a set $u$ of *slots* with $s(u)\cap u=\varnothing$ and $|u|=q(\mu)$, and hence one of every size $k\le q(\mu)$.

*Proof.* In each cycle $(x_0x_1\dots x_{m-1})$ take $x_0,x_2,\dots,x_{2\lfloor m/2\rfloor-2}$ (`cycle_slots`) and combine over the cycles (`Slots.combine`). $\square$

**Lemma 5.2** (`batch_switch`). If $(A,B)$ is a batch of $k\le q(\mu)$ switches, then $A$ and $B$ have a common $\mu$-related matching $Q$.

*Proof.* Choose $s$ of type $\mu$ (`realize`) and slots $u$ of size $k$. On the labels, let $f_s$ swap $L_x$ with $R_{s(x)}$ for every $x\in u$ (`flipEdges s u`). Each swapped pair is an edge of $\mathrm{cross}\,s$, so $f_s$ fixes $\mathrm{cross}\,s$; likewise $f_1$ fixes $\mathrm{cross}\,1$ (`flip_fixed`). Applying $f_s$ and then $f_1$ to $\mathrm{cross}\,1$ gives $\mathrm{cross}\,\beta$, where $\beta$ is the product of the disjoint transpositions $(x\;s(x))$, $x\in u$ (`Slots.template`, `Slots.batch`); $\beta$ has type $[2^k,1^{n-2k}]$ (`Slots.batch_type`). Put $Q=f_1(\mathrm{cross}\,s)$. Relabelling the $\mu$-related pair $(\mathrm{cross}\,1,\mathrm{cross}\,s)$ by $f_1$ shows that $\mathrm{cross}\,1$ and $Q$ are $\mu$-related; relabelling it by $f_s$ and then $f_1$ shows that $\mathrm{cross}\,\beta$ and $Q$ are $\mu$-related (`Slots.common`). The matching $Q$ need not respect the halves $L$, $R$, which is why the formal statement quantifies over all matchings. Finally the batch type is a single conjugacy class, so conjugating (`cross_conj`) and relabelling by the chart of $(A,B)$ transports $Q$ to any batch of $k$ switches. $\square$

**Corollary 5.3** (`Cost.batch`). For $\mu\ne[1^n]$, a product of $k\le q(\mu)$ disjoint transpositions costs at most $2$. Since $q(\mu)\ge1$ (`capacity_pos`), a single transposition costs at most $2$.

## 6. Connectivity and the uniform upper bound (Layers, Uniform)

**Lemma 6.1** (`layers`). Every permutation is a product $ab$ of two involutions.

*Proof.* On each cycle, indexed by $\mathbb Z/m$ from a chosen origin, $b:j\mapsto -j$ and $a=sb:j\mapsto 1-j$ are involutions. $\square$

**Lemma 6.2** (`peel_batch`, `involution_count`, `Cost.layer`). An involution with $c$ transpositions, $c\le kq(\mu)$, costs at most $2k$.

*Proof.* Split off $\min(c,q)$ of its transpositions as a batch (Corollary 5.3) and induct. $\square$

**Theorem 6.3** (`uniform_cost`, `matchingGraph_connected`, `uniform_upper`). For $\mu\ne[1^n]$ every permutation costs at most $4\lceil\lfloor n/2\rfloor/q(\mu)\rceil$. Hence $X_\mu$ is connected and $D_\mu\le 4\lceil\lfloor n/2\rfloor/q(\mu)\rceil$.

*Proof.* Each involution of Lemma 6.1 has at most $\lfloor n/2\rfloor$ transpositions, so it costs at most $2\lceil\lfloor n/2\rfloor/q\rceil$ by Lemma 6.2. All extended distances are finite (Section 2), so the graph is connected. $\square$

The distance and diameter bounds, including Lemma 4.1 and Corollary 4.2 above, use this connectivity to take a shortest walk between any two vertices: Mathlib's `SimpleGraph.diam` is $0$ for a disconnected graph.

## 7. The switch graph (Metric)

**Theorem 7.1** (`switch_distance`, `switch_diameter`). Let $\sigma=[2,1^{n-2}]$ (`switch`; `switch_rank`: $r(\sigma)=1$). If $(A,B)$ is charted by $s$, then $d_{X_\sigma}(A,B)=n-c$, where $c$ is the number of cycles of $s$ (fixed points included), the number of alternating cycles of $A\cup B$. Hence $D_\sigma=n-1$.

*Proof.* A transposition costs $1$ for $\sigma$ (Lemma 2.1(4)), so by Lemma 3.1 every $s$ costs at most $\ell(s)=n-c$ (`switch_cost`). Lemma 4.1 with $r=1$ gives $d\ge\ell(s)$. The maximum $n-1$ is attained by an $n$-cycle (`len_bound`, Corollary 4.2). $\square$

This is Jennings' distance formula and diameter [2, Theorem 3.4, Corollary 3.5]; the package proves it again from Lemmas 3.1 and 4.1 and does not import it.

## 8. The comparison $D_\mu\le n-1$ (Pairs, Blocks, Four, Sharp)

Fix $\mu\ne[1^n]$, $\mu\ne\sigma$; then $r(\mu)\ge2$ (`nonswitch_rank`). Choose $s$ of type $\mu$.

**Lemma 8.1** (`three_comm`, `three_or_twos`). Either every 3-cycle costs at most $2$ for $\mu$ (`Three μ`), or $s$ is a fixed-point-free involution, that is, $\mu=[2^{n/2}]$.

*Proof.* Let $t=(x\;y)$. Then $s\cdot(t s^{-1}t)=(s t s^{-1})\,t=(s(x)\;s(y))(x\;y)$, a product of two permutations of type $\mu$ (each costs $1$). If $s$ is not an involution take $x$ with $s^2x\ne x$ and $y=s(x)$; if $s$ is an involution with a fixed point $x$, take $y$ moved by $s$. In both cases $(s(x)\;s(y))(x\;y)$ is a 3-cycle, and Lemma 2.1(3) gives every 3-cycle. $\square$

**Lemma 8.2** (`pair_cost`, `small_capacity`). If `Three μ`, a product of two transpositions costs at most $2$.

*Proof.* Equal transpositions give $1$; two transpositions sharing a point give a 3-cycle. Two disjoint ones form a batch if $q(\mu)\ge2$ (Corollary 5.3). If $q(\mu)\le1$, then $\mu=[3,1^{n-3}]$, each 3-cycle costs $1$, and $(a\,b)(c\,d)$ is a product of two 3-cycles. $\square$

**Corollary 8.3** (`paired_word`, `paired`). If `Three μ`, every $p$ costs at most $E(\ell(p))$, where $E(d)=2\lceil d/2\rceil$ (`evenCost`): pair consecutive transpositions of a shortest word, and use Corollary 5.3 for a leftover one.

**Lemma 8.4** (`blocks`, `join_lists`, `block_factor`). For every permutation $s$ of $[n]$ ($n\ge2$) there are $a$ of the same cycle type as $s$ and $b$ with $ab$ an $n$-cycle, $\ell(b)=n-1-\ell(s)$, and $b$ moving at most $n-\ell(s)$ points.

*Proof.* Cut the list $1,2,\dots,n$ into consecutive blocks whose lengths are the cycle lengths of $s$ (fixed points included). Let $a$ rotate each block and $b$ be the cycle through the last entries of the blocks. Joining two consecutive cyclic lists multiplies by the transposition of their last entries (`join_lists`), so $ab$ is the $n$-cycle of the whole list. $b$ is a cycle on as many points as $s$ has cycles. $\square$

**Lemma 8.5** (`full_cost`). If $p$ is an $n$-cycle and every $t$ with $\ell(t)=n-1-r(\mu)$ moving at most $n-r(\mu)$ points costs at most $k$, then $p$ costs at most $1+k$.

*Proof.* By Lemma 8.4 applied to $s$, an $n$-cycle is the product of a type-$\mu$ permutation (cost $1$) and such a $t$; all $n$-cycles are conjugate. $\square$

**Theorem 8.6** (`diameter_le_switch`). $D_\mu\le n-1$.

*Proof.* If `Three μ`: a permutation with $\ell(p)\le n-2$ costs at most $E(n-2)\le n-1$ (Corollary 8.3); an $n$-cycle costs at most $1+E(n-1-r)\le 1+(n-r)\le n-1$ by Lemma 8.5, since $r\ge2$.

Otherwise $\mu=[2^m]$, $n=2m$, and $q=r=m$ (`twos_data`), so Theorem 6.3 gives $D_\mu\le4$ (`twos_bound`); this suffices for $n\ge6$, and $n=2$ is the switch. For $n=4$, $\mu=[2,2]$, every permutation costs at most $3$ (`four_bound`): $\ell\le1$ costs $\le2$ (`cheap`); a double transposition is a batch; a 4-cycle costs $\le 1+2$ by Lemma 8.5; and a 3-cycle costs $\le3$ along an explicit path $\mathrm{cross}\,1 - U - W - \mathrm{cross}\,\tau$ of $[2,2]$-related matchings, $\tau$ a 3-cycle on $0,1,2$, each step checked by kernel `decide` (`four_triple`, `four_rel`). $\square$

Theorems 6.3, 7.1 and 8.6 with Corollary 4.2 prove (A) (`switch_largest`) and (B) (`bounds`).

## 9. The strict bound for $n\ge5$ (Peel, Strict)

**Lemma 9.1** (`peel_two`, `shrink`). Let $r(\mu)=2$, so $\mu$ has nontrivial part $[3]$ or $[2,2]$ (`rank_two_types`). If $\ell(p)\ge3$ and $p$ moves fewer than $2\ell(p)$ points, there is $b$ of type $\mu$, moving only points that $p$ moves, that agrees with $p$ on two points moved by $p$; so $b^{-1}p$ moves at least two points fewer than $p$.

*Proof.* For $[3]$: $p$ is not an involution (an involution moves exactly $2\ell$ points), so take $x$ with $p^2x\ne x$ and $b=(x\;p(x)\;p^2(x))$, which agrees with $p$ at $x$ and $p(x)$. For $[2,2]$: $\ell(p)\le 2q(p)$ gives two slots $u$ of $p$ (Lemma 5.1), and $b=\prod_{x\in u}(x\;p(x))$ agrees with $p$ on $u$. $\square$

**Lemma 9.2** (`rank_two_save`). If $r(\mu)=2$, `Three μ`, $\ell(p)\ge3$, and $p$ moves at most $\ell(p)+2$ and fewer than $2\ell(p)$ points, then $p$ costs at most $1+E(\ell(p)-2)$.

*Proof.* With $b$ from Lemma 9.1 and $t=b^{-1}p$: $t$ moves at most $\ell(p)$ points, so $\ell(t)\le\ell(p)-1$. As $\ell(b)=2$, the signs give $\ell(t)\equiv\ell(p)\pmod 2$ (`sign_len`), so $\ell(t)\le\ell(p)-2$. Then $p=bt$ costs at most $1+E(\ell(p)-2)$. $\square$

**Lemma 9.3** (`via_full`, `len_conj`). If `Three μ`, every $p$ costs at most $1+E\bigl((n-1-r)+(n-1-\ell(p))\bigr)$.

*Proof.* Lemma 8.4 gives $p\sim a$ with $ab$ an $n$-cycle and, on applying it again to $s$ of type $\mu$, a permutation $u$ of type $\mu$ and $v$ with $uv$ an $n$-cycle, $\ell(v)=n-1-r$. Conjugate by $c$ with $cuvc^{-1}=ab$; then $a=(cuc^{-1})\,(cvc^{-1}b^{-1})$, where the first factor costs $1$ and the second has $\ell\le(n-1-r)+(n-1-\ell(p))$. Including the undoing factor $b^{-1}$ in one word before pairing is what saves the extra step. $\square$

**Theorem 9.4** (`strict_bound`, `unique_maximizer`). For $n\ge5$ and $\mu\ne[1^n],\sigma$: $D_\mu\le n-2$. Hence for $n\ge5$, $D_\mu=n-1$ only for the switch.

*Proof.* If $\mu=[2^m]$ then $n\ge6$ and $D_\mu\le4\le n-2$. Otherwise `Three μ` holds and, by Corollary 8.3, only permutations with $E(\ell(p))\ge n-1$ need work: $\ell(p)=n-1$ ($p$ an $n$-cycle) or $\ell(p)=n-2$ with $n$ odd.
- $r\ge3$: Lemma 9.3 gives $1+E(n-1-r)\le n-2$ for an $n$-cycle, and $1+E(n-r)\le n-2$ when $\ell(p)=n-2$ and $n$ is odd.
- $r=2$, $\ell(p)=n-2$, $n$ odd: $p$ moves at most $n=\ell(p)+2<2\ell(p)$ points, and Lemma 9.2 gives $1+E(n-4)=n-2$.
- $r=2$, $p$ an $n$-cycle: Lemma 8.5 with $k=n-3$. The residual $t$ has $\ell(t)=n-3$ and moves at most $n-2$ points; if $E(n-3)\le n-3$ it costs at most $n-3$, and otherwise $n$ is even, $n\ge6$, and Lemma 9.2 gives $1+E(n-5)=n-3$. $\square$

## 10. Small orders and the maximizers (Small)

**Lemma 10.1** (`other_lower`). For $\mu\ne[1^n],\sigma$, $D_\mu\ge2$: a pair charted by a transposition is distinct, and it is not $\mu$-adjacent, since then $\ell(AB)$ would be both $2$ and $2r(\mu)\ge4$.

**Lemma 10.2** (`four_other`, `full_two`). For $n=4$ and $\mu\in\{[3,1],[4]\}$, $D_\mu\le2$. Permutations with $\ell\le2$ cost $\le E(2)=2$ (Corollary 8.3). A 4-cycle costs $1$ for $[4]$, and $2$ for $[3,1]$ through an explicit matching $D$ that is $[3,1]$-related to both ends of a pair charted by a 4-cycle (`six`: the product of the partner maps moves 6 points; checked by `decide`).

**Lemma 10.3** (`twos_commute`, `twos_tie`). For $n=4$, $D_{[2,2]}=3$.

*Proof.* If $M,N$ are $[2,2]$-related, $MN$ is a fixed-point-free involution, so $M$ and $N$ commute and share no edge. Let $A=\mathrm{cross}\,1$ and $B=\mathrm{cross}\,\tau$ with $\tau$ a 3-cycle on $0,1,2$, a pair of type $[3,1]$. They are distinct, they share the edge at $L_3$, so they are not adjacent, and they have no common neighbour: a common neighbour $Q$ commutes with both, so $Q(L_3)$ is again a point where $A$ and $B$ agree; these points are only $L_3$ and $A(L_3)$ (checked by `decide`), and $Q(L_3)=L_3$ contradicts that $Q$ has no fixed point, while $Q(L_3)=A(L_3)$ is a common edge of $Q$ and $A$. So $D\ge3$, and $D\le3$ by Theorem 8.6. $\square$

**Theorem 10.4** (`maximizers`). $D_\mu=n-1$ exactly for $\sigma$, for $[3]$ at $n=3$ and for $[2,2]$ at $n=4$.

*Proof.* For $n\ge5$ use Theorem 9.4. At $n=4$ use Lemmas 10.2 and 10.3. At $n=3$ the only partitions other than $[1^3]$ and $\sigma$ are $[3]$, with $2\le D\le2$ (Lemma 10.1, Theorem 8.6). At $n=2$ the only one is $\sigma$. $\square$

## 11. What this says about Conjecture 30

[1] proposes the conjecture after noting Jennings' theorem $D_\sigma=n-1$ [2] and confirms it by computer for $n\le10$. The conjecture does not state the range of $\mu$ or that the graphs are connected. Statement (A) reads it over every relation other than the identity, for every $n\ge2$, includes connectivity, and allows ties. In that reading the conjecture holds; (D) shows the ties are exactly $[3]$ at $n=3$ and $[2,2]$ at $n=4$, and (C) shows that from $n=5$ on the switch is the unique maximizer, with every other relation at most $n-2$.

## 12. Relation to earlier work

- **The source paper.** Gupta, Herman, Lacaze-Masmonteil, Maleki and Meagher [1] define the scheme (Definition 2), state Conjecture 30 (Conjecture 6.2 in arXiv:2510.17135v2) after Conjecture 29 (6.1 there, the switch has the smallest spectral gap for $n\ge5$), and confirm Conjecture 29 for $n\le15$ and Conjecture 30 for $n\le10$ by computer. The definitions of Section 1 follow their Definition 2.
- **The switch graph.** Jennings [2] proves that the distance between two perfect matchings in the switch graph is $n$ minus the number of components of their union (Theorem 3.4) and that the diameter and every eccentricity are $n-1$ (Corollary 3.5). Theorem 7.1 is this result; the package proves it again and does not depend on [2]. The single-switch case of Lemma 5.2 is proved explicitly in the B13 report [9, §4, step 1], which chooses a common neighbour containing the edge of the switching transposition, so that the transposition fixes it; the batch version for $k\le q(\mu)$ disjoint switches at once, the comparison of Section 8, the strict bound and the maximizers are the parts of the argument we did not find in the sources we read. Cioabă, Royle and Tan [3] study the combinatorial and spectral properties of the switch graph, there called the flip graph; Diaconis and Holmes [6] compute its eigenvalues through random walks.
- **The scheme.** Srinivasan [4] gives an inductive algorithm for the spectra of the scheme; Godsil and Meagher [5] treat the scheme and its eigenvalues. Gupta et al. motivate Conjecture 30 by the link between spectral gap and diameter, citing among others Mohar [7].
- **Orbital diameters.** The perfect matchings of $K_{2n}$ are the partitions of $2n$ points into $n$ blocks of size $2$, and the relations $\mu$ are the orbitals of $S_{2n}$ on them, so $\max_\mu D_\mu$ is the orbital diameter studied by Sheikh [8] (block size $k=2$, $l=n$ blocks there). For block size 2, [8] proves that the switch graph has diameter at least $n/2$ (Proposition 4.3, Theorem 1.5) and at least $\min(\lceil (n+1)/2\rceil,\,n-1)$ (Corollary 4.7), conjectures $D\ge\lfloor k/2\rfloor(l-1)$ for that orbital, which for $k=2$ is $D_\sigma\ge n-1$, proves that for $n\ge3$ the orbital diameter is at most $5$ exactly when $n\le6$ (Theorem 1.2(2), Table 1), and records a MAGMA computation of the orbital diameter $n-1$ for $3\le n\le9$ and a lower bound $9$ at $n=10$ (Appendix 1, Table 13). At $n=2$ the only non-diagonal orbital has diameter $1$ (Theorem 1.6(1)). For $n=3,4$ the bound of Corollary 4.7 equals $n-1$, so with Table 13 it shows that the switch attains the maximum there; Table 13 lists the orbital diameters without naming the orbitals that attain them. [8] does not bound the diameter of each orbital in terms of $\mu$ and does not classify the maximizers; (B) and (D) are not in [8]. Its lower bounds count the transpositions needed to move one partition to another, in the spirit of Lemma 4.1 but for the switch orbital only.
- **Connectivity.** Connectivity of every $X_\mu$, $\mu\ne[1^n]$, already follows from Higman's criterion, recalled in [8, p. 1]: a transitive group is primitive if and only if all its non-diagonal orbital graphs are connected. The $X_\mu$ are the non-diagonal orbital graphs of $S_{2n}$ on perfect matchings, which [8] treats as a primitive action for $2n\ge5$ (pp. 2–3), that is, for $n\ge3$; at $n=2$ the only graph is a triangle. For $n\ge5$ connectivity also follows from the proofs of Conjecture 29: a spectral gap of at least $2n-1>0$ forces connectivity. These are the B13 report of the open-problems catalog (Q2662, 2026-10-09) [9], the edge-conditioning reduction repository perfect-matching-eigenvalues (2026-11-25) [10], and Yoon-Jong Lee's Lean 4 formalization (Zenodo, 2026-12-03) [11]. Lee's abstract describes $\mu$-preserving flips and a two-step Laplacian comparison with the switch graph; these resemble the common-neighbour step of Lemma 5.2. Theorem 6.3 proves connectivity for every $n\ge2$ by a direct path argument, without spectra.
- **Computer checks.** Beyond the check of [1] for $n\le10$ and the computation of [8] for $n\le9$, the repository [10] reports a computer check of the diameter conjecture for $n\le17$ (1,187 diameter bounds), using the coefficients of $(I+A_\mu)^{n-1}$ in the orbital basis; its README gives no general proof of Conjecture 30.

Our literature search (arXiv, Crossref, OpenAlex citations of [1], Semantic Scholar where reachable, MathOverflow, GitHub, formal-conjectures, openai/math and the Palomar registry, as of December 2026) found no earlier proof, disproof or formalization of Conjecture 30, of the strict bound, of the maximizers or of the uniform bounds. Google Scholar was reachable only through web search, so citation coverage is incomplete. This is not a claim of priority.

## 13. Relation to the Lean proof

The Lean proof follows Sections 1–10. Matchings are fixed-point-free involutions; the points of the scheme are `Vertex n`, the matchings of `Fin n ⊕ Fin n`; partitions are Mathlib's `Nat.Partition n`, and the cycle type of a permutation, fixed points included, is `Equiv.Perm.partition`. The diameter is `SimpleGraph.diam`, which is $0$ for a disconnected graph, so (A) states connectivity separately. The hypothesis $\mu\ne[1^n]$ is `μ.parts ≠ identityType n`; the switch is `switch hn`, rank and capacity are `rank` and `capacity`, and $\lceil a/b\rceil$ is `ceil a b = (a+b-1)/b`, all in natural numbers.

| Step | Lean |
|---|---|
| Statements | `conjecture30`, `diameter_bounds`, `diameter_strict`, `diameter_maximizers` (`Challenge.lean`, `Solution.lean`) |
| Section 1 | `Matching`, `Matching.relabel`, `cross`, `Chart`, `Related`, `chart_cross` (`Basic.lean`); `orbit_separate`, `coloring`, `chart_exists` (`Charts.lean`); `Chart.product_type`, `Chart.doubled`, `related_iff`, `Vertex`, `identityType`, `X`, `adj_iff` (`Type.lean`); `perfectEquiv`, `chart_iff_edges`, `batch_iff` (`Fidelity.lean`) |
| Section 2 | `Cost`, `Cost.one`, `Cost.mono`, `Cost.mul`, `Cost.conj`, `Cost.direct`, `cost_bound` (`Uniform.lean`); `diam_bound` (`Metric.lean`) |
| Section 3 | `len`, `len_partition`, `len_mul`, `cycle_word`, `word`, `image_support`, `word_coloring`, `len_le_word`, `len_triangle` (`Length.lean`) |
| Section 4 | `rank`, `len_eq`, `rank_pos`, `len_bound`, `Chart.length_eq`, `walk_lower`, `distance_lower`, `full_exists`, `diameter_lower` (`Metric.lean`) |
| Section 5 | `halves`, `capacity`, `Slots`, `cycle_slots`, `Slots.combine`, `slots_max`, `slots_of_le` (`Slots.lean`); `flipEdges`, `flip_fixed`, `Slots.batch`, `Slots.template`, `Slots.batch_type` (`Template.lean`); `realize`, `Related.symm`, `Slots.common`, `cross_conj`, `Batch`, `batch_switch` (`Batch.lean`); `Cost.batch`, `capacity_pos` (`Uniform.lean`) |
| Section 6 | `layers`, `involution_count`, `peel_batch` (`Layers.lean`); `Cost.layer`, `ceil`, `ceil_spec`, `uniform_cost`, `matchingGraph_connected`, `uniform_upper` (`Uniform.lean`) |
| Section 7 | `switch`, `switch_rank`, `switch_ne`, `switch_cost`, `switch_distance`, `switch_diameter` (`Metric.lean`) |
| Section 8 | `nonswitch_rank`, `join_lists`, `blocks`, `block_factor`, `full_type`, `rank_two_types` (`Blocks.lean`); `Three`, `three_comm`, `three_or_twos`, `small_capacity`, `pair_cost`, `evenCost`, `paired_word`, `paired` (`Pairs.lean`); `four_rel`, `four_triple` (`Four.lean`); `cheap`, `full_cost`, `twos_data`, `twos_bound`, `four_bound`, `diameter_le_switch`, `bounds`, `switch_largest` (`Sharp.lean`) |
| Section 9 | `sign_len`, `len_capacity`, `shrink`, `peel_two`, `rank_two_save` (`Peel.lean`); `len_conj`, `via_full`, `strict_bound`, `unique_maximizer` (`Strict.lean`) |
| Section 10 | `Small.six`, `Small.full_two`, `Small.twos_commute`, `Small.twos_tie`, `other_lower`, `four_other`, `maximizers` (`Small.lean`) |
| Scale corollary | `diameter_scale` (`MatchingDiameter.lean`) |

## References

1. H. Gupta, A. Herman, A. Lacaze-Masmonteil, R. Maleki, K. Meagher, *On the second largest eigenvalue of certain graphs in the perfect matching association scheme*, Electron. J. Combin. 33(3) (2026), #P3.39. https://doi.org/10.37236/15092 (arXiv:2510.17135)
2. R. H. Jennings, *Geodesics in a graph of perfect matchings*, Sém. Lothar. Combin. 74 (2017), Art. B74e, 10 pp. arXiv:1306.3611
3. S. M. Cioabă, G. Royle, Z. K. Tan, *On the flip graphs on perfect matchings of complete graphs and signed reversal graphs*, arXiv:2006.12994.
4. M. K. Srinivasan, *The perfect matching association scheme*, Algebr. Comb. 3(3) (2020), 559–591. https://doi.org/10.5802/alco.104
5. C. Godsil, K. Meagher, *Erdős–Ko–Rado Theorems: Algebraic Approaches*, Cambridge University Press, 2015. https://doi.org/10.1017/CBO9781316414958
6. P. Diaconis, S. P. Holmes, *Random walks on trees and matchings*, Electron. J. Probab. 7 (2002), no. 6, 1–17. https://doi.org/10.1214/EJP.v7-105
7. B. Mohar, *Eigenvalues, diameter, and mean distance in graphs*, Graphs Combin. 7 (1991), 53–64. https://doi.org/10.1007/BF01789463
8. A. Sheikh, *Orbital diameters of the symmetric and alternating groups*, J. Algebraic Combin. 45 (2017), 1–32. https://doi.org/10.1007/s10801-016-0719-1
9. Open-problems catalog, B13 research report (Q2662, smallest matching-scheme spectral gap), 2026-10-09, CC0. https://github.com/10m-u/open-problems-catalog/tree/ca8d4d44ba3db527f19f28928c240168f545ecfe/solutions/b13-2026-10-09
10. *An edge-conditioning reduction for perfect-matching eigenvalues*, repository perfect-matching-eigenvalues, 2026-11-25. https://github.com/claude-make-no-mistakes/perfect-matching-eigenvalues
11. Yoon-Jong Lee, *Elementary resolution of Conjectures 1.3 and 6.1 for the perfect matching association scheme*, Zenodo, 2026-12-03, MIT. https://doi.org/10.5281/zenodo.24773722 (Lean: https://github.com/kpcpark/pm-scheme-eigenvalues)
