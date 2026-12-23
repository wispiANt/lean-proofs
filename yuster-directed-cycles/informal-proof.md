# Why a cover can cost more than half the cycle length times a packing

Fix $k\ge4$. We first build a finite loopless digraph $D$ with nonnegative integer weights on ordered pairs. Write $W$ for their sum. Every closed directed walk of length $k$ will have weight at least $3k$, yet $W<6\tau_k(D)$. The walk condition lets us enlarge the graph later, even when a simple cycle projects to a walk with repetitions.

## 1. Two families of translations

Set $r=3k$ and $\varepsilon=1/300$. We need a finite abelian group $X$ of order $m$ with two sets of steps $M,H$ of sizes $2d,d$, where $d\ge100k$. The following construction proves `host_exists`.

Choose a prime $p>r$, an integer $L\ge\max(100k,pr/\varepsilon,4/\varepsilon)$ and an extension field $F$ of the prime field with at least $3L+2$ elements. Take a linear functional $\ell:F\to\mathbb F_p$ with $\ell(1)=1$. Put $B=\ell^{-1}(1)$, $d=L|B|$, $K=4|B|\le\varepsilon d$. In $X=F^r$ use the steps
$$c(a,a^2,\ldots,a^r),\quad c\in B,$$
with $a$ in disjoint nonzero parameter sets of sizes $2L,L$ respectively. The first two coordinates recover $a$ and $c$.

In an equality between sums with at most $r$ terms in total, the Vandermonde determinant forces equality of the coefficient sums separately for each parameter. Applying $\ell$ gives equality of multiplicities modulo $p$, hence over the integers. Thus the two types balance separately. For a fixed sum of two steps the first step has at most $2|B|=K/2$ choices, since only parameters in one fixed representation can occur. For three steps the first two have at most $(3|B|)^2\le K^2$ choices. The remaining step is forced.

For either type $J$ and subsets $P,Q\subseteq X$, the number of translations from $P$ into $Q$ is at most
$$|J||P||Q|/m+\varepsilon md.$$
Indeed, expand the indicators using characters $x\mapsto\exp(2\pi i\ell(y\cdot x)/p)$. For $y\ne0$, put $f(a)=\sum_{j=1}^r y_j a^j$. Summing over $B$ cancels unless $f(a)$ belongs to the prime field. Otherwise some $u\in\ker\ell$ has $\ell(uf(a))\ne0$, since vanishing on the kernel would give $\ell(xf(a))=\ell(x)\ell(f(a))$ for every $x$, forcing $f(a)=\ell(f(a))$ by nondegeneracy. Translation by $u$ then multiplies the sum by a nontrivial phase. Each prime-field value occurs at most $r$ times by polynomial root counting. Thus the character sum on $J$ has modulus at most $pr|B|$. The zero character gives the main term. Orthogonality and Parseval for the two indicators, with Cauchy–Schwarz on nonzero frequencies, bound the error by
$mpr|B|\sqrt{u(1-u)v(1-v)}$ for $u=|P|/m,v=|Q|/m$. The square root is at most $1/4$, giving the claim (`mixing_centred`, `mixing`).

## 2. Weighted walks

Take $s=108kd^2$. Vertices are $(x,j)$ with $x\in X$ and $0\le j<s$. Put both arcs between distinct vertices in each cluster of fixed $x$, with weight 3. In each layer of fixed $j$, steps of type $M,H$ give forward arcs of weight 4, 5 respectively. Allow return arcs between arbitrary layers of weight zero for the negative of any three-step sum or any two-step sum involving $H$. All other pairs have weight zero. Balance rules out loops and overlap between the arc classes.

In a closed walk of length $k$, the forward steps sum to the same vector as the steps used in the returns. Together they have at most $3k$ terms. Give the types scores 1 and 2. Balance makes the total forward score equal to the score on the return side, at least 3 per return. Thus the forward weights above 3 compensate every return. Counting the positive weights gives
$$W=ms(3(s-1)+13d).$$
These are `Host.walk_weight` and `Host.sum_wt`.

## 3. Inside a cluster

Delete any cover $U$. A vertex is live if it starts a simple surviving path of length $k-3$ inside its cluster. If $b$ vertices in that cluster are dead and $A$ internal arcs survive, then `cluster_bound` gives
$$A\le s^2/2+ks-b^2/(2k).$$

To see this, remove vertices one by one in order of minimum current mutual degree (both arcs present). Keep the original live labels. If the minimum exceeds $k-1$, extend a simple mutual path of length $k-2$ from the chosen vertex greedily. Every mutual neighbour of the far end outside the path is live and has neither arc to the chosen vertex, since either direction would complete a cycle using the path or its reverse. The chosen vertex is live too. Accounting for the path vertices, its mutual degree is at most its number of missing live-live pairs plus $k-1$. The small degree case is immediate. Summing, ordered mutual pairs exceed ordered missing live-live pairs by at most $2(k-1)s$.

On the dead vertices the underlying simple graph has no clique of size $k-2$. Such a clique admits a directed spanning path by successive insertion, contradicting deadness. Turán’s bound gives at least $b^2/(k-3)-b\ge b^2/k-b$ ordered missing dead-dead pairs. Start with one arc per unordered pair, add one for each mutual pair and subtract one for each missing pair. These estimates give the displayed bound.

## 4. Across a layer

Let $E$ consist of surviving forward arcs in one layer with both ends live. Count distinct ordered endpoint pairs $T_3$ of three-step paths in $E$ and $T_2$ of two-step paths involving type $H$. For each such pair, follow the path and then take $k-4$ or $k-3$ steps respectively on a fixed witnessing live path at the last cluster. Close with the corresponding return arc. Balance prevents any repeated cluster on the forward path. The internal path is simple and the length-zero extension at $k=4$ is valid. Hence the closing arc belongs to $U$. It identifies the endpoint clusters, starting layer and return type. All these charges are distinct (`closing2`, `closing3`, `cover_split`).

Here is the bound from `layer_bound`. Call a degree high at $K$ or above, using degrees in $E$. An arc whose tail has high indegree and head has high outdegree extends in at least $K^2$ ways to a three-step path with that middle arc. Multiplicity per pair is at most $K^2$, so there are at most $T_3$ such arcs. A type $H$ arc with at least one of these high degrees extends in at least $K$ ways to an eligible two-step path, counted with the marked arc. Each pair admits at most $K/2$ paths and two marks per path, giving at most $T_2$ such arcs.

Partition vertices into low indegree, both degrees high, and high indegree with low outdegree. Let their proportions be $x,y,z$ in that order. Arcs entering the first or leaving the last class cost at most $mK$ in total. Remaining uncharged arcs can only go from first to middle or middle to last with type $M$, or first to last with either type. The four mixing bounds give at most
$$md(2xy+2yz+3xz+4\varepsilon)\le md(4/5+4\varepsilon),$$
since for $t=x+z$ we have $2t(1-t)+3t^2/4\le4/5$. Thus $|E|\le T_2+T_3+m(K+4d/5+4\varepsilon d)$.

## 5. Combining costs

Each dead vertex can account for at most $6d$ further surviving forward arcs by its two degrees. In a cluster the penalty $b^2/(2k)$ offsets this loss up to $18kd^2$, by squaring $b-6kd$. Starting with $s(s-1)$ internal arcs per cluster and $3md$ forward arcs per layer, subtract surviving arcs and add forced returns. The endpoint charges cancel, giving `Host.cover_bound`
$$|U|\ge m(s(s-1)-s^2/2-ks-18kd^2)+sm(3d-K-4d/5-4\varepsilon d).$$
Using $18kd^2=s/6$ and $K\le d/300$, six times this bound minus $W$ is at least $ms(d/10-6k-4)>0$. Apply it to a minimum cover (`final_arith`, `base`).

## 6. Every large order

Put $N=|V(D)|$. For $n\ge2N^2$, Bertrand’s postulate gives a prime $q$ strictly above $\lfloor n/(2N)\rfloor$ and at most twice that floor. Thus $q\ge N$ and $Nq\le n\le2Nq$. Replace each vertex by $q$ independent copies and each arc by all lifts. Each lifted cycle projects to a closed walk. Summing lifted weights over arc-disjoint cycles gives $3k\nu_k\le q^2W$.

Inject the base vertices into $\mathbb F_q$ by $\iota$. For each $a,t\in\mathbb F_q$ the map $v\mapsto(v,a\iota(v)+t)$ embeds the base graph. Two distinct base vertices and their images determine the affine function, so the $q^2$ copies are arc-disjoint. Each requires at least $\tau_k(D)$ cover arcs. Adding isolated vertices up to order $n$ preserves the packing upper bound and cover lower bound.

Since $W$ and $6\tau_k(D)$ are integers, their difference in the favourable direction is at least one. The enlarged graph therefore has
$$2\tau_k-k\nu_k\ge q^2/3\ge n^2/(12N^2).$$
This proves `gap` and hence `quadratic_gap`. Taking positive orders beyond the threshold gives `fails_for_large_orders`. Choosing one such order proves `fails_for_all_k`.
