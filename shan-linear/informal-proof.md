# Covering an affine plane with translated difference sets

We give a negative answer to the inequality in [Shan, Problem 8.3](https://arxiv.org/pdf/2612.20621v1#page=32). We use ordinary finite counting.

## A family of block systems

Work over the field $F$ of residues modulo 307. Take
$$
D=\{0,1,3,23,29,41,88,103,133,160,181,185,224,231,241,275,294,299\}.
$$
The Lean kernel checks primality, $|D|=18$ and, for each integer from 0 to 306, that its residue is $a-b$ for some $a,b\in D$. There are exactly $18\cdot17=306$ ordered pairs of distinct entries. Consequently every nonzero difference occurs exactly once. The translates $D+t$ meet pairwise. Two distinct elements $x,y$ belong to exactly one translate since $x-y=a-b$ determines $a,b$ and then $t=x-a$.

Take the 94,249 points of $F^2$. The hosts are the vertical lines and graphs of $x\mapsto mx+b$. Two points with equal first coordinate and distinct second coordinates determine a vertical line. Otherwise their differences determine a unique slope and intercept. Each host has a fixed parametrization by $F$ using the second coordinate for vertical lines and the first coordinate otherwise.

A placement chooses one permutation of $F$ on every host. The block named by $(i,t)$ is the image of $D+t$ under the permutation for host $i$, followed by that host's parametrization. This gives $307\cdot308\cdot307=29,028,692$ names. Each block has size 18, blocks on the same host meet, and two distinct points occur together in exactly one block. At a point, removing it from its incident blocks partitions the other 94,248 points into sets of size 17. Thus exactly 5,544 blocks contain the point.

## What a small cover forces

Fix a set $T$ of 5,272 names. On each host after the first chosen block every further block adds at most 17 points. If $h$ hosts are used, the union therefore has size at most $17|T|+h$. To cover all points requires $|T|-h\le18|T|-94249=647$. Write $S$ for the hosts with exactly one chosen name and $s=|S|$. As $|T|\ge 2h-s$, we must have $s\ge3978$.

Let $\Omega$ be the finite nonempty set of placements and $E$ the placements on which $T$ covers. We count $E$ by a reversible change of permutations. Put $C=\binom{307}{18}$. For each $i\in S$ let $L_i$ be its chosen local translate before applying any permutations. In addition to $w\in E$, choose an arbitrary 18-subset $A_i$ of $F$ for every $i\in S$. Fix for each pair of equal-size subsets a permutation carrying the first onto the second. Such a permutation exists by matching the subsets and their complements.

Precompose $w_i$ with the chosen permutation from $A_i$ to $L_i$. Retain $w$ unchanged off $S$. Record this new placement $u$ and the tuple $g$ of original chosen blocks on $S$. This encoding is injective. The image of $A_i$ under $u_i$ and the host parametrization is $g_i$, so we recover $A_i$ by injectivity. This determines the precomposition and hence the original permutation.

For a fixed $u$, let $U$ consist of points missed by the chosen blocks off $S$, which did not change. Put $a=|U|$. Then $a\ge94249-18(5272-s)=18s-647$. The tuple $g$ must cover $U$. If no such tuple exists the count is zero. Otherwise $a\le18s$ and $b=18s-a$ lies between 0 and 647.

## Counting the tuples

For $x\in U$, write $k_x$ for the number of hosts in $S$ through $x$. Assign each point to a host whose chosen block covers it. The number of assignments is at most $p=\prod_{x\in U}k_x$. Fix one assignment. If some host is assigned more than 18 points it gives no tuples. Otherwise removing the forced points leaves $b$ slots in total. On a host with $j$ slots the remaining subset has at most $\binom{307}{j}\le307^j$ possibilities. The residual sets determine the tuple. Thus the tuple count is at most $p\,307^b$, even if some tuples have several assignments.

For every nonnegative integer $k$,
$$2k\,17^k\le13\,18^k.$$
Check the values through 17 directly. For $k\ge17$ induction works since $17(k+1)\le18k$. As $\sum k_x\le307s$ by counting incidences, multiplication and padding by powers of $17\le18$ give
$$2^a p\,17^{307s}\le13^a18^{307s}.$$
The kernel checks the integer comparison
$$13^{18}18^{307}2^{21}\le2^{18}17^{307}C.$$
Also $(2\cdot307)^b\le13^b2^{3882}$ since $2\cdot307\le13\cdot2^6$ and $6b\le3882$. Multiply these bounds, raising the comparison involving $C$ to power $s$, and cancel using $a+b=18s$. This yields
$$p\,307^b 2^{21s}\le C^s2^{3882}.$$
Sum over $u$ and use the injection to get $|E|C^s2^{21s}\le|\Omega|C^s2^{3882}$. Cancelling gives $|E|2^{79656}\le|\Omega|$ because $21\cdot3978-3882=79656$. When $s<3978$, $E$ is empty and the same bound holds.

## Existence and duality

The number of candidate sets is at most $2^{79080}$. Indeed, with $n=29028692$ and $t=5272$, we have $t!\binom nt\le n^t\le2^{25t}$. In the factorial, bound each factor in $(256,512]$, $(512,1024]$, $(1024,2048]$, $(2048,4096]$, and $(4096,5272]$ below by the left endpoint. The product is at least $2^{52720}$. Now $25t-52720=79080$.

Since $79080<79656$, the union of the bad placement sets has cardinality strictly below $|\Omega|$. Choose a placement outside it. A smaller cover could be enlarged to 5,272 names, so every cover has size at least 5,273.

Use the block names as vertices and take one edge per point consisting of its incident names. Two distinct points give edges meeting in exactly one vertex, hence distinct edges since each has size 5,544. Transversals are precisely covers by block names. For every transversal $T$,
$$29028692+94249<5545\cdot5273\le5545|T|.$$
This proves the claimed strict violation.
