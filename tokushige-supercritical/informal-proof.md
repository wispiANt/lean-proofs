# The finite weighted formula above critical bias

For a family $F$ on $n$ labels and $0<p<1$, put $q=1-p$ and
$$\mu_p(F)=\sum_{X\in F}p^{|X|}q^{n-|X|}.$$
Admissibility means every ordered choice of $r$ members, allowing repetitions, has at least $t$ common labels. Write $G_i$ for the sets meeting the first $t+ri$ labels in at least $t+(r-1)i$ points, for any integer $i\ge0$. A prefix longer than the ground set includes every label. The threshold stays unchanged.

Let $r,t,d$ be positive integers and $n=rd+t-1$. Define $H$ by its omissions, the complements of its members. Allow all sets of size less than $d$ and all $d$-sets on the first $rd-1$ labels.

## Statement 1 · Feasibility

$H$ is admissible. If one of the $r$ omissions is smaller than $d$, the sum of the sizes is at most $rd-1$. Otherwise their support has that size at most. In either case their union leaves at least $t$ labels.

## Statement 2 · Long blocks

For $i\ge d$, $G_i\subseteq G_{d-1}$. The threshold is at least $n-d+1$, so at most $d-1$ points are omitted anywhere. The last fitting prefix has size $t+r(d-1)$ and allows exactly this cap on omissions in the prefix.

## Statements 3 and 4 · Strict finite witnesses

For every natural $i$, $\mu_p(H)>\mu_p(G_i)$ at both tuples below. Each entry is a numerator over the indicated denominator.

| Statement | $(r,t,d,p)$ | $n$ | Denominator | $H$ | $G_0$ | $G_1$ |
| --- | --- | --- | --- | --- | --- | --- |
| 3 | $(3,1,2,5/6)$ | 6 | $6^6$ | 40625 | 38880 | 40500 |
| 4 | $(5,2,2,24/25)$ | 11 | $25^{11}$ | 2314223405236224 | 2197265625000000 | 2314137600000000 |

Indeed put $u=q/p$. Divide the mass by $p^n$ and give each omission of size $j$ weight $u^j$. For $H$ this gives $1+nu+\binom{2r-1}{2}u^2$. For a fitting block of length $m=t+ri$ it gives $(1+u)^{n-m}\sum_{j=0}^i\binom mj u^j$ by splitting off the free labels. Substitute and apply Statement 2.

## Statement 5 · Negation of the finite conjecture

The universal assertion for $r\ge1$, $1\le t\le n$, $0<p<1$ that some model value equals the attained optimum and dominates all model values is false. Statement 4 and feasibility suffice. This answers [Tokushige, Conjecture 2, author manuscript p. 2](https://n-tokushige.github.io/x/jh-new.pdf#page=2), also if only fitting indices are considered.

## Statement 6 · Six-point value

For $n=6,r=3,t=1$ and every $0<p<1$, the attained maximum is
$$\max\{p,\ p^4+4p^3q,\ p^6+6p^5q+10p^4q^2\}.$$
The star, the four-label model and $H$ attain the respective values. The maximum includes ties. [Han, v3, §9.1, pp. 26–27](https://github.com/luke7628/layerwise-brace-daykin/blob/2a5a898ba647ce7f3349af53429d1a8447b4b671/paper/layerwise-brace-daykin.pdf#page=26) gives the maximum of the last two terms for families without a common point, with a crossover at $4/5$. Including the star gives the formula above and hence the comparison in Statement 3. The direct proof below uses explicit finite matchings and groups of triples.

No three omissions can cover the six labels. If some label never occurs in an omission, all members lie in a star. Otherwise any union of two omissions has size at most four, since a remaining label could be supplied by a third omission. Similarly a single omission has size at most three.

At most ten pairs occur. The fifteen edges split into five perfect matchings, each losing at least one edge. For instance pair the sixth point with $j$ modulo five and pair $j+a$ with $j-a$ for $a=1,2$. Without a triple this gives the last displayed bound.

If a triple occurs, relabel it as $T=\{0,1,2\}$. Every pair meets it. There are three internal pairs and the nine crossing pairs split into three perfect matchings by cyclic shifts. Thus at most nine pairs occur. Other triples replace one member of $T$ by one outside. Two replacements differing in both coordinates give a union of size five. Split the nine cells into three cyclic diagonals, each contributing at most one. Including $T$ there are at most four triples. The four-label model has omission polynomial $(1+4u)(1+u)^2$, so dominates these bounds rank by rank.

## Statement 7 · Each fixed supercritical bias

Fix $r\ge3$ and $(r-1)/r<p<1$. For $t=1$ and every sufficiently large $d$, on $n=rd$ labels $H$ beats all $G_i$ simultaneously.

Write $C(m,j)$ for the probability of at most $j$ omissions on $m$ labels and $B(m,j)=\binom mj p^{m-j}q^j$ for exactly $j$. The fitting value is $C(1+rj,j)$. Increasing $m$ by one costs $qB(m,j)$ by Pascal's identity. Along this step the point mass strictly increases if $q(m+1)<j$, since its ratio is $p(m+1)/(m+1-j)$. For all sufficiently large $j$ this holds through $m+1=1+r(j+1)$ because $qr<1$.

Set $N=r(j+1)$. Moving from $1+rj$ to $N$ costs strictly less than $(r-1)qB(N-1,j)$ since there are at least two steps. The extra allowed omissions of size $j+1$ on the first $N-1$ labels have exactly that weight, by the binomial coefficient ratio. Hence $H$ at $d=j+1$ beats the last fitting model. Moving instead to $N+1$ costs at most $rqB(N,j)$, and raising the cap adds $B(N+1,j+1)=qB(N,j)(N+1)/(j+1)$, which is larger. Thus the fitting values are eventually nondecreasing, which is the bound used in the proof.

Each earlier value is strictly below one. Choose $1<x<1/(qr)$ and put $y=p+qx$. Bernoulli's inequality gives $y^{-r}\ge1-r(1-y^{-1})\ge1-rq(x-1)>1/x$. Weighting each omitted label by an extra factor $x$ bounds the failure probability by
$$y^{1+rj}/x^{j+1}=(y/x)(y^r/x)^j.$$
This tends geometrically to zero. The last fitting value thus eventually dominates all earlier exceptions. Apply Statement 2. This comparison gives no optimality assertion at general fixed bias.

## Statement 8 · Rigidity near one

For $r\ge3$, $d\ge2$, $n=rd$, $t=1$, $0<p<1$ and $0<q/p<2^{-n}$, $H$ attains the maximum. Among admissible families equality holds exactly for permutations of $H$.

In units of $p^n$, all ranks above $k$ together contribute at most $2^nu^{k+1}<u^k$. A family matching or beating $H$ therefore has every omission below rank $d$ and at least $\binom{n-1}d$ omissions of rank $d$.

In every partition into $r$ equal blocks, at least one block is absent from the omission family. Average over permutations of any given partition. Every $d$-set occurs equally often, so the allowed fraction is at most $(r-1)/r$. The preceding count attains that bound. Every partition has exactly one absent block. Two disjoint absent blocks could be completed to a partition, so the absent blocks intersect. Their count is $\binom{n-1}{d-1}$, the equality case of Erdős–Ko–Rado for $n>2d$.

Here is the direct exchange proof used in Lean. Choose an absent block $U+x$ adjacent to a present block $U+y$, where plus denotes adjoining one label. Such a pair exists by minimizing the number of labels outside a fixed present block among absent blocks. For any disjoint base $V$ of size $d-1$ avoiding $x,y$ and disjoint from $U$, complete $U+x,V+y$ to a partition. All other blocks are present. Exchanging $x,y$ shows $V+x$ must be absent, while $V+y$ was present. For any other base avoiding $x,y$, use an intermediate base disjoint from both and avoiding $x,y$, possible because $n\ge3d$. Thus all blocks through $x$ avoiding $y$ are absent. Any absent block avoiding $x$ would be disjoint from one such block. Consequently all absent blocks contain $x$, and counting gives the entire star.

Finally if a larger omission exists, select $d+1$ labels inside it. Choose a disjoint $(d-1)$-set so that the two sets together contain $x$. Partition the remaining labels into $r-2$ blocks of size $d$. All these blocks and the small set are allowed. Together with the original larger omission they cover the ground set, a contradiction. The resulting family is a relabeling of $H$. Relabeling preserves weight, so no admissible family can strictly beat $H$, which is feasible by Statement 1. Conversely, among admissible families every relabeling of $H$ has the same weight as $H$.
