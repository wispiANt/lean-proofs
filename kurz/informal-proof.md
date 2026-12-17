# Splitting binary divisible point sets by additive energy

Let $d\ge1$ be fixed. We prove that for all sufficiently large $r$, in
**every** finite binary vector space $V$, a $2^r$-divisible set $S$ of
$d(2^{r+1}-1)$ points is a disjoint union of the nonzero parts of $d$
subspaces of dimension $r+1$. Section 6 obtains the function requested by
[Kurz, Conjecture 11.13](https://arxiv.org/pdf/2112.11763v5#page=103).

## 1. A lattice of Walsh coefficients

Write $M=2^{r+1}$ and identify points with nonzero vectors. Put
$h=1_S+d1_{\{0\}}$ and $F(\xi)=\sum_x h(x)(-1)^{\xi(x)}$.
Write $\chi_\xi(x)=(-1)^{\xi(x)}$ and let expectations over the dual be
uniform. The number of points where $\xi$ is nonzero is a multiple of $M/2$.
Hence $F(\xi)$, which is $dM$ minus twice that number, lies in $M\mathbb Z$.

For $x\ne0$ a functional nonzero at $x$ pairs the signs at $x$ with their
negatives by translation. Orthogonality gives inversion and Parseval, so
$$
 \mathbb E F=d,\qquad \mathbb E F^2=dM-d+d^2.
$$
Because $F^2\ge M|F|$, for $M\ge d$ we have $\mathbb E|F|\le2d$,
$\mathbb E F_-\le d^2/M$ and $\Pr(F\ne0)\le 2d/M$.
See [orthogonality](Kurz/Walsh.lean) and [spectral estimates](Kurz/Spectral.lean).

## 2. Finding a subspace with positive density

Take any $A\subseteq S$ with $|A|\ge M/8$. Write $G$ for the transform
of $1_A$ and $U=1_{\{F\ne0\}}$. Two applications of Cauchy–Schwarz give
$$
 |A|^4=(\mathbb E FG)^4
 \le (\mathbb E F^2)^2(\mathbb E UG^2)^2
 \le (2dM)^2(2d/M)\mathbb E G^4.
$$
By orthogonality $\mathbb E G^4$ counts ordered quadruples in $A$ with
equal pair sums. It is at least $c|A|^3$ for $c=1/(64d^3)$.

Use the sumset conclusion of the Balog–Szemerédi–Gowers theorem in
[PaperLib](PaperLib/Combinatorics/Additive/BalogSzemerediGowers.lean).
It gives a nonempty $B\subseteq A$ with $|B|\ge c|A|/8$ and
$|B+B|\le D|B|$, where $D=(2^{41}/c^{19})/(c/8)$.
[Plünnecke–Ruzsa](PaperLib/Combinatorics/Additive/PlunneckeRuzsa.lean)
bounds the fourfold sumset by $D^4|B|$. Apply
[Ruzsa covering](PaperLib/Combinatorics/Additive/CommonEnergy.lean)
to $3B,B$ to obtain $3B\subseteq X+2B$ with $|X|\le D^4$, using $-B=B$.
The set $\langle X\rangle+2B$ contains zero and is stable under addition
by each element of $B$. It contains $T=\langle B\rangle$.
For an integer $n>D^4$, we get $|T|\le 2^nD|B|$.
Thus $b=\min(c/64,1/(2^nD))$ gives both $|T|\ge bM$ and
$|A\cap T|\ge b|T|$. This is [the density bound](Kurz/Energy.lean).

## 3. Refinement and rounding

Choose $0<e<\min(b/4,1/(1000d^3))$, put $t=e/(8d)$ and take an integer
$L>2d/t$. Require
$$
 M\ge 8d,\qquad d^2/M\le e,\qquad d2^L\le ebM.
$$
These conditions depend only on $d$. Start with $H=T$. For $W=H^\perp$
give each frequency mass $|F(\xi)|/|V^*|$. If a coset $\xi+W$ outside $W$
has mass greater than $t$, intersect $H$ with $\ker\xi$. This costs at most
a factor two in order and adds that coset to the annihilator. Since total
mass is at most $2d$, after at most $L$ cuts every such coset has mass at
most $t$ and $d\le e|H|$.

Let $g(x)$ be the average of $h$ on $x+H$. Put
$a_\xi=F(\xi)\chi_\xi(x)/|V^*|$. Inversion gives $g(x)=\sum_{\xi\in W}a_\xi$.
On averaging the square of the inversion formula over the coset, only pairs
whose sum lies in $W$ survive. The terms indexed by $W\times W$ give
$g(x)^2$. The remaining variance satisfies
$$
 \sum_{\xi\notin W} a_\xi\sum_{\eta\in\xi+W}a_\eta\le 2dt=e/4.
$$
Also $g(x)+g(y)\le g(x+y)+g(0)+4e$, since the difference in the other
direction weights each coefficient on $W$ by
$(1-\chi_\xi(x))(1-\chi_\xi(y))\in\{0,4\}$, and the negative mass is at
most $e$. See [refinement](Kurz/Walsh.lean).

Since $h^2\ge h$, we have $g(1-g)\le e/4$, so either $g\le e$ or
$g\ge1-e$. Also $g\le 1+d/|H|\le1+e$. Some dense coset meets $A$,
since otherwise averaging $1_A$ over $T$ gives at most $e<b$.
For $K=\{x:g(x)\ge1-e\}$, two members have sum with average at least
$1-7e>e$. Thus $K$ is nonempty and closed under addition. It is a binary
subspace containing $H$.

## 4. The order gap

Write $k=|K|$ and $s=\sum_{x\in K} h(x)$. Then
$(1-e)k\le s\le dM$. At most $2ek$ points of $K$ are outside $S$,
since $s=|K\cap S|+d$ and $d\le ek$. Every other coset of $K$ has
$h$-mass at most $ek$, by averaging over $H$.

The transform of $1_K$ is $k$ on $K^\perp$ and zero elsewhere.
Multiply $MF\le F^2$ by this transform and average. Inversion and
the translation formula give the [moment inequality](Kurz/Moment.lean)
$$
 Ms\le\sum_x h(x)\sum_{u\in K}h(x+u)
 \le sk+dMke.
$$
Indeed each inner sum is at most $k(1+e)$ inside $K$ and $ke$ outside.
As $s>k/2$ and $de<1/10$, the inequality rules out $k\le M/2$.
Both orders are powers of two, hence $M\mid k$. Also $k\le 2dM$.
This completes [extraction](Kurz/Extraction.lean).

## 5. Exhaustion and exactness

For the family $C$ already chosen, let $A$ be the uncovered points of $S$.
While $|A|\ge M/8$ extract another $K$ meeting $A$. For each earlier $J$,
choose $x\in K\setminus J$. The translate $x+(K\cap J)$ lies in $K$
and in a sparse coset of $J$. Hence
$|K\cap J|\le 2e|K|+e|J|\le 6edM$ by [the overlap bound](Kurz/Intersection.lean).
With at most $d$ earlier spaces, the loss between $|K|$ and the number
of newly covered points is at most $\delta=10ed^2M$, including the holes.
After $n\le d+1$ steps we therefore have
$$
 \sum_{K\in C}|K|+|A|\le |S|+n\delta,\qquad n\delta<M/8.
$$
Since every order is at least $M$, step $d+1$ is impossible.

For $R=h-\sum_{K\in C}1_K$, counting copies pointwise gives
$$
 \|R\|_1\le d+2|A|+\sum_{K\in C}|K|-|S|
 \le d+|A|+n\delta<M
$$
at termination. Each coefficient of $R$ lies in $M\mathbb Z$ and has
absolute value below $M$. All vanish and inversion gives $R=0$.
At zero this forces $|C|=d$. Summing gives total order $dM$, forcing
each order to be $M$. Elsewhere the multiplicities give exactly the
desired partition. See [exhaustion](Kurz/Exhaustion.lean),
[residual exactness](Kurz/Moment.lean) and [partition](Kurz/Partition.lean).

## 6. Small parameters and a growing function

For $d=1$, every coefficient is greater than $-M$ because the origin
contributes $+1$. The lattice then makes every coefficient nonnegative.
The sign inequality from Section 3 gives $h(x+y)+h(0)\ge h(x)+h(y)$.
Thus $S\cup\{0\}$ is a subspace of order $M$ for every $r$.
See [the simplex case](Kurz/One.lean).

For each $r$ take the largest member of the finite set consisting of $1$
and all positive $j\le r$ for which splitting holds in every ambient space.
This works at each positive $r$. Given any $N$, eventually $r\ge N+1$
and multiplicity $N+1$ works by the [uniform theorem](Kurz.lean).
The maximum therefore tends to infinity, as proved in [Growth](Kurz/Growth.lean).
