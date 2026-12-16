# Maximum diversity on a uniform layer

Let $\mathcal F$ be an intersecting family of $k$-subsets of an $n$-set, with $k\ge2$ and $n\ge4k$. We prove
$$
\gamma(\mathcal F)=|\mathcal F|-\max_i|\{A\in\mathcal F:i\in A\}|\le {n-3\choose k-2}.
$$
Equality holds precisely when some triple $X$ meets every member in at least two points and all $k$-sets meeting $X$ in exactly two points belong to $\mathcal F$.

The proof follows the method of [Zhang, pp. 4–8](https://arxiv.org/pdf/2612.08871v1#page=4). We give the estimates with their finite constants, strengthen the projection step and certify the resulting inequalities on two ranges. The only combinatorial theorem we take as given is Kruskal–Katona in its colex formulation ([Frankl–Kupavskii, Theorem 18, p. 7](https://arxiv.org/pdf/1811.01111v1#page=7)). The initial colex segment minimizes the immediate lower shadow. Its shadow is again initial, so iteration gives the assertion at each lower rank. In this order the set containing the largest point of a symmetric difference comes later. The first $\binom mr$ sets of rank $r$ form the complete layer on the first $m$ points.

## Reduction to families with large diversity

Write $M_k=\binom{n-3}{k-2}$. Diversity is the minimum count avoiding a point. We may assume every such count is at least $M_k$. It suffices to find a triple $X$ meeting every member at least twice. Avoiding any particular point of $X$ then leaves exactly $M_k$ possible sets, all of which are forced. Conversely, in the exact-two family the three degrees on $X$ are $2M_k$, and each outside degree is $3\binom{n-4}{k-3}$ for $k\ge3$, zero for $k=2$. The ratio is $3(k-2)/(2(n-3))<1$. Each all-three addition increases all three leading degrees by one. Thus the diversity remains $M_k$.

## Ranks two and three

We handle both ranks for every allowed size. This covers all $n<16$. An intersecting collection of edges is a star subfamily or a full triangle, by considering two adjacent edges and an edge missing their common vertex. For $k=3$ one has $n\ge12$ and needs at least $n-3\ge9$ sets avoiding each point. If two points cover, the two exclusive links have at least nine edges each. Two disjoint edges in either link leave at most four edges in the other. Each link is therefore a star with at least $n-3$ edges on $n-2$ vertices, hence full, and the centers must agree or there are disjoint edges across the links.

In the absence of a two-point cover, a triple avoiding a given pair contains all its codegree witnesses. Thus codegrees are at most three. Summing codegrees over an avoiding triple bounds every degree by nine. For a pair of codegree three, only one triple can avoid both points. At most $9-3+1=7$ avoid its first point. Otherwise every degree is at most six. Take $abc$ with $a$ of maximum degree. If this degree is at most five, at most $2(5-1)=8$ members avoid $a$ since each meets $b$ or $c$. At degree six every avoiding triple must have codegree two with $a$ at each of its points, by counting the six members through $a$. Thus $b$ contributes zero or at most $6-2=4$ avoiding members, and so does $c$. This contradicts the required nine, including at $n=12=4k$.

## Upper shadows and conditioned densities

For $k\ge4$ put $s=\lfloor n/4\rfloor$ and $h=\lfloor n/2\rfloor$. For $s\le t\le\lceil n/2\rceil$, let $U_t$ be the $t$-sets containing a member of $\mathcal F$, with density $b_t$ on that layer. Write $b_t(i)$ and $b_t(\bar i)$ for the densities conditioned on containing and avoiding $i$, respectively, and $d_t=\min_i b_t(\bar i)$. By uniform extension each avoiding density and the whole density are nondecreasing. Averaging the avoiding densities gives $b_t\ge d_t$. On deleting $i$, complements of the original sets avoiding $i$ form at least $\binom{n-3}{n-1-k}$ sets on $n-1$ points. The rank $n-1-t$ lower shadow therefore has at least $\binom{n-3}{n-1-t}$ members. Hence
$$
 d_t\ge\binom{n-3}{t-2}/\binom{n-1}{t},\qquad d_s\ge L=\frac{s(s-1)}{(n-1)(n-2)}.
$$
Every layer is intersecting. Thus $b_t\le t/n$ for $2t\le n$ by Erdős–Ko–Rado ([Zhang, Theorem 1.1, p. 1](https://arxiv.org/pdf/2612.08871v1#page=1), also derived below). For odd $n$, complementary sets cannot both occur, so $b_h+b_{h+1}\le1$. If a triple works on any layer, it works on the original family, since a violating set can be extended without adding any point of the triple. Assume from now on that no triple works. We will contradict these density ceilings.

## Opposite sections

We adapt Zhang’s Claim 2.1 (p. 5), replacing its relaxed thresholds by finite expressions and including $t=4$. For $4\le t<n/2$ define

$$D=\frac{(t)_3(4n-3t-7)}{(n-1)_4},\qquad
T=\frac{(t-1)_2(3n-2t-6)}{(n-2)_3}.$$

If $d_t>D$, for every pair $i,j$ at least one of the two exclusive sections (containing $i$ and avoiding $j$ or vice versa) has density at most $T$, with denominator $\binom{n-2}{t-1}$.

Here $(x)_i=x(x-1)\cdots(x-i+1)$. Set
$$
 M=\binom{n-3}{t-2},\quad
 (A,B,C)=\left(\binom{n-6}{t-2},\binom{n-6}{t-3},\binom{n-6}{t-4}\right),
 \quad E=d_t\binom{n-1}{t}-M.
$$
Pascal's identity gives $D\binom{n-1}{t}=M+2C+B-A$ and $T\binom{n-2}{t-1}=M-A+C$. Thus $E\ge0$ and $E>2C+B-A$.

### The common point

Suppose both sections exceed $M-A+C$. Stripping the specified point from each gives cross-intersecting families of rank $t-1$ on $n-2$ points. [Frankl and Kupavskii, Theorem 3, p. 2](https://arxiv.org/pdf/1811.01111v1#page=2) with $a=b=t-1$, $u=v=3$ gives a third point missed by fewer than $C$ sets in each section. Both size inequalities are strict and $t=4$ is allowed. Here is the argument for this specific implication used in the proof.

Put $l=t-2$, $r=n-t-2$, $m=n-6=r+l-2$, and $J=\binom{m+1}r+\binom m{r-1}$. If $x\ge C=\binom mr$ members of one link avoid a given third point, their complements on the remaining $n-3$ points have rank $r$. Their $l$-shadow has size at least
$$ A+\min(x,J)-C. $$
Indeed, pass to colex and truncate at $J$. After the full block on $m$ points the next $\binom m{r-1}$ sets append one new point to an initial segment of $(r-1)$-sets on $m$ points. The following block of that same length appends the next new point to such a segment. Each partial block contributes at least its length via shadows containing its new point. To see this, count incidences with $(l-1)$-subsets on those $m$ points. The two complete layers on $m$ points have equal size since $(l-1)+(r-1)=m$, so the shadow is at least as large as the segment. These contributions and the initial $A$ sets are disjoint.

Each shadow set is forbidden in the part of the opposite link through the third point. Thus more than $\min(x,J)$ members of the opposite link avoid it. Since $J=\binom{n-5}{t-3}+B\ge C$, applying this in both directions shows that if there is no common point as claimed, **every** third point has more than $J$ avoiders in each link.

Among such counterexamples maximize $\sum_{Y\in U_t}\sum_{y\in Y}2^y$ in a fixed ordering. Outside the two distinguished points, replace a block $V$ by a disjoint equally large block $U$ whenever $V$ is present, $U$ absent, and the replacement is new. Require $\max U>\max V$. Some such move changes the family. Indeed, choose members from opposite sections both avoiding the largest available point $p$. Replace the first by a $t$-set disjoint from the second containing $p$ and the first distinguished point. This is possible since $n\ge2t$, and the two differences give the blocks.

Choose a changing move of minimum block size. It preserves both section sizes and intersection. For the latter, suppose a new member $X$ misses a surviving $Y$. Two new members both contain $U$, so $Y$ was old. The original of $X$ met $Y$ in $H=Y\cap V\ne\varnothing$. Replace $H$ in $Y$ by $|H|$ elements of $U$ including its maximum. The result was already present, by minimality for a smaller move, or by survival of $Y$ for the full move. It misses the original of $X$, a contradiction.

Only a point in $U$ can lose avoiders. If $|U|\ge2$, at most $B$ sets per section can move, by specifying two included and two excluded points besides the distinguished pair. Since $J-B\ge C$, no common point emerges. For a singleton move $d\mapsto c$, suppose fewer than $C$ avoid $c$ afterwards on both sides. On the first side more than $J-C$ old members contain $c$ but miss $d$, by counting old avoiders of $d$. On the other side more than $J-C$ contain $d$ but miss $c$, by counting lost avoiders of $c$. Since $B\ge C$, these two opposite traces each have size greater than $\binom{n-5}{t-3}$. After stripping the fixed points they are cross-intersecting $(t-2)$-families on $n-4$ points. This is impossible. The complements of the first family have rank $n-t-2$ and size greater than $\binom{n-5}{n-t-2}$. Their $(t-2)$-shadow contains at least $\binom{n-5}{t-2}$ sets by Kruskal–Katona, leaving at most $\binom{n-5}{t-3}$ for the second family. The move therefore preserves a counterexample while strictly increasing the binary weight. This proves the common-point assertion.

### Counting traces on the resulting triple

Let $X$ be the distinguished pair and common point. For $i\in X$ write $M-e_i$ for the count with trace $X\setminus\{i\}$, $s_i$ for the count with trace $\{i\}$, and $e$ for the count missing $X$. Two deficits are below $A$ since the corresponding links each have more than $M-A$ members through the common point. For $X=\{i,j,\ell\}$, counting avoiders of $i$ gives
$$ e_i+E\le s_j+s_\ell+e. $$

When $e_i\le A$, take outside complements of the singleton or empty traces. Their respective ranks $r'=n-t-2,n-t-3$ lie between $l=t-2$ and $n-6$. Every $l$-subset of a complement is missing from the opposite pair section. In colex the family with the same size has shadow of size at most $e_i$, so it lies inside the first $n-6$ points. Indeed any further set adds a shadow member outside the full block since $l>0$. Double counting incidences in that block gives relative size at most $e_i/A$. Thus $s_i\le Ce_i/A$ and $e\le Be_i/A$. The third deficit is at most $2C+B-E<A$. Summing now gives $3AE\le(2C+B-A)\sum e_i$. If the sum is positive, this contradicts $E\ge0$, $E>2C+B-A$ and $\sum e_i<3A$. Otherwise the singleton and empty traces vanish, yielding the excluded triple. This proves the exclusive-section bound.

### Pointwise bounds for the shadow argument

For a rank-$t$ layer on $m$ points write $p=t/m$, let $\beta$ be its density, and put $h_j=\beta(j)-\beta(\bar j)$. Then $\sum h_j=0$ by double counting. The full layer has $m=n$ and $ph_j=b_t-b_t(\bar j)\le b_t-d_t$.

After deleting any $i$ we have $m=n-1$ and $\beta=b_t(\bar i)$. For another point $j$ let $c,c'$ be the exclusive densities through $j$ and $i$ respectively. Subtracting the two avoiding counts cancels all sets missing both points, giving $\beta-b_t(\bar j)=p(c-c')$. If $d_t\ge d>D$ then $\min(c,c')\le T$ and consequently $c\le T+(\beta-d)/p$. Since $h_j=(c-\beta)/(1-p)$ this gives
$$
h_j\le (T-d)/(1-p)+(\beta-d)/p.
$$
If $d_t>T$ take $i$ minimizing the avoiding density and $d=d_t$. Every $h_j$ would be negative, contradicting their zero sum.

## A stronger finite shadow comparison

For the full layer or any fixed deletion on $m$ points, let $g,g'$ be its indicators at ranks $t,t+1$, $p=t/m$, $u=(t+1)/m$, $\eta=1/m$, $b=\mathbb E g$, $b'=\mathbb E g'$, $\delta=b'-b$. Put
$$
\sigma=(1-\eta)(1-2\eta)(1-3\eta),\quad W=(t^2-1)/(tm),\quad
E(b)=\frac{(m-t-1)_2}{t^2}b^2+\frac{(t-1)(3m-t-4)}{t(m-t)}b(1-b).
$$
We use $\sigma=(1-\eta)(1-2\eta)(1-3\eta)$ as the coefficient of the sum of squares. Zhang defines $\sigma$ by the same product but prints $\sigma^2$ in (1). Let $I$ average over $t$-subsets of a $(t+1)$-set and $r=g'-Ig$. Then
$$ E(b)\le Wm(\delta-\|r\|^2)+\sigma\sum h_i^2. \tag{1} $$
This is the form of Zhang’s display (1) on p. 4 with the coefficient derived below. To verify the range, let $w_j$ be the squared norms of orthogonal levels at rank $t$. The standard slice spectrum gives averaging singular values squared $(t)_j(m-t-1)_j/((t+1)_j(m-t)_j)$ and disjointness eigenvalues $(-1)^j(t)_j/(m-t)_j$. Thus $\sum j(m-j+1)w_j=(t+1)(m-t)(\delta-\|r\|^2)$ since $\langle g',Ig\rangle=b$. For $j\ge1$ the negative disjointness eigenvalue is at most
$$
\frac{(t)_2[j(m-j+1)-(3m-t-4)]+t(m-2)(m-3)1_{j=1}}{(m-t)_3}.
$$
Equality holds at 1,2,3 and the numerator increases from 3 onward while absolute eigenvalues do not increase. Use the zero disjointness form, $w_1=(1-\eta)p(1-p)\sum h_i^2$ and multiply through by $(m-t)_3/((m-t)t^2)$ to obtain (1). This works at $t=m/2$ too.

Here are details of the spectral calculation. All inner products on a layer use uniform probability. Span the degree-$j$ space by $1_{A\subseteq X}$ with $|A|=j$. These spaces are nested up to the slice rank. Summing over $j$-sets containing a fixed $l$-set gives its indicator times $\binom{t-l}{j-l}$ at rank $t$. At the top we have all point masses. Level $j$ is the orthogonal difference from the previous space. Avoidance of $A$ expands as the sum of containment indicators for $R\subseteq A$ with coefficients $(-1)^{|R|}$, so the two generating systems agree modulo lower degrees up to sign.

From rank $l$ to $t$, inclusion averaging acts on a containment indicator of degree $j$ by $(l)_j/(t)_j$. Its adjoint averages over supersets and acts on avoidance by $(m-t)_j/(m-l)_j$. Thus both preserve the filtration and, by adjointness, the orthogonal levels. Their composition acts on level $j$ by the product, including a possible zero at the middle. At rank $l\le m/2$, disjointness averaging is self-adjoint and sends containment to avoidance times $(l)_j/(m-l)_j$. Indeed, disjoint $l$-sets containing a specified $j$-set number $\binom{m-l-j}{l-j}$ if that set misses the argument and zero otherwise. This is the full-intersection case of the fixed-intersection count, obtained by choosing the prescribed intersection and then the remaining points. It yields the signed multiplier above.

For an intersecting indicator of mean $b$, the disjointness form vanishes, and the nonconstant eigenvalues are at least $-t/(m-t)$. Thus $0\ge b^2-tb(1-b)/(m-t)$, giving the density ceiling also on every deletion. For the one-step inclusion operator the squared multiplier is $1-j(m-j+1)/((t+1)(m-t))$. The norm identity follows from $\|Ig\|^2=b-\delta+\|r\|^2$. At any rank with point probability $p$, centered point indicators have diagonal variance $p(1-p)$ and off-diagonal covariance $-p(1-p)/(m-1)$. Their covariances with $g$ are $p(1-p)h_i$, giving the expression for $w_1$.

### Projecting the residual

Project the residual after removing its component parallel to the next indicator. For $a_i=b'(i)-b(\bar i)$, through density next minus avoiding density now, $a_i\ge0$ by upward closure and $\sum a_i=m\delta$. With $x_i$ the point indicators on the next slice, $\langle r,x_i\rangle=u a_i-p h_i$. Since $r$ is supported on $g'$, $w=r-(\delta/b')g'$ has mean zero, $\|r\|^2=\delta^2/b'+\|w\|^2$, and
$$
\langle w,x_i\rangle=C[A(a_i-\delta)-h_i],\qquad
 C=p(1-u\delta/b'),\quad A=\frac{ub}{p(b+(1-u)\delta)}.
$$
This follows by substituting $b'(i)=b-ph_i+a_i$. The centered point Gram matrix at the next rank is $u(1-u)/(1-\eta)$ times projection off constants, hence $mW\|w\|^2\ge K\sum(A(a_i-\delta)-h_i)^2$, $K=(m-1)WC^2/(u(1-u))$.

Suppose $0<x<B$, $H\ge0$, $x\le b\le y\le B$, $b'\le B$, $h_i\le H+(b-x)/p$. Let $\Delta=B-x$ and define
$$
 K_0=\frac{(m-1)Wp^2}{u(1-u)}(1-u\Delta/B)^2,\quad
 V=\frac{m\Delta u}{p}\frac{y}{y+(1-u)\Delta},\qquad
 Z=H+(y-x)/p+V/m.
$$
Then $K\ge K_0$ and $mA\delta\le V$ by monotonicity. For $K_0>\sigma$ put $\rho=\sqrt{1-\sigma/K_0}$. Set $v_i=A(a_i-\delta)+V/m\ge0$, $z_i=h_i+V/m\le Z$. Both sums equal $V$. For each $i$,
$$
 z_i^2-(K_0/\sigma)(z_i-v_i)^2
 \le\min\{2 Z v_i/(1+\rho), Z^2, v_i^2/\rho^2\}.
$$
For negative $z_i$ the left hand side is nonpositive. Otherwise the linear bound follows from $(v_i-\rho z_i)^2\ge0$, the last from completing the square. Summing the two quadratic caps amounts to bounding a sum of squares of nonnegative entries at most $Z$ with sum at most $V/\rho$. Its maximum is at most $\Psi(c,Z)=jZ^2+(c-jZ)^2$ with $c=V/\rho$, $j=\lfloor c/Z\rfloor$, by concentrating mass. Indeed, transferring mass from a smaller positive entry to a larger one until one vanishes or the other reaches the cap can only increase the squared sum. The feasible set grows with either input. Also $\sum z_i^2=\sum h_i^2+V^2/m$, and $\delta-\delta^2/b'=b\delta/(b+\delta)\le y\Delta/(y+\Delta)$. Therefore (1) requires
$$
 E(x)+\sigma V^2/m
 \le Wm\Delta\, y/(y+\Delta)
 +\sigma\min\{2ZV/(1+\rho),\Psi(V/\rho,Z)\}.\tag{2}
$$
Here $b\le1/2$ by Erdős–Ko–Rado on $m$ points, so $E(x)\le E(b)$. A strict violation rules out the simultaneous assumptions on the old and new densities. This test uses no monotonicity of the full expression in $b$ or $B$.

## A lower bound on growth when the starting layer is sparse

This adapts Zhang’s Claim 2.2 (pp. 6–7) using exact second-level cancellation on both slices. For $n\ge50$, $3n/8\le t\le h$ set $a=b_s$, $b=b_t$, $R=s/(n-s)$, $r=t/(n-t)$, $q=1-t/n$, $P_{\ell i}=(\ell)_i/(n-\ell)_i$. Let $\mu=1/P_{s2}$, $\tau=1/P_{t2}$. Use J for inclusion averaging from s to t and $K_\ell$ for disjointness averaging at rank $\ell$. With f and g the respective indicators define
$$a q H_t=\langle (Jf)_1,g_1\rangle.$$
Then $\langle Jf,(1-\tau K_t)g\rangle=a$, by support and intersection. Give $f$ the source form $1-\mu K_s$, nonnegative on nonconstant levels. Both second levels vanish. Starting with $i=3$, the absolute multiplier divided by the square root of the source weight is at most
$$
 e=(1+\tau P_{t3})\max\left\{
 \sqrt{\frac{P_{s3}}{P_{t3}(1+\mu P_{s3})}},
 \sqrt{\frac{P_{s4}}{P_{t4}(1-\mu P_{s4})}}\right\}.
$$
Indeed the squared singular value of $J$ is $P_{si}/P_{ti}$, nonincreasing in $i$, and on $i\ge4$ the source weight is at least $1-\mu P_{s4}$. Write $U$ and $V$ for the ordinary squared norms of level one of $f$ and $g$. Since $\langle f,K_s f\rangle=0$, the nonconstant part has source form $a-(1-\mu)a^2$. The constant and first-level contributions to the identity are $(1-\tau)ab$ and $(1+\tau r)aqH_t$. Cauchy–Schwarz above level two bounds that contribution by
$$
 e\sqrt{(a[1+(\mu-1)a]-(1+\mu R)U)(b(1-b)-V)}
 \le e\left(\sqrt{a[1+(\mu-1)a]b(1-b)}-\sqrt{(1+\mu R)UV}\right).
$$
Also $aq H_t\le\sqrt{R/r}\sqrt{UV}$. Move the constant and first-level terms in the identity to obtain
$$q(1+\tau r-e\sqrt{(1+\mu R)r/R})H_t
 \ge1+(\tau-1)b-e\sqrt{(1/a+\mu-1)b(1-b)}.$$
Minimizing the right side over $b\in[0,1]$, or applying Cauchy–Schwarz to $2b-1$ and $2\sqrt{b(1-b)}$, yields
$$
 H_t\ge G_t(a_0)=
 \frac{1+\tau-\sqrt{(\tau-1)^2+e^2(1/a_0+\mu-1)}}
 {2q(1+\tau r-e\sqrt{(1+\mu R)r/R})}
$$
whenever $a\ge a_0>0$ and the denominator is positive. The checker verifies positivity where used. It chooses an upper bound on $e$ before applying the argument, so this bound may be substituted throughout.

As in Zhang, set $w_i=a-b_s(\bar i)$ with sum zero. Point projection gives $aH_t=(1-1/n)\sum_i w_i h_i(t)$ since the mean of $Jf$ on sets avoiding $i$ equals $b_s(\bar i)$. Multiply
$$ b_{t+1}(i)-b_t(\bar i)=b_{t+1}-b_t+(t/n)h_i(t)+(1-(t+1)/n)h_i(t+1) $$
by $w_i$ and sum. The differences on the left are nonnegative and sum to $n(b_{t+1}-b_t)$. The weighted right side sums to $a[tH_t+(n-t-1)H_{t+1}]/(n-1)$. Since $w_i\le a-L$, if $a\le a_1$ and $a_1>L$, both rates are positive and $t+1\le h$, then
$$
 b_{t+1}-b_t\ge
 \frac{tG_t(a_0)+(n-t-1)G_{t+1}(a_0)}
 {(n-1)n(1-L/a_1)}. \tag{3}
$$

## One-point shadow test

Use $P=t/m$ to denote $p$ inside (2). Suppose the true old density $z$ is at least $x>0$, the point cap is $H+(z-x)/P$ with $H\ge0$, and the target $B$ satisfies $x<B<2x$. Suppose (2) fails strictly using both endpoints equal to $x$ and target $B$. In particular $K_0>\sigma$. Write $V,\rho,Z$ for the values at these arguments. A sufficient extra condition to deduce that the **new** density is at least $B$ is
$$
mW(2x/B-1)\ \ge\ \frac{2\sigma V}{P}(1/\rho+u). \tag{4}
$$

Indeed, suppose the new density were below $B$. Monotonicity gives $x\le z<B$. Apply (2) at the singleton interval $[z,z]$ with adjusted point cap. Then $\rho_z\ge\rho$, and
$$
V_z=\frac{mu}{P}\frac{(B-z)z}{(1-u)B+uz},
\qquad 0\le V-V_z\le \frac{mu}{P}(z-x).
$$
The numerator $(B-z)z$ decreases and the denominator increases. For the second bound the factor $z/((1-u)B+uz)$ increases and is at most one. Thus $Z_z\le Z+(z-x)/P$. For fixed $c$, increasing a height cap $Z$ by $w\ge0$ increases $\Psi(c,Z)$ by at most $2cw$. To see this, truncate each maximizing entry $a$ down to $Z$, losing at most $2aw$ on its square, and use $\sum a\le c$. Consequently the quadratic cap at $z$ increases by at most $2V(z-x)/(P\rho)$. The linear cap increases by at most $2V(z-x)/P$. The same larger bound therefore applies to their minimum.

The base term $mW(B-z)z/B$ decreases by at least $mW(2x/B-1)(z-x)$. The left correction $\sigma V_z^2/m$ decreases by at most $2\sigma Vu(z-x)/P$. Also $E(z)\ge E(x)$ since $z\le1/2$. By (4) the strict violation persists at $z$, a contradiction. This deduction needs only the stated sufficient condition and imposes no general monotonicity requirement on (2).

## Verifying the finite recurrence for $16\le n<200$

We propagate lower bounds $d\le d_t$ and $b\le b_t$, the latter separately for each interval of possible $b_s$. In the arithmetic below a tick is $2^{-44}$. Start at $t=s$ with $d$ equal to $L$ rounded down. For $n<50$ start with $[d,1]$. Otherwise cut that interval at $.073,.080,.086$, each rounded up to a tick. Initialize each $b$ to its left endpoint.

1. Check $2t<n$ and $D<d$. If $T<d$, the section argument ends the case. Otherwise check $d\le T$. Advance $d$ on $m=n-1$ points with $x=d$, $P=t/m$ and $H=(T-d)/(1-P)$. The bound applies to every deletion, including a minimizer at rank $t+1$.
2. In each surviving interval start the next whole-layer bound at the maximum of the new deletion bound and the old $b$. Include $b$ plus the increment (3) whenever $n\ge50$, $8t\ge3n$, $t<h$ and the upper endpoint of the interval is below one. Use the interval endpoints for $a_0,a_1$ and round the increment down.
3. Discard an interval if the proposed bound exceeds $(t+1)/n$ for $t<h$, or if its sum with the old $b$ exceeds one for $t=h$ (the odd crossing). Otherwise also advance $x=b$ with $m=n$, $P=t/m$ and $H=(b-d)/P$, using the old $d$. Take the maximum with the estimate in step 2, repeat the discard test and pass survivors to the next rank.

An advance proposes $B=x+j\lfloor 2^{30}/m\rfloor$ ticks when $x$ is expressed in ticks. A zero increase is valid by monotonicity. For a positive increase and $n<50$ cover $[x,B]$ by closed subintervals, bisecting at the integer midpoint to depth at most ten. On $[x',y']$ use (2) with starting height $H+(x'-x)/P$. Every leaf must give a strict violation, since any old density above $B$ already suffices. For $n\ge50$ use the singleton test (4). The linear cap alone suffices if it gives a strict violation. A quadratic cap requires positive height and a positive lower bound for $\rho$.

All quantities have lower and upper integer endpoints. Sums use corresponding endpoints, differences use opposite endpoints, products and quotients round down and up after rescaling, and subtraction and division require nonnegative differences and positive denominators. Square roots are bracketed by checking integer squares. Only separated endpoints establish a strict inequality. For the quadratic cap use upper bounds on both mass and height and ordinary quotient and remainder.

The 184 rows in [Finite.lean](OrdinaryDiversity/Finite.lean) are the successive proposed integers $j$, one per advance, deletion first and then the surviving intervals in order. [Replay.lean](OrdinaryDiversity/Replay.lean) checks the above recurrence and requires exact consumption. The checks eliminate every interval in all 184 rows. The odd crossing is needed for $n=19$, and $d>T$ ends $n=23$. The other eliminations use the ordinary layer ceiling. The proposal values carry no mathematical assumptions.

## Polynomial certificates for $n\ge200$

Set $e=1/n$, $p=t/n$, $r=n\bmod 4$, $s_0=s/n=(1-re)/4$, $h_0=h/n\in\{1/2,1/2-e/2\}$. Here $e,r$ are local variables, distinct from the earlier spectral constants. Put
$$
A_i=10^{-4}\big((600,740,810,850,880,900,915)_i
-re\,(0,700,1050,1250,1400,1500,1575)_i\big),\quad 0\le i\le6.
$$
Use six bins $[A_i,A_{i+1}]$ and a seventh $[A_6,1]$. For each pair of arrays in `d`, `b0`, …, `b6`, read the two rows as polynomials $U,V$ in ascending powers. Their function is
$$
F(p,e)=10^{-10}\big(U(8p-3)+200e\,V(8p-3)\big).
$$
Call these functions $d(p,e)$ and $b_i(p,e)$. For $i=0,\ldots,5$ let $(a,b,c)$ be triple $i$ from `rates` divided by $10^6$. With $z=2p-1$ put
$$
Q_i(p)=(p-1/2)(a+bz/2+cz^2/3).
$$
The proof checks the following four groups of assertions.

* **Start.** For every residue $r$, $A_0<L<A_1<\cdots<A_6$, $d(s_0,e)<L$, $b_0(s_0,e)<L$, and $b_i(s_0,e)<A_i$ for $i>0$. Thus at least one bin contains the true $a=b_s$, and the two starting bounds hold in that bin.
* **Advance.** For $197/800\le p\le1/2$ verify $D<d(p,e)<T$ and use (4) and the strict violation of (2) to raise the deletion bound to $d(p+e,e)$. This works for each deletion with $H=(T-d)/(1-P)$. For the whole family check the same advance for $b_i$ up to $p_i$ with $H=\max(0,(b_i-d)/P)$. Here $p_i$ runs through $.425,.430,.435,.440,.445,.450,.500$. The maximum keeps $H\ge0$ even if the whole bound at a particular argument is weaker than the deletion bound. The induction only invokes these checks at actual ranks $s\le t<h$.
* **Growth.** For $i<6$, set $p_* = \lceil np_i\rceil/n\in[p_i,p_i+e]$. From $p_*$ to $h_0$ use (3). On each step check
$$
\frac{pG_t(A_i)+(1-p-e)G_{t+1}(A_i)}
     {(1-e)(1-L/A_{i+1})}
>
\frac{Q_i(p+e)-Q_i(p)}e.
$$
The left side is exactly $n$ times the lower increment in (3). The right side is $a+b(z+e)+c((z+e)^2+e^2/3)$. Here $p\ge.425>3/8$, and the last step used has $t+1=h$. The code checks algebraic inequalities on the larger interval $p_i\le p\le1/2$, without applying the spectral estimate beyond its range.
* **Finish.** For every $p_*\in[p_i,p_i+e]$, the code checks $b_i(p_*,e)+Q_i(h_0)-Q_i(p_*)>h_0$ when $i<6$. For $i=6$ it directly checks $b_6(h_0,e)>h_0$. Thus in every bin the telescoped lower bound contradicts Erdős–Ko–Rado at $h$. There is no odd final crossing in this proof.

### Translation to the certificate

In the polynomial shadow test set $M=m/n$, so $P=p/M$, $u=(p+e)/M$. The helper `poly` returns both $x=F(p,e)$ and $f=(F(p+e,e)-x)/e$. It uses the polynomial extension through $e=0$, by updating a Horner divided difference $v$ to $(8p-3+8e)v+8x$ when updating the old partial value $x$. Now $B=x+ef$, $m(B-x)=Mf$, and the base term is $MWfx/B$. The check of (4) is multiplied by $e$. The quantity `ik` is $\sigma u(1-u)/((m-1)WP^2)$ with $P=p/M$. The positive square root tests $K_0>\sigma$. In the linear-cap branch $Z>0$ for $e>0$ follows from $V>0$. The quadratic branch verifies $Z>0$ separately and checks $jZ^2+(c-jZ)^2$ for one proposed integer $j\ge0$. This expression is an upper bound for $\Psi(c,Z)$ for **any** such integer. Its successive difference in $j$ is $2Z((j+1)Z-c)$, so the floor choice minimizes it. No subdivision at floor changes is needed.

In `growth`, writing $v=t/n$ or $(t+1)/n$, the first quantity under the maximum defining the squared high-level factor is
$$
A_3=\frac{s_0(s_0-e)(s_0-2e)}{(1-s_0)(1-s_0-e)(1-4e)}
\frac{(1-v)(1-v-e)(1-v-2e)}{v(v-e)(v-2e)}.
$$
The ratio of the second quantity to this one is
$$
\frac{(s_0-3e)(1-v-3e)(1-4e)}
{(v-3e)((1-s_0-2e)(1-s_0-3e)-(s_0-2e)(s_0-3e))}.
$$
The code verifies positivity of the denominator and that this ratio is below one. It then computes the squared spectral constant as $((1-4e)/(1-v-2e))^2 A_3$. The other factors simplify by $1+\tau r=(1-2e)/(v-e)$ and $1+\mu R=(1-2e)/(s_0-e)$, with the letters $r,R$ here denoting the odds ratios in (3). Both numerator and denominator of each rate are verified positive.

### Exact affine arithmetic

Each terminal box uses two formal variables $X,Y\in[-1,1]$. An object of class `A` represents $(c+xX+yY+\epsilon)/S$, with $|\epsilon|\le E$ and $S=10^{12}$. Its raw radius is $R=|x|+|y|+E$. The first variable represents the horizontal coordinate and the second represents $1/n$. Using the same variables throughout a box preserves linear cancellations. Each split covers its parent including the midpoint, and converting endpoints to a center and radius rounds outwards.


For a product, after retaining the constant and both linear terms, the raw residual is at most
$$
 (|c_1|E_2+|c_2|E_1+R_1R_2)/S
$$
before rounding. For reciprocals use $1/(c+h)=1/c-h/c^2+h^2/(c^2(c+h))$ with $|h|\le R<c$. For a root let $a=\lfloor\sqrt{Sc}\rfloor$ and bracket $v=\sqrt{S(c+h)}$ by integer roots at both endpoints. The identity $2a(v-a)=Sc-a^2+Sh-(v-a)^2$ bounds the remainder using these brackets. Each retained coefficient costs less than a tick of rounding error. The positive part of an interval crossing zero is enclosed by the interval from zero to its upper endpoint.

### Numerical data and coverage

The following are the integer coefficient pairs $(U,V)$, followed by the six triples for $Q_i$ in order.

```text
d = ([1815102440, 1534171490, 330914960, -26407040, -15939360, -1639840, 3863680, 4298240, 1381120], [12526490, 23742650, 6891240, -592760, 1709440, 1651840, 470400])
b0 = ([2375411246, 2185537147, 339749755, -104683137, -48359469, -31201421, 119537518, 221611805, 104825343], [29298660, 23394045, -5795206, 2020835, 24409973, 44970037, 22471490])
b1 = ([2486314194, 2155623945, 323728008, -95072687, 12148062, 45918169, 29105204, 2498755, -2427287], [21459827, 21610934, 3020169, 4832249, -2005524, -8462537, -4493825])
b2 = ([2551677150, 2150961525, 361876524, -84190189, -159458299, -131607865, 159658716, 266840599, 98149980], [18202984, 20259997, -14591455, -37524417, -1097086, 48758919, 28980056])
b3 = ([2593880448, 2145415296, 275436033, -143365568, 198894582, 238166476, -266991605, -421983170, -133086424], [13023541, 4957935, 4807180, 69329359, 21294732, -116990998, -81829157])
b4 = ([2620117363, 2125857044, 330119911, -14036827, -50933654, -223383059, -4321410, 259417428, 132772376], [12019405, 18303148, 16610180, -7132681, -28173924, 3529867, 14244674])
b5 = ([2641370545, 2137291531, 338648818, -120907139, -68270960, 138873331, 97602294, -180006585, -134199559], [11479945, 19992431, 5374657, -23734358, -9905406, 32185913, 21494790])
b6 = ([2658424521, 2140518815, 322438251, -114374618, -11984078, 33267597, -21093183, -13328134, 13198149], [12176603, 16810342, -4314485, -7811857, 8343634, 3630880, -3576386])
rates = [(2620343, 69430, -11756704), (2349114, 52029, -9379718), (2216761, 40784, -8666204), (2113101, 31417, -8237102), (2062362, 24165, -8052607), (2024028, 18142, -7937553)]
```

The checks range over $0\le e\le1/200$. For the finish check the horizontal variable $z\in[0,1]$ stands for $p_*=p_i+ze$. Test both possible values of $h_0$. The growth tests use all four residues, and the shadow tests use $197/800\le p\le p_i$ for a whole layer and up to $1/2$ for a deletion. In particular $s_0\ge197/800$. At $e=0$ the tests use the continuous formulas for divided differences. The induction itself only uses $e>0$.

[Barrier.lean](OrdinaryDiversity/Barrier.lean) specifies the arithmetic. [Polynomial.lean](OrdinaryDiversity/Polynomial.lean) records the start and finish trees. Its four imports [GrowthTree0](OrdinaryDiversity/GrowthTree0.lean), [GrowthTree1](OrdinaryDiversity/GrowthTree1.lean), [GrowthTree2](OrdinaryDiversity/GrowthTree2.lean) and [GrowthTree3](OrdinaryDiversity/GrowthTree3.lean) record the growth trees by residue, and [ShadowA.lean](OrdinaryDiversity/ShadowA.lean) and [ShadowB.lean](OrdinaryDiversity/ShadowB.lean) record the advance trees. A leaf verifies strict lower bounds on its entire rectangle. A fork splits the horizontal interval when its width exceeds three times the vertical width, and the vertical interval otherwise. The midpoint is rounded down to a tick. Both closed halves must pass. This proves coverage by induction on the tree. The supplied trees pass every test. Thus for every size from 200 onwards some initial interval applies and all applicable intervals give $b_h>h/n$, impossible.

Both ranges contradict the absence of a triple. Descending the triple and applying the opening count proves the bound and both directions of equality.
