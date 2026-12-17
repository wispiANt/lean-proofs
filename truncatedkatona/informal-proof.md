# The threshold for truncated Katona families

Write $a=(n+t)/2$ and $q=\sqrt{n\log n}$, with natural logarithms. Fix $t\ge2$. We prove a win at $\lceil a+q/2\rceil$ and a strict loss at $\lfloor a+cq\rfloor$ for each fixed $0<c<1/2$, in each case for sufficiently large $n$.

For $m=t+2r\le n$ let $S_m$ require at least $(m+t)/2$ points of the first $m$. Two members share at least $t$ such points, even when equal. Write $M=t+2\lfloor(n-t)/2\rfloor$. The question of [Gu and Wu, p. 16](https://arxiv.org/pdf/2611.25346v2#page=16) concerns the first rank at which truncating $S_M$ is optimal among all admissible families. [Ahlswede, Bey, Engel and Khachatrian, Problem 6](https://www.math.uni-bielefeld.de/ahlswede/homepage/public/164.pdf#page=4) ask for the exact range. We determine the leading asymptotic.

## Endpoints

At $k=n$, Katona's theorem gives optimality. When $M=n-1$ the unrestricted family ignores the last point. These two cases match the two extremizers in PaperLib. Thus there is a least winning rank for $n\ge t$. It is at least $b=(M+t)/2=\lfloor a\rfloor$, since a single $t$-set beats the empty construction below $b$. Every rank above $b$ is full in $S_M$, because at most one point lies outside the core. Restricting a competitor to an earlier winning rank and counting the extra ranks proves persistence.

## Strict loss

We develop the smaller-core comparison of Ahlswede and coauthors, Theorem 7. Work in uniform cube probability. Put $P_h(j)=2^{-h}\binom hj$. The modal atom for $h=2r$ or $2r-1$ is $B_r=P_{2r}(r)$. Squaring the recurrence $B_r/B_{r-1}=(2r-1)/(2r)$ and inducting from $r=1$ gives
$$
1/(2\sqrt r)\le B_r\le1/\sqrt{r+1}.
$$
For $h/2\le j<h$ we have
$$
P_h(j)\ge \frac{\exp(-(j-h/2)^2/(h-j))}{2\sqrt h}.
$$
Indeed for $\lceil h/2\rceil\le i<j$, the ratio $P_h(i)/P_h(i+1)$ is $1+(2i+1-h)/(h-i)$. Bound it by $\exp((2i+1-h)/(h-j))$ and telescope the differences of squares. Reflect to handle the other half.

By symmetry, twice the mass of $S_m$ equals one minus the mass of the $t-1$ central ranks between the cutoffs. The modal upper bound therefore gives
$\Pr(S_M)-\Pr(S_m)\le(t-1)/\sqrt m$.
At $k\ge b$ the truncated advantage of $S_m$ equals $\Pr(|A|>k,\ A\notin S_m)$ minus this full-cube difference.

Choose $c<p<1/2$, $\alpha=(1-4p^2)/4$, $\beta=2p^2/(1-3\alpha)<1/2$ and $m=t+2\lfloor\alpha n/2\rfloor$. Eventually $\alpha n\le m\le2\alpha n$. Write $h=n-m$, $d=cq$. Require independent core and outside counts in
$$
[m/2-2\sqrt m,m/2-\sqrt m],\qquad
[h/2+d+3\sqrt m,h/2+d+4\sqrt m].
$$
Their sum exceeds $a+d$ since $\sqrt m>t/2$ eventually. The first count fails the core test. Each interval contains at least $\sqrt m/2$ integers. The reflected exponent cost in the first is at most $16$ once $\sqrt m\ge8$. In the second, eventually $d+4\sqrt m\le pq$ and $h/2-d-4\sqrt m\ge (1-3\alpha)n/2$, so the cost is at most $\beta\log n$. Thus truncation saves at least
$$
\frac{e^{-16}}{16}\sqrt{m/n}\,n^{-\beta}.
$$
This exceeds $(t-1)/\sqrt m$ eventually. Hence the loss is strict.

## The first failing prefix

We adapt Gu and Wu's exchange in Lemmas 2.5–2.6. Choose a maximum family $F$ minimizing the sum of element labels. PaperLib's shifts preserve intersection and cardinality, and preserve each moved set's rank. Consequently replacing a present point by a missing earlier one always gives a member of $F$.

Call a prefix $S$ of size $s$ good when every $A,B\in F$ satisfies
$$
\max(0,|A\cap S|+|B\cap S|-s)+|(A\cap B)\setminus S|\ge t.
$$
This lower bound on intersection shows by maximality that one can rearrange or enlarge the prefix and enlarge the tail, subject to the rank limit. The empty prefix is good. If the entire ground set is good, taking $A=B$ forces $F\subseteq S_M$. Otherwise take the first failure, at the point $b'$ immediately following a good prefix $S$. Write $T$ for the remaining $N=n-s-1$ points.

A failing pair omits $b'$ on both sides. With just one occurrence the bound cannot decrease. With two occurrences failure would require a missing prefix point on one side, and shifting $b'$ there contradicts goodness. For sets omitting $b'$, a common tail point can be shifted to $b'$ on one side. Hence the old bound is at least $t+1$ whenever they share a tail point. The failing pair therefore has disjoint tails and prefix ranks summing to $s+t$.

Let $W_i$ contain the tails of members omitting $b'$ with prefix rank $i$ that have such a partner of rank $j=s+t-i$. For $X\in W_i$ all $i$-prefixes occur. All $(i-1)$-prefixes with $b'$ added over $X$ are absent by goodness against the partner. Add these images over $H\subseteq W_i$, deleting all rank-$j$ blocks over disjoint neighbors of $H$ in $W_j$. Against an old member containing $b'$, the new common point covers the possible loss. Any other conflict requires equality in the old bound and hence a deleted neighbor. Two images lose at most two prefix points and gain $b'$, so a conflict requires $i=j$ and disjoint tails. In that case require $H$ intersecting.

For $i\ne j$ take $H=W_i$ and delete all of $W_j$. With $E_i=\binom si|W_i|$, maximality gives $iE_i\le(s+1-i)E_j<jE_j$ if $W_i$ is nonempty. Reversing gives a contradiction. Thus $2p=s+t$ for the only possible rank $p$. If $N=0$, goodness against a rank-$p$ witness forces every member to have at least $p$ prefix points, as required for $M=s$. Otherwise it suffices to find an intersecting $H\subseteq W=W_p$ with
$$
\frac{|H|}{|W|}>\frac{\binom sp}{\binom sp+\binom s{p-1}}
=\frac12-\frac{t-1}{2(s+1)}.
$$
Indeed delete the blocks over $W\setminus H$ and add the images over $H$.

## Disjointness matching

Set $k=\lceil a+q/2\rceil$, $d=q/2$ and $L=k-p\ge N/2+d$. Each $X\in W$ has a disjoint partner. For every disjoint pair $X,Y\in W$, the interval $X\subseteq Z\subseteq T\setminus Y$ belongs to $W$ through rank $L$ by enlargement with the same partner. Above $L$, the complement belongs to $W$ by the reversed pair. The union of all intervals thus has size at most $2|W|$. Outside $D=\{X\in W: |X|+L<N\}$ the tails occur in complete complementary pairs, by applying this rule to a partner and $X$.

On two copies of $D$ join disjoint sets. While Hall fails on the current family, take a subfamily $A$ with smaller neighborhood $B$. Save $A\setminus B$ and discard $B\setminus A$, removing both. All neighbors of a saved set lie in the discarded part by symmetry. The saved union is intersecting, meets all remaining sets, and has size at least $(|D|-|R|)/2$ at termination. The residual $R$ has a permutation pairing disjoint sets.

For nonempty $R$, put $m=|R|$ and $\delta=N/2-\sum_{X\in R}|X|/m>d$. A point-star in $R$ contains at least $m(1/2-\delta/N)$ sets by averaging. Adjoin it to the saved sets, then maximize this intersecting family inside $W$. It takes one of each complete pair. If both nonempty sides were absent, disjoint witnesses against them would contradict intersection. The full side of an empty/full pair can always be taken. Thus
$$
|H|\ge |W|/2-m\delta/N.
$$
For empty $R$ omit the star and use zero deficit.

## Entropy on the cube

We prove the case of [Samson's cube estimate](https://arxiv.org/pdf/2003.05179v6#page=17) needed here, motivated by Theorem 2.5 and equations (4), (28). Let $B$ be the union of intervals from **all** disjoint pairs of $R$. We show $\log |B|\ge\log m+2\delta^2/N$.

Take positive weights $a_x$ on the whole cube. Put $r_x=a_x\sum_{y\cap x=\varnothing}a_y$, $Z=\sum r_x$ and $\Phi=Z-2\sum_{x\in R}\log a_x$. The permutation and $\log u\le u-1$ bound $\Phi$ below. For multipliers $b_x>0$, symmetry and $2b_xb_y\le b_x^2+b_y^2$ give $Z(ba)\le\sum b_x^2r_x$. Near the infimum with gap $\varepsilon$, changing only coordinate $x$ by a factor $v$ yields
$$
(1-v^2)r_x+2\,1_R(x)\log v\le\varepsilon.
$$
Outside $R$ use $v=1/2$. Inside use $v=1/\sqrt{r_x}$ and $\log\sqrt{r_x}\le\sqrt{r_x}-1$ to get $(\sqrt{r_x}-1)^2\le\varepsilon$. Thus along a minimizing sequence $r\to1_R$.

For $0\le u\le1$ put
$$
f(z)=\sum_{x\subseteq z}a_xu^{|z|-|x|},\quad
g(z)=f_{1-u}(T\setminus z),\quad P(z)=f(z)g(z),
$$
where $f_v$ denotes the first sum at time $v$. Both factors stay positive. Let $A$ sum over immediate predecessors, $A^*$ over successors. Counting added points gives $f'=Af$, $g'=-A^*g$. The edge sums are adjoint. Thus $P$ has constant total $Z$ and the rank moment has constant derivative $\sum_z g(z)Af(z)$, since its derivative in turn cancels by adjointness. The endpoints are $r$ and its reflection, so this flux is $D=\sum_z(N-2|z|)r_z$.

For $F=\sum gf\log f$, differentiation gives
$$
F'=\sum_{w\prec z}g(z)f(w)(1+\log f(z)-\log f(w)).
$$
In $F''$, after taking out $g(z)$, the square $(Af(z))^2/f(z)$ combines with two-step paths. For distinct ordered $i,j\in z$ put $w=z\setminus\{i\}$, $w'=z\setminus\{j\}$, $v=w\cap w'$. Swap $i,j$ in one logarithmic sum. Each off-diagonal contribution becomes
$$
f(v)(s-1-\log s)\ge0,\qquad s=\frac{f(w)f(w')}{f(v)f(z)}.
$$
On the diagonal use $f(w)^2/f(z)\ge2cf(w)-c^2f(z)$. Reflecting for the other factor gives, for $H=\sum P\log P$,
$$
H''\ge4cD-c^2NZ.
$$
Indeed every vertex has $N$ incident edges. Use $c=2D/(NZ)$ and midpoint convexity after subtracting $2D^2u^2/(NZ)$. Since endpoints have equal entropy,
$H(1/2)\le H(0)-D^2/(2NZ)$.

In the scaling limit $H(0)\to0$, $Z\to m$, $D\to2m\delta$. Outside $B$ either $z$ or its complement contains no member of $R$. The midpoint mass at $z$ is at most $\sum_{x\subseteq z}r_x$, and the same holds with $z$ complemented. Thus it vanishes there, as does its entropy contribution by continuity. On $B$ use the tangent bound $x\log x\ge (1+\log h)x-h$ at $h=m/|B|$. The resulting lower limit is at least $m\log(m/|B|)$, proving the claim.

## The uniform gain and the limit

Since $|B|\le2|W|$, we have $m\le2|W|\exp(-2\delta^2/N)$. For $2d^2\ge n$,
$$
(s+1)\frac{m\delta}{N|W|}
\le (n-N)\frac{2\delta}{N}e^{-2\delta^2/N}
\le \frac{n e^{-2d^2/n}}{e d}.
$$
Indeed $\exp(2(\delta^2-d^2)/N)\ge1+2(\delta^2-d^2)/N\ge\delta/d$. Now set $x=2d^2/n$, $y=(n-N)/N$ and use $xy\le e^{xy-1}$. At $d=q/2$ the last bound equals $2/(e\sqrt{\log n})$, strictly below $(t-1)/2$ eventually. This produces the forbidden gain and proves the upper win.

The grid ranks lie in range eventually because $q=o(n)$. By persistence, strict loss gives $k^*>a+cq$, while the win gives $k^*<a+q/2+1$. Letting $c$ approach $1/2$ from below proves the limit.
