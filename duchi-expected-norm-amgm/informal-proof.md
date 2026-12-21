# Expected norms of ordered products

## Sampling and the short PSD inequalities

Fix $n>0$, $0\le m\le n$ and self-adjoint positive semidefinite operators on a finite-dimensional real inner product space. A word has score equal to the operator norm of its product in written order. Denote its uniform mean over all words by $W$ and over ordered distinct labels by $D$. Repeated operators at different labels are allowed.

The recursion `iid` sums over a head label and then the remaining positions. Splitting a function at its initial value proves by induction that it sums over all $n^m$ functions (`allWords`). For a fixed distinct word, each injection of the $m$ positions into the $n$ labels is realized by $(n-m)!$ permutations of the labels. This explains the uniform sampling convention. The multiplicity also follows by applying the double-sum identity below to the indicator of one injection.

In [Sampling.lean](Duchi/Sampling.lean), `distinctWords` proves the identity by summing in two orders. Let $f$ be any real-valued function on words, for example the score, and $S$ the sum of $f$ over all $n!$ relabellings of a fixed distinct word. Every injective word $w$ has the same shuffle sum $S$, since a permutation carries the fixed word to $w$ and composition reindexes the permutations. Summing over the $(n)_m=n!/(n-m)!$ injections and then reversing the order gives

$$
(n)_m S=\sum_w\sum_\sigma f(\sigma\circ w)
=\sum_\sigma\sum_w f(\sigma\circ w)=n!\sum_w f(w).
$$

For each fixed permutation $\sigma$, the map $w\mapsto\sigma\circ w$ is a bijection on injections. Dividing gives $S/n!=\sum_w f(w)/(n)_m$. For the product norm score this is $D$.

More generally each equality pattern with $j$ letters occurs $(n)_j$ times. We name letters in order of appearance and average them over distinct labels. This gives the counts of [Counts.lean](Duchi/Counts.lean). In the recursion, swapping two unused labels pairs their fresh branches.

Empty products and single draws give equality. For two draws,
$2\|AB\|\le\|A\|^2+\|B\|^2=\|A^2\|+\|B^2\|$.
Thus the mean on repeated labels dominates the distinct mean.

For three draws write $L=\|ABC\|$. If $L>0$, choose unit singular vectors $x,y$ with $ABCy=Lx$ and $CBAx=Ly$. For $T=ABC$ take a unit $y$ maximizing $\|Ty\|$ and normalize $Ty$ to get $x$. Expanding $\|T^*x-Ly\|^2$ gives at most $L^2-2L^2+L^2=0$, proving the adjoint relation. Applying $A^2B$ to $Cy$ and $C^2B$ to $Ax$ gives

$$
\|A^2B\|\|Cy\|\ge L\|Ax\|,\qquad
\|C^2B\|\|Ax\|\ge L\|Cy\|.
$$

Both vector norms are positive. Multiplication and AM–GM give $2L\le\|A^2B\|+\|C^2B\|$. Positivity of $B$ on $Ax-Cy$ gives $2L\le\|ABA\|+\|CBC\|$. Finally $3L\le\|A^3\|+\|B^3\|+\|C^3\|$ by submultiplicativity, scalar AM–GM and the cube identity. For self-adjoint $A$ the C*-identity applied to $A$ and $A^2$ gives $\|A^4\|=\|A^2\|^2=\|A\|^4$. Submultiplicativity bounds $\|A^3\|$ above by $\|A\|^3$ and $\|A^4\|$ above by $\|A^3\|\|A\|$. Cancel for $A\ne0$. The zero case is immediate. All three inequalities also hold for $L=0$. Average over distinct triples. By relabelling and reversal (taking adjoints), the means for aab and abb sum to at least $2D$, while aba and aaa each have mean at least $D$. Combining these bounds with the distinct pattern gives `three_draws` in [Short.lean](Duchi/Short.lean). The theorem `psd_short` in [Results.lean](Duchi/Results.lean) combines the cases of zero through three draws.

## Four draws and the cost of repetitions

Use $n\ge4$, $a=1/(n-2)$ and $c=1/((n-1)(n-2))$. Write $P,R,J$ for the sums of pattern means with two, three and one different labels respectively. We use this order within the two lists throughout.

```text
P   aaab  aaba  aabb  abaa  abab  abba  abbb
R   aabc  abac  abbc  abca  abcb  abcc
```

Counting gives

$$
\frac{n^4 W}{(n)_3}=(n-3)D+R+aP+cJ. \tag{1}
$$

For orthogonal projections set $H(g)=3g+3g^2+g^3$. For distinct labels carrying $A,B,C$ define

$$
Q(A,B,C)=3\|ABC\|+\|ABCA\|+2\|BABC\|+aH(\|AB\|)+c\|A\|.
$$

Then $\mathbb E Q=R+aP+cJ$. Indeed idempotence collapses adjacent repeats. The pair scores with one, two and three switches are $\|AB\|,\|AB\|^2,\|AB\|^3$, with multiplicities $3,3,1$. The last two identities follow from $ABA=(AB)(AB)^*$ and $ABAB=(AB)(AB)^*(AB)$. Indeed the squared norm of $ABAB$ is the norm of $(ABA)^3$, so the cube identity applies. For triples, `abac` and `abcb` both give the mean of $\|BABC\|$ by reversal and relabelling.

### Pairing the two orientations

Take a fourth projection $E$, put $L=\|ABCE\|>0$, and choose unit vectors with $ABCEy=Lx$, $ECBAx=Ly$. Then $Ax=x$, $Ey=y$. Put $g=\|Bx\|$, $h=\|Cy\|$, $v=L/(gh)$. Since $L=\langle Bx,Cy\rangle$, all three numbers lie in $(0,1]$ and $\|CBx\|\ge gv$. Also $\|ABC\|\ge\|CBAx\|\ge gv$ and $\|AB\|\ge g$.

Write $p=Bx$, $u=\|Cp\|/g\ge v$. Orthogonality gives $x-p\perp p$, $\|x-p\|=\sqrt{1-g^2}$ and $\|Cp-u^2p\|=gu\sqrt{1-u^2}$. Testing $ABCA$ on $x$ and using Cauchy–Schwarz gives

$$
\|ABCA\|\ge\langle Cp,x\rangle
\ge gu(gu-\sqrt{1-u^2}\sqrt{1-g^2}).
$$

Taking the positive part makes the last expression increasing in $u$, so it bounds from above
$\ell(g,v)=[(gv)^2-gv\sqrt{1-v^2}\sqrt{1-g^2}]_+$, where $[b]_+=\max(0,b)$.
Further, $BABC(Cy)=LBx$, hence $\|BABC\|\ge Lg/h$. Reversal gives $\|CECB\|\ge Lh/g$. Their sum is at least $2L$.

Define $S(g,v)=3gv+\ell(g,v)+aH(g)+c$. Since $\|A\|=\|E\|=1$, the preceding bounds show that

$$
S(g,v)+S(h,v)\ge 2Kghv \tag{2}
$$

implies $Q(A,B,C)+Q(E,C,B)\ge2(K+2)L$. The latter holds trivially for $L=0$. Average over distinct quadruples and use (1) to obtain

$$
W\ge\frac{(n)_3}{n^4}(n-1+K)D. \tag{3}
$$

This is the reduction in [Operators.lean](Duchi/Operators.lean) and [Four.lean](Duchi/Four.lean).

### Four through seven labels

Here $a\ge1/5$ and $c\ge1/30$. We claim

$$
gv\sqrt{1-v^2}\sqrt{1-g^2}\le3gv(1-g)+\tfrac{13}{30}g^2(1-v).
$$

For $g\le4/5$, square to get $\sqrt{1-g^2}\le3(1-g)$. Otherwise the product of radicals is at most $2\sqrt{(1-v)(1-g)}$, and AM–GM on the right suffices since $v\le13g/10$. Now $H(g)-7g^2=g(1-g)(3-g)\ge0$. Substitution gives $S(g,v)\ge(4+7a+c)g^2v$ because the remaining lower bound is $g^2(1-v)(7a+c-v-13/30)\ge0$. Adding the two orientations proves (2) with $K=4+7a+c$. Then $(n)_3(n-1+K)=n^4$, proving the positive four-draw cases.

## Building real witnesses

For unit vectors $u_i$ in the plane and weights $0\le w_i\le1$, take $T_i=w_i u_i u_i^\top$. Use the permutation construction of De Sa (2020, Section 2.3) in [Blocks.lean](Duchi/Blocks.lean),

$$
A_i=\bigoplus_{\sigma\in S_n}T_{\sigma(i)}.
$$

These PSD contractions act in dimension $2n!$. Binary weights give orthogonal projections. Permuting blocks linearly identifies the ranges, so the ranks agree. A block diagonal operator has norm equal to the largest block norm by summing squared vector norms and testing one block. Multiplying rank-one factors thus gives the score of any nonempty word as the maximum, over assignments of different letters to different slots, of

$$
q(i_1,\ldots,i_m)=\prod_{j=1}^m w_{i_j}
\prod_{j=1}^{m-1}|\langle u_{i_j},u_{i_{j+1}}\rangle|. \tag{4}
$$

Every assignment extends to a permutation. Consequently each pattern has a single score. For four draws use four active slots numbered 0 through 3 and pad with zero weights. Assignments touching padding score zero.

### Strict four-draw examples

Set $u(x)=(1-x^2,2x)/(1+x^2)$, so the dot product for $x,y$ is $1-2(x-y)^2/((1+x^2)(1+y^2))$. Use the following two lists.

| Family | $1000x$ in slot order | Weights |
|---|---|---|
| Projections | $-5,-3,3,5$ | $1,1,1,1$ |
| PSD | $-2,-1,1,2$ | $1,99999/100000,99999/100000,1$ |

In the next table an entry $b$ represents $1-b/10^7$. The lists give upper bounds by pattern in the order of (1), and the last column gives a lower bound $d$ for $D$.

| Family | Pair entries | Triple entries | Distinct |
|---|---|---|---|
| Projections | 79,159,79,159,239,159,79 | 799,879,799,2079,879,799 | 880 |
| PSD | 119,139,219,139,259,239,119 | 299,419,399,479,419,299 | 320 |

For clarity, here is a reproducible finite calculation of the bounds in [Rational.lean](Duchi/Rational.lean). Use exact fractions and the dot product above in (4).

```text
for each family:
    for each listed pattern with entry and j different letters:
        for each ordered j-tuple of distinct slots from 0,1,2,3:
            replace each letter by its corresponding slot
            check 10^7 q(word) <= 10^7 - entry
    check 10^7 q(0,1,2,3) >= 10^7 d
```

Let $P_*,R_*$ sum the respective upper bounds. Since $J\le1$, (1) gives $W<D$ if

$$
(6n^2-11n+6)d-(n-1)(n-2)R_*-(n-1)P_*-1>0.
$$

Indeed the coefficient of $D$ after moving the distinct term to the other side and dividing by $n$ is $6n^2-11n+6>0$. Multiplying the displayed difference by $10^7$ gives $954z^2+7195z+2739$ for projections with $z=n-8$, and $394z^2+1751z+380$ for PSD with $z=n-5$. The projection polynomial is positive for $n\ge8$ and the PSD polynomial for $n\ge5$.

## Five or more draws

Take $k=m-1\ge4$ edges and $n\ge k+1$. Assign different letters to distinct integer slots in $\{0,\ldots,n-1\}$. Charge each edge between slots $i,j$ the energy $\min(9,(i-j)^2)$. Let $e$ be the minimum total charge over assignments. Every change of letter costs at least one unit. We show that **the independent mean energy exceeds $k$**.

For a five-letter word the following table groups the 52 patterns by their number of letters.

| Different letters $j$ | 1 | 2 | 3 | 4 | 5 |
|---|---:|---:|---:|---:|---:|
| Patterns | 1 | 15 | 25 | 10 | 1 |
| Sum of lower bounds | 0 | 32 | 97 | 51 | 4 |

[Five.lean](Duchi/Five.lean) proves a lower bound for each pattern with arbitrary distinct integer positions. For each of the four jumps, [jump_cases](Duchi/Energy.lean) gives cost zero with equal endpoints, one at distance at most one, four at distance at most two, or nine. In each combination, integer linear arithmetic uses these distance constraints and distinctness to rule out a smaller total. The last row sums the resulting bounds by number of letters.

Each pattern on $j$ letters has $(n)_j$ labellings. Weighting the last row by these counts and expanding shows that the five-letter energy sum is at least

$4n^5+nB(n)$, where

$$
B(n)=11(n-5)^3+96(n-5)^2+237(n-5)+112.
$$

For $0\le r\le3$ and $n\ge5+r$, we have $B(n)>rn^3$. Check $n=5,6$ directly. For $n\ge7$ the difference $B(n)-3n^3$ equals $8z^3+99z^2+312z+29$ with $z=n-7$.

Split the $k$ edges into groups of four and $r$ leftover edges. Adjacent groups share an endpoint. The full minimum is at least the sum of the separate minima since every assignment restricts to each group. Earlier full windows use the estimate with zero remainder, giving mean greater than four. The final full window gives more than $4+r/n$. Each leftover edge contributes at least the indicator of distinct endpoints, of mean $1-1/n$. Adding pays the entire deficit and gives $\mathbb E e>k$ ([Windows.lean](Duchi/Windows.lean)).

Now use (4) with all weights one and $u_i=u(\delta i)$ for small $\delta>0$ with $\delta n<1/2$. Put $b=(1+(\delta n)^2)^2$. Each dot product is nonnegative and at most $1-2\delta^2 j/b$ for edge charge $j$. Since $1-x\le1/(1+x)$ for $x\ge0$, multiplication for an assignment of total charge $J'$ gives

$$
q\le\frac{b}{b+2\delta^2 J'}
\le 1-\frac{2\delta^2 e}{b+2\delta^2(9k)}.
$$

This holds also for the maximum. Consecutive slots give $D\ge1-2\delta^2 k$ by induction. Prepend an edge of absolute overlap $u$ to a tail of $j$ edges with product $P$. We have $0\le u\le1$ and $u\ge1-2\delta^2$. Thus $uP\ge u(1-2\delta^2j)\ge1-2\delta^2(j+1)$. By continuity at zero choose $\delta$ so that $\mathbb E e>k(b+18\delta^2 k)$. Averaging the upper bound gives $W<D$ ([Long.lean](Duchi/Long.lean)). These projections are PSD contractions. Together with the four-slot examples and the positive cases this proves `proj_negative`, `psd_negative` and the classification for $0<n$ and $m\le n$. The universal projection inequality holds exactly for $m\le3$ or for $m=4$ with $n\le7$.

## Sharp four-draw coefficient for $n\ge96$

Return to (2) and define

$$
B(t)=3/t-3,\quad U(t)=a(3/t+3+t)+c/t^2,\quad
F(s)=B(\sqrt{1-s^2})+U(\sqrt{1-s^2})/s.
$$

We will prove (2) with $K=3+M$ where $M$ is the minimum of $F$ on $0<s\le1/\sqrt2$.

### From two orientations to one scalar bound

Set $t=\sqrt{gh}$ and $x=\sqrt{1-t^2}$. AM–GM applied separately to each power gives $g+h\ge2t$ and $H(g)+H(h)\ge2H(t)$. The key estimate is

$$
\ell(g,v)+\ell(h,v)\ge2t^2v[v-x]_+.
$$

For $v\le x$ this is immediate. Otherwise put $w=\sqrt{1-v^2}$, $y=\sqrt{1-g^2}$ and $z=\sqrt{1-h^2}$. Then $2w^2\le g^2+h^2$ and $y^2+z^2\le2x^2$. Cauchy–Schwarz gives $w(gy+hz)\le(g^2+h^2)x$. Dropping the positive parts on the left gives a lower bound $(g^2+h^2)v(v-x)$, as required. Dividing the resulting bound on $S(g,v)+S(h,v)$ by $2t^2v$ reduces the task to

$$
B(t)+[v-x]_++U(t)/v\ge M. \tag{5}
$$

### Minimum and the shift estimate

Here $0<a\le1/94$ and $0<c\le a/95$. For $0<t\le1$ we have $U(t)\ge7a$ since $3/t+t\ge4$. The following upper bounds follow by replacing $1/t$ by its endpoint bound and $t$ by 1 in the positive linear term.

$$
t\ge2/3\implies U(t)\le17a/2+3c<39/400,\qquad
t\ge19/20\implies U(t)\le(60/19+4)a+2c<(7/25)^2.
$$

At $s=7/25$ we have $t=24/25$ and $F(s)<1$. For $s<a$ we have $F(s)\ge7a/s>7$. Thus continuity on $[a,1/\sqrt2]$ gives an attained global minimum $M<1$.

If $t^2\le1/2$, then $B(t)\ge1$. Otherwise $x<1/\sqrt2$. When $U(t)\le x^2$, we have $x>0$ and the left side of (5) is at least $F(x)$. Indeed for $v\le x$ the reciprocal term suffices, and for $v>x$ the surplus is $(v-x)(1-U(t)/(vx))\ge0$.

It remains to handle $x<z=\sqrt{U(t)}$. Since $t>2/3$, the coarse bound gives $x^2<39/400$, hence $t>19/20$. The finer bound gives $z\le7/25$. Put $r=\sqrt{1-z^2}$, so $24/25\le r\le t$. Then

$$
t-r=(z-x)\frac{z+x}{t+r}\le\frac7{24}(z-x).
$$

Consequently $B(r)-B(t)=3(t-r)/(rt)\le19(z-x)/20$ and $1/r^2-1/t^2=(z^2-x^2)/(rt)^2\le z-x$. Using $c\le a/20$ and $r\le t$ gives $U(r)-U(t)\le a(z-x)$. Also $7a\le z^2$ implies $a\le z/25$. Therefore

$$
M\le F(z)\le B(t)+\tfrac{19}{20}(z-x)+z+\tfrac1{25}(z-x)
\le B(t)+2z-x.
$$

The left side of (5) dominates this last expression by $v+z^2/v\ge2z$. This proves (5), including $x=0$, and (3) now gives $W\ge (n)_3(n+2+M)D/n^4$. See [Reduction.lean](Duchi/Reduction.lean) and [Minimum.lean](Duchi/Minimum.lean).

### Equality

Choose a minimizing $s$, put $t=\sqrt{1-s^2}\ge s$, and use four active unit-weight slots in (4) with vectors

$$
(1,0),\quad(t,s),\quad(0,1),\quad(-s,t).
$$

Absolute overlaps around this cycle are $t,s,t,s$ and opposite slots are orthogonal. The [cycle certificate](Duchi/Cycle.lean) bounds the repeated-label patterns from above. The largest pair overlap is $t$, so $P\le H(t)$ and $J\le1$. A nonzero path on three different slots uses both edge weights. The three patterns with adjacent repeats contribute at most $ts$ each, the two with an immediate return at most $t^2s$ each, and the triangle contributes zero. Thus $R\le3ts+2t^2s$. The four slots in displayed order give $d=t^2s>0$. By permutation invariance, `meanLower` in [Templates.lean](Duchi/Templates.lean) gives $D\ge d$.

Apply `estimate` from the same file to (1), keeping the actual distinct-word mean $D$ in the first term. By `cycleCost` in [Optimum.lean](Duchi/Optimum.lean) and $F(s)=M$,

$$
\frac{n^4 W}{(n)_3}
\le (n-3)D+3ts+2t^2s+aH(t)+c
=(n-3)D+(5+M)d
\le (n+2+M)D.
$$

The last inequality uses $5+M\ge0$, since $5+M=2+3/t+U(t)/s$ and $U(t)\ge7a>0$ by the earlier lower bound. The universal bound `sharp_lower` applied to this same family gives the reverse inequality. Hence equality holds for this equal-rank family with $D>0$, proving `sharp_attained` and completing `sharp_optimum`.

## Complex spaces

On real endomorphisms the star is the adjoint, so self-adjointness and idempotence are exactly `IsStarProjection` (`projection_iff`). A finite-dimensional complex space becomes a finite-dimensional real space with inner product the real part of the complex one. Restriction of scalars preserves products, identity and the operator norm because the unit ball and the action are unchanged. Self-adjoint maps remain self-adjoint, nonnegative real quadratic forms remain nonnegative, and projections remain projections. Thus each word has the same score over both fields. Applying the real inequalities to their averages gives `complex_positive`, `complex_psd_short` and `complex_sharp_lower`.
