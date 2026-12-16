# Four disjoint members on $4k+1$ points

Take $k\ge1$ and $n=4k+1$. The four members must be distinct. We show that every admissible family of size at least
$$
 B_k=\sum_{j=k+1}^n\binom nj+\binom nk-\binom{n-2}k+\binom{n-2}{k-3}
$$
is one of the families below. A negative lower index contributes zero.

## 1. Construction and reduction

Give two points weight two and all others weight one. Take all sets of weight at least $k+1$. Four disjoint members would require weight $4k+4$, one more than the total. The three contributions to $B_k$ are all sets of size above $k$, the $k$-sets meeting the marked pair and the $(k-1)$-sets containing it. See **Construction**.

On five points with nonempty members, at most three singletons occur. With at most two we get at most $26+2=28$, with equality precisely in the construction. With three we must omit their complementary pair and this suffices, since four disjoint nonempty sets need at least three singletons. This gives the other equality type. If the empty set occurs, there are at most two singletons. With two, on the remaining three points we must omit their triple and every pair. With one, each complementary pairing on the remaining four points loses a pair. With none we have at most 27 sets. This settles **One**.

For $k\ge2$ first exclude the empty set. Closing upwards preserves admissibility by choosing a nonempty witness inside each of four disjoint sets. Shift an eligible $j$-only set to its $i$-only mate for $i<j$ if that mate is absent. In a new matching undo the move, exchanging the opposite label into any other member using $j$. Its mate was present since that member stayed. Thus shifts preserve admissibility. On the sections using exactly one label the shift takes union and intersection, so upward closure persists. Layer sizes stay fixed and the sum of labels decreases at every nontrivial shift. We work with the resulting shifted up-set. Section 9 removes these reductions.

## 2. The two small certificates

**Nine points.** Here $B_2=481$. With a singleton at $x$, each present edge off $x$ leaves six points with ten complementary triple pairs. Each pair loses at least one triple. Each absent triple off $x$ is disjoint from at most ten such edges. Thus the 28 possible edges off $x$ cost at least 28 omissions among edges and triples. At least six singletons are absent, giving at most 478 members (**TwoSingleton**).

Without singletons there are already ten omissions. Index points from zero in the following finite tests. If any edge avoids $0,1$, then $23$ is present by shifting. Test edges $15,06,24,16,25,47$ in that order, stopping at the first negative answer or at the end. In the case of a first negative answer at $47$, test $36$ and $07$ in all four ways. These ten leaves in **TwoEdges** can be checked by the following enumeration.

1. Close positive edges downwards and negative edges upwards in coordinate order on increasing pairs.
2. Enumerate unordered triples of pairwise disjoint positive edges. Mark their complementary triples absent.
3. Count distinct negative edges and marked triples together. At every leaf there are at least 22. Thus at least 32 of the 512 sets are absent.

Consequently all edges meet the first two points, and containment in the construction forces equality.

**Thirteen points.** Write $s_i$ for the layer sizes and $d_i$ for omissions. Section 3 below gives $a+c/2\le1/2+b+3D$ also at $k=3$, by averaging the two bounds on $a$ and $a+c$ involving $t$. Hence
$$
 30s_3+55s_2\le4290+12d_4+20d_5,\qquad
 122+d_4+d_5\le s_1+s_2+s_3.
$$
A singleton leaves twelve points. Each partition into three four-sets loses a block, costing at least $\binom{12}4/3=165$ omissions. This contradicts $18d_4+25s_2+10d_5\le630+30s_1$ even at $s_1=13$. Thus $s_1=0$, $d_4\le35$ and the inequality is strict for $d_4$ if a pair occurs.

In that case every triple meets every pair, since a disjoint pair and triple leave eight points with 35 complementary four-set pairs. There is at least one triple since $s_2\le78$, so $s_2\le78-45=33$. Two distinct pairs would allow at most $286-2\binom{11}3+\binom{10}3=76$ triples. This falls short of 122 even with the pairs. The unique pair therefore gives the two marks by containment (**Three**, **ThreeCap**).

With no pairs we need $s_3\ge122+d_4$. The following recursion specifies the entire verification in **TripleData** and **TripleTree**. Start with an empty list of known positives and a list of all 286 increasing triples. For each triple $(a,b,c)$ of labels from 0 to 12, form $169a+13b+c$. These numbers increase strictly between consecutive entries. Equal sets have the same increasing enumeration and hence the same number, so the entries are distinct. There are $\binom{13}3=286$ possible sets, proving completeness. At a test of $X$, on the positive branch add $X$ to the known positives. On the negative branch delete from the possible list all triples coordinatewise above or equal to $X$. At each of the 52 leaves form the down-set of the positives and count distinct four-sets complementary to three mutually disjoint triples in that down-set. If this count is $w$, the test requires $w>35$ or fewer than $122+w$ possible triples. Each witness forces a different missing four-set after deduplication. The stored leaves supply just enough witnesses and verify each comparison, disjointness and distinctness. For an independent enumeration, the branch tests in preorder are given below. A dot denotes a leaf. Read the positive subtree before the negative subtree.

```text
1,4,8 0,4,9 0,5,8 2,3,4 1,5,6 0,1,10 3,7,11 . 2,6,10 4,7,9 . 1,8,11 . 3,5,11 . 3,5,8
0,3,11 . . 0,5,11 . . 3,5,9 0,6,8 0,3,10 1,5,11 . 0,6,9 4,7,9 . 0,4,10 0,1,11 0,3,11
1,6,7 0,7,10 . . . . . . . . . 0,3,10 0,6,7 1,7,11 2,4,7 3,4,7 . . . 2,4,5 2,3,7 2,4,6
1,5,7 1,2,9 0,6,8 0,5,9 1,3,9 0,4,10 3,6,8 0,4,11 0,8,10 . . . 0,3,11 1,4,9 2,4,7 0,8,11
2,5,9 . . 1,3,10 2,5,7 1,6,9 2,4,11 . . . . . . . . . . . . . . . . . . . . . . . . .
```

## 3. Densities and partitions

All averages are uniform on the stated layer or ordered partition. Write $E$ for expectation. Assume $k\ge4$ except that the partition count applies at rank three as well.

Write $G$ for the k-layer indicator, $\mathcal C$ for the $k-1$ layer, and $\mathcal B$ for the missing $k+1$ sets. Use uniform layer densities a, c, b respectively, with D the density missing on layer $k+2$. Put
$$
 A=\frac{7k+1}{4n},\quad C_*=\frac{(k-1)(k-2)}{4kn},\quad
 \alpha=\frac{k}{3k+2},\quad
 \beta=\frac{3k+1}{k+1}-\frac{3\alpha(k-1)}{2k+4},\quad
 \xi=\frac{3k(3k+1)}{(k+1)(k+2)}.
$$
The target densities are $A,C_*$. Any present $k-2$ set forces a missing block in every partition of its complement into three $k+1$ sets. Hence its density is ≤3b and so are all earlier densities by upward closure. The sum of binomial coefficients through $k-2$, divided by ${n\choose k-1}$, is at most $(k-1)/(2k+4)$ by the geometric series with ratio $(k-1)/(3k+3)$. Thus
$$
 a+\alpha c\ge A+\alpha C_*+\beta b+\xi D. \tag{1}
$$

Sample four ordered disjoint k-sets $X_i$ and a spare point s uniformly. Write N for the number of present blocks, $p_j=\Pr(N=j)$,
$t=\Pr(G(X_1)G(X_2)G(X_3)=1)=p_3/4$ and $q=E G(X_1)G(X_2)$. Since N≤3,
$$
 4a\le2+4t,\qquad 6q=4a-1+p_0+4t,\qquad p_1/4=1/2-a+t-p_0/2.
$$
The triple forces $X_4+s\in\mathcal B$, so $t\le b$.

Let $e=\Pr(Y\in\mathcal C,G(X_2)=1)$ where Y is $X_1$ with one uniformly chosen point u removed. Then
$$
 e\le\tfrac23(b-t)+2D,\qquad c\le p_1/4+3e. \tag{2}
$$
For the first bound both $X_1,X_2$ are present on the event defining e. When $N=3$ the remaining unoccupied $k+2$ points after using Y, $X_2$ and the third present block form a missing set. The two choices of third block cost ≤2D. When $N=2$, either $X_3+s$ or $X_4+u$ is missing. In the second event swap u and s, preserving $X_1$'s success because Y is present. This is a uniform involution of the sample including the removed point. Each event therefore costs at most $\Pr(N=2,G(X_1)=G(X_2)=1,X_3+s\in\mathcal B)$ after symmetry. Given that $X_3+s$ is missing, $X_3$ is missing. The three other positions are exchangeable and the case where all three succeed has unconditional probability t. Thus each cost is ≤$(b-t)/3$. The second inequality in (2) follows by testing whether any other block is present.

At three successes we may also charge the two possible additional successes directly at cost $2t$ in place of $2D$. Thus
$$
 a\le1/2+t,\qquad a+c\le1/2+2b-t+6\min(D,t)\le1/2+2b+5D.
$$
This second estimate matters at small ranks. With a bound $hb$ on the density at $k-2$, use
$$
 \beta_h=\frac{3k+1}{k+1}-h\alpha\frac{k-1}{2k+4},\qquad
 b_h=\frac{1/2-A-\alpha C_*}{\beta_h-1}
$$
in (1), initially with $h=3$. In the upper bound on $a+\alpha c$ use $a\le1/2+t$ and then $t\le b$, keeping the term $-t+6D$. For the bound on $c$ use the last estimate above with $\xi\ge5,\beta_3>2$. This gives
$$
 b\le b_3<.05,\qquad c\le(1/2-A-\alpha C_*)/(1-\alpha)<(k-1)/n.
$$
The scalar comparisons here and below are checked by rational substitution at ranks 4 through 63 and by clearing positive denominators and expanding about 64 above that range.

## 4. Disjointness and inclusion on different layers

On $j$-sets take the spaces spanned by indicators of containing any prescribed set of at most $i$ labels. Degree $i$ means the orthogonal difference from the preceding space. These spaces exhaust all functions because containing a given $j$-set specifies it. With the uniform inner products the reverse averaging maps are adjoints by counting incidences. We use falling factorials.

Write $l<L$ for the two levels on $N$ points with $L<N/2$. Average an $l$-layer function on disjoint sets or on subsets of a given $L$-set, obtaining operators $K,I$. For a monomial specifying inclusion of $i$ points the resulting leading coefficients are
$$
 (-1)^i(l)_i/(N-L)_i,\qquad (l)_i/(L)_i.
$$
Indeed disjoint sampling requires the $i$ points outside the $L$-set. Inclusion sampling requires them inside. These maps and their adjoints preserve the degree filtrations, hence also their orthogonal differences. On the $i$-th difference the first map equals the second times $(-1)^i(L)_i/(N-L)_i$, since the difference after scaling is of lower degree and orthogonal to it. This ratio has extrema on positive degrees at 1 and 2 when both occur. Use
$$
 q=L/(N-L),\quad q'=q(L-1)/(N-L-1),\quad
 A=(q-q')/2,\quad
 B=\frac{q+q'}2\sqrt{\frac{l(N-L)}{L(N-l)}}.
$$
The denominator in the ratio is $N-L$, since the larger set has already been exposed. Using $N-l$ would underestimate even the degree-one magnitude. The inclusion norm follows by multiplying consecutive-step bounds. At step $j\to j+1$, the squared norm on degree $i$ is $(j+1-i)/(j+1)\cdot (N-j-i)/(N-j)$ by composing with the adjoint. Both factors decrease with $i$. The product of first-degree norms telescopes to the square root above. Thus $K+AI$ and its adjoint have centered norm at most $B$.

For the gap of three, set $s=1/k,\ l=k-2,\ L=k+1,\ N=4k+1$. Then
$$
 q=(1+s)/3,\quad q'=q/(3-s),\quad
 A\le 1/6,\qquad B=(1+1/(3-s))\sqrt{1-2s}/6\le2/9.
$$
Both inequalities hold for every $k\ge4$. For the density $h_0$ at $k-2$, each present set has disjoint missing-$(k+1)$ density at least $1/3$ by partition, and containing missing density zero by upward closure. Testing the centered norm bound gives
$$
 h_0(1/3-7b/6)\le (2/9)\sqrt{h_0 b}.
$$

This implies $h_0\le .67b$ by division and squaring for $h_0>0$. For ranks 4 through 8 even one present $(k-2)$-set would give $b\ge\binom{3k+3}{k+1}/(3\binom n{k+1})>b_3$. Hence use $h=0$ through 8 and $h=.67$ afterwards in $\beta_h,b_h$. The letters $A,B$ used for operator constants above are local to that calculation.

On a single layer $l=L=j$ the same argument gives eigenvalues $(-1)^i(j)_i/(N-j)_i$. The first-degree projection of a function $G$ is $\sum_{i\in X}c_i$, where $c_i=(N-1)(E[G\mid i\in X]-EG)/(N-j)$. In fact these coefficients sum to zero and conditioning on one label shows that the remainder after subtracting the mean and this linear function is orthogonal to every coordinate.

## 5. Supersaturation on a complement

All letters in this section are local. The estimate supplies a nonnegative quantity even when three successes occur.

For $k\ge4$ take $n=3k+1$, $H$ the indicator of any family of $k$-sets of $[n]$, $z=EH$, $r=k/n$, $h=k/(2k+1)$, $C=5h/3$. If $J$ denotes the probability both of two ordered disjoint random $k$-sets are in the family then
$$
 J\ge C(z-r).
$$

Relabel so conditional densities given inclusion of the successive labels are nonincreasing. Assume failure, so $\Delta=z-r>0$. Sample three disjoint sets and one spare point uniformly. If $N$ counts successes then $\binom N2\ge N-1+1_{N=0}$. Write $f$ for density off label 1. Conditional on 1 being spare, the probability of zero successes is at least $1-3f$. Therefore
$$
 J\ge z-1/3+(1-3f)/(3n)=\Delta-f/n,\qquad
 0<\Delta< b f,\quad b=1/(n(1-C)).
$$
Using only $\Pr(N=0)\ge0$ gives $\Delta<D=b/3$. Write $z_*=r+D<1/2$, $v_*=z_*(1-z_*)$.

Use the orthogonal decomposition $H=z+L+V$, $L(X)=\sum_{i\in X}c_i$ the centered linear projection with $\sum c_i=0$, and put
$$
 p=\frac{k(n-k)}{n(n-1)}=\frac{1-r}3,\quad
 w=EL^2=p\sum c_i^2,\quad \omega=EV^2=z(1-z)-w.
$$
By the disjointness spectrum in Section 4, the minimum eigenvalue beyond degree one is the degree-three eigenvalue $-h+g$ where
$$
 g=h\left(1-\frac{(k-1)(k-2)}{2k(2k-1)}\right).
$$
Thus $J\ge(1+h)z\Delta+g\omega$ and
$$
 \omega<\frac{\Delta(C-h-(1+h)\Delta)}{g}\le\omega_*,
 \qquad \omega_*=\frac{D_0(C-h-(1+h)D_0)}g,\qquad
 D_0=\min(D,(C-h)/(2(1+h))).
$$
Subtracting this quadratic upper bound from $z(1-z)$, then minimizing in $\Delta$, yields
$$
 w>w_0=r(1-r)-\frac{(C-h-(1-2r)g)^2}{4g(1+h-g)}.
$$

For $4\le k\le63$, **StructureData** checks by exact rational substitution that $13/15<w_0/p$, $v_*/p<11/10$, and verifies the scalar inequalities used below.

### Ruling out large coefficients

Fix $i$ either first or last, and put $d=n|c_i|/(n-1)$, the absolute difference between the densities given presence and absence of $i$. For $j\ne i$, the random variable $H(A+i)-H(A+j)$, on uniform $(k-1)$-sets off $i,j$, has mean $c_i-c_j$. Hence its variance is at least $d_j(1-d_j)$, since its second moment dominates the absolute mean, $d_j=|c_i-c_j|$. The mean of $d_j$ over $j\ne i$ is $d$ and their variance equals $(w/p-(n-1)d^2/n)/(n-1)$.

Let $P_i$ average transpositions of $i$ with one uniform other label. Then $\langle V,P_i V\rangle\ge0$. In fact both sections of $V$, with and without $i$, have mean zero by orthogonality to constants and linear functions. On this pair of centered sections with their norms rescaled by $\sqrt r,\sqrt{1-r}$, respectively, the diagonal entries of $P_i$ are $(k-1)/(n-1),(n-k-1)/(n-1)$. The off-diagonal consists of inclusion averaging and its adjoint times $\sqrt{k(n-k)}/(n-1)$, by conditioning on whether the transposition changes membership. The centered norm of the inclusion average between layers $k-1,k$ on $n-1$ points is
$\sqrt{(k-1)(n-k-1)/(k(n-k))}$ by Section 4. The off-diagonal norm is at most the geometric mean of the diagonal entries, proving positivity.

Averaging half the squared difference of $V$ under these transpositions now gives
$$
 \omega\ge \langle V,(I-P_i)V\rangle
 \ge p\left(d(1-d)+\frac{d^2}{n}\right)-\frac{w}{n-1}.
 \tag{S}
$$
Indeed each changed orientation has probability $p$, and the residual difference subtracts the mean from the indicator difference.

For the last label, $d\le z/(1-r)<2/3$. For the first label, $f=z-rd$ implies $\Delta< br(1-d)/(1-b)$. In (S) use
$w=z(1-z)-\omega\le r(1-r)+(1-2r)\Delta-\omega$, then divide by $1-d>0$, obtaining
$$
 \frac{n-1}n d-\frac1n
 \le\left(\frac{n-2}{n-1}\frac{C-h}g+\frac{1-2r}{n-1}\right)
 \frac{br}{(1-b)p}.
$$
This too gives $d<2/3$. Thus $u=|c_i|<2/3$, while (S) yields
$$
 u(1-u)\le\frac{(n-2)\omega_*+v_*}{np}<2/9.
$$
Hence $u<1/3$. By the chosen ordering the two extreme labels control all the others.

### The range $k\ge64$

Here $n\ge193,\ p>2/9,\ b<6/n,\ D<2/n,\ z_*<.35$ and $(C-h)/g<8/9$. In the first-label inequality the right side is at most $9/(n-6)$ by substitution. Thus $u<2/3$ and $n\omega<2$. From (S),
$$
 nu(1-u)\le((n-2)\omega+1/4)/p<81/8.
$$
This forces $u<1/10$ and then $u<12/n$. Thus $n\sum c_i^2\le144$. But $nw\ge nr(1-r)-n\omega>(n-1)p-2>144p$, a contradiction (**LocalScalarLarge**).

### The range $4\le k\le63$

Let $\Phi=E e^{2\pi i L}$. As $H$ is integer-valued,
$$
 |\Phi|\ge E\cos(2\pi V)
 \ge T(40\omega_*),\qquad T(x)=1-x/2+x^2/24-x^3/720.
$$

To see the lower bound, Taylor's inequality gives $\cos y\ge T(y^2)$ by successively integrating the bounds starting with $\cos y\le1$. At $0\le u\le9$ the tangent to $T$ is below $T(v)$ for $0\le v\le9$, since the difference is $(v-u)^2(30-2u-v)/720$. Beyond 9 the tangent decreases from at most $T(9)<-1$. Use $u=40\omega_*<9$, $v=4\pi^2 V^2$ and $Ev\le u$. Integrality gives the first step by rotating the phase.

For $R=|\sum_i e^{2\pi i c_i}|/n$, we claim
$$
 R^2\le R_*^2=\max\{(1-11.7/n)^2,.27^2\}+.31^2.
$$

By concavity of sine, $\sin(\pi |c_i|)\ge3|c_i|\sin(\pi/3)$. Hence $1-\cos(2\pi c_i)\ge13.5c_i^2$, so the mean cosine is at most $1-11.7/n$. It is at least $T(44/13)>-.27$ by the same tangent estimate since $\sum c_i^2<1.1$. The mean sine has magnitude at most .31 since the coefficients sum to zero and $|\sin y-.56y|\le.31$ on $[-2\pi/3,2\pi/3]$. For positive $y$ use the chord for the lower bound. For the upper bound use $\sin y\le y-y^3/6+y^5/120$. Subtracting $.56y+.31$ and multiplying by 120 gives $(y-1)^2(y^3+2y^2-17y-36)-2.2y-1.2\le0$.

The coefficient of $t^k$ in
$\prod_{j=1}^n(1-r+rte^{2\pi i c_j})$
is $\binom nk r^k(1-r)^{n-k}\Phi$. Bound its absolute value by the average absolute value on the roots of unity of order $n+1$, by orthogonality. By arithmetic-geometric mean applied to squared magnitudes, each absolute value is at most
$(1-a+aR\cos\theta)^{n/2}$
after rotating the angle, with $a=2r(1-r)$. The base lies in $[0,1]$ so take exponent $m=\lfloor n/2\rfloor$. Averaging the expansion in exponentials and retaining only constant powers gives
$$
 |\Phi|\le
 \frac{\sum_{j=0}^{\lfloor m/2\rfloor}\binom{m}{2j}(1-a)^{m-2j}(a^2 R_*^2)^j\binom{2j}j4^{-j}}
 {\binom nk r^k(1-r)^{n-k}}
 < T(40\omega_*).
$$

The strict comparison is a finite rational test. For each integer $k=4,\ldots,63$, substitute the displayed values into the sum with $R_*^2$. Subtract the quotient from $T(40\omega_*)$. Every difference exceeds $608/10000$ (**StructureData**, **Fourier**, **LocalFinite**). This contradicts the lower bound and completes the local estimate.

## 6. Transport between adjacent layers

Resume $n=4k+1$ and the notation of Section 3.

On k-sets let K average a function over disjoint k-sets, and define
$$
 \rho=k/(3k+1),\quad d=(k-1)/(3k),\quad u=d(k-2)/(3k-1),\quad \gamma=(1-\rho)/\rho^2,
$$
$$
 U=1-KG/\rho,\quad T(X)=G(X)\Pr(G(X_2)G(X_3)=1\mid X_1=X),
 \qquad Y'=GU+\tfrac35\gamma T.
$$
Then $ET=t$, $m=E(GU)=a-q/\rho$. On a successful block the conditional success density on its complement is $KG$, so Section 5 gives $Y'\ge0$ since $(3\gamma/5)(5k/(3(2k+1)))=1/\rho$. This also holds off the family.

For a subfamily of the present $(k-1)$-sets of density $z$ in that layer, its upper shadow has density at least
$$
 \min(\lambda z,z+(\lambda-1)C_*),\qquad \lambda=k/(k-2).
$$
Complement the sets. The Kruskal–Katona theorem gives the following standard shadow inequality. Among families of a given number of equal-sized sets, taking the initial segment in colex order minimizes the number of immediate subsets. In colex order the larger of two sets contains the greatest point in their symmetric difference. Apply this to the resulting $(3k+2)$-sets. The segment fits inside $4k$ points by the bound on $c$. Split it into $a_0$ sets avoiding the last of these points and $a_1$ containing it. Then $a_0$ is the smaller of the total and $\binom{4k-1}{3k+2}$. Count deletions in each group preserving the split. The two shadow sizes are at least $a_0(3k+2)/(k-2)$ and $a_1(3k+1)/(k-1)$ by counting possible extensions. Normalize by $\binom nk$. The breakpoint has density $C_*$, the initial slope is $\lambda$, and the other slope is at least one.

For a present $(k-1)$-set $Z$, let $w_Z$ be the probability that a uniform $k$-set off $Z$ is present, multiplied by $(3k+2)/((2k+2)\rho)$, and set it to zero otherwise. Every extension $X$ of a present $Z$ is successful and $Y'(X)\ge1-w_Z$ by conditioning the disjoint sample to avoid the extra point. For $0<t'\le1$ take the subfamily where $1_{\mathcal C}(Z)-w_Z\ge t'$. Its shadow lies in $Y'\ge t'$. For its density $z\le c$, the minimum above is at least $\lambda z-(\lambda-1)\max(c-C_*,0)$. Integrating these finite step functions over $t'$ gives
$$
 \lambda C_*+j(c-C_*)\le m+3\gamma t/5+He,\qquad
 H=\lambda(3k+2)/((2k+2)\rho),
$$
where $j=1$ for $c\ge C_*$ and $j=\lambda$ otherwise.

Use $m\le a+(1-4a-4t)/(6\rho)$ from Section 3. At $a=A,t=0$ this upper bound equals $\lambda C_*$, and its slope in $a$ is $-1/(3\alpha)$. Solving for $c$ and substituting in (1) with (2) gives

$$
 a\ge A+s_0(b-t)+s_1t,\qquad
 (s_0,s_1)=\left(F(2H/3),F(3\gamma/5-2/(3\rho))\right),
\quad
 F(p)=\min_{j\in\{1,\lambda\}}
 \frac{\beta_h-\alpha p/j}{1-1/(3j)}.
$$
Indeed each of the two possible choices for the shadow slope gives a lower bound using its own coefficients. Taking componentwise minima weakens both, as $b-t,t\ge0$. The $D$ term can be dropped because $\xi\ge2\alpha H$.

Write $t=yb$ with $0\le y\le1$. For $b=0$ any $y$ works. The following table lists a guaranteed lower bound $\delta\le(1-y)s_0+ys_1$, an upper bound on $b$, and the constant $g$ for the two-mark test.

| $k$ | $y$ | $\delta$ | $b$ cap | $g$ |
|---|---|---:|---:|---:|
|4|0 to .8|1.2|.043|.480|
|4|.8 to 1|2.4|.043|.450|
|5|0 to 1|1.75|.038|.470|
|6 to 8|0 to 1|2|.035|.470|
|9 to 15|0 to 1|2|.033|.490|
|16 to 63|0 to 1|1.2|.030|.515|
|64 and above|0 to 1|2.76|.030|.515|

For the last row the two slopes can be weakened to $s_0=2.76,\ s_1=3.45$ by clearing denominators for $k\ge64$. We use $a\ge A+\delta b$ in Section 7, retaining the two slopes for the final sign test.

## 7. The two largest coefficients

Label points from 1 again. Let $L$ denote the centered linear projection of $G$. Its coefficients $c_i$ are nonincreasing by shifting. Suppose some successful $k$-set avoids both first labels.

Work on the $N'=4k-1$ points off 1 and 2. Let J be the outside k-layer success indicator of density f. For $i=1,2$ let $R_i$ indicate failure of a $(k-1)$-set extended by i, and set $R=(R_1+R_2)/2,\ r=ER,\ x=E R(1-R)$. Since $R_1\le R_2$, their means are $r-2x,r+2x$ and $0\le x\le r/2$. Let B indicate a missing outside $k+1$ set, of density h. Write $P=1-A$, $P'=3k(3k-1)/(n(n-1))$. Counting the errors inside and outside the first two stars and using $a\ge A+\delta b$ gives
$$
 f\ge \ell=\tfrac23 r+\delta b/P,\qquad h\le b/P',\qquad
 c_i\le p-ER_i\quad(i=1,2),\quad
 p=\frac{n-1}{n-k}(1-a)\le p_* (1-\delta b/P),\quad p_*=3k/n.
$$
The coefficient estimate counts failures given i present but the other label absent.

For $j=k-1,k+1$ let $K_j$ send layer j to layer k by disjoint averaging, and $I_j$ by inclusion averaging in the applicable direction. On J's support, $2K_{k-1}R+K_{k+1}B\ge1$, by partitioning the remaining points into sizes $k-1,k-1,k+1$, then adding the marks to the first two blocks. Also $I_{k-1}R=I_{k+1}B=0$ there by shifting and upward closure.

On these $N'$ points take $l,L'$ to be the smaller and larger of $k,j$. Use Section 4 with $L'$ in place of $L$, in both directions. In particular the pairs $(q,q'/q)$ for the minus and plus cases are
$$
 \left(\frac{k}{3k-1},\frac{k-1}{3k-2}\right),\qquad
 \left(\frac{k+1}{3k-2},\frac{k}{3k-3}\right).
$$
Denote the corresponding constants by $A_\pm,B_\pm$. The variance of $R$ equals $r-r^2-x$.

Testing against J and separating means (write $-,+$ for $k-1,k+1$) gives
$$
 \tfrac12\le (1+A_-)r+B_-\sqrt{(1/f-1)(r-r^2-x)}
 +\tfrac12\min\{h/f,(1+A_+)h+B_+\sqrt{(1/f-1)h}\}. \tag{7}
$$
The elementary term uses $\langle J,K_{k+1}B\rangle\le h$.

We claim $p-r+.6x\le g$. If $\ell=0$ then (7) is impossible. Otherwise reuse $y=\delta b/(P\ell)$, so $r=1.5\ell(1-y)$ and $h\le z\ell y$, with $z=P/(\delta P')$. Since $x\le r/2$, failure of the claim implies
$$
 \ell(1.05(1-y)+p_* y)<p_*-g,\qquad
 x/\ell\ge \max(0,(1.5(1-y)+p_* y-(p_*-g)/\ell)/.6).
$$

Here $y$ is a new variable, independent of the earlier ratio $t/b$. Since $g>p_*/2$, the first inequality gives $\ell<1/2$. The following exact rectangle test rules out (7). The entries are upper bounds on $p_*,z,1+A_-,1+A_+,B_-^2,B_+^2$, with $g$ exact. Divide all seven columns, ordered as $p_*,g,z,1+A_-,1+A_+,B_-^2,B_+^2$, by $S=1000\cdot2^{40}$. The rows are for the two rank-four intervals, 5, 6, 7, 8, 9–12, 13–15, 16–31, and 32–63. Check each enclosure by rational substitution. For $k\ge64$ take $(.750,.515,.375,1.113,1.117,.050,.053)$, using $\delta=2.76$. The same enclosures follow by inserting $0<1/k\le1/64$ in the two pairs above and bounding the inclusion norm by one.

```text
776125854900706 527765581332480 1082852360688485 1259440591816146 1252221576078223 42231242066851 104274671770003
776125854900706 494780232499200 541426180344243 1259440591816146 1252221576078223 42231242066851 104274671770003
785365448411429 516770465054720 718048409976164 1250543444778198 1247522808438154 44767379603729 90933739820074
791648371998720 516770465054720 614432968463059 1245035225569883 1243822528921600 46423543567059 83190990072170
796198075286069 516770465054720 604731395276800 1241290758726064 1240969264098059 47589665329640 78141055417804
799644820200728 516770465054720 597560667269566 1238580292158736 1238735502721663 48455091573223 74589761955281
807804461223184 538760697610240 592044722648616 1236527692160394 1243822528921600 51418847046703 74561387417646
811115135244591 538760697610240 578690330408422 1231671987017924 1234721841461968 51588046916348 66798494189846
818036651065344 566248488304640 955249463847944 1229703568900263 1236997700727140 53918335947689 66103116858184
821374299010530 566248488304640 935549367493615 1225592244443708 1229166102169431 54132146381773 59925334847370
```

Start with $[0,1/2]\times[0,1]$. On $[a_1,a_2]\times[y_1,y_2]$ use the upper enclosure for $p_*$, which weakens both conditions since $\ell y\le1$. Test the first condition at $a_1,y_2$, and take a lower bound $X$ on $x/\ell$ from the second at that corner, rounded down to a multiple of $1/S$, using zero if $a_1=0$. Substitute $f\ge\ell,\ h\le z\ell y$ in (7). The right hand side is at most
$$
 (1+A_-)\tfrac32a_2(1-y_1)+ B_-\sqrt{V}
 +\tfrac12\min\{zy_2,(1+A_+)za_2y_2+B_+\sqrt{(1-a_1)zy_2}\},
\quad V=(1-a_1)\big[\tfrac32(1-y_1)(1-\tfrac32a_1(1-y_2))-X\big].
$$
A negative radicand rules out the rectangle. Otherwise test for a strict upper bound of $1/2$ using either alternative. To compare $\sqrt u+\sqrt v<R$, check $R>0,\ R^2>u+v,\ 4uv<(R^2-u-v)^2$. If undecided, bisect the first interval when $4(a_2-a_1)>y_2-y_1$, otherwise the second. All rectangles close by depth 36 (**FiniteMarkData**, **MarkBridge**, **LargeMarks**).

So $p-r+.6x\le g$. By ordering, $c_i\le p-r-2x$ for $i\ge2$, while $0\le c_1\le\min(p_*,p-r+2x)$. Write $S_i=\sum_j c_j^i,\ w=EL^2=\kappa S_2,\ \kappa=k(n-k)/(n(n-1))$.

Thus $c_i\le Z:=g-2.6x$ for $i\ge2$, $c_1\le Z+4x$, and $0\le c_1\le p_*=3k/n$. Set $j=1/(ng)$. Using $(c_i+j)^2$ as weights gives
$$
 S_3\le (Z-2j)S_2+Znj^2+4x(p_*+j)^2.
$$
Indeed $\sum (c_i+j)^2(c_i-Z)\le4x(p_*+j)^2$ and the sum of linear coefficients vanishes. Also
$$
 S_4\ge 2(g-j)S_3-(g-j)^2 S_2+(2S_2-1)/n
$$
by summing $(c_i^2-(g-j)c_i-1/n)^2\ge0$. Both improvements use centering and preserve the affine dependence of these bounds on $w$ at fixed $x$.

## 8. A square with controlled error

### Linear and quadratic terms

We need

$$
 Y_{\rm lin}=GU+\gamma\frac{k}{k+1}T,\qquad E[Y_{\rm lin}L]\ge d w .
\tag{4}
$$

Write $L(X)=\sum_{i\in X}c_i$ where the coefficients sum to zero. For any function H its linear coefficients are $(n-1)(E[H\mid i\in X]-EH)/(n-k)$. Their differences are $\Delta_{ij}H=E_Z[H(Z+i)-H(Z+j)]$, Z a uniform $(k-1)$-set off i,j. The scalar product of two centered linear functions is $\kappa=k(n-k)/(n(n-1))$ times the coefficient dot product. All these formulas follow by conditioning on one label. For $i<j$, put $J(Z)=G(Z+i)-G(Z+j)\ge0$. On the $3k$ points off $Z,i,j$, let V be the density of G and R its probability of two ordered disjoint successes. Then
$$
 \Delta_{ij}Y_{\rm lin}=E J(Z)\big[1-(1-\rho)V/\rho+\gamma k R/(3k+1)\big].
$$
Indeed in the product of the two or three success indicators, contributions where another row uses the opposite label cancel upon exchanging these rows. The probability that the opposite label is unused is $1-\rho$ or $(k+1)/(3k+1)$ respectively. Partition the $3k$ points into three k-sets. The number of successful pairs is at least the number of successes minus one. Thus $R\ge V-1/3$. Since $\gamma k/(3k+1)= (1-\rho)/\rho$, the bracket is at least $1-(1-\rho)/(3\rho)=d$. Multiplying by $c_i-c_j\ge0$ and summing over $i<j$ proves (4).

Put $v=a(1-a),\ c_0=1-a/\rho$. The spectral multipliers of $G\mapsto U$ on positive degrees are 1 on the linear part, $-d$ on the quadratic part and in $[-d,u]$ on degrees ≥2. Consequently
$$
 -3\gamma t/5\le m\le a+\frac{1-4a-4t}{6\rho},\qquad
 \frac{m-ac_0-uv}{1-u}\le w\le\frac{m-ac_0+dv}{1+d},
$$
$$
 EU^2\le B_2=c_0^2+(u-d)(m-ac_0)+udv+(1-u)(1+d)w.
$$
The last bound follows by $s^2\le(u-d)s+ud$ on the interval. For $L_j=\sum_{i\in X} c_i$ on the j-layer let
$$
 \kappa_j=j(n-j)/(n(n-1)),\quad
 H_{3,j}=\frac{n-2j}{n-2},\quad
 H_{4,j}=1-\frac{6(j-1)(n-j-1)}{(n-2)(n-3)},\quad
 H_{22,j}=\frac{3(j-1)(n-j-1)n(n-1)}{j(n-j)(n-2)(n-3)}.
$$
Then $E L_j^2=\kappa_j\sum_i c_i^2,\ E L_j^3=H_{3,j}\kappa_j\sum_i c_i^3,\ E L_j^4=H_{22,j}(E L_j^2)^2+H_{4,j}\kappa_j\sum_i c_i^4$. These follow by grouping ordered terms by their number of distinct indices. With $s_i=(j)_i/(n)_i$, the cubic coefficient is $s_1-3s_2+2s_3$. The fourth-power and squared-second-power coefficients are $s_1-7s_2+12s_3-6s_4$ and $3(s_2-2s_3+s_4)$.

### The nonnegative expression

Each row of the tables below gives the endpoints of a $b$-interval followed by $M,B,J,l,\tau,W,C,r,U_1,F$. Here $H,R,J,r,F$ are fresh scalar parameters or functions of them. Put

$$
 Q=\frac{-2M}{1+M^2},\quad \sigma=\frac{1-M^2}{1+M^2},\quad D_0=J^2/(2B)-d,
$$
$$
 R=(1-Q)(l+2B\tau)+\sigma J,\qquad H=\frac{C-(1-Q)(W-B\tau^2)-QD_0}{\sigma}.
$$

Set $P=B L^2+lL+W,\ P'=J L+H$, and define

$$
 A_2=\tfrac35(1-Q)B,\qquad A_1=\frac{k}{k+1}R-2\tau A_2,\qquad A_0=A_2\tau^2.
$$

Because $Q^2+\sigma^2=1$, expansion gives
$$
\begin{aligned}
 &(U+P)^2+G(D_0^2+(P')^2-2D_0P)-2C GU-2R Y_{\rm lin}L
      +2\gamma T(A_0+A_1L+A_2 L^2)\\
 &=(1-G)(U+P)^2+G((P-D_0+Q U)^2+(P'-\sigma U)^2)
      +2(1-Q)B Y'(L-\tau)^2\ge0 .
\end{aligned}\tag{8}
$$
In particular the constant term uses $m$ without a triple correction. The two multipliers of $T$ are different because the linear projection and pointwise lower bound have different requirements. In expectation the terms testing $L^2$ against $U,G$ combine as $2BE[(U+dG)L^2]$ since $J^2-2D_0 B=2dB$. The quadratic projection of $U+dG$ vanishes and its lower projections sum to $c_0+da+(1+d)L$. Also $E[UL]=E[GL]=w$.

### The error from three successes

Condition on the uncovered $(k+1)$-set $\mathcal D$ after the first three blocks. Write $z=L_{k+1}(\mathcal D)$, and $\theta$ for the conditional probability that the three blocks succeed. Then $E\theta=t$, and $\theta$ vanishes unless $\mathcal D$ is missing. Conditional on success and $\mathcal D$, the mean of $L$ on the first block is $-z/3$ by symmetry. The unconditioned variance given $\mathcal D$ is
$$
 V_0\left(S_2-\sum_{i\in\mathcal D} c_i^2-z^2/(3k)\right),\qquad V_0=2k/(9k-3),
$$
by sampling $k$ of $3k$ labels. Bound the squared deviation multiplied by success by that multiplied by the missing indicator. In the negative terms weaken this indicator back to $\theta$, and use $\sum_{i\in\mathcal D}c_i^2\ge z^2/(k+1)$. The expected error divided by $2\gamma$ is then at most $A_0t+A_2V_0S_2b+E[\theta(z_2z^2+z_1z)]$, where

$$
 z_2=A_2(1/9-V_0(1/(k+1)+1/(3k))),\qquad z_1=-A_1/3 .
$$

With $D_r=r^2-U_1r+F$, take $h_1=(z_1-2rz_2)/(2D_r(U_1-2r))$ and $\lambda_0=z_2r^2-z_1r-h_1D_r^2$.

The majorant $\lambda_0+h_1(z^2+U_1z+F)^2\ge z_2z^2+z_1z$ matches value and derivative at $-r$. The row tests verify $h_1>0$ and $h_1F^2+\lambda_0>h_1r^2(U_1-r)^2$, which makes the residual quadratic after division by $(z+r)^2$ positive everywhere.

Indeed the difference divided by $h_1(z+r)^2$ is monic with linear coefficient $2(U_1-r)$ and constant $(h_1 F^2+\lambda_0)/(h_1r^2)$. Use $\theta\le1$ on the nonnegative square only.

Write $L_i=E[L^i]$ and $Z_i=E[(L_{k+1})^i]$ in this paragraph. The resulting upper bound on the nonnegative expectation in (8) is
$$
\begin{aligned}
 &B_2+2Wc_0+W^2+a(D_0^2+H^2-2D_0W)-2Cm\\
 &+(l^2+2(1-D_0)l+2JH-2Rd+2B(c_0+da+W))w\\
 &+2B(1+d+l)L_3+B^2L_4\\
 &+2\gamma\big[(A_2\tau^2+\lambda_0)t+A_2V_0 S_2 b+
 h_1(Z_4+2U_1Z_3+(2F+U_1^2)Z_2+F^2)\big].
\end{aligned}
$$
Use the moment formulas above. The coefficient of $S_4$ is negative, and after its substitution the coefficient of $S_3$ is positive. Both signs are checked. Substitute both bounds from Section 7. The result is affine in $x,m$ and convex in $w$ at fixed $a,b,t$. In particular it suffices to take $x=0,1/4$ and
$$
 m\in\{-3\gamma t/5,\ a+(1-4a-4t)/(6\rho)\},\qquad
 w=(m-ac_0-y' a(1-a))/(1-y'),\quad y'\in\{u,-d\}.
$$
This first uses the two endpoints for $w$ as functions of $m$, then convexity along each endpoint in $m$.

### Exact checks on the full parameter range

In the following tables divide each integer by 1000. Read the groups in the order of Section 6, with the two rank-four intervals separated. Endpoints in a group are consecutive, starting at zero and covering the stated cap. The final group is for $k\ge64$.

**4, low**

```text
0 8 367 696 1112 -281 1291 603 -1712 1854 -356 -213
8 16 360 702 1117 -332 1378 608 -1996 1710 -375 -209
16 24 380 780 1173 -426 1578 596 -3086 1558 -399 -203
24 32 614 1498 1236 -1005 2180 260 -13484 1447 -416 -197
32 43 700 1861 1714 -919 2075 309 -15723 1355 -457 -195
```

**4, high**

```text
0 6 362 684 1094 -270 1192 596 -1390 1900 -340 -212
6 10 304 607 1022 -362 1249 613 -1256 1663 -369 -204
10 13 269 566 994 -396 1311 636 -1238 1554 -387 -199
13 16 249 541 987 -412 1388 662 -1313 1478 -401 -195
16 19 245 537 992 -415 1432 674 -1393 1449 -408 -194
19 22 245 537 1005 -416 1499 691 -1552 1415 -416 -192
22 26 263 562 1052 -419 1641 712 -2064 1368 -429 -189
26 31 324 702 1176 -502 1909 685 -3929 1319 -446 -187
31 43 447 1208 1320 -900 2313 431 -11359 1297 -456 -183
```

**5**

```text
0 5 338 633 1068 -219 1169 603 -1166 1935 -350 -207
5 9 287 566 1008 -301 1237 625 -1085 1662 -381 -200
9 13 264 537 997 -327 1320 653 -1159 1535 -400 -195
13 17 261 533 1003 -332 1371 668 -1254 1489 -409 -193
17 22 270 544 1039 -334 1494 695 -1602 1418 -424 -190
22 27 335 704 1184 -432 1798 671 -3506 1338 -446 -186
27 38 546 1268 1359 -845 2236 403 -11685 1321 -448 -182
```

**6–8**

```text
0 6 313 586 1044 -203 1175 618 -1029 1815 -368 -200
6 10 281 542 1014 -255 1261 648 -1063 1601 -394 -194
10 15 277 536 1020 -265 1319 665 -1168 1534 -405 -192
15 21 285 545 1055 -265 1444 697 -1497 1445 -421 -188
21 26 372 793 1249 -441 1828 635 -4270 1340 -450 -185
26 35 470 1209 1437 -682 2353 478 -11905 1328 -447 -181
```

**9–15**

```text
0 5 302 549 1029 -140 1143 620 -861 1848 -382 -195
5 9 279 520 1011 -190 1231 648 -941 1619 -409 -192
9 13 272 504 1008 -194 1277 669 -977 1547 -418 -190
13 18 269 476 1009 -169 1355 713 -1032 1456 -431 -185
18 24 309 498 1096 -105 1597 792 -1702 1344 -454 -181
24 33 482 1128 1417 -606 2151 501 -9303 1312 -458 -177
```

**16–63**

```text
0 5 299 524 1019 -108 1147 628 -803 1809 -401 -192
5 10 289 499 1014 -115 1214 660 -855 1626 -421 -188
10 14 286 470 1012 -89 1280 703 -885 1514 -435 -185
14 20 306 429 1030 8 1428 798 -1024 1382 -453 -179
20 30 430 1032 1337 -578 1892 502 -6345 1295 -477 -177
```

**64 and above**

```text
0 5 299 524 1019 -108 1147 628 -803 1809 -401 -192
5 10 289 499 1014 -115 1214 660 -855 1626 -421 -188
10 14 286 470 1012 -89 1280 703 -885 1514 -435 -185
14 30 306 429 1030 8 1428 798 -1024 1382 -453 -179
```

For each row check $B,R,A_2,h_1>0,\ \sigma\ne0$, the strict quartic comparison, and the signs described above after each successive moment substitution. Specifically use the coefficients of $S_3,S_4,S_2^2$ in the moment formulas, obtaining
$$
 Q_4=B^2\kappa_kH_{4,k}+2\gamma h_1\kappa_{k+1}H_{4,k+1}<0,
$$
$$
 Q_3=2B(1+d+l)\kappa_k H_{3,k}+4\gamma h_1U_1\kappa_{k+1}H_{3,k+1}+2(g-j)Q_4>0.
$$
The coefficient of $S_2^2$ is $B^2H_{22,k}\kappa_k^2+2\gamma h_1 H_{22,k+1}\kappa_{k+1}^2>0$. These tests justify the replacements and convexity. At large ranks clear denominators of known sign and check polynomial signs coefficientwise in $k-64$ (**LargeSigns**).

For each of the eight endpoint choices of $x,m,w$, compute the **negative** of the resulting upper bound as follows.

1. Interpolate $b$ over the row, $y=t/b$ over its interval in Section 6 and $a$ from $A+s_0(b-t)+s_1t$ to $1/2+t$, using three independent parameters in $[0,1]$. At $b=0$ either endpoint for $y$ is harmless. Each of $a,b,t,m$ is affine in each parameter separately. The degree of $w$ is at most two in each.
2. Expand in the basis $X^i(1-X)^{4-i}$, independently for the three parameters. A constant at degree one uses the two coefficients $(1,1)$, an affine interpolation uses its endpoint values. Multiply by convolution, raising lower degrees by powers of $X+(1-X)$ before addition. Degree four suffices since the highest degree comes from $w^2$.
3. At ranks 4 through 63 there are 321 rows counted with multiplicity across ranks. All $321\cdot8\cdot125=321000$ coefficients are strictly positive (**Box**, **BoxCheck**, **BoxSound**).
4. At $k\ge64$ introduce $u_0=k-64\ge0$. Use ordinary powers of $u_0$ in addition to the three bases above. Carry positive denominator factors $k,4k+1,4k-1,4k-2,3k+1,k+1,3k-1,8k^2-2$ as multisets, using their union with maximum multiplicities for sums and adding multiplicities for products. Rational constants use positive integer denominators. On all four rows and eight corners the resulting numerator coefficients through the recorded degree are strictly positive (**Params**, **Frac**, **Poly4**, **UniformCheck**). This handles the whole half-line, including 64.

For precision, the arithmetic checks encode indices $i,j,l,h$ by $i+5j+25l+125h$, omitting $h$ for the finite check. The degree bounds make this encoding injective and ensure multiplication gives convolution. Evaluate signed integer coefficients at base $D=2^{1024}$ with a shared positive denominator. To multiply two such integers, separate the signs and write the smaller magnitude as $b=b_0+2^{16384}b_1$, with $0\le b_0<2^{16384}$. Compute $ab=ab_0+2^{16384}(ab_1)$ recursively, using ordinary multiplication for the final block or after 210 steps. The identity holds for all inputs by induction on the remaining steps (**Box**). Track an upper bound on the sum of absolute coefficients by adding scaled bounds for sums and multiplying bounds for products. Before the sign test the bound must be below $2^{1022}$. Subtract the repunit $1+D+\cdots+D^{s-1}$ for $s$ slots. Require a nonnegative result and zero in the high bit of every slot. Indeed at the first negative coefficient after subtraction, reduction modulo $D$ puts a one in the high bit, since lower slots required no borrow and every magnitude is below $D/2$. This proves positivity of every original coefficient. The verification of this implication and of the representation under arithmetic is in **Digit**, **Pack**, **Pack4Digit** and **Pack4**.

At every point of the closed cube some product of basis functions is positive, including at its vertices. The constant power of $u_0$ suffices at zero. Thus the upper bound is strictly negative, contradicting (8). The assumed outside success is impossible.

## 9. Recovering equality

The shifted family at rank at least four has its $k$-layer inside the two stars. The positive slopes force $a=A$ and $b=0$. Thus the stars are full and every $(k+1)$-set is present. A member of size at most $k-2$ leaves room for three such sets. A member of size $k-1$ missing a mark leaves room for a $k$-set through that mark and two $(k+1)$-sets. These contradictions give containment in the construction, hence equality by size.

Undo a shift from $j$ to $i$. Full upper layers stay full. The only ambiguous case has $i$ marked and $j$ unmarked, with other mark $v$. On each $(k-1)$-set off $i,j,v$, exactly one extension by $i,j$ was present. If disjoint bases made opposite choices, the two extensions would leave $2k+1$ points including $v$, enough for a present $k$-set through $v$ and a $(k+1)$-set. Any two bases have a common disjoint base since the $4k-2$ available points leave at least $2k$ outside their union. Thus all choices agree. This recovers the two stars, possibly with $j$ replacing $i$, and the same containment argument recovers the other layers. The argument works down to rank two. Undoing upward closure loses nothing by the original size hypothesis.

Finally if the empty set was present, replace it by a missing singleton, which exists since four singletons are forbidden. A matching using the new singleton would give one using the empty set instead. This gives a nonempty-member maximizer containing a singleton, impossible for $k\ge2$. Together with Section 1 this proves both maxima and all equality cases.
