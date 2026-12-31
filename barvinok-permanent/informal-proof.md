# From matching marginals to a Frobenius budget

All logs are natural. For positive order write $G=\sum a_{ij}^2$, $s=\gamma/n$, and
$B(x)=1+\log x+x\log\Gamma(1+1/x)$ for $x>0$.
Terms multiplied by a zero probability are taken as zero. The only use of the
numerical threshold $0<s\le10^{-9}$ is in the scalar comparison.

## 1. The matching distribution

When the permanent is zero the exponential bound is immediate and equality
is impossible. Otherwise put probability proportional to
$\prod_i a_{i,\sigma(i)}$ on permutations. Mathlib uses the transposed
index order, and transposition preserves the permanent. Write $p$ for this law
and $Q$ for its matrix of marginals. Each row and column of $Q$ sums to one.
If $a_{ij}=0$, then $q_{ij}=0$. Taking logs on the positive products gives
$$\log\operatorname{per} A=H(p)+\sum_{ij}q_{ij}\log a_{ij}.$$
In general $Q$ differs from $A$. See [Barvinok.lean](Barvinok.lean).

## 2. Random order and its equality condition

[Entropy.lean](Entropy.lean) implements the random-order method credited to
Anari–Rezaei in Nguyen, Proposition 1.1. Fix a row order. After recording
some rows, predict the next column using that row's marginal restricted to
the unused columns and divided by its remaining mass. At histories of zero
mass the predictor may be a subprobability. At any realized transition with
positive probability it assigns positive mass to the actual column.

Compare the joint law of history and next column with the history law times
the predictor. Summing $u\log(u/v)-u+v\ge0$ gives the entropy increment
bound, with equality only for identical joint measures. The increments
telescope from the empty history to the entire matching. Average over all
row orders. For each matching the induced column order is uniform, since
composition with its inverse permutes the set of orders. Thus
$$H(p)\le\sum_i L(q_i),\qquad
 L(q)=\mathbb E_\rho\sum_j q_j\log\frac{\sum_{\rho(b)\ge\rho(j)}q_b}{q_j}.$$
In case of equality every reveal in every ordering must be tight. Taking
distinct rows $i,i'$ first and second gives
$$q_{i'y}=\sum_{x\ne y} q_{ix}\frac{q_{i'y}}{1-q_{i'x}}.$$
Zero denominators in the formal total division convention contribute zero.
The rigidity argument below only divides by positive denominators.

## 3. A Gamma inequality for one row

We adapt Nguyen §6's deletion argument and use the Gamma recurrence in
Sra, Lemma 2.1. The resulting marginal estimate also follows from Sra,
Theorem 5.4. Here is the pairing proof in [GammaShape.lean](GammaShape.lean)
and [Row.lean](Row.lean).

Let $f(t)=\log\Gamma(1+t)$, $h(x)=xf(1/x)$, and
$D(x,y)=(h(x)-h(x/(1-y)))/y$ for $0<x,y<1$. The key inequality is
$$D(x,x)+D(y,y)\le D(x,y)+D(y,x).$$

To see it, replace $f$ by a finite Euler approximation. Put $M=m+1$ and
$$f_m(t)=t\log m-\sum_{i=1}^M\log((t+i)/i)-t^3/(6M^2),\qquad m\ge1.$$
Mathlib's Bohr–Mollerup limit gives pointwise convergence. For $a=t+i$,
$$-4/a^3+6t/a^4\le 2i/(a+1)^3-2(i-1)/a^3.$$
Summation gives at most $2M/(t+M+1)^3\le2/M^2$. The cubic correction
cancels this upper bound in $2f_m'''+t f_m''''$. Consequently
$H(t)=f_m'(t)-f_m(t)/t$ is concave for $t>0$. Indeed
$t^3H''=t^3f_m'''-t^2f_m''+2tf_m'-2f_m$ vanishes at zero by continuous
extension and has derivative $t^2(2f_m'''+tf_m'''')\le0$.

With the approximant in place of $f$, differentiation of $z f_m(u/z)/u$
in $z$ gives $-H(u/z)/z$. For $x\le y$, concavity at the point
$(1-x)/z$ between $(1-y)/z$ and $1/z$ implies that
$D(z,y)-D(z,x)$ is nonincreasing in $z$. Evaluate at $x,y$ and pass
to the limit. This passage needs only the values of the approximants.

For a remaining set $S$ of columns, let $T=\sum_{j\in S}q_j$, $x_j=q_j/T$
and $V(S)=\sum_{j\in S}q_j h(x_j)$. Removing $i$ changes $V$ by
$$V(S)-V(S\setminus\{i\})
= -q_i\log x_i + \sum_{j\in S} q_j x_i
  [D(x_j,x_i)-D(x_i,x_i)].$$
This follows from $h(x)+\log x=-(1-x)D(x,x)$ by the Gamma recurrence.
A zero total gives zero on both sides. At a single positive share the
identity uses $h(1)=0$. Zero shares make no contribution to the paired terms.

In an ordering, take $S$ to be the tail starting at $i$. Pair each summand
indexed by $j$ with the summand obtained by swapping the ranks of $i$ and $j$.
The same set remains, and $q_j x_i=q_i x_j$. Thus each pair has nonnegative
sum by the key inequality. Telescoping and averaging gives
$$L(q)\le V(\text{all})=\sum_j q_j(B(q_j)-1-\log q_j).$$

## 4. Controlling the scalar envelope

[Curvature.lean](Curvature.lean) proves convexity of
$B(x)+x\log x/2$ on $(0,1]$ and concavity of $B(x)+c x\log x+d x^2$
on $(0,u]$ whenever $c+2dx\le 1/(2+x)$ there. For the latter use
$1+\log x+x f_m(1/x)$ in place of $B$. The second derivative before
the two added terms is $-1/x^2+f_m''(1/x)/x^3$. Telescoping
$1/(t+i)^2\le 1/(t+i-1/2)-1/(t+i+1/2)$ gives $f_m''(t)\le1/(t+1/2)$.
For convexity add $t^2/(2M)+t^3/(6M^2)$ to $f_m$. The resulting second
derivative is at least $1/t-1/(2t^2)$ by telescoping the consecutive
differences of $1/t-1/(2t^2)$ and bounding the tail by $1/M$.
Pass to pointwise limits in the convexity and concavity inequalities.

The reciprocal values follow from $\Gamma(k+1)=k!$. Stirling implies
$B(1/k)\to0$. Using these points and $B(1)=1$ gives
$$x-x\log x/3\le B(x)\le x-x\log x/2\quad(0<x\le1).$$
The right side lies below its tangent at $2^{-m}$, namely
$(1/2+(m/2)\log 2)x+2^{-m-1}$.

[Slope.lean](Slope.lean) sets $\beta=B'(s)$. Use the concave function
with $c=0.49,d=0$ up to $1/32$. Its tangent at $s$ lies above its value
at $1/32$. Substituting the lower bound there, the dyadic upper line
with $m=20$ at $s$ and $\log s\le-29\log 2$ gives $\beta\ge9.8$.
Concavity of $B$ gives $s\beta\le B(s)$, hence
$\beta\le 1-\log(s)/2$. Bounding $\log(1/(2^{14}\sqrt{s}))$ by its
argument minus one gives $s\beta^2\le10^{-6}$, so $s\beta\le10^{-6}$.

## 5. Transferring the bound to the given entries

Write $d(q,a)=q\log(q/a)-q+a$. [Tangent.lean](Tangent.lean) proves
$$qB(q)-d(q,a)\le qB(s)+\beta(a^2-sa)+s\beta(q-a).$$
For $q=0$ the slack is $(1-2s\beta)a+\beta a^2$. Otherwise $a>0$.
Divide the slack by $q$ and put $r=a/q$. This gives
$$B(s)-B(q)+\beta q r^2+s\beta(1-2r)+r-1-\log r.$$
Values at $r>2$ strictly exceed the value at 2 by $\log(r/2)\le r/2-1$.

For $q\beta^2\le1/64$ use the concavity from §4 with $c=0,d=8\beta^2$
up to $1/(64\beta^2)$, an interval containing $s$. The tangent gives
a gain $8\beta^2(q-s)^2$. On $0<r\le2$ the log remainder is at least
$(\sqrt r-1)^2\ge(r-1)^2/6$. Completing the square leaves at least
$2\beta^2(q-s)^2+\beta q(r-1)^2$. Equality requires $q=s,r=1$.

For $q\beta^2\ge1/64$ each of the following comparisons is strict.

* Up to $r=0.295$ use $r-1-\log r\ge 2\log 2-3r$ and the dyadic line
  with $m=0$. The resulting affine lower bound is positive at $q=0,1$,
  using $9.8r^2-3r+2\log 2-1>0$ at the latter endpoint.
* On $[0.295,0.4]$, $[0.4,0.6]$, $[0.6,0.9]$ use respectively
  $m=1,3,8$. The slope of each line is at most $9.8r^2$.
  Its intercept plus $3\cdot10^{-6}$ is below the log remainder, by
  $\log 2-r$ on the first two intervals and $(1-\sqrt r)^2$ on the third.
* From $0.9$ to 2 use $B(q)\le0.6\beta q$, which follows from
  $1/q\le(8\beta)^2$ and the log tangent at 128. Also $1000s\le q$,
  so $\beta q r^2$ covers both this bound and the possible loss $3s\beta$.

## 6. Equality and the asymptotic

[Reduction.lean](Reduction.lean) sums the inequality. The two total masses
are $n$, the linear term cancels and $\beta(G-sn)\le0$. The entropy estimate
and the matching identity give the claimed log bound. Equality forces
$Q=A$, all entries zero or $s$, and equality in the random-order estimate.
For $s=1/k$, every row contains exactly $k$ positive entries. If two rows
intersect and a column of the second lies outside the first, its conditional
probability in §2 is at least $1/k$, and strictly greater when the first
row used a shared column. The marginal cannot then be $1/k$. For $k=1$
intersection already forces identical supports. Unit column sums of $Q$
give exactly $k$ rows per support. Label the support classes and number the
rows and columns within each class independently. Conversely, for $g$ such
blocks there are $(k!)^g$ contributing permutations and each weighs $k^{-gk}$.
The budget is $g$. These constructions are in [Barvinok.lean](Barvinok.lean).

For the block statements set $s=1/k$ directly, so $sn=g$ even if $n=g=0$.
In that case the empty matrix has budget zero and its single empty permutation
has weight one. For any $k>0$, the identity $n=gk$ gives a bijection between
the indices and pairs of block and within-block indices. Use this bijection
on both sides. Each row has $k$ entries of size $1/k$, hence sum one and
squared sum $1/k$. This proves attainment of the displayed value for every
positive $k$. The maximum and uniqueness theorem assumes $k\ge10^9$.

[Asymptotic.lean](Asymptotic.lean) telescopes the Robbins step from Mathlib
and uses the limit of Stirling's sequence. This gives an upper remainder
$1/(12m)$ in $\log m!$. For real $x\ge2$, log convexity interpolates
$\log\Gamma(1+x)$ between consecutive factorial values starting at
$m=\lfloor x\rfloor$. The extra term $(x-m)\log(m+1)$ is bounded using
$\log(1+1/m)\le1/m$ and the tangent to $x\log x$ at $m$. The total
remainder is at most $3/x$. Substituting $x=n/\gamma$ gives an exponent
error at most $3\gamma^2/n$. For $n\ge6\gamma^2$, exponentiating costs
a factor at most $1+6\gamma^2/n$. [Solution.lean](Solution.lean) collects
the five results. The classical lower bound for doubly stochastic matrices
is external to the formalization.
