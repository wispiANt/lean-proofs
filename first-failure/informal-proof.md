# Two vanishing moments

## Joint theorem

Fix an integer $h\ge2$. There are integers $r\ge3$, $t\ge1$ and a rational
$0<p<1-1/r$ such that, for $d_s=t+rs$,

$$W_s=\sum_{i=0}^s\binom{d_s}i(1-p)^i p^{d_s-i}$$

satisfies $W_s<W_0=p^t<W_h$ whenever $1\le s<h$.
The same $r,t,p$ work on every sufficiently large layer with
$0\le k\le n$ and $k=pn$. There $d_h\le n$, $t\le k$, and the numbers
$b_s$ of $k$-sets missing at most $s$ of the first $d_s$ points satisfy
$b_s<b_0=\binom{n-t}{k-t}<b_h$ for $1\le s<h$. The winning family is
$r$-wise $t$-intersecting, allowing repetitions. The slack has positive
linear coefficient as computed below, and admissible levels are unbounded.

This extends the disproof of the uniform criterion in Frankl and Wang,
[arXiv:2603.07991v2, Conjecture 6.4, p. 25](https://arxiv.org/pdf/2603.07991v2#page=25).
Since $h\ge2$, the comparison $b_1<b_0$ implies their weak hypothesis.
The strict slack holds, yet the family counted by $b_h$ exceeds the bound.
The [finite examples](../frankl-wang-exact/README.md) win at index two.

## Moving the upper tail

Put $F_s(a)=e^{-(s+a)}\sum_{i=0}^s(s+a)^i/i!$.
The polynomial $e^{s+a}F_s(a)$ for $s=h$ starts strictly below $e^h$
at $a=0$ by the positive omitted terms of the exponential series.
It increases strictly and reaches at least $e^h$ by $a=e^h$ by its
linear term. By continuity take a positive root of $F_h(a)=F_0(a)$.

Integration by parts gives
$T_{s+1}(b)=b^{s+1}e^{-b}+(s+1)T_s(b)$ for
$T_s(b)=\int_b^\infty x^s e^{-x}\,dx$. Consequently $T_s(s+a)=s!F_s(a)$
and $T_s(0)=s!$. Split at $s+a$ and write $x=(s+a)y$.
Parametrize the lower and upper intervals by $w>0$ using

$$y_-=w/(e^w-1),\qquad y_+=y_-+w=e^w y_-.$$

Both start at 1 in the limit. The lower branch decreases to 0 and the
upper increases without bound. Indeed, for $A=e^w-1-w$ and
$B=e^w(w-1)+1$, the absolute derivatives are $J=B/(e^w-1)^2$
and $K=e^w A/(e^w-1)^2$. Both are positive by $e^x>1+x$ at $x=\pm w$.
The two branches share $u=y-1-\log y$, strictly increasing with $w$.
Write $L=Je^{-ay_-}$ and $D=Ke^{-ay_+}$. Changing variables gives

$$C_s\int_0^\infty e^{-su}D\,dw=s!F_s(a),\quad
C_s\int_0^\infty e^{-su}L\,dw=s!(1-F_s(a)),$$

where $C_s=(s+a)^{s+1}e^{-s}$. These changes of variables also prove
integrability.

## Why all intermediate tails are smaller

The logarithm of $D/L$ is $(1-a)w+\log A-\log B$. Its second derivative
is $-B/A^2+e^w A/B^2>0$. To see the sign, expand $e^{w/3}A-B$.
The constant vanishes. For $j\ge1$ the coefficient times $3^j j!$ is

$$c_j=4^j-1-3j-3^j(j-1).$$

The first four vanish, $c_5=36$, and
$c_{j+1}-4c_j=9j+(j-4)3^j$ is positive for $j\ge4$.
Thus $e^{w/3}A>B$, proving strict convexity.

Set $G=(e^a-1)D-L$ and $z=e^{-hu}$. The integral identities at 0 and
$h$ give $\int G=\int zG=0$. The sign of $G$ equals the sign of
$\log(D/L)+\log(e^a-1)$, a strictly convex function. Thus $G$ cannot
vanish identically. Continuity and zero integral give points of both
signs and a zero $c$ between them. Since $z$ decreases strictly,
$(z-z(c))G$ has the same strict sign at those two points. It also has
zero integral, so it takes the opposite sign somewhere. On that side
of $c$ this forces another zero of $G$. Strict convexity now gives
exactly two roots with successive signs positive, negative, positive.

For $0<s<h$, subtract from $z^{s/h}$ the affine function interpolating
it at the two root values of $z$. Strict concavity makes the difference
positive between them and negative outside. Multiplication by $G$
therefore gives a strictly negative integral. Both affine terms integrate
to zero against $G$, so $\int e^{-su}G<0$. Equivalently $F_s(a)<F_0(a)$.
Increasing $a$ slightly preserves all these finitely many inequalities
and makes $F_h(a)>F_0(a)$ by strict increase of the polynomial.

## From probabilities to families

Take $t=\lfloor ar\rfloor$ and initially $p=1-1/r$.
For fixed $s,i$ in the sum, $d_s/r\to a+s$ and
$\binom{d_s}i/r^i\to(a+s)^i/i!$ by multiplying the fixed number of
falling factors. Also $r\log(1-1/r)\to-1$ by differentiation at 1, so
$p^{d_s-i}\to e^{-(a+s)}$. Thus $W_s\to F_s(a)$.
Choose one large $r$ and then a slightly smaller rational $p$ by
continuity. All comparisons remain strict.

For all sufficiently large admissible layers, $k\ge d_h$ and
$n-k\ge h$, so each required pattern fits. For $0\le i\le s\le h$
a fixed pattern of $i$ omissions has probability
$(k)_{d_s-i}(n-k)_i/(n)_{d_s}$ on the uniform layer, where falling
factorials count ordered choices. Equivalently, its count is
$\binom{n-d_s}{n-k-i}$. Choose the omitted positions in
$\binom{d_s}i$ ways. Dividing each falling factor by $n$ shows that
$b_s/\binom nk\to W_s$ along the exact layers, the fixed trace limit
also discussed by Tokushige on p. 4 of *A product version of the
Erdős–Ko–Rado theorem*. The proof uses floors of $pn$ and $(1-p)n$
in this limit, which equal $k$ and $n-k$ on every admissible layer.
One threshold suffices for the finite list, $k\ge d_h$ and $n-k\ge h$.

At index zero all $t$ points are required. For any $r$ winning sets,
their omitted points cover at most $rh$ points of the block, leaving
at least $t$ common points even with repetition. Finally
$(r-1)(n-k)-(k-t)=(r(1-p)-1)n+t$ with $r(1-p)-1>0$.
Multiplying the denominator and numerator of $p$ by any positive
integer gives arbitrarily large admissible $n,k$.
