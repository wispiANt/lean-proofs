# A polynomial inequality on the nonnegative orthant

We prove Conjecture 2 on page 5 of [Kato, Kosuda and Tokushige](https://n-tokushige.github.io/x/MI_final.pdf).
Write $m=r-1\ge2$, $P_k(t)=\sum_{j=0}^{k-1}t^j$, and $P=P_r$.
For $x_i\ge0$ put $a=\prod_i x_i$, $s_i=P(x_i)-1=x_iP_m(x_i)$,
and let $f_k$ sum $\prod_{i\in T}s_i$ over all subsets of size at most $k$.
This includes the empty product. We show that

$$ F=\sum_{j=0}^{m-1}a^j f_{m-1-j}\ \ge\ G=\prod_i P_m(x_i), $$

with equality precisely for constant tuples.

## 1. Two expansions

Put $D=F-G$, $Q=\prod_i P(x_i)$ and $w_T=\prod_{i\in T}s_i$.
In $F$ the coefficient of $w_T$ before substituting for $a$ is
$P_{\max(m-|T|,0)}(a)$. Since $w_{[r]}=aG$ and $Q=\sum_T w_T$,
we obtain

$$ aD+Q=\sum_T w_T P_{r-|T|}(a). $$

Multiplication by $1-a$ and the geometric sum formula give the identity
from the original paper, $a(1-a)D=aQ-\prod_i(P(x_i)-(1-a))$.
When $a=1$, each subset on the right of the first expansion is counted
once for each index it omits. Summing the products omitting one factor
therefore gives $D=Q(\sum_i 1/P(x_i)-1)$.

## 2. Positive inputs

We adapt the logarithmic normalization of
[Shimizu and Tokushige](https://arxiv.org/pdf/2609.33187v1), p. 2.
Take $g=a^{1/r}$, $u_i=\log x_i-\log g$, $c=1-a$. Then $\sum_i u_i=0$.
For $x=g e^u$ define $R(x)=(P(x)-c)/(gP(x))$. The numerator is
$xP_m(x)+a>0$. Put

$$ h(u)=\begin{cases}\log R(x)/c & c\ne0,\\
1/r-1/P(x)& c=0.\end{cases} $$

We have $h(0)=0$ by the geometric sum formula. If $c\ne0$, then
$cD=Q(1-\prod_iR(x_i))$. A negative sum of the $h(u_i)$ forces
$\prod_i R(x_i)<1$ for $c>0$ and $\prod_i R(x_i)>1$ for $c<0$.
Either way $D>0$. For $c=0$ the omission identity gives
$D=-Q\sum_i h(u_i)$. In each case a zero sum gives $D=0$.

## 3. Concavity for nonnegative arguments

We adapt Lemma 1 of [Shimizu and Tokushige](https://arxiv.org/pdf/2609.33187v1).
Set $p=P(x)$, $q=p-c$, $A=\sum_{j=0}^m jx^j$ and $B=\sum_{j=0}^m j^2x^j$.
Differentiation with respect to $u$ in either branch gives
$h'=A/(pq)$ and $h''=(Bpq-A^2(p+q))/(pq)^2$.

We need $xpB\le(1+x)A^2$. At $x=1$, reflection gives $2A=mp$ and
$B\le mA$. Otherwise the finite sums satisfy
$(x-1)A=rx^r-xp$ and $(x-1)B=r^2x^r-x(p+2A)$.
Substitution gives

$$ (x-1)^2((1+x)A^2-xpB)=rx^{r+1}(r(1+x^m)-2p). $$

Pairing $j$ with $m-j$ gives $x^j+x^{m-j}\le1+x^m$ since
$(1-x^j)(1-x^{m-j})\ge0$. This proves the bound, with strict chord
inequality $2p<r(1+x^m)$ when $x\ne1$ by taking $j=1$.
For $u\ge0$, $q=xp+a-x^r\le xp$. Thus $x$ times the numerator of
$h''$ is $q(xpB-(1+x)A^2)+A^2(q-xp)\le0$, proving concavity.

## 4. One negative argument

For $u>0$ let $x=g e^u$, $y=g e^{-mu}$. Then $x>y>0$ and $x^m y=a$.
We show $m h(u)+h(-mu)<0$. This is the analogue of Lemma 2 of
Shimizu and Tokushige. Set $d=x/y>1$ and $w=yP(x)/(P(x)-c)$.
On their domain, $dw$ is the reciprocal of their $\theta$.
We now use a different argument, comparing geometric sums by cross
multiplication and induction. For $c\ne0$, $w-y$ has the sign of $c$.
Also $dw>1$ since $xP(x)-(P(x)-c)=x^m(x-y)>0$.

Write $E=R(x)^mR(y)$. Cancelling $g^r$ gives
$(dw)^mP(y)E=P_m(y)+x^m$. Using
$x^m(1-w)=(dw-1)P_m(x)$ and the geometric sum formulas at $w,dw$ gives

$$ (dw)^mP(y)(1-E)=(dw-1)(P_m(dw)P_m(y)-P_m(x)P_m(w)). $$

The ratio $P_m(dt)/P_m(t)$ strictly increases for positive $t$.
Indeed, compare $0<s<t$ by cross multiplication. For $m=2$ the difference
is $(d-1)(t-s)$. Increasing the length from $n$ to $n+1$ adds the sum
of $(d^n-d^i)(s^i t^n-t^i s^n)>0$ over $0\le i<n$.
Applying this comparison at $w,y$ shows $1-E$ has the sign of $c$.
Consequently $\log E/c<0$.

For $c=0$ we have $x>1$, $y=x^{-m}<1$. The strict chord bounds give
$2yP(x)<r(1+y)$ and $2P(y)<r(1+y^m)$.
Since $(1+y)P_m(y)=2P(y)-1-y^m$, these imply
$yP_m(y)P(x)<mP(y)$. Using $yP_m(y)=P(y)-1$ yields
$1<m/P(x)+1/P(y)$, as required.

## 5. Balanced tuples and equality

We adapt the balancing argument of Shimizu and Tokushige, pp. 2–3,
using a single Jensen bound on $m$ slots.

If the $u_i$ are not all zero, at least one is negative. Put
$v_i=\max(u_i,0)$, $w_i=\max(-u_i,0)$ and $S=\sum v_i=\sum w_i>0$.
Omitting one negative index leaves exactly $m$ slots for the $v_i$
and removes only a zero. Jensen gives $\sum h(v_i)\le m h(S/m)$.
By concavity and $h(0)=0$, each $w_i>0$ satisfies

$$ (w_i/S)m h(S/m)+h(-w_i)\le m h(w_i/m)+h(-w_i)<0. $$

For $w_i=0$ the left side vanishes. Summing proves
$\sum h(u_i)<0$. Constant positive inputs give $u_i=0$ for every $i$
by balance, hence equality. Conversely, if all $u_i=0$ then all $x_i=g$.

## 6. A zero coordinate

Remove one zero and call the remaining entries $y_i$. Since $a=0$,
only $f_{m-1}$ remains in $F$. Expanding the product and omitting the
full subset gives $D=\prod P(y_i)-(1+\prod y_i)\prod P_m(y_i)$.

For $y>0$ write $T=P_m(y)$. Then $T^m+(yT)^m<P(y)^m$.
Indeed $(b+t)^m>b^m+mtb^{m-1}$ for positive $b,t$, by induction
starting at $m=2$. For $y\le1$ take $(b,t)=(T,y^m)$ and use $T\le m$.
For $y\ge1$ take $(b,t)=(yT,1)$ and use $T\le my^{m-1}$.
At zero the scalar inequality becomes equality.

Set $z_i=P_m(y_i)/P(y_i)$. AM–GM applied to each column of powers gives
$\prod z_i+\prod(y_i z_i)\le\sum_i(z_i^m+(y_i z_i)^m)/m$.
The latter is strictly below one if any $y_i>0$, proving $D>0$.
For all zero inputs $F=G=1$, completing the equality case.
