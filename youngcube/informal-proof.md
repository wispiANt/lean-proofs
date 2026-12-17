# Two axis tests for the mixed Young inequality

Write $N_p(a,b)$ for the square of the counting norm of a nonnegative pair. It equals $(a^p+b^p)^{2/p}$ for finite $p$ and $\max(a,b)^2$ at infinity. Put $L_p=N_p(1,1)=2^{2/p}$ with $1/\infty=0$. Let $B$ have the extended meaning in the [region test](README.md).

## Why one bit suffices

For two pairs $(a,b),(c,e)$ the ordinary convolution has entries $ac,ae+bc,be$. Its squared norm is

$$S=(a^2+b^2)(c^2+e^2)+2abce.$$

Absolute values can only increase the output norm. Suppose $S\le K N_p(a,b)N_q(c,e)$ for all nonnegative pairs. Group terms of the convolution by all but the first coordinate. At each remaining output index the vector of three entries is a sum of one-bit convolutions. Minkowski bounds its norm by $\sqrt K$ times the convolution of the two arrays of input slice norms. Inducting gives $K^{d/2}$, since nested counting norms with a common exponent recombine, also for maxima. This adapts [Lemma 2.1(i)](https://arxiv.org/pdf/2507.06115v1#page=5) and the [binary Fourier induction](https://arxiv.org/pdf/2507.01359v1). Zero extension preserves counting norms and identifies these finite sums with lattice convolution.

Conversely take products of the same input pairs over the $d$ coordinates. The sums factor, as do all three norms. Thus any finite admissible constant $C$ in positive dimension gives the one-bit squared bound with $K=(C^2)^{1/d}$. An infinite constant automatically dominates the claimed optimum.

## The axes

Against $(1,1)$ the sharp bound for $S/N_s(a,b)$ is $B(s)$. This is the test (4.1) of [Beltran et al.](https://arxiv.org/pdf/2507.06115v1#page=11) at output two. At $s=1$ use $2(a^2+ab+b^2)\le2(a+b)^2$, sharp at $(1,0)$. For $s\ge2$, convexity of $x^{s/2}$ applied to $a^2,b^2$ gives

$$N_s(a,b)\ge L_s(a^2+b^2)/2.$$

At infinity this follows from the maximum. Since $2ab\le a^2+b^2$, the axis value is at most $6/L_s$, attained at $(1,1)$.

For $1<s\le2$ write a positive pair, up to scale and order, as $(e^{t/2},e^{-t/2})$ with $t=|\log a-\log b|$. Its squared norm is $D(s,t)$ and the quotient is $(4\cosh t+2)/D(s,t)$. Zero entries follow by continuity. With $A=s/2$ and $b'=1-A$, the logarithmic derivative has the sign of

$$\sinh(b't)-\tfrac12\sinh(At).$$

If $A\ge2b'$, doubling the hyperbolic sine shows strict negativity for $t>0$, including the immediate case $b'=0$. Otherwise $\sinh(At)-2\sinh(b't)$ has negative derivative at zero and is positive at $\log(2)/(A-b')$ by expansion into exponentials. The ratio $\sinh(At)/\sinh(b't)$ increases strictly on the positive half-line. Its derivative numerator vanishes at zero and has derivative $(A^2-b'^2)\sinh(At)\sinh(b't)>0$. This proves existence and uniqueness of the stated positive root and gives the maximum at $T(s)$ in both cases.

## From axes to all pairs

The point masses and the two axes force

$$K\ge\max\{1,B(p)/L_q,B(q)/L_p\}.$$

We prove sufficiency. If $q\ge2$, then $S\le S(a,b,1,1)(c^2+e^2)/2$ by $2ce\le c^2+e^2$. Apply the axis bound and the convexity estimate above. Exchange inputs for $p\ge2$. With both exponents at most two, the input norms dominate the Euclidean norms. This handles zero entries. For $p=1$, use $S\le(a+b)^2(c^2+e^2)$, and exchange inputs for $q=1$.

In the remaining case use exponential pairs with parameters $t,u\ge0$. Set $X=\cosh t$, $Y=\cosh u$. We must show $4XY+2\le K D(p,t)D(q,u)$.

For $1<s\le2$ the gap $D(s,t)^2-4\cosh^2t$ is nondecreasing on $t\ge0$. Indeed put $a=e^{st/2}$, $b=e^{-st/2}$, $Z=a+b$, $r=4/s$. Differentiating $Z^r-e^{2t}-e^{-2t}-2$ gives $2((a-b)Z^{r-1}-(a^r-b^r))$. For $t>0$, convexity of $x^{r-1}$ orders the two secant slopes to $Z$ from $b<a$. Clearing the denominators $a,b$ proves nonnegativity.

Exchange inputs to arrange $X\ge Y$. Put $m=X/Y$, $v=\operatorname{arcosh}m$, $h=Y^2-1$, $U=D(p,v)$ and $V=D(q,0)$. Since $0\le v\le t$, the gaps give squared lower bounds $U^2+4m^2h$ and $V^2+4h$. Their product exceeds or equals $(UV+4mh)^2$ because the difference is $4h(U-mV)^2$. The axis test gives $KUV\ge4m+2$. Adding $4mh$ and using $K\ge1$ proves the claim since $m(1+h)=XY$.

## Constant one

A flat pair against a point mass requires $2\le L_p$ and, after exchange, $2\le L_q$. Thus both exponents are at most two. The preceding proof gives exactly the two tests for the remaining interior and includes either input exponent one. If one exponent is two, the flat pair against $(1,x)$ with finite partner $s>1$ would require $1+x+x^2\le(1+x^s)^{2/s}$. The left minus right vanishes at zero with right derivative one. This excludes every such partner. These are the boundary segments from Figure 1 and the same output-two question described in [Remark 15](https://arxiv.org/pdf/2507.01359v1#page=27).
