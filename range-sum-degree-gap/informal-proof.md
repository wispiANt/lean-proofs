# The degree gap, the equality cases and the cubic obstruction

Let $p$ be an odd prime, $m=(p-1)/2$, and $H(a)=[h(a)]$ the least nonnegative representative of $h(a)$. We assume $h$ is nonconstant and $\sum_a H(a)=p$ in the integers. Degrees and inequalities below are ordinary integer quantities. Polynomial identities are over $\mathbb F_p$. The names in parentheses identify the corresponding steps in the supporting modules. The five conclusions are collected in [Solution](Solution.lean).

## 1. The degree of a root product

[Moments](RangeSumDegreeGap/Moments.lean), `rootProduct`, `prod_monic`, `prod_natDegree`, `W_natDegree`, `W_ne`, `derivative_W`. We can restrict to $\deg h<p$ since a larger degree already satisfies the gap. Put
$$
F=\prod_a(X-a)^{H(a)},\qquad W=X^p-X,\qquad u=F-W.
$$
The integer sum makes $F$ monic of degree $p$. Thus $\deg u<p$, and $W'=-1$.

(`interpolate`, `cleared_prod`, `prod_derivative`.) Write $W=(X-a)Q_a$. The polynomial $Q_a$ is zero at every other field element and $Q_a(a)=W'(a)=-1$. Both sides of $\sum_a h(a)Q_a=-h$ have degree below $p$ and agree everywhere. Apply the product rule, clearing the linear denominator of each factor with $W$. This works also for exponent zero and gives
$$
WF'=F\sum_a h(a)Q_a=-Fh.
$$

(`degree_of_derivative`, `degree_shift`.) In particular $F'\ne0$ and comparing degrees gives $\deg F'=\deg h$. The derivative of $F-X^p$ is $F'$. Its leading term survives differentiation because its degree is positive and below $p$. Thus $\deg(F-X^p)=\deg h+1>1$.

[RangeGap](RangeSumDegreeGap/RangeGap.lean), `range_sum_gap`. Adding $X$ now gives $d=\deg u=\deg h+1$. Set $R=F'+h$. Since $u'=F'+1$, we have
$$
uF'=RF\ne0,\qquad uu'=(1+R)u+RW.
$$
The degree of $R$ is $2d-1-p=2t$ for $t=\deg h-m$. In particular $t\ge0$.

## 2. A small product divisible by u

[Truncation](RangeSumDegreeGap/Truncation.lean), `truncate_square`, `degree_below_char`. Suppose $d+2t+1<p$. Divide $u^2=AW+B$ with $\deg B<p$. Then $\deg A=2d-p=2t+1$. Differentiating and substituting the identity for $uu'$ gives
$$
(A'-2R)W=2(1+R)u+A-B'.
$$
The right side has degree below $p$, so both sides vanish. Consequently $A'=2R$ and $B'=2(1+R)u+A$. Since the remainder has degree below the characteristic, this last equation gives $\deg B\le d+2t+1$, including when $B$ is constant.

[Auxiliary](RangeSumDegreeGap/Auxiliary.lean), `auxiliary`. Put $D=Au'-Ru$. Substituting for $uu'$ and $u^2$ yields
$$
u(D-A)=R(Au-B),\qquad u(D-AR)=Au-RB.
$$
The identity $uD=Au+R(Au-B)$ bounds $\deg D$ by $4t+1$. We will also use this calculation for $t=0$ in `endpoint_shape`.

For $t>0$ neither difference vanishes identically.

* If $D=A$, cancellation gives $Au=B$. Differentiation gives $Au'=2u+A$, whereas the definition gives $Au'=Ru+A$. This forces $R=2$, contradicting $\deg R=2t$.
* If $D=AR$, then $Au=RB$ and $Au'=Ru+AR$. Differentiate $Au=RB$, substitute $A'$ and $B'$, and use the latter equation to obtain $R'B=(R-2R^2)u$. Multiply by $R$, substitute $RB=Au$ and cancel $u$. We get $2R^3=R^2-AR'$. The left side has degree $6t$ since $p$ is odd. The right side has degree at most $4t$.

[Divisibility](RangeSumDegreeGap/Divisibility.lean), `detector_dvd`, `gap_bound`. Differentiating $uF'=RF$, multiplying by $R$ and substituting for $RF$ yields
$$
RF'(u'-R)=u(R'F'-RF'').
$$
Modulo $u$, the two differences $D-A$ and $D-AR$ equal $AF'$ and $A(u'-R)$, respectively. Thus
$$
u\mid R(D-A)(D-AR).
$$
This retains all factor multiplicities. Whenever both differences are nonzero, the degree of the product gives $d\le 2t+2(4t+1)=10t+2$.

(`range_sum_gap`.) If $t>0$ and $18t<p-1$, then $d+2t+1=(p+3)/2+3t<p$, as required above. From $(p+1)/2+t=d\le10t+2$ we conclude $18t+1<p\le18t+3$. The only odd possibility is $3(6t+1)$, composite since $t>0$. Hence $t=0$ or $9\deg h\ge5(p-1)$.

## 3. Classification and the uniform bound

[Endpoint](RangeSumDegreeGap/Endpoint.lean), `endpoint_shape`, `endpoint_linear`, `endpoint_value`. Suppose $t=0$ and $p\ge5$. Now $d=m+1>2$, $d+1<p$ and $R=r$ is a nonzero constant. The division above gives $\deg A=1$ and $\deg D\le1$. If both differences were nonzero, `gap_bound` would give $d\le2$. Hence $D=kA$ for $k=1$ or $k=r$. Write $A=2rY$ with $Y=X-b$, using $A'=2r$. We have
$$
2Yu'-u=2kY.
$$
In particular $u(b)=F(b)=0$. The product defining $F$ then shows $h(b)\ne0$.

(`endpoint_shift`, `endpoint_euler`.) Substitute $u'=r+1-h$ and differentiate the preceding equation. This gives $2Yh'+h=r+1-2k$. In the translated polynomial $h(X+b)$, the coefficient of $X^i$ for $0<i<m$ is killed by the nonzero scalar $2i+1$, so it is zero. Only the constant and the term of degree $m$ remain. Thus $h=a+c(X-b)^m$ with $a,c\ne0$.

[Families](RangeSumDegreeGap/Families.lean), `sign_power`, `flip_power`, `scale`, `paired_sum`. For $x\ne0$, $(x^m)^2=1$. Since the unit group is cyclic of order $p-1>m$, a generator $z$ has $z^m\ne1$ and hence $z^m=-1$. Translation and multiplication by $z$ permute the inputs. Pairing the sum with its reindexed copy exchanges the two signs away from the center, so
$$
2p=2[a]+(p-1)([a+c]+[a-c]).
$$
(`values`, `half_val`.) The last parenthesis is either one or two since $0<[a]<p$. In the former case $[a]=(p+1)/2$ and in the latter $[a]=1$. Both off-center representatives cannot be positive, since then both would be one, forcing $c=0$. Thus $c=\pm a$.

(`classify`, `half_mul`, `exceptional_iff`, target `classification`.) Absorb the sign by scaling the translated variable by $1$ or $z$. At $p=3$ the degree is one and every linear polynomial of positive degree is $1+(aX+b)$ with $a\ne0$. Conversely each of $1+X^m$ and $(1+X^m)/2$ has degree $m$. The paired sum gives range sum $p$ for each, using $[1/2]=(p+1)/2$ and $1/2+1/2=1$ in the field. Invertible affine input substitutions preserve both degree and sum.

(`gap_outside_families`, `uniform_gap`, target `gap`.) The classification removes the equality case of the degree dichotomy outside those families. When $\deg h\ge p$, the claimed inequality follows directly.

## 4. Sharpness

[Sharpness](RangeSumDegreeGap/Sharpness.lean), `sharpExample`, `sharp_example`, target `sharpness`. At $p=19$ take
$$
5+17X^2+6X^4+3X^6+14X^8+15X^{10}.
$$
Its leading coefficient is nonzero and it is even. Direct evaluation at $0,\ldots,9$ gives $5,3,1,1,0,0,0,2,0,0$, so the full sum is $5+2(3+1+1+2)=19$. The degree is $10>9$ and $9\cdot10=5(19-1)$.

## 5. The exact eventual proposal

[Cubic](RangeSumDegreeGap/Cubic.lean), `power_sum_zero`, `power_sum_top`, `sum_eval_zero`, `sum_eval_top`. Over the prime field the sum of $x^i$ is zero for $0\le i<p-1$ and $-1$ for $i=p-1$. Thus summing evaluations gives zero below degree $p-1$ and the negative of the leading coefficient at degree $p-1$.

(`fibrePoly`, `fibre_eval`, `fibre_moment`, `fibre_sum`.) For any map $f$ put
$$
h(Y)=\sum_x(1-(Y-f(x))^{p-1}).
$$
Each summand indicates $Y=f(x)$, so $\sum_y h(y)y^j=\sum_x f(x)^j$. If any such moment is nonzero, $f$ cannot be constant. Every fibre then has size below $p$, so the lifts count the fibres exactly and sum to $p$.

(`fibre_degree`.) Let $r\le p-1$ be the least index with nonzero moment. If $\deg h<p-1-r$, summing $Y^rh$ gives zero, a contradiction. If $\deg h>p-1-r$, the index $p-1-\deg h$ is nonnegative since the indicator polynomial has degree at most $p-1$. This index is below $r$ but gives a nonzero sum by the degree-$p-1$ calculation. Therefore $\deg h=p-1-r$.

(`cubic_lower_moments`, `cubic_first_moment`, `cubic_profile`, target `cubic`.) Take $p=3k+2$ with $k\ge3$ and $f(x)=x^3+x$. The moments through $k$ vanish by degree. At $k+1$ the exponents in the binomial expansion are $k+1+2i$, $0\le i\le k+1$. The term $i=k$ has exponent $p-1$ and coefficient $k+1$. The higher term $x^{p+1}$ agrees with $x^2$ on the field and sums to zero. Thus the moment is $-(k+1)\ne0$. The degree is $2k$ and the integer range sum is $p$.

[Thirds](RangeSumDegreeGap/Thirds.lean), `factor_two_mod_three`, `arbitrarily_large_two_mod_three`, `no_two_thirds_cutoff`, target `no_cutoff`. Any positive integer congruent to two modulo three has a prime divisor in that class. Removing a prime factor congruent to one preserves the residue and decreases the number. Apply this to $3M!-1$ with $M=N+10$. No prime at most $M$ divides it. For the resulting $p>N$ use `cubic_counterexample`, the existence consequence of `cubic_profile`. Its degree exceeds $m$, so `exceptional_iff` excludes both families. Finally
$$
2k=\lfloor 2(p-1)/3\rfloor,\qquad 3(2k)=2(p-1)-2.
$$
This disproves the exact eventual inequality. These examples leave two questions unresolved for nonconstant polynomials of range sum $p$ outside the exceptional families. Does the eventual floor bound hold? Does the eventual bound hold for every fixed coefficient strictly between $5/9$ and $2/3$, with the cutoff allowed to depend on that coefficient?
