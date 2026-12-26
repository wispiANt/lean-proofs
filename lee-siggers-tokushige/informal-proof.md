# Why one block suffices, and when two thresholds do better

Let $q=1-p$. Until the endpoint discussion assume $0<p<1$. Write
$P_m(i)=\binom mi p^{m-i}q^i$ and $H_m(i)=\sum_{k=0}^iP_m(k)$.
These count omissions. Use $H_m(-1)=0$ for the empty initial sum.
Let $G_j=H_{t+2j}(j)$. All indices of actual models are nonnegative integers.
The [statements](Challenge.lean) use the names in the [README](README.md).

## 1. Models and reductions

A model on a block of size $t+2j$ permits at most $j$ omissions from that block. Any two members jointly omit at most $2j$ labels, leaving at least $t$ common ones. Summing over unused coordinates contributes a factor of one. Thus two copies of the model give $G_j^2$. Similarly, on $n=t+i+j$ labels, $D_n(i)$ and $D_n(j)$ are cross-$t$ and give $H_n(i)H_n(j)$.

The two-label binomial recurrence in [Weights](LST/Weights.lean) gives
$$
(j+1)(G_{j+1}-G_j)
=qP_{t+2j}(j)\big(p(t+2j+1)-(j+1)\big).
$$
Below half bias the expression in parentheses decreases strictly with $j$. Its sign change gives exactly the two inequalities defining a winning index. At a zero both adjacent indices win. The least index at which the expression is nonpositive exists by the Archimedean property. The proof in [Range](LST/Range.lean) handles $j=0$ separately.

An empty family gives zero. For nonempty families, taking upward closures preserves the cross condition, and every new set has positive weight. Hence equality at a positive maximum requires both original families to be increasing. For $t\ge2$ apply the same shift to both families. Within each orbit swapping labels $i<j$, move a lone member toward $i$. The only possible new conflict would involve a moved set losing a common $j$. The other family must then have retained a set with $j$ but without $i$, hence also its swap. Testing the preimage against that swap rules out the conflict. Shifts preserve sizes and measures. Each effective shift decreases the sum of the labels over both families. [Shift](LST/Shift.lean) implements this as induction.

For the dimension-independent result take the largest winner $s$, put $K=t+s$, $M=K+s$, $C=G_s$. If necessary adjoin unused coordinates before applying the large-dimension bound. A block describing a padded family cannot contain an added coordinate. Otherwise a subset of the other block labels just one short of the threshold changes membership when that coordinate is inserted. [Padding](LST/Padding.lean) removes these coordinates afterward.

## 2. A bound between adjacent thresholds

Remove the last label from a shifted increasing family. Its absent and present sections $A_0,A_1$ satisfy $A_0\subseteq A_1$, and every immediate extension of a member of $A_1$ lies in $A_0$. The pairs $(A_0,B_1)$ and $(A_1,B_0)$ are still cross-$t$.

On $m$ remaining labels, set $x_i=\mu_p(A_i)$. For each $k>0$ the expression
$$
(m+1-k)p x_1-kq x_0
$$
is bounded above by its value for the two thresholds of minimum sizes $k+1,k$ respectively, provided the absent section excludes the empty set. To see this, charge each immediate extension its atom weight divided by its size for every predecessor in the present section. The charges total at most $x_0$. On subtracting the resulting lower bound on $kq x_0$, the coefficient of a size-$a$ present atom has the sign of $a+1-k$. The threshold therefore maximizes the score. Equality saturates every charged upper bound, so every deletion of a member of $A_0$ belongs to $A_1$. This and the extension property permit all single exchanges at the minimum occupied size. Increasingness fills the higher layers. The precise consecutive-threshold conclusion is proved in [Jump](LST/Jump.lean).

Write $L_m(i,u)=H_m(i)-(1-u)P_m(i)$ for $0\le u\le1$. For $0\le i<m$, substituting $k=m-i$ gives
$$
 x_0\le L_m(i,u)\quad\Longrightarrow\quad x_1\le L_m(i+1,u).
$$
Equality on the right forces equality on the left and the threshold structure above ([Levels](LST/Levels.lean)).

## 3. The common interval induction

For $t\ge2$ put $z=p/q$, $e_i=(i+1)/(t+i)$ and $b_i=\min(z,e_i)$.
Define $f_0=1$, $f_{j+1}=f_j e_j/b_j$, $R_m(j)=f_jP_m(j)$ and $T_m(j)=\sum_{a\le j} R_m(a)$. These factors stay at one as long as the successive $e_j$ do not exceed $z$. Increasing factors imply
$T_{m+1}(j)\ge T_m(j)-q R_m(j)$ by Pascal's identity.

Let $g_c(u)=u/(c+(1-c)u)$ and $h_c(u)=1-g_c(1-u)$. For $N=t+i+j+1$, $e_i\le z$ and $c=e_i b_j$, [ShortGraph](LST/ShortGraph.lean) proves
$$
 x=\mu_p(A)\ge H_N(i)+uP_N(i+1)
 \quad\Longrightarrow\quad
 y=\mu_p(B)\le T_N(j)+R_N(j+1)(1-g_c(u)).
$$
This holds for nonempty shifted increasing cross pairs. The inequality in the premise allows testing a smaller first mass. When $e_j\le z$ the right side uses the ordinary binomial levels.

Here are details of the induction. Put $m=N-1$, $X=H_m(i)$, $Y=T_m(j)$, $w=(i+1)/N$, $\nu=(t+i)/N$, $\beta=b_j(1-w)$. Then $w=e_i\nu$ and $\nu+\beta\le1$. Pascal and adjacent atom ratios give
$$
\begin{aligned}
 qP_m(i)&=wP_N(i+1),&pP_m(i+1)&=(1-w)P_N(i+1),\\
 pR_m(j+1)&=\nu R_N(j+1),&qR_m(j)&=\beta R_N(j+1).
\end{aligned}
$$
At the tested first mass $x'$ the two section inputs may be reduced to $\min(x_0,x')$ and the value that makes their weighted mean $x'$. They remain ordered and retain the jump implication. At $x'=x$ no reduction occurs. The jump bound and the mean put both inputs between $X-P_m(i)$ and $X+P_m(i+1)$.

The induction hypothesis bounds the opposite mass at $X-aP_m(i)$ by $Y+R_m(j+1)h_l(a)$ and at $X+bP_m(i+1)$ by $Y-R_m(j)g_r(b)$. Here $l=e_{i-1}b_j<c$ and $r=e_i b_{j-1}\le c$ when defined. At a missing neighbor use $c/2$. When $i=0$, every set has size at least $t$, which bounds the opposite mass on the left. When $j=0$, the same size condition forces the right distance to vanish. For $i>0$ the induction hypothesis on $(i-1,0)$ at parameter one then bounds the opposite mass by $T_m(0)$. For $i=0$ the size condition alone suffices on both sides. If a lower section is empty, shifting forces the corresponding family to contain just the full set. The minimum size bound on the other family then suffices. These boundary arguments are in [Interval](LST/Interval.lean).

Subtract $Y$ and divide by $R_N(j+1)$. It suffices to bound the resulting opposite average by $1-g_c(u)-\beta$.

* With both inputs on the left, let their distances be $a\ge b$ in units of $P_m(i)$. Put $U=a+zb$, so $u=w(1-U)$. The average is at most $\nu(h_l(a)+h_l(b)/z)\le\nu h_{b_j}(U)$.
* On the right take distances $a\le b$ in units of $P_m(i+1)$. Put $V=b+a/z$, so $u=w+(1-w)V$. The upper bound is $-\beta(g_r(b)+zg_r(a))\le-\beta g_{e_i}(V)$.

For either inequality, fix $U$ or $V$. Convexity of $h$ and concavity of $g$ reduce the check to one distance zero and the two distances equal. At zero use monotonicity in the parameter. At equal distances clear the positive denominators. On the left the two signs are $zb_j-l>0$ and $z^2-l>0$. On the right they are $ze_i-r\ge0$ and $z^2-r\ge0$. [Arc](LST/Arc.lean) keeps the strictness conditions. The two resulting bounds are at most $1-g_c(u)-\beta$ by $w=e_i\nu$, $\beta=b_j(1-w)$ and $\nu+\beta\le1$.

* For a strict crossing with distances $a,b>0$ on opposite sides, the jump gives $a+b\le1$ and $u=w(1-a)+(1-w)b$. On $a+b=1$ the bound $\nu h_l(a)-\beta g_r(b)$ is strictly smaller than the target because $l<c$, $r\le c$, and $b=u$. At fixed $u$, interpolate between this boundary and the point with one distance zero. Convexity preserves strictness because the boundary receives positive weight.

[Splice](LST/Splice.lean) and [Crossing](LST/Crossing.lean) implement these comparisons. At an actual input, equality at an endpoint either saturates the section jump or has identical first sections. In the central case $e_j\le z$, the parameter on the right is strictly smaller than $c$. Identical sections then require $u=w$ and their mass is $X$. Conversely, a saturated jump forces a full threshold. Equal masses of nested sections force the sections themselves to coincide.


## 4. Passing from a block to all dimensions

Return to $0<p<1/2$ and the largest winner $s$. Put $w=z^2$, $D=P_M(s)$ and $C=H_M(s)$. Define $X_d=H_M(s-d)$, continuing by zero after $s$, and
$$
 V_0=C,\quad V_{d+1}=V_d+D Q_d/w^{d+1},
 \qquad Q_0=1,\quad Q_{d+1}=Q_d\frac{(K-d-1)_+}{K+d+1}.
$$
Here $a_+=\max(a,0)$. Since $e_i\le z$ for $i<s$ and $e_i>z$ thereafter, the raised sums of section 3 at $s+d$ are exactly $V_d$ while the index fits. This follows by cancelling the extra factor in successive atom ratios. [TailEstimate](LST/TailEstimate.lean) also enlarges $c$ to $w$ on intervals to the left of $C$, which weakens the upper bound. For a nonempty first section take $0\le d\le s$, $0<u\le1$ and $p^M\le x\le C$. At $d=s$ this forces $u=1$. Along $x=(1-u)X_{d+1}+uX_d$, the opposite mass $y$ satisfies
$$
 ((1-u)w+u)y\le(1-u)w V_{d+1}+uV_d.
$$
At the first nonempty level $p^M$ use the minimum size bound instead.

For tail labels outside the first $M$, take a subset $a$ for the first family and its tail complement for the second. Any common labels must now occur in the first $M$. Write $x,y$ for the two section masses and $X=x/C,Y=y/C$. The original measures divided by $C$ are respectively $\mathbb E_p X$ and $\mathbb E_q Y$. In particular $Y$ decreases with $a$.

Define a positive weight $U$ at a nonempty section by linear interpolation in $x$ between the values $w^{s-i}$ at $H_M(i)$. If the section is empty let $d$ be the fewest additional tail labels needed to make a member possible, capped at $t$, and set $U=w^{s+d}$. Adding a tail label gives
$q^2 U_0\ge p^2 U_1$. Indeed the jump inequality limits the rise by one level at the same interpolation fraction. The distance for empty sections falls by at most one, and the first possible nonempty neighbor contains only the full block. This is the edge estimate in [TailApplication](LST/TailApplication.lean).

The second estimate is pointwise. With $\rho=(1-w)C/D$, for $0<\alpha\le1$ it reads
$$
 \Delta=U(1-\alpha Y)-(\rho+(1-\rho)\alpha)(X-\alpha)\ge0.
$$
Equality requires $\alpha=1$ and $X\le1$. Section 5 supplies the proof.

To see why these estimates suffice, order the families so that $A'=\mathbb E_p X\le B'=\mathbb E_q Y$. Inducting on tail coordinates gives
$$
 (\mathbb E_p U)(\mathbb E_q Y)\le\mathbb E_p(UY).
$$
The difference contributed by the two section averages is
$(q^2U_0-p^2U_1)(Y_0-Y_1)\ge0$, with each average taken at its corresponding bias. For $\alpha=\min(1,A')$ the expected gap is bounded above by
$$
 (1-\alpha B')\mathbb E_p U-(\rho+(1-\rho)\alpha)(A'-\alpha).
$$
If $A'>1$ this is negative. Hence $\alpha=A'$ and $A'B'\le1$. Equality forces every pointwise gap to vanish, since every tail has positive mass. Thus $\alpha=1$, $X\le1$ everywhere and its average is one, so $X=1$ everywhere. The gap then gives $Y=1$ everywhere too. See [Tilt](LST/Tilt.lean) and [Tails](LST/Tails.lean).

## 5. Proof of the pointwise estimate

At the left knots use $X=X_d/C$, $Y=V_d/C$, $U=w^d$. Write $D_d=P_M(s-d)$ with the zero continuation. Put
$$
 T_d=(D_d-(1-w)X_d)/D,\qquad \kappa=T_0=1-\rho.
$$
This $T_d$ is the auxiliary sequence named `Tseq` in [Ratios](LST/Ratios.lean), distinct from the raised sums in section 3. Let $L_0=1$ and give $L$ successive ratios $(s-d)_+/(z(K+d+1))$. They decrease and are bounded by the corresponding ratios of $Q$, using $s\le z(K-1)$. Consequently $L_{d+j}\le L_dL_j$, $L_d\le Q_d$ and $D_d=D w^d L_d$. Summing gives $X_d\le w^d L_d C$, hence $T_d\ge\kappa w^d L_d$. Also
$T_d-T_{d+1}=w^{d+1}(L_d-L_{d+1})\ge0$ and the sequence eventually vanishes. The initial drop is strictly positive, so $\kappa>0$.

The step in [RootStep](LST/RootStep.lean) and [Survival](LST/Survival.lean) is
$$
 \sqrt{\kappa T_d}-\sqrt{\kappa T_{d+1}}
 \le \frac{1+z}{2}(\sqrt{Q_d}-\sqrt{Q_{d+1}}).
$$
For $d\le s$ put $c,b$ equal to the square roots of the ratios of $L,Q$. The difference of squares on the left is $\kappa w^{d+1}L_d(1-c^2)$. The sum of the roots is at least $\kappa z^d\sqrt{L_d}(1+zc)$. Use $\sqrt{L_d}\le\sqrt{Q_d}$ and the ratio inequality
$z^{d+2}(1-c^2)\le(1+z)(1-b)(1+zc)/2$ proved in `root_ratio`. After $s$ the left side is zero. Summing yields $\sqrt{Q_d}\le\rho+\sqrt{\kappa T_d}$.

Now set $E=U-\rho X$, $F=U(1-\rho+\rho Y)$. The quantity $\rho\Delta$ is the affine function
$$
 (\rho+(1-\rho)\alpha)(\rho\alpha+E)-\alpha F.
$$
At $(T_d,Q_d)$ its value is
$$
 \rho(\sqrt{T_d}-\alpha\sqrt\kappa)^2+
 \alpha\big((\rho+\sqrt{\kappa T_d})^2-Q_d\big)\ge0.
$$
The knot pairs $(E,F)$ start at $(T_0,Q_0)$ and update by multiplying the old pair by $w$ and adding $(1-w)(T_d,Q_d)$. The positive contribution from the starting knot forces $\alpha=1$ in equality. Between knots $X,U$ interpolate linearly and section 4 supplies a linear upper bound on $UY$. If the first section is empty, the other must have sets of size at least $t-d$, hence $y\le H_M(2s+d)\le V_{s+d}$. This uses the same zero-continued knots ([Knots](LST/Knots.lean), [LocalLeft](LST/LocalLeft.lean)).

For $x>C$, testing at $C$ forces $y\le C$. [Mirror](LST/Mirror.lean) proves $x-C<U(C-y)$. At the knots this follows from the left estimate with $\alpha=1$ and the strict comparison $H_M(s+d)<V_d$ for $1\le d\le K$. Between knots, when the opposite weight $W$ satisfies $UW\le1$, the product of the two interpolation scales bounds $y$ by the reflected left interval, and interpolation preserves strictness. Zero opposite mass satisfies the same bound. For $UW>1$, exchanging the sections gives $W(x-C)\le C-y$, enough for strictness. Finally the right-hand atom ratios give $U-\rho X\ge1-\rho$. Splitting the gap into $\alpha[U(1-Y)-(X-1)]$ and $(1-\alpha)[U-\rho X-(1-\rho)\alpha]$ proves strict positivity.


## 6. Recovering the winning family

Restrict both families to the first $M$ labels with empty tail. By section 4 each restriction has mass $C$. For $s=0$ both must consist of the full block. For $s>0$ test section 3 at the right endpoint with $i=s-1,j=s$. The right side there is $C$. Apply the contact conclusion to both orders of the pair.

If one family is $D_M(s)$, every member of the other must have size at least $t+s$. Indeed, delete up to $s$ of its labels from the full block and test against the resulting member of the first family. Matching masses force equality with the threshold. Otherwise both ignore the last coordinate. Removing it gives the symmetric interval $i=j=s-1$ with parameter $u=p$, by Pascal's identity. Here $e_i\le z$ implies $1-g_{e_i^2}(p)\le p$. Since both masses equal $C$, the bound must be sharp. The parameter is interior, so both ignore the next coordinate as well. The remaining even-dimensional pair is at the full knot with index $s-1$, where the ignored-coordinate alternative would require $z<e_{s-1}$. Hence the common smaller block is forced. Its mass equals $G_s$, so the two indices tie. See [CoreEquality](LST/CoreEquality.lean).

Increasingness supplies the full cylinder on the recovered block. Its mass already equals the original mass, so no extra set can occur. To reverse a simultaneous shift, only the case where the recovered block contains the favored label and misses the other can change the block. Remove the favored label, leaving a set $J$ of size $t+2r-1$. Each $(t+r-1)$-subset of $J$ can be completed by one of the two labels in each original family. Two such subsets covering $J$ meet in $t-1$ points, hence opposite completions on opposite sides are impossible. Adjacent subsets have a common partner covering $J$ with either one. This follows by including the union of their complements and filling to size $t+r-1$, possible for $t\ge2$. Single exchanges connect the subsets. The same label works throughout, and increasingness and the preserved measure give exactly the common block. [Reverse](LST/Reverse.lean) proves the descent. Together with section 1 this proves the main result for $t\ge2$.

## 7. The fixed-dimension comparison

Let $n\ge t\ge2$, $i=\lfloor(n-t)/2\rfloor$. If $z<e_i$, then $p<1/2$ and a winner of index at most $i$ exists. Use the main theorem, since that block fits. In the remaining case $z\ge e_i$, order the shifted families so that $x\le y$.

We first exclude $x<H_n(i)$ by a direct comparison in the given dimension. Return to the notation $R,T$ of section 3, omitting the subscript $n$. For $a<b$, $n=t+a+b+1$ and $e_a\le z$, [FiniteRatios](LST/FiniteRatios.lean) proves
$$
 H(a)R(b+1)<P(a+1)T(b),\qquad
 e_a b_b H(a+1)R(b+1)\le P(a+1)T(b).
$$
Here $b_b=\min(z,e_b)$. In fact the backward atom ratios at indices $k+1$ and $j+1$ are
$$
 z(k+1)/(n-k),\qquad z b_j(t+j)/(n-j)
$$
for ordinary and raised atoms respectively. When $k\le j$ and $e_k\le z$, the second is at least the first, strictly for $k<j$. The normalized sums $H(k)/P(k)$ and $T(j)/R(j)$ update by multiplying by the corresponding ratio and adding one. Induct from the left boundary, where the first normalized sum is one. This proves the first comparison using the strict last step. For the second compare normalized sums at $a+1,b$ and use $e_a b_b\le z b_b(t+b)/(n-b)$.

For $x=H(a)+uP(a+1)$ insert the interval bound on $y$. Clearing the positive denominator and factoring out $1-u$ leaves a linear inequality in $u$ whose two endpoint checks are precisely the displayed comparisons, the first multiplied by $e_a b_b$. Thus for $u<1$ the product is strictly less than $H(a+1)T(b)$. Repeating the endpoint comparison up to the balanced knot proves
$x y<H(i)H(n-t-i)$ for $x<H(i)$, since $T(n-t-i)=H(n-t-i)$. [FiniteProduct](LST/FiniteProduct.lean) handles $i=0$ by the minimum mass $p^n$.

If $n=t+2i$, testing at $H(i)$ bounds $y$ by $H(i)$, leaving only $x=y=H(i)$. The even-knot argument in section 6 gives the common full model because $z\ge e_i$. For $n=t$ use the size bound directly.

If $n=t+2i+1$, testing at $H(i+1)$ would force $y\le H(i)$, so $H(i)\le x<H(i+1)$. Write $B=H(i)$, $P=P(i+1)$, $a=e_i$, $x=B+uP$. The symmetric interval gives $y\le B+(1-g_{a^2}(u))P$. The product on this curve equals
$$
 (1-W)B(B+P)+W\left(B+\frac{a}{1+a}P\right)^2,\qquad
 W=\frac{u(1-u)(1+a)^2}{a^2+(1-a^2)u}.
$$
The denominator minus the numerator of $W$ is $(a-(1+a)u)^2$. Hence this is a convex combination. The second value is $G_i^2$ by Pascal, since $a/(1+a)=(i+1)/n$.

The product can attain the larger value only with equality in the interval bound. At $u=0$ the threshold conclusion and the partner test in section 6 give $D_n(i),D_n(i+1)$. At an interior contact $u=(i+1)/n$, both masses equal $G_i$ by symmetry of the curve at this parameter. Applying the contact conclusion in both orders removes the last coordinate. The even-knot argument gives a common block on the remaining coordinates. This also excludes other optimizers when the two candidate values are equal ([FiniteOdd](LST/FiniteOdd.lean)).

All full thresholds are fixed under shifting and have only themselves as preimages, since shifts preserve each layer count. For blocks use section 6. [FiniteChoice](LST/FiniteChoice.lean) realizes every listed entry, and [FiniteMany](LST/FiniteMany.lean) applies the bound to each such witness. Hence the selected value dominates the entire list. Conversely every listed realization with that value is optimal, in either order.

## 8. One common point and endpoint biases

For $t=1$, $0<p<1/2$, [Curve](LST/Curve.lean) and [Star](LST/Star.lean) bound $y$ by
$F(x)=p^2(1-x)/(p^2+(1-2p)x)$. Induct over coordinates using the two mixed sections. For $x_0\le x_1$ the difference
$F(qx_0+px_1)-qF(x_1)-pF(x_0)$ is a positive factor times
$(x_1-x_0)(q^2x_0+p^2(1-x_1))$. In the reverse ordering the absent-absent bound also applies and $F$ decreases. Now $p^2-xF(x)$ equals $p^2(x-p)^2/(p^2+(1-2p)x)$. Equality gives $x=y=p$. A sharp split either puts all members through the split label or preserves the equal section masses. In the latter case induction gives stars, and the absent sections test their singletons against each other, forcing the same center. Two copies of a star attain $p^2$.

At half bias, $B$ is contained in the complement dual of $A$. This bounds the sum by one, hence the product by $1/4$. Equality requires both measures to equal $1/2$ and the inclusion to be equality. Cross-intersection with one's dual is equivalent to being increasing. Odd binomial symmetry gives $G_r=1/2$ for every $r$ at this bias. A star supplies a witness when $n\ge1$ ([Endpoint](LST/Endpoint.lean)).

For $1/2<p<1$, replace $B$ by the dual for an upper bound on the sum. Each set contributes its own weight if it belongs to $A$ and its complement's weight otherwise. The heavier choice forces every strict majority into $A$ and excludes every strict minority. The sum bound is twice the majority mass plus the middle-layer mass. To attain the square of half this sum, the two measures must agree and $B$ must be the dual. Since middle atoms have equal weight, exactly half the middle layer belongs to $A$. Conversely every such choice works. Choosing the middle sets containing a specified label gives exactly half by complementation, including when the layer is empty ([Majority](LST/Majority.lean)).

Finally, if $n<t$ one family must be empty. At zero bias the empty set alone has positive weight and cannot occur on both sides. At unit bias only the full set has positive weight, and when $n\ge t$ the two singleton families consisting of this set are admissible. [Finite](LST/Finite.lean) assembles the cases.
