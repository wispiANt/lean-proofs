# Energy and concentration on sign cubes

All expectations are uniform. Write $X=x^TBx-\operatorname{tr}B$. Since $x_i^2=1$, $X$ is a sum of mixed products $x_ix_j$. In particular it is even under the antipodal map and has zero mean. The argument also works for nonsymmetric matrices, because each pair uses only $B_{ij}+B_{ji}$. We first give the concentration estimate used in both proofs.

## 1. A linear estimate

The two-slope estimate is labeled CLOSED (2) in the Lean comments.

For $L=a\cdot x$ and a set $U$ of mass at most $\rho\le3/10$, we claim

$$
E[1_U L^2]\le C(\rho)E L^2,\qquad
C(\rho)=\frac34+
\begin{cases}\frac43(\rho-\frac14)&\rho\le1/4,\\
\frac75(\rho-\frac14)&\rho>1/4.
\end{cases}
$$

At $\rho=1/4$, equality for a nonzero form requires exactly three nonzero coefficients of the same absolute value. The set consists exactly of the assignments on which their signed contributions agree.

To reduce the coefficient range, let $N$ be the number of assignments, $M=\sum_U L^2$, $b_i=\sum_U Lx_i$, and $S=\sum a_i^2$. Orthogonality gives $\sum L^2=NS$. Suppose $M\ge CNS>0$. Then $a\cdot b=M$, so $\|b\|^2\ge M^2/S\ge CNM$. Also $b_i^2\le |U|M$. Normalize $b$ to squared length three. Each new squared coordinate is at most $3\rho/C$, hence at most

$$
u=1+\frac{32}{15}(\rho-1/4)_+\le6/5.
$$

The restricted squared mass for this normalized form is at least $3\|b\|^2/M$ by Cauchy applied to $\sum_U L(b\cdot x)=\|b\|^2$. Thus an upper bound $3CN$ in this range proves the claim. At equality $a$ and $b$ are proportional by equality in Cauchy. This transfer only requires one application of the restricted second-moment matrix.

### The trigonometric bound

Write $d=14/15$, $\theta=\arccos d$, $T_j(\cos t)=\cos(jt)$, $e=T_3(d)$. Take
$P=\sum_{j=0,2,3,4,8,13} c_jT_j$ with $c_3=c_{13}=1/50$, $c_4=39/50$, $c_8=-14/125$ and $c_2,c_0$ fixed by $P'(e)=P(e)=0$. Put $k=\theta\sin\theta\,P'(d)/2$, $R=1+P(d)/k$. We use

$$
P(\cos(\theta y))\ge \max(0,P(d)+k(1-y^2)).
$$

Polynomial identities give a positive quotient by $(z-e)^2$ on $[-1,1]$ and
$P(z)\ge P(d)+P'(d)(z-d)-2(z-d)^2$ for $13/20\le z\le1$.
On each rational subinterval the proof expands an affine pullback into nonnegative multiples of $x^i(1-x)^{m-i}$ and checks the endpoints. The comparisons $P'(d)>15$, $0<P(d)<31/10$ and $k>29/30$ settle $y^2\ge17/4$ by nonnegativity. Otherwise $x=|\theta y|\le1$ and $\cos x\ge13/20$. On $(0,1]$, $\sin t/t+5t^2/36$ decreases by differentiation. Comparing at $t=\theta$ yields
$$
\cos x\ge d-\frac{\sin\theta}{2\theta}(x^2-\theta^2)+\frac5{144}(x^2-\theta^2)^2.
$$
The correction dominates $2(\cos x-d)^2$ after multiplication by $P'(d)$ since $|\cos x-d|\le |x^2-\theta^2|/2$. This proves the bound.

For $v>0$ define $H(v)=\sum_{j>0}|c_j|\,|\cos(j\theta v)|^{3/v^2}$ using the five frequencies above and set $K=3P(d)/4-c_0$. The scalar estimates are

$$
H(v)\le K\quad(0<v\le1),\qquad
H(v)\le K+(v^2-1)/25\quad(1<v\le\sqrt{6/5}),
$$

with strict inequality for $v<1$ in the first estimate. Here is how Lean checks them.

* Put $s=15(1-\cos(\theta v))$, $J=|T_j(1-s/15)|$. For $v\le1$, $0<s\le1$ and $3/v^2\ge3+(279/92)(1-s)/s$. This follows by differentiating $(1-\cos t)/t^2+(1-\cos t)/12$ and comparing at $\theta v,\theta$. Equality $s=1$ forces $v=1$.
* Write $V(t)=1+t/2+t^2/3+t^3/4$ and $E(z)=(\sum_{i=0}^4 (z/4)^i/i!)^4$. The inequalities $-\log J\ge(1-J)V(1-J)$ and $1+z\le E(z)\le\exp z$ for $z\ge0$ imply $J^{3/v^2} E((1-s)r)\le J^3$ for $0\le r\le (279/92)(1-J)V(1-J)/s$. At zero the power vanishes.
* For $0\le x=1-s\le1/512$, let $q=|T_j(d)|$. Polynomial bounds give $J\le q+bx$ and a constant lower rate $r$. The cubic comparisons $(q+bx)^3\le(q^3+mx)(1+rx)$ use rational coefficients in LinearNear. The weighted constant terms sum to $K$ and the weighted slopes have negative sum. This preserves contact at $x=0$.
* On $[1/512,1]$ write $T_j(1-s/15)=1-s\,t_j(x)$. Each $t_j$ has nonnegative power coefficients. Bounds at both endpoints of a box therefore give upper bounds for $J$ and lower bounds for $(1-J)/s$ at every admissible point. One may always use $J\le1$. FarTerms verifies the polynomial identities, and Far checks the integer inequalities for the envelope, the rate and the weighted power. FarTree uses 988 leaves on a grid of denominator $2^{28}$. Each leaf bounds the weighted sum strictly below $K$. Each split covers both closed halves. The expression divided by $s$ is only used for $s>0$.
* For $v>1$, $1<s\le v^2$. The analogous differential comparison with coefficient $1/5$ gives $3/v^2\ge3-b$ with $b=31(s-1)/(10s)$. For $0\le b\le1$, bound $J^{1-b}$ above by its cubic Taylor polynomial in $1-J$ at zero. Differentiation proves the bound and monotonicity. Multiply by $J^2$ and clear $s^3$. Two polynomial checks split $s-1\in[0,1/5]$ at $7/50$ and prove the bound with $(s-1)/25$.

For a normalized linear form $Y$ of squared coefficient length three, independence gives $E\cos(j\theta Y)=\prod_i\cos(j\theta a_i)$. Apply weighted AM–GM with weights $a_i^2/3$ to the absolute products. Zero coefficients contribute factors one. This is the cosine averaging method of Cao and Xiao, §4.2. It yields

$$
E P(\cos(\theta Y))\le c_0+\sum_{a_i\ne0}(a_i^2/3)H(|a_i|)
\le 3P(d)/4+(u-1)/25 .
$$

On the complement of $U$ use $Y^2\ge R-P(\cos(\theta Y))/k$. Nonnegativity of $P$ allows the full expectation in the error term. The result is $E[1_U Y^2]\le3C(\rho)$, using $3k\le P(d)$ and $P(d)+32/375\le16k/5$. At $\rho=1/4$, saturation forces every nonzero normalized coefficient to have magnitude one. There are three. Their sum has square nine on agreement and one otherwise. The agreement event has mass $1/4$, so saturation identifies $U$ exactly.

## 2. Open signs and equality

Use $D_i f(x)=(f(x)-f(x^i))/2$, where $x^i$ flips coordinate $i$. Walsh inversion and Parseval follow by multiplying out the two-point sums. A character on $S$ survives $D_i$ exactly when $i\in S$. Write $W_j$ for squared coefficient mass at level $j$, and $\mathcal E=\sum_i E(D_i f)^2=\sum_j j W_j$. Even functions have zero coefficients at levels one and three.

Set $f=X_+$, $A=\{X>0\}$, $p=\Pr(A)$, $m=Ef$, $b=Ef^2$. A nonzero centered form gives $b>0$. On an edge, the squared increment of the positive part is at most its increment times the increment of $X$. Summing and using $\sum_iD_i X=2X$ gives $\mathcal E\le2b$.

Suppose $p\le1/8$. The support of $D_i f$ lies in $U_i=A\cup A^i$, of measure at most $1/4$. Its level-two projection $g_i$ is $x_i$ times a linear form omitting $i$. The identity $E[g_iD_i f]=E[g_i^2]$ and the linear bound imply $E[g_i^2]\le3E[(D_i f)^2]/4$ by expanding the square of $g_i-3D_i f/4$ on $U_i$. Thus

$$
4(b-m^2)\le\mathcal E+2W_2=\mathcal E+\sum_i E[g_i^2]\le7\mathcal E/4\le7b/2.
$$

Since $m^2\le pb$, this forces $p=1/8$. At equality $f$ is constant on $A$ and the edge and projection inequalities are equalities. Some derivative has positive mass. For it the three signed linear contributions agree on $U_i$, and $g_i=3D_i f/4$ there. The projection is nonzero throughout $U_i$. At a point of $A$ the flipped point must be outside $A$ by constancy, hence the derivative is positive. This fixes the fourth sign. Agreement of those four switched coordinates has mass $1/8$, so the inclusion is equality.

Edge equality forces $X=0$ at every exterior neighbor of $A$. Fix the remaining signs and expand in the four selected signs. The eight odd-parity equations kill the constant and four linear terms and equate complementary pair coefficients. The six pair coefficients are independent of the remaining signs. The even patterns have values $2S$ or $2(2a-S),2(2b-S),2(2c-S)$ with $S=a+b+c$. Exactly the agreement patterns are positive precisely when $S>0$ and $2a,2b,2c\le S$. Counting those patterns proves the converse. The all-ones matrix of order four realizes equality. Negating the matrix handles the opposite tail.

## 3. Ties, parity and overlap

Append five unused signs. Add a positive multiple of the product of two fresh signs, smaller than every nonzero absolute value on the old cube (any positive multiple works if all values vanish). This removes all ties and preserves every nonzero sign. The new positive probability is at most the old nonnegative probability. It suffices to exclude $p\le2/15$ for tie-free forms. The argument applies also to the negative of the original matrix.

**Parity.** Each prescribed product of any four signs accounts for at least $3/64$ of the whole cube in the closed positive event. Indeed, the eight assignments of this parity fall into four antipodal pairs. Reversing all remaining signs identifies the probabilities within a pair. Choose the four representatives with first sign positive. The branches are $T+L_j+b_j$ with a common centered tail quadratic $T$. Only the constants need sum to zero, since each head pair product averages to zero. Reversing the orientation of a pair changes the sign of its linear term $L_j$. Write $p_j$ for the closed positive probability in that pair.

Use one fair sign to orient a representative. Its coordinates become signed copies of that sign, so the slice is quadratic with mean $b_j$. If $b_j\ge0$, centering and §2 give $p_j\ge1/8$, with the constant case immediate. To mix two representatives, use two independent fair signs. Orient by the first and choose the representative according to whether the signs agree. Each head coordinate is a signed copy of one of the two signs, so the mixture is again quadratic. Its mean is $(b_i+b_j)/2$. Thus $b_i+b_j\ge0$ gives $p_i+p_j\ge1/4$.

In each partition of the four branches into two pairs, the pair sums of constants add to zero. Choose one pair with nonnegative sum in each partition. The three chosen edges form a triangle or a star. In a triangle, adding the three pair bounds and dividing by two gives $\sum p_j\ge3/8$. In a star, if any leaf has a nonnegative constant, its singleton bound and a disjoint chosen pair give the same result. Otherwise only the center has a positive constant. Label it 1.

It remains to treat $d=b_1>0$ with $b_2,b_3,b_4<0$ and $1/8\le t=p_1<3/8$. Write $q=\Pr(T>0)$ and $M=ET_+=ET_-$. Pairing opposite tail assignments gives $2t\ge\Pr(T>-d)\ge\max(q,1-M/d)$. For each other branch write $c=-b_j$, $g=(T+L_j-c)_+$, $a=Eg$, $B=Eg^2$. Pairing again gives $a\ge M-qc$. For $p_j\le1/8$ the projection estimate of §2 after homogenization gives
$$
4(B-a^2)\le7\mathcal E(g)/4\le7(B+ca)/2 .
$$
The extra term comes from multiplying $g$ by the unshifted quadratic. Thus $B\le8a^2+7ca$ and Cauchy yields $a\le p_j(8a+7c)$, also immediate when $p_j>1/8$.

Put $A_0=d(1-2t)$, $h=7-16t$, $U_j=8A_0+hc$, $V_j=hp_j+2t$. Then $U_jV_j\ge7A_0$ by $a\ge A_0-2tc$ and the preceding inequality (for $p_j>1/8$ use $V_j\ge7/8$). Let $u=(\sum U_j)/3$ over these three branches. Multiply $U_jV_j\ge7A_0$ by $u^2$, use $7A_0(u-U_j)^2\ge0$ and divide by $U_j>0$ to get $u^2V_j\ge7A_0(2u-U_j)$. Summing and dividing by $u>0$ gives $63A_0\le(\sum U_j)(\sum V_j)$. Since $\sum U_j=d(31-64t)$, their probabilities sum to at least $3(3-8t)/(31-64t)\ge3/8-t$. Multiplying the four-branch sum by $1/8$ proves the parity claim.

**Overlap.** Rescale the tie-free quadratic so $Ef^2=1$. Put $\delta=1-m^2/p$, $e_i=E(D_i f)^2$, $d_i=\Pr(A\cap A^i)$, $V=\sum e_i d_i/p$. The projection argument now uses $\Pr(U_i)=2p-d_i$. With $\epsilon=p-1/8\ge0$, the two slopes in §1 give
$$
4(1-m^2)\le\sum_i(1+C(2p-d_i))e_i
\le2(7/4+14\epsilon/5)-4pV/3.
$$
Hence $V+3\delta\le36\epsilon/(5p)\le9/20$, so $0\le\delta\le3/20$. Also $z_i=1-E[f1_{A^i}]/m$ lies in $[0,1]$ and $\sum z_i\le4$. Indeed sum $\sum_i(X(x)-X(x^i))=4X(x)$ over $A$. Interior edges cancel and each crossing contributes at least the positive endpoint.

## 4. Excluding the remaining closed range

Order coordinates by decreasing energy. Put $s=\sum_{i>4} e_i$, $t=e_5$, so $s+4t\le2$. We compare two bounds on the energy left after fixing the leading signs.

In the Lean comments, (A) denotes the cell energy estimate, (B) the two-cell comparison, (C) the clipped edge count and (D) the variance bound. The “source algorithm” is the finite exclusion test at the end of this section.

**Cell energy.** A nonnegative function $g$ supported on mass $q$ has $\mathcal E(g)\ge\lambda(q)Eg^2$, where
$$
\lambda(q)=
\begin{cases}
3/2-2q & q\le1/2,\\
(u-\sqrt{u^2-8(1-q)})/2,\quad u=7/2-2q & q>1/2 .
\end{cases}
$$
Indeed the even nonconstant Walsh terms cost at least two and the odd terms at least one. Thus energy is at least $3Eg^2/2+E[g(y)g(-y)]/2-2(Eg)^2$. For small support use Cauchy and nonnegativity. Otherwise $\lambda<1$. On the support with antipode absent (mass $w\le1-q$) the cost before subtracting the mean term is $3/2$. Where both are present split into even and odd parts with costs two and one. The odd part has mean zero. After subtracting $\lambda Eg^2$, weighted Cauchy absorbs the mean term since
$$
2\left(\frac{w}{3/2-\lambda}+\frac{q-w}{2-\lambda}\right)
\le2\left(\frac{1-q}{3/2-\lambda}+\frac{2q-1}{2-\lambda}\right)=1 .
$$
Lean completes squares on antipodal pairs. The rate decreases with $q$.

Pair opposite assignments on the first $k=4,5$ signs into cells $H_j$. Order $q_j=\Pr(A\mid H_j)$ decreasingly. Put $r_j=E[f^2 1_{H_j}]$, $Q_k=2^{k-1}p$, $x=q_1/Q_k$. Conditioning on individual assignments and using antipodal symmetry gives
$$
\sum_{i>k} e_i\ge\sum_j r_j\lambda(q_j)\ge R\lambda(q_1)+(1-R)\lambda(q_2),\quad
R=(\sqrt{x(1-\delta)}+\sqrt{(1-x)\delta})^2.
$$
Indeed Cauchy inside and outside the first cell gives $\sqrt{1-\delta}\le\sqrt{x r_1}+\sqrt{(1-x)(1-r_1)}$. Call the right side $L$ and put $T=\sqrt{(1-x)r_1}-\sqrt{x(1-r_1)}$. Then $L^2+T^2=1$, so $T\le\sqrt\delta$. For $x+\delta\le1$ we have $\sqrt x\le\sqrt{1-\delta}$ and $\sqrt{1-x}\ge\sqrt\delta$. Hence $\sqrt{r_1}-\sqrt R=\sqrt x(L-\sqrt{1-\delta})+\sqrt{1-x}(T-\sqrt\delta)\le\sqrt{1-\delta}L+\sqrt\delta T-1\le0$, where the last inequality follows by expanding the squared distance between the two unit vectors.

Write $Q=16/15$. For four signs the first cell misses one parity, so $1/8\le x\le1-3/(64p)\le83/128$. Thus $q_1\le Qx$ and $q_2\le Q\min(x,1-x)$. For five signs write $x'$ for the analogous fraction, at most $1/2$ since $p\ge1/8$. Represent each cell by the Boolean assignment with first bit false. Take the coordinatewise XOR of two representatives. Lean checks all sixteen possible differences to find an omitted coordinate leaving even parity, then verifies that even XOR parity gives equal fourfold products. They jointly miss at least $3/64$. Hence $q_1\le\min(1,2Qx')$ and $q_2\le\min(1,2Qx',2Q(1-x')-3/4)$. These two energy estimates bound $s$ and $s-t$ from below.

**Counting edges.** Condition on $A$. Let $K$ count the first four flips staying in $A$ and $Y=\sum_i\min(e_i,t)1_{A^i}$. Then $0\le Y\le s+tK\le2$, $E_A Y\le V$, and $E[fY]/m\ge s+4t-t\sum z_i\ge s$. Let $\mu=1-x-q_2/Q_4$ be the fraction outside the first two four-sign cells. We claim
$$
E_A(K-1)_+\le4\mu .
$$
Let $T$ indicate those two cells and $Z$ count neighbors in them along the $K$ edges. Reversal of directed edges gives $E_A Z=E_A KT$. Each vertex sees each opposite-parity cell at most once. For two cells of opposite parity $Z\le\min(1,K)$, so $(K-1)_+\le4(1-T)+KT-Z$. If both cells have the same parity, add $\epsilon K/4$ to the right, with $\epsilon=-1$ on that parity and $+1$ on the other. In the first case $Z=0$, in the second $T=0$ and $Z\le2$. The bound follows from $(K-1)_+\le3K/4$ and $K\le4$. The correction sums to zero as every edge joins opposite parities.

For $V\le v<s$ interpolate $Y$ toward $s+tK$ until its conditional mean equals $v$. Its weighted mean can only increase. The squared coefficient of variation of $f$ on $A$ is $\delta/(1-\delta)$. Cauchy therefore yields
$$
(s-v)^2(1-\delta)\le\delta\operatorname{Var}_A Y
\le\delta\min\{v(s+4t-v),\,v(s+t-v)+4t(s+4t)\mu\}.
$$
The second upper bound uses $Y^2\le(s+t)Y+t(s+4t)(K-1)_+$.

**Finite exclusion.** TailBridge scales the real inequalities by a grid denominator of 24,000,000. TailTree covers the closed box $[0,3/20]\times[1/8,83/128]\times[0,2]$ in $(\delta,x,s)$. The following tests use exact integer comparisons with proved implications for real points of a box.

* Lower bounds for the two rates use the linear formula or a quadratic comparison below the smaller root. To bound $R$ above by $r$, check $x+\delta\le r\le1$ and $(r-x-\delta)^2\ge4x\delta(1-r)$ at the upper corner. For ordered lower rates $a\le b$ this gives a lower energy bound $ra+(1-r)b$. For five signs, 37 rows with 800 leaves in total cover the required ranges of $x'$ from zero through $1/2$ at the respective upper endpoints of $\delta$. Where no positive bound is needed use zero.
* Use $v=9/20-3\delta_{\min}$. Raise the lower endpoint of $s$ by the four-sign estimate. Lower its upper endpoint using $(s-v)^2(1-\delta)\le2v\delta$ if $s>v$. For a surviving interval with $s_{\min}>v$, a proposed lower bound $j$ on $q_2$ follows if $q_2<j$ would force a weighted rate above $s_{\max}$. This bounds $\mu$ without rounding an inverse. Bound $t$ by both $(2-s_{\min})/4$ and $s_{\max}$ minus the five-sign lower energy bound.
* The 775 binary splits cover both closed children at each cut. Of the 776 leaves, 186 have incompatible energy endpoints and 590 violate a variance inequality strictly. The maximum depth is 25. Lean checks all leaf propositions by kernel reduction and composes the coverage proofs.

Thus $p\le2/15$ is impossible. Removing the perturbation gives the claimed strict bound on each closed event, including the empty cube and diagonal forms where both probabilities are one.
