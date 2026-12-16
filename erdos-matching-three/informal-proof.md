# Three disjoint sets and the two extremal families

Let $[n]=\{1,\dots,n\}$ and let $\mathcal F$ be a family of $k$-subsets with no three pairwise disjoint members. Assume $k\ge1$ and $n\ge3k$. Put

$$
A=\binom{3k-1}{k},\qquad B(n,k)=\binom nk-\binom{n-2}k.
$$

We prove that the maximum is $A$ when $n=3k$ and $B(n,k)$ thereafter. The only maximizers are all sets avoiding one point in the former case and all sets meeting a fixed pair in the latter. These constructions work by counting available points and by the pigeonhole principle, respectively. We call the second construction a two-star. For $k=1$ the maximum is two, and the assertions follow directly. For $k>1$ the difference $(B-A)/\binom nk$ is negative at $3k$ and equals $(k-1)/(3(3k+1))$ at $3k+1$, by cancellation of factorials. Since $B$ increases with $n$, the answer is $\max(A,B)$.

We use labels starting at 1, one more than their indices in the formal statements. All expectations and inner products below are finite uniform averages unless a conditioning event is specified.

## 1. Reduction to one layer per rank

The arguments here correspond to Diagonal, Exchange, Upstream, Induction, RankTwo and Trim. Bence-Muk’s reduction (§11, formalized as `emc2_of_diagonal`) assumes the bound at $3k+1$ for every positive rank. We prove this hypothesis and carry equality through the induction. The later square and two distinguished points adapt ideas of Iarovikova et al., Appendix E.

**The partition case.** Any two $r$-sets are connected by successive single replacements. If the ground set has at least $2r+1$ points, two consecutive sets in this path have a common disjoint $r$-set. Thus the disjointness graph is connected too.

When $n=3k$, a uniform ordered partition into three $k$-sets has at most two rows in the family. Averaging gives density at most $2/3=A/\binom nk$. At equality every partition has exactly two successes. In particular two missing sets cannot be disjoint. Along an exchange path from a missing set to a member choose consecutive sets $Ai,Aj$ of these two types, where $Ai=A\cup\{i\}$. For a disjoint base $B$ of size $k-1$ outside $i,j$, compare the partitions beginning with $(Ai,Bj)$ and $(Aj,Bi)$. Their third rows coincide, so $Bi$ is missing and $Bj$ present. Connectivity on $3k-2$ labels propagates this to every base. Each $k$-set avoiding $i$ is disjoint from some such $Bi$, so it is present. Their count proves equality of the families.

**Shifts.** For $i<j$ move each $j$-only set to its $i$-mate if that mate is absent. Size is preserved. A new disjoint triple could have only one moved member. Undo its move. If another row contains $j$, it survived only because its $i$-mate was already present. Substitute that mate to obtain an original disjoint triple, a contradiction. Effective shifts decrease the sum of all labels, so we reach a shifted family, closed under every downward replacement.

If a shift produces a two-star, its input was a two-star as well. When both or neither shifted labels are centers, every two-element orbit is full or empty. A center $j$ without $i$ is impossible since an orbit avoiding the other center would have only its $j$-mate present. For centers $i,y$ with $j$ outside, all sets through $y$ and all sets through both $i,j$ were present. For every $(k-1)$-base avoiding $i,j,y$ exactly one extension by $i,j$ was present. Opposite choices on disjoint bases leave room for a third row through $y$. Thus the choice is constant by connectivity on $n-3\ge 2(k-1)+1$ points when $n\ge3k+1$, $k\ge2$. This recovers the two centers before the shift.

For $n\ge3k+2$ delete the last point and separately take its link, the sets left after removing it from members containing it. Neither family has three disjoint rows. Three disjoint link rows would leave at least two unused smaller points, so we could extend one row by the last point and the other two by those points using shiftedness. Induct on $n$ for the two-star assertion. Both smaller problems lie above their partition thresholds and Pascal's identity gives $B(n-1,k)+B(n-1,k-1)=B(n,k)$. Equality forces equality in the deletion. If any member missed its two centers, replacing the last point by an unused noncenter would contradict the deletion. Cardinality then gives the full star, and the preceding argument undoes all shifts.

**The critical layer.** For $k=2,n=7$, write $ij$ for the edge $\{i,j\}$ with $i<j$. Shiftedness allows either endpoint to be lowered while keeping the endpoints distinct. At least one of the disjoint edges $16,25,34$ is absent.

* If $16$ is absent, every edge lies in the first five points, giving at most $\binom52=10$ edges.
* If $25$ is absent, every edge either contains 1 or lies in $\{2,3,4\}$, giving at most $6+3=9$ edges.
* If $34$ is absent, every edge meets $\{1,2\}$. There are $6+5=11$ possible edges, so equality requires the full two-star.

Henceforth $k\ge3$ and $n=3k+1$. In a shifted family of size at least $B$ remove members of greatest label sum until exactly $B$ remain. This preserves shiftedness. No admissible family strictly contains a two-star, since a new outside member leaves enough points for two disjoint rows through different centers. It therefore suffices to exclude a shifted family of density

$$a=B/\binom nk=\frac{5k+1}{3(3k+1)}$$

having a member missing both 1 and 2. Assume such a family exists. We will bound two real numbers $m,w$ by linear inequalities, then derive a quadratic inequality impossible throughout the resulting region.

## 2. Averages on a layer

This section supplies the estimates in Complement and the Spectral modules. Let $G$ be the family indicator. Write $Kf(X)$ for the average of $f$ over $k$-sets disjoint from $X$. For a set $S$ put $h_S(X)=1_{S\subseteq X}$, and let $V_j$ be the span of the $h_S$ with $|S|\le j$. Take $V_{-1}=0$ and $W_j=V_j\cap V_{j-1}^\perp$. Orthogonal projection onto successive spans gives a decomposition into the $W_j$ through $k$, because $V_k$ contains all point masses.

Write $(u)_j$ for a falling factorial. For $|S|=j$, counting gives
$Kh_S=(k)_j/(n-k)_j\cdot 1_{S\cap X=\varnothing}$. Inclusion-exclusion expands the last indicator as $\sum_{T\subseteq S}(-1)^{|T|}h_T$. Disjointness is symmetric, so $K$ is self-adjoint. It preserves both $V_j$ and $W_j$, and acts on $W_j$ by $(-1)^j(k)_j/(n-k)_j$, since the difference from that multiple lies in $V_{j-1}$. Equivalently, one can project off the lower inclusion moments one degree at a time, as in SpectralCore.

On $2k+1$ points the smallest multiplier is $-k/(k+1)$. An intersecting indicator of mean $z$ has disjoint inner product zero, so $0\ge z^2-kz(1-z)/(k+1)$ and $z\le k/(2k+1)$. This proves the instance of the Erdős–Ko–Rado bound used here. Return to $3k+1$ points and set

$$
\rho=\frac{k}{2k+1},\quad d=\frac{k-1}{2k},\quad t=d\frac{k-2}{2k-1},
\qquad U=1-KG/\rho,\quad Y=GU.
$$

Where $G=1$ the members in the complement are intersecting, so $Y\ge0$ everywhere. Write $m=EY$, $v=a(1-a)$, $c=EU=1-a/\rho$, and $L$ for the $W_1$ projection of $G$. Put $w=EL^2$. On degree $j>0$ the multiplier taking $G$ to $U$ is $\lambda_j=(-1)^{j+1}(k-1)_{j-1}/(2k)_{j-1}$. It starts at $1,-d,t$, and from degree two on lies in $[-d,t]$. If $v_j$ is the squared norm at degree $j$, then $\sum_{j>0}v_j=v$, $v_1=w$, $m-ac=\sum_{j>0}\lambda_jv_j$. Bounding the tail from both sides yields

$$
w_-(m)=\frac{m-ac-tv}{1-t}\le w\le\frac{m-ac+dv}{1+d}=w_+(m).
$$

Using $\lambda_j^2\le(t-d)\lambda_j+dt$ in the same tail gives

$$
EU^2\le B_2=c^2+(t-d)(m-ac)+dtv+(1-dt-t+d)w.
$$

Let $X_i=1_{i\in X}$, $p=k/n$, $\kappa=k(n-k)/(n(n-1))$. For a function $Z$ set $b_i=E[(X_i-p)Z]/\kappa$. These sum to zero. As $E[X_i^2-X_iX_j]=\kappa$ for $i\ne j$, the linear form $\sum b_i X_i$ has the required coordinate correlations to be the degree-one projection. In particular, for $G$ the coefficients are
$c_i=(n-1)(E[G\mid i\in X]-a)/(n-k)$, $L=\sum c_iX_i$, $w=\kappa\sum c_i^2$ and $E[ZL]=\kappa\sum b_ic_i$. Since $\Pr(X_i=1,X_j=0)=\kappa$,

$$b_i-b_j=\Delta_{ij}Z=E_A[Z(Ai)-Z(Aj)]$$

for a uniform $(k-1)$-set outside $i,j$. Thus $c_1\ge\cdots\ge c_n$.

## 3. Swapping two labels

The Swap modules and Association use a uniform ordered triple of disjoint $k$-sets $X,X',X''$. One point remains unused. Write
$H(X)=\Pr(G(X')=G(X'')=0\mid X)$.

Fix $i<j$ and use the bases $A$ from §2. Set $G_i(A)=G(Ai)$, $D=G_i-G_j\ge0$, and let $K'$ average on disjoint bases. Let $V(A)$ average $G$ on the $k$-sets of the $2k$ points outside $A,i,j$. If $D(A)=1$, complementary successes there are impossible beside $Ai$, so $V(A)\le1/2$. Conditional on $Ai$, a second row uses $j$ with probability $\rho$. Thus

$$U(Ai)=1-K'G_j(A)-(1-\rho)V(A)/\rho,\qquad U(Ai)-U(Aj)=K'D(A).$$

Symmetry cancels the two $K'$ terms in $E[D\,U(Ai)+G_jK'D]$, giving
$\Delta_{ij}Y=E[D(1-(1-\rho)V/\rho)]\ge d\,ED$.
Multiply by $c_i-c_j$ and sum over $i<j$. The identity
$\sum_{i<j}(c_i-c_j)(b_i-b_j)=n\sum c_ib_i$ for centered vectors proves
$E[YL]\ge dw$.

For $H$ couple the outcomes at $Ai,Aj$ by transposing the labels. If the other label is unused, the difference is zero. When one of the other two rows contains it, let $B$ be that row's unmarked part and $C$ the wholly unmarked row. The difference of double-failure indicators is $D(B)(1-G(C))\ge0$, so $H$ is increasing under downward shifts. Each choice of the marked row has probability $\rho$. After averaging over $A$, every disjoint pair $B,C$ has exactly $\binom{k}{k-1}$ completions $A$. Thus given $B$ alone, $C$ is uniform on $k$-sets of the remaining $2k$ unmarked points. Consequently

$$\Delta_{ij}H=2\rho E[D(1-V)]\ge\rho\,ED.$$

Any two functions increasing under downward shifts have nonnegative covariance on a uniform layer. Condition on whether its least point is present. On the two smaller layers this follows by induction, with constant layers immediate. The two conditional mean gaps are nonnegative since replacing a uniform element of a uniform set avoiding the point by that point gives the uniform law containing it (each output has the same number of preimages). The covariance of the conditional means is therefore also nonnegative.

For $H$ write $b_i$ for its linear coefficients. Summing the last swap inequality over $j$ with $i=1$ gives $b_1\ge\rho c_1$, and $c_1\ge0$. The mean gaps at point 1 are $nc_1/(n-1)$ and $nb_1/(n-1)$. Their product times $p(1-p)$ alone yields $\operatorname{Cov}(G,H)\ge n\rho\kappa c_1^2/(n-1)$.

Let $J=E[G(X)G(X')]=\rho(a-m)$. Three successes are impossible. Inclusion-exclusion gives $EH=1-2a+J$, $E[GH]=a-2J$ and $1-3a+3J\ge0$. Hence

$$
m_-=\frac{2\rho a-a^2(2-\rho)}{\rho(2+a)}
\le m\le a+\frac{1-3a}{3\rho}=m_+,\qquad
\kappa c_1^2\le B_1(m)=\frac{n-1}{n\rho}(2a^2-(2+a)J).
$$

Section 6 verifies $25B_1<17w_-$ at both endpoints. Affinity gives $\kappa c_1^2\le17w/25$ throughout.

## 4. Two distinguished points

This is the mixed-layer calculation of MarkedCount, SpectralMixed, MarkedScalar and Marked. Work on the $N=3k-1$ points outside 1 and 2. Let $T$ be $G$ on level $k$, and $C_i(A)=1-G(Ai)$ on level $k-1$ for $i=1,2$. Write

$$R_0=(C_1+C_2)/2,\quad r=ER_0,\quad x=E[R_0(1-R_0)],\quad e=ET>0.$$

Since $C_1\le C_2$ are binary, $0\le x\le r/2$, $4x=EC_2-EC_1$, and $z=(17EC_1+8EC_2)/25=r-18x/25$. Outside successes count exactly the missing members inside the two-star. As $\binom N{k-1}/\binom Nk=1/2$, counting just those missing members with one mark gives $e\ge r$. Given mark $i$ present, the other is absent with probability $(n-k)/(n-1)$. The coefficient formula then gives $c_i\le 2k/n-EC_i$.

Let $K_0$ average level $k-1$ functions over sets disjoint from a given $k$-set, and $I$ average them over its $(k-1)$-subsets. On $T=1$, $IR_0=0$ by shifting. On the remaining $2k-1$ points take two disjoint uniform $(k-1)$-sets $A,B$. We must have $C_1(A)+C_2(B)\ge1$. Averaging gives $K_0R_0\ge1/2$ on $T=1$.

Set $\alpha=k/[4(2k-1)]$ and $B=(2-\alpha)/5$ in this section. On centered functions the norm of $K_0+\alpha I$ is at most $B$. Here are the details. With the uniform inner products the adjoints are reverse incidence averages, by counting pairs. On a monomial $h_S$ of degree $j$, the leading coefficients of $K_0$ and $I$ are respectively $(-1)^j(k-1)_j/(N-k)_j$ and $(k-1)_j/(k)_j$. The disjoint adjoint also preserves the filtration by inclusion-exclusion. The inclusion adjoint adds one random point, giving

$$I^*h_S=(1-j/(N-k+1))h_S+\frac{1}{N-k+1}\sum_{i\in S}h_{S\setminus\{i\}}.$$

Thus both maps send $W_j$ into $W_j$ on the target layer, by testing against lower degrees with the adjoints. Comparing leading coefficients as in §2 gives on degree $1\le j\le k-1$

$$
K_0=(-1)^j\frac{(k)_j}{(N-k)_j} I,\qquad
I^* I=(1-j/k)(1-j/(2k))\,\mathrm{Id}.
$$

The signed ratio begins at $-4\alpha,2\alpha$ and decreases in magnitude, so after adding $\alpha$ its absolute value is at most $3\alpha$. Orthogonality bounds the squared norm by $9\alpha^2(k-1)(2k-1)/(2k^2)$. Subtracting this from $B^2$ gives $(195y+y^2)/1600$ for $y=1/(2k-1)$.

Write $V=(K_0+\alpha I)R_0$ and $\mu=EV=(1+\alpha)r$. Expand $E[(V-\mu-B(T-e))^2]\ge0$. Using $E[TV]\ge e/2$ and $\operatorname{Var}(R_0)=r-x-r^2$ gives

$$2e(1/2-\mu)\le B(r-x-r^2+e(1-e)).$$

Suppose $z<1/6$. Then $r<25/96$. Put $P=36(1+\alpha-B)/25$. Since $0\le\alpha\le3/20$, we have $B\ge37/100$, $0<P\le6/5$ and $Px\le Pr\le B$. Subtract the last right side from $2eB(1-r)-ePx$. The difference is
$x(B-Pr)+(e-r)(B-Px)+B(e-r)^2\ge0$. Dividing by $2e$ now gives $1/2\le B+(1+\alpha-B)z$, impossible because $\alpha+5B=2$. Hence

$$\frac{17c_1+8c_2}{25}\le M=\frac{2k}{n}-\frac16.$$

For either sign of the coefficients we obtain
$\kappa\sum c_i^3\le c_2 w+(c_1-c_2)\kappa c_1^2\le Mw$.

## 5. A square and four corners

We use Moments, SquarePointwise, SquareScalar and Square. Put $p_j=(k)_j/(n)_j$, $Q_j=\sum c_i^j$. The probability that $j$ specified points are all present is $p_j$. Group ordered terms in $L^3$ by the number of distinct labels. Before probability weighting the groups give $Q_3,-3Q_3,2Q_3$, using $\sum c_i=0$. In the fourth power they give
$Q_4,3Q_2^2-7Q_4,12Q_4-6Q_2^2,3Q_2^2-6Q_4$. Indeed the second group consists of $-4Q_4$ and $3(Q_2^2-Q_4)$, the third is $6\sum_i c_i^2(2c_i^2-Q_2)$, and the total is zero. Thus

$$
EL^3=H_3\kappa Q_3,\qquad EL^4=H_{22}w^2+H_4\kappa Q_4,
$$
$$
H_3=\frac{p_1-3p_2+2p_3}{\kappa},\quad
H_{22}=\frac{3(p_2-2p_3+p_4)}{\kappa^2},\quad
H_4=\frac{p_1-7p_2+12p_3-6p_4}{\kappa}.
$$

Put $S=3L$. The letters $x,j$ below are new scalar parameters. Divide each entry in the seven parameter columns by 1000.

| Rank | $x$ | $b$ | $j$ | $\ell$ | $\tau$ | $u$ | $C$ |
|---|---|---|---|---|---|---|---|
| 3 | 419 | 37 | 316 | 170 | 3151 | 828 | −135 |
| 4–7 | 325 | 52 | 335 | 75 | 2779 | 609 | −261 |
| 8–19 | 276 | 61 | 342 | 31 | 2476 | 466 | −261 |
| 20 and above | 229 | 68 | 343 | −8 | 2301 | 370 | −253 |

Define
$$
q=\frac{-2x}{1+x^2},\quad \sigma=\frac{1-x^2}{1+x^2},\quad D=\frac{j^2}{2b}-d,
$$
$$
R=(1-q)(\ell+2b\tau)+\sigma j,\quad
h=\frac{C-(1-q)(u-b\tau^2)-qD}{\sigma},\quad
P=bS^2+\ell S+u,\quad P'=jS+h.
$$

Since $q^2+\sigma^2=1$ and $(1-q)(P-b(S-\tau)^2)+qD+\sigma P'=C+RS$, expansion gives

$$
\begin{aligned}
&(U+P)^2+G(D^2+(P')^2-2DP)-2Y(C+RS)\\
&=(1-G)(U+P)^2+G\big((P-D+qU)^2+(P'-\sigma U)^2\big)
+2(1-q)bY(S-\tau)^2\ge0.
\end{aligned}
$$

Take expectations. Since $R>0$, §3 gives $-2R E[YS]\le-6Rdw$. Also $E[GS]=E[US]=3w$. The choice $j^2-2bD=2bd$ combines the quadratic couplings into $2b E[(U+dG)S^2]$. As $S^2\in V_2$ and the quadratic component of $U+dG$ vanishes, replace $U+dG$ here by $c+da+(1+d)L$. By the moments above the contributions involving $Q_3,Q_4$ become

$$
\kappa\sum_i c_i^2(P_3 c_i+P_4c_i^2),\qquad
P_3=18b(1+d+3\ell)H_3,\qquad P_4=81b^2 H_4.
$$

Here $P_4<0$ and $P_3+2P_4M>0$. Bound the concave quadratic by its tangent at $M$, then apply the signed cubic bound of §4. The result is at most $(P_3M+P_4M^2)w$. Collecting all terms and bounding $EU^2$ by $B_2$ gives

$$
\begin{aligned}
0\le F(m,w)={}&B_2+2uc+u^2+a(D^2+h^2-2Du)-2Cm-6Rdw\\
&+9\ell^2 w+6(1-D)\ell w+6jhw+18b(c+da+u)w\\
&+81 b^2 H_{22}w^2+(P_3M+P_4M^2)w.
\end{aligned}
$$

For fixed $m$ the right side is convex in $w$ since $H_{22}>0$. Its maximum on the allowed interval occurs at an endpoint. Substituting either affine endpoint $w_\pm(m)$ leaves an affine function plus a nonnegative multiple of the square of an affine function, again convex. It suffices to check both ends of the $m$ interval for each substitution.

## 6. Exact signs

Here is a reproducible finite calculation for the remaining inequalities. The eight quantities tested for strict positivity are

* $R$ and $P_3+2P_4 M$,
* $17w_-(s)-25 B_1(s)$ for $s=m_-,m_+$,
* $-F(s,w_\pm(s))$ for both signs and both $s=m_-,m_+$.

Also test $-H_4,H_{22},b,1-q,\sigma$. All constants are rational. The following pseudocode specifies the arithmetic, including the infinite range.

~~~text
for K in 3, 4, ..., 19, 20+Z
    use the row for K (last row for 20+Z)
    evaluate the displayed definitions in order, with n = 3K+1
    represent each result by integer polynomials (N,D) in Z
    start integers as (integer,1) and Z as (Z,1)
    add (N,D),(U,V) as (NV+DU,DV)
    negate (N,D) as (-N,D)
    multiply as (NU,DV)
    divide as (NV,DU) after checking positive(U)
    for each of the thirteen quantities check positive(N) and positive(D)
positive(P) means P[0] > 0 and P[i] >= 0 for every i > 0
~~~

Use ordinary coefficient convolution for multiplication, with missing coefficients zero. One can shorten a pair by cancelling a common factor, checking equality by cross multiplication and positivity of the replacement denominator. For example $H_4=-(3K^2-3K-2)/((3K-2)(3K-1))$. CertificateCheck lists the shortened expressions for the symbolic calculation. CertificatePoly proves that these operations preserve evaluation and that the sign test suffices for $Z\ge0$. For $3\le k\le19$, the Lean kernel checks the rational certificates rank by rank in Certificate. For $k\ge20$, CertificateLarge checks the last row symbolically at $k=20+Z$. Since the constant coefficient is positive and all higher coefficients are nonnegative in each sign test, the result holds for every $Z\ge0$. Each of the thirteen tests succeeds for all eighteen inputs. In particular all four corners are strictly negative. This contradicts $0\le F(m,w)$ and excludes the outside member.

The critical layer is now proved at every rank. Section 1 propagates the two-star bound and its equality case to all larger ground sets. Together with the partition case this proves both assertions.
