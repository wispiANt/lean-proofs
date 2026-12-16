# The sharp bound with no two-point cover

## 1. Constructions, shifting and propagation

Write $[n]=\{1,\dots,n\}$, one higher than the formal labels. Call a family admissible if it consists of $k$-sets, has a disjoint pair but no disjoint triple and escapes every set of at most two points. A disjoint pair forces $2k\le n$. With rank zero the disjointness conditions are inconsistent, and at rank one the two singletons cover the family. Thus $k\ge2$. Write

$$
S(n,k)=\binom nk-\binom{n-2}k,\qquad
H(n,k)=S(n,k)+1-\binom{n-k-2}{k-1}.
$$

We prove that the maximum is $\binom nk$ below $3k$, $\binom{3k-1}k$ at $3k$, the size of $\mathcal A_2$ for $3k<n<d(k)$ and $H(n,k)$ from $d(k)$ onwards. The starting values $d(k)$ are $8,12,15,17$ at ranks $2,3,4,5$ respectively and $3k+1$ at every higher rank.

**Constructions and the partition bound.** Below $3k$ take all sets. Two fit disjointly, three do not, and removing two points leaves room for a member. This is $\mathcal A_k$ with the prefix truncated to $[n]$. Also $H\le S+1\le\binom nk$. At $3k$ a random ordered partition into three equal parts meets the family in at most two rows. Averaging gives $(2/3)\binom{3k}k=\binom{3k-1}k$.

For $n\ge3k$ every $\mathcal A_i$, $2\le i\le k$, requires $i$ points from a block of size $3i-1$. Three members cannot be disjoint. Two disjoint $i$-sets in the block can be completed disjointly anywhere, and even after deleting two points we can choose $i$ block points and complete a member. Thus the partition bound is attained by $\mathcal A_k$. Counting sets with zero or one point in the five-point block gives
$$|\mathcal A_2|=\binom nk-\binom{n-5}k-5\binom{n-5}{k-1}.$$
For $\mathcal H$ choose a $k$-set $B$ avoiding 1 and 2. Include $B$, every set through 1, and all sets through 2 meeting $B$. Counting the missing sets through 2 avoiding 1 and $B$ gives $H$. A disjoint triple would need $B$ and a set through 2 avoiding $B$. A set through 1 disjoint from $B$ gives a pair. A putative cover must use 1 and a point of $B$, so a set through 2 and a different point of $B$ escapes it. Consequently once we prove the stated upper bounds, each winner belongs to (10) and every candidate is bounded by that winner.

**Graphs.** Suppose $n\ge6$ and there are more than $\max(10,n+2)$ edges. Off any vertex there are more than three edges. If intersecting, they have a common endpoint, since an intersecting graph without a center lies in a triangle. That would give a two-cover. Thus off each vertex there are two disjoint edges. All its neighbors lie among their four endpoints. At most seven edges meet a fixed edge $e$, leaving at least four off $e$, necessarily intersecting and hence centered at some $a$. Take two disjoint edges avoiding $a$. Each meets $e$, since every edge off $e$ contains $a$. The star off $e$ must have its leaves among their endpoints outside $e$, at most three possibilities. This contradiction gives the result since $H(n,2)=n+2$.

**Keeping a witness during shifting.** A shift $j\to i$, $i<j$, moves every member containing $j$ but not $i$ to its $i$-mate if that mate is absent. This preserves size. A disjoint triple afterwards could contain at most one new member. Undo that move and, if another row contains $j$, replace it by its $i$-mate, which had to be present for the row to survive. This contradicts the original hypothesis. Effective shifts decrease total label sum. At termination we have a shifted family, closed under every downward replacement.

A shift can introduce a cover. Stop just before this happens. Enlarge the new cover to a pair $D$. Every old member escaping $D$ moved and contained $j$, so $D\cup\{j\}$ is a three-point cover. Relabel it as $1,2,3$. Each singleton trace occurs since the other two points do not cover. Shift just outside the three points. Traces are preserved and now the least possible unmarked $(k-1)$-set occurs with each singleton. Adjoin **all** $k$-sets in $[k+2]$. Each meets the marks, and every singleton trace there was already present. A disjoint triple would have to use exactly one mark per member, so is still impossible. Shift freely to completion. The full prefix persists, because a downward replacement inside it is already present.

In either case we obtain a shifted family of at least the original size, with no triple and with a member avoiding 1 and 2. Lowering its coordinates gives $X_0=\{3,\ldots,k+2\}$. In particular the whole prefix on $[k+2]$ is present and no pair covers. If the shifted family is intersecting, adjoin a disjoint partner of a member. A triple would require two disjoint old members. Thus for an admissible maximum no enlargement is possible and the shifted result is itself admissible. The same extension works whenever a nonempty family with no triple has no two-cover.

**Propagation.** We need only prove the initial rows through $d(k)$. For $n=m+1>d(k)$ and $k\ge3$ take a shifted admissible maximum. Split into deletion $G$ off $n$ and link $D$ of rank $k-1$ after removing $n$. Deletion remains admissible. A member avoiding any prescribed pair can have $n$ replaced by a spare point off the pair. Likewise in a disjoint pair we may move $n$ off both rows. Three disjoint link members would lift to a triple using $n$ and two unused smaller points, since $m\ge3k$.

By induction $|G|\le H(m,k)$. Pascal's identity gives
$$H(m+1,k)-H(m,k)=S(m,k-1)-\binom{m-k-2}{k-2}.$$
If the link has no two-cover, extend it as above and apply induction since $m\ge d(k-1)$. Its bound $H(m,k-1)$ is at most the displayed increment by $\binom{m-k-2}{k-3}\ge1$.

Otherwise let $a,b$ cover the link. Take $Y\in G$ avoiding both. Link members off $Y$ are intersecting, since two disjoint ones lift by using $n$ and one spare smaller point off all three rows. On the $m-k-2$ remaining labels off $a,b,Y$ take uniform ordered disjoint $(k-2)$-sets $A,B$. The link cannot contain both $Aa$ and $Bb$, where juxtaposition denotes adjoining a point. Each marginal is uniform. Thus at least $\binom{m-k-2}{k-2}$ members of the pair family are missing. This proves exactly the increment bound and closes the induction.

### The nine finite rows

| $k$ | $n$ | Bound | Binary splits |
|---|---|---|---|
|3|10|60|6|
|3|11|70|1|
|3|12|80|5|
|4|13|365|14|
|4|14|455|8|
|4|15|567|12|
|5|16|2256|38|
|5|17|2976|16|
|6|19|14295|103|

Here is a finite verification procedure. For each sorted $k$-tuple record its counts in the prefixes $[t]$, $1\le t\le n$. The counts determine the tuple by differences. A present tuple forces every tuple with componentwise greater or equal counts, by lowering coordinates in order. Three tuples, repetitions allowed, are incompatible if their counts sum to at most $t$ for **every** $t$. Indeed, order all $3k$ tagged entries by value. The $i$th entry is at least $i$, so assigning position $i$ to it produces three disjoint lower tuples. The formal version lowers a repeated label to an earlier gap. Take the last prefix before that label whose count equals its length, counting the empty prefix as tight. Between that prefix and the repeated label there must be an unused place, since at least two occurrences arrive at the label. Moving one occurrence there respects every prefix limit and decreases total label sum.

Enumerate tuples by the two choices of including or skipping each successive label. Start with $X_0$ required. Split on a pivot being present or absent. Absence excludes the whole cone of tuples with no larger prefix counts. On the present side add the pivot to the required list. Whenever a putative member together with two required tuples or copies of itself forms an incompatible triple, exclude its cone too. At a leaf select disjoint pairs of indices outside the excluded mask. If a pair together with a required tuple or a copy of either endpoint is incompatible, it costs at least one more absence. Subtract all these losses from the layer size. This proves a bound at a leaf and taking both branches proves the same bound at their parent. For a search without hints one may simply split to exhaustion, rejecting incompatible required triples. The included trees stop earlier by charging pairs.

The data in `FiniteData10` through `FiniteData19` and the corresponding proof trees supply explicit witnesses for these steps. The enumeration and masks are checked against the definitions. Prefix counts use six-bit digits, 128 bits per tuple and 256 tuples per block. Adding three counts and $31-t$ never carries, and bit 5 is set exactly when the sum of counts exceeds $t$. An incompatible triple has none of these bits set. The mask for an absent tuple intersects the tests for each count being no larger than the given one. The checker counts unused padding up to $2^{15}$ as absent, sums adjacent bit blocks to count exclusions, checks disjointness of every group of charges and verifies total loss at least $2^{15}$ minus the claimed bound. The table identities, each split and each leaf have proofs. No search program or outside arithmetic result is assumed.

### The remaining initial rows

From now on $k\ge7$, $n=3k+1$. Suppose a shifted counterexample contains $X_0$. Trim it to exactly $H(n,k)+1$ members. As long as necessary remove a member outside $[k+2]$ of largest label sum. This preserves shiftedness and $X_0$, since the prefix has size $\binom{k+2}k\le\binom{n-1}{k-1}\le H$. Let
$$
a=\frac{H(n,k)+1}{\binom nk},\qquad a_0=\frac{S(n,k)}{\binom nk}=\frac{5k+1}{3(3k+1)}.
$$
All inner products and expectations use uniform probability on the indicated finite sets. Sections 2 and 3 derive restrictions on two moments. Section 4 controls the cubic moment using members off the two marks. Section 5 combines them in a nonnegative square whose expectation would be strictly negative. The disjoint averages, swaps and square calculation adapt the corresponding arguments of `erdos-matching-three` to the actual density $a$.

## 2. Averages on a layer

This section gives the disjointness estimates used below. Let $G$ be the family indicator. Write $Kf(X)$ for the average of $f$ over $k$-sets disjoint from $X$. For a set $S$ put $h_S(X)=1_{S\subseteq X}$, and let $V_j$ be the span of the $h_S$ with $|S|\le j$. Take $V_{-1}=0$ and $W_j=V_j\cap V_{j-1}^\perp$. Orthogonal projection onto successive spans gives a decomposition into the $W_j$ through $k$, because $V_k$ contains all point masses.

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

## 4. Marks, witnesses and the cubic moment

We prove $\sum c_i^3\le M\sum c_i^2$ with a cap $M$ specified below. Work on the $N=3k-1$ points outside marks 1 and 2. Write $\ell=k-1$, $s=2\ell+1$, $L_0=\binom{s}{\ell}$, $T_0=\binom Nk$. Let $T$ be the indicator of members on this unmarked ground set, called witnesses. Put $u=\sum T$, $e=u/T_0$. On unmarked $\ell$-sets let
$$
C_i(A)=1-G(Ai),\quad R_0=(C_1+C_2)/2,\quad r=ER_0,\quad x=E[R_0(1-R_0)].
$$
The binary values satisfy $C_1\le C_2$, so $4x=EC_2-EC_1$ and $0\le x\le r/2$. Conditional on mark $i$ present, the other is absent with probability $(n-k)/(n-1)$. Thus $c_i\le C_*-EC_i$ where $C_*=(n-1)(1-a)/(n-k)$, also an upper bound for every coefficient. Counting the missing single-mark members gives
$$
J_0=\sum(C_1+C_2)=rT_0\le u+L_0-2,\quad r\le e+D_0,\quad D_0=(L_0-2)/T_0,
$$
since $\binom N\ell=T_0/2$ and the trimmed size is $S-L_0+2$.

### How many witnesses?

On the complement of a witness, disjoint $\ell$-sets $A,B$ have $C_1(A)+C_2(B)\ge1$ and the same inequality with labels exchanged. Thus for $Y=C_1+C_2$, $Y(A)+Y(B)\ge2$. Uniform marginals give weight at least $L_0$ on that complement. Hence $u\ge2$. Take two witnesses and a point of the second outside the first. If the weight through this point in the first complement is $h'$, the second complement gives $J_0\ge L_0+h'$. Let $p=\ell/s$. In the first complement condition a uniform disjoint pair on its second row containing the point. Its first row is uniform among sets missing that point. This gives
$$J_0\ge(1-p)L_0(2-h'/(pL_0)).$$
The lines cross at $h'=p(1-2p)L_0$. Thus $u\ge\ell L_0/s^2$. For any two witnesses at distance $d$ (size of either difference), their complements overlap on $s-d$ points. Adding weights counts at most $2\binom{s-d}\ell$ twice. For several witnesses subtract this much per pair, since multiplicity $j$ contributes $j-\binom j2\le1$.

For $7\le k\le19$ use the following update whenever $u>\binom N{d-1}$, $1\le d\le k$. Some two witnesses have distance at least $d$. Otherwise the inclusion vectors of all witnesses on $(d-1)$-sets are independent. Indeed any rational dependence holds on every lower level by summing one-point extensions and dividing by $k-j$ on level $j$. For fixed witness $X$ sum these relations with signs $(-1)^{|A|}$ over $A$ outside $X$ through size $d-1$. The multiplier of witness $Z$ is $(1-1)^{|Z\setminus X|}$, isolating $X$. This contradicts the dimension. Consequently
$$u\ge L_0-2\binom{s-d}\ell+2.$$
Starting with the ceiling of $\ell L_0/s^2$, run $d=1,\ldots,k$ in order, retaining the larger bound at each applicable update. This yields $e\ge E_*=(L_0-2\binom{s-d_*}\ell)/T_0$ with $d_*=\lceil k/2\rceil$ except $d_*=10$ at $k=18$.

For $k\ge20$ a radius-three ball has at most $\binom k3\binom n3$ members. Delete three points of the center including all removed points and add three, restoring any padding. Twice this bound is smaller than $\ell L_0/s^2$. Indeed the product is at most $2k^6$ and $16k^8<(k-1)L_0$ holds at 20 and persists because $(21/20)^8<2$ while $L_0$ at least doubles. Choose three witnesses successively at mutual distances at least four. Each factor in $\binom{s-4}\ell/L_0$ is at most $11/20$, so this ratio is below $1/10$. Subtracting overlaps gives $J_0>2.4L_0$, hence $u>1.4L_0$ and $r\le12e/7$. Also $L_0/T_0<1/40000$ by evaluation at 20 and the successive ratio $4(2k+1)^2/[3(3k+1)(3k+2)]<1$. Since $T_0/\binom nk<1/2$, we have $0\le a_0-a<1/80000$.

### The mixed averages

Let $K_0$ average functions on $\ell$-sets disjoint from a given $k$-set and $I$ average on its $\ell$-subsets. On witnesses $IC_i=0$ by shiftedness and $K_0R_0\ge1/2$ by the preceding count. We will also use $h=k/(2k-1)$ and $R_h=(1-h)C_1+hC_2$. We claim $K_0R_h\ge h$ on witnesses. In a witness complement the class $Y=0$ is intersecting and its disjoint neighbors have $Y=2$. Let their respective class densities be $z_0,z_2$. For $\lambda=\ell/(\ell+1)$ the disjoint average of the zero-class indicator has second moment at most $z_0^2+\lambda^2 z_0(1-z_0)$ by §2, and is supported on the two-class. Cauchy–Schwarz gives $z_0\le\lambda z_2$ since $z_0\le\ell/s$ and $z_0+\lambda^2(1-z_0)\le\lambda$. As $R_h$ takes values $0,h,1$ on these three classes, the claim follows.

For $\alpha\ge0$ the squared norm of $K_0+\alpha I$ on centered functions is bounded by
$$
B=\max_{j=1,2}\left(\alpha+(-1)^j\frac{(k)_j}{(2k-1)_j}\right)^2(1-j/k)(1-j/(2k)).
$$
Indeed the leading coefficients on degree $j$ incidence monomials are $(-1)^j(\ell)_j/(2k-1)_j$ and $(\ell)_j/(k)_j$. The adjoints are reverse incidence averages. The disjoint adjoint preserves the filtration by inclusion-exclusion, and the inclusion adjoint adds one random point, giving
$$I^*h_A=(1-j/(2k))h_A+\frac1{2k}\sum_{i\in A}h_{A\setminus\{i\}}.$$
Thus the two maps preserve pure degrees by orthogonality. Their ratio is the signed ratio displayed above, and $I^*I$ acts by the last two factors. From degree two onwards both these factors and the unsigned ratio decrease.

**Ranks at least 20.** Take $\alpha=k/[4(2k-1)]$, $\beta=(2-\alpha)/5$. The signed ratios begin at $-4\alpha,2\alpha$, so $B\le9\alpha^2(k-1)(2k-1)/(2k^2)\le\beta^2$. The last difference is $(195y+y^2)/1600$ for $y=1/(2k-1)$. Put $V=(K_0+\alpha I)R_0$, $\mu=EV=(1+\alpha)r$. Expanding the square of $V-\mu-b(T-e)$ gives, for $b>0$,
$$2be(1/2-\mu)\le\beta^2(r-x-r^2)+b^2e(1-e).$$
Suppose $z=r-18x/25<.164$. Then $r<25/96$. If $e<.003$ we have $\mu<.004$ from $r\le e+1/40000$. With $b=1/2$, division by $e$ gives $.496<(3/8)^2(12/7)+1/4$, impossible. Hence $r\le121e/120$. Use $b=\beta$ and divide by $\beta$. The right side is at most
$$2e[\beta(1-r+1/240)-(1+\alpha-\beta)18x/25].$$
Indeed writing $P=36(1+\alpha-\beta)/25$, the difference is
$x(\beta-Pr)+(e-r)(\beta-Px)+\beta(e-r)^2+\beta e/120$.
Here $Px\le Pr\le\beta$ since $P\le6/5$ and $\beta\ge.37$. If $e<r$ use $r-e\le e/120$. We get $1/2\le\beta+(1+\alpha-\beta)z+\beta/240$, impossible since $\alpha+5\beta=2$, $1+\alpha-\beta\ge.75$ and $\beta\le3/8$.

Thus $(17c_1+8c_2)/25\le C_*-.164\le M=2k/n-.1639$. Section 5 checks $25 B_1\le17 w_-$ at both endpoints, hence throughout by affinity. We get
$$\kappa\sum c_i^3\le c_2 w+(c_1-c_2)\kappa c_1^2\le Mw.$$

**Ranks 7 through 19.** Put $H_*=.428$ at 7 and 8, $.431$ at 9 and $.470$ afterwards. Use the following $\alpha$ numerators in increasing rank order, all divided by $10^6$.

$$161066,155625,151611,148527,146085,144102,142460,141077,139898,138880,137992,137211,136519.$$

We claim $(19c_1+10c_2)/29\le H_*$. It suffices that $r-18x/29\ge Z=C_*-H_*$. Otherwise $r<F_*=29Z/20$ since $x\le r/2$. Put $y=r+(4h-2)x=ER_h$. The variance of $R_h$ is $y-y^2-4h(1-h)x$. Each row gives $(1+\alpha)2hF_*<h$. Thus $(K_0+\alpha I)R_h$ has mean below $h$ but is at least $h$ on witnesses. Cauchy–Schwarz with $T-e$ gives
$$
e(h-(1+\alpha)y)^2-B(1-e)(y-y^2-4h(1-h)x)\le0.
$$
This remains true on replacing $e$ by $\max(E_*,r-D_0)$. The following exact check gives the opposite sign. Each line lists endpoint pairs $(r,e,x_{\min})$. The upper edge is $x=r/2$.
$$
\begin{array}{cc}
(0,E_*,0)&(D_0+E_*,E_*,0)\\
(D_0+E_*,E_*,0)&(Z,Z-D_0,0)\\
(Z,Z-D_0,0)&(F_*,F_*-D_0,F_*/2)
\end{array}
$$
Interpolate horizontally with $s'$ from left to right, then vertically with $t'$ between the two $x$ edges. The polynomial has bidegree at most $(3,2)$. For each of these 39 regions expand after substituting $s'=u'/(1+u')$, $t'=v'/(1+v')$ and multiplying by $(1+u')^3(1+v')^2$. All twelve coefficients are positive. This tests the endpoints too, by the leading coefficients. Equivalently these are positive Bernstein coefficients up to positive binomial factors. This describes the arithmetic in `MixedBernstein` and `MixedRows`.

### Turning the weighted bound into a cubic bound

The table in §5 divides $[m_-,m_+]$ by percentages. Write $m_l,m_r$ for the ends of a row. For each row direct substitution gives $\kappa Q\le w_-(m_l)$ and either $C_*\le R_*$ or $B_1(m_r)\le\kappa R_*^2$. Thus $Q'=\sum c_i^2\ge Q$ and $A=\max(c_1,H_*)\le R_*$. The weighted bound and ordering imply
$$c_2\le B(A)=(29H_*-19A)/10.$$
For $b,q\ge0$ set $f_b(v)=\max(0,v-b)(v+q)^2$. This is increasing and convex, since the slope jumps upwards at $b$ and the second derivative above $b$ is $6v+4q-2b$. If $b-2q\le M$, expand $(c_i-b)(c_i+q)^2$ and use $\sum c_i=0$ to get
$$
\sum c_i^3-MQ'\le (b-2q-M)Q+nbq^2+\sum f_b(c_i).
$$
Put $b=B(A)$. Only the leading term can contribute to the sum, giving the upper bound $2.9(A-H_*)(A+q)^2$. The resulting expression is convex in $A\ge H_*$. Check $0\le b\le M+2q$ and nonpositivity of the upper bound at the two endpoints of each segment, using the following rules.

* For $k\ge8$ use $[H_*,R_*]$ and $q=.02$, except in the second row for 8. There split at $.620$ and use $.05,.20$ respectively.
* At 7 above $.5$, divide at $.550,.600,.630$ and use $.09,.11,.15,.21$ respectively, stopping at $R_*$.

For $k=7$, $A\le.5$ we retain three terms. If $P$ is the count of points of $X$ among the first $j$ labels, $GP\le G+P-1+1_{P=0}$. Taking expectations gives
$$
\kappa\sum_{i\le j} c_i\le a+j(7/22)(1-a)-1+\binom{22-j}7/\binom{22}7.
$$
Hence the sums through 3 and 4 are at most $1.208,1.379$. In particular $c_4\le.345$. Take $q=.09$. Choose the first $b$ in the table at least $c_4$ and let $T$ be the previous endpoint, starting at 0. The last column bounds the sum of the first three $f_b$ values.

| $b$ | Upper bound $C'$ |
|---|---|
|.215|.1431|
|.280|.0862|
|.296|.0721|
|.306|.0634|
|.330|.0424|
|.345|.0292|

For clarity, these entries can be verified as follows. If $T>0$, then $T\le B(A)$, and the first three terms are at least $T$. For $T=0$ raise any negatives among them to zero. This leaves the function values unchanged and the total bound still holds, since a shortened positive prefix of length at most two has sum at most $\max(.5,2H_*)$. Set $V=\min(1.208,1.379-T)$. The three successive partial sums are bounded by
$$
s_1=\min(A,V-2T),\quad s_2=\min(A+B(A),V-T),\quad s_3=\min(A+2B(A),V).
$$
Therefore the sum of the three function values is bounded by $f_b(s_1)+f_b(s_2-s_1)+f_b(s_3-s_2)$. Indeed take supporting slopes at the original ordered entries. They are decreasing and nonnegative, so summation by parts makes the sum of the linear changes nonnegative. On $[.428,\min(.5,(29H_*-10T)/19)]$ split where either term in a minimum meets the other. On each segment the differences are affine and the sum convex, so evaluating at the breakpoints proves the last column. Finally $b\le M+.18$ and $(b-.18-M)Q+22b(.09)^2+C'\le0$ for each applicable row. This completes the cubic estimate at rank seven.

## 5. A square and four corners

Put $p_j=(k)_j/(n)_j$, $Q_j=\sum c_i^j$. The probability that $j$ specified points are all present is $p_j$. Group ordered terms in $L^3$ by the number of distinct labels. Before probability weighting the groups give $Q_3,-3Q_3,2Q_3$, using $\sum c_i=0$. In the fourth power they give
$Q_4,3Q_2^2-7Q_4,12Q_4-6Q_2^2,3Q_2^2-6Q_4$. Indeed the second group consists of $-4Q_4$ and $3(Q_2^2-Q_4)$, the third is $6\sum_i c_i^2(2c_i^2-Q_2)$, and the total is zero. Thus

$$
EL^3=H_3\kappa Q_3,\qquad EL^4=H_{22}w^2+H_4\kappa Q_4,
$$
$$
H_3=\frac{p_1-3p_2+2p_3}{\kappa},\quad
H_{22}=\frac{3(p_2-2p_3+p_4)}{\kappa^2},\quad
H_4=\frac{p_1-7p_2+12p_3-6p_4}{\kappa}.
$$

Put $S=3L$. The parameters $x,j$ here are unrelated to the preceding variables. For $7\le k\le19$ the next table specifies the rational data. The endpoints are percentages of the interval for $m$. Divide $M,Q,R_*$ by 1000 and each of the final seven entries by 100000. All decimals in this proof are exact.

| $k$ | Percent | $M$ | $Q$ | $R_*$ | $x$ | $b$ | $j$ | $\ell$ | $\tau$ | $u$ | $C$ |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 7 | 0–40 | 460 | 467 | 469 | 19612 | 9014 | 34539 | -11034 | 239816 | 26246 | -56511 |
| 7 | 40–60 | 370 | 575 | 574 | 22725 | 7890 | 34132 | -6197 | 240516 | 32164 | -46651 |
| 7 | 60–70 | 350 | 630 | 620 | 24323 | 7487 | 34186 | -3927 | 239863 | 35329 | -42252 |
| 7 | 70–75 | 335 | 657 | 642 | 25155 | 7290 | 34242 | -2736 | 239420 | 37091 | -39890 |
| 7 | 75–80 | 320 | 671 | 651 | 26018 | 7089 | 34309 | -1479 | 238905 | 39018 | -37329 |
| 7 | 80–85 | 310 | 684 | 651 | 26922 | 6877 | 34378 | -134 | 238311 | 41148 | -34488 |
| 7 | 85–100 | 295 | 698 | 651 | 30030 | 6119 | 34458 | 4707 | 235880 | 49266 | -23185 |
| 8 | 0–50 | 510 | 474 | 520 | 20486 | 8368 | 34475 | -9101 | 244120 | 29591 | -51921 |
| 8 | 50–100 | 395 | 604 | 649 | 31140 | 5587 | 33793 | 6410 | 244236 | 52836 | -18793 |
| 9 | 0–50 | 460 | 477 | 520 | 31533 | 5340 | 33352 | 7022 | 249047 | 53991 | -16931 |
| 9 | 50–100 | 460 | 603 | 648 | 31533 | 5340 | 33352 | 7022 | 249047 | 53991 | -16931 |
| 10 | 0–50 | 495 | 478 | 520 | 31350 | 5281 | 33149 | 6866 | 251236 | 53633 | -16834 |
| 10 | 50–100 | 495 | 601 | 649 | 31350 | 5281 | 33149 | 6866 | 251236 | 53633 | -16834 |
| 11 | 0–50 | 495 | 477 | 520 | 31350 | 5281 | 33149 | 6866 | 251236 | 53633 | -16834 |
| 11 | 50–100 | 495 | 598 | 649 | 31350 | 5281 | 33149 | 6866 | 251236 | 53633 | -16834 |
| 12 | 0–50 | 495 | 475 | 520 | 31350 | 5281 | 33149 | 6866 | 251236 | 53633 | -16834 |
| 12 | 50–100 | 495 | 596 | 650 | 31350 | 5281 | 33149 | 6866 | 251236 | 53633 | -16834 |
| 13 | 0–50 | 520 | 473 | 520 | 29417 | 5444 | 33037 | 5194 | 247392 | 49616 | -17124 |
| 13 | 50–100 | 520 | 593 | 651 | 29417 | 5444 | 33037 | 5194 | 247392 | 49616 | -17124 |
| 14 | 0–50 | 520 | 471 | 520 | 29417 | 5444 | 33037 | 5194 | 247392 | 49616 | -17124 |
| 14 | 50–100 | 520 | 591 | 652 | 29417 | 5444 | 33037 | 5194 | 247392 | 49616 | -17124 |
| 15 | 0–50 | 520 | 469 | 520 | 29417 | 5444 | 33037 | 5194 | 247392 | 49616 | -17124 |
| 15 | 50–100 | 520 | 588 | 653 | 29417 | 5444 | 33037 | 5194 | 247392 | 49616 | -17124 |
| 16 | 0–50 | 520 | 468 | 520 | 29417 | 5444 | 33037 | 5194 | 247392 | 49616 | -17124 |
| 16 | 50–100 | 520 | 586 | 654 | 29417 | 5444 | 33037 | 5194 | 247392 | 49616 | -17124 |
| 17 | 0–50 | 520 | 466 | 520 | 29417 | 5444 | 33037 | 5194 | 247392 | 49616 | -17124 |
| 17 | 50–100 | 520 | 584 | 654 | 29417 | 5444 | 33037 | 5194 | 247392 | 49616 | -17124 |
| 18 | 0–50 | 520 | 464 | 520 | 29417 | 5444 | 33037 | 5194 | 247392 | 49616 | -17124 |
| 18 | 50–100 | 520 | 583 | 655 | 29417 | 5444 | 33037 | 5194 | 247392 | 49616 | -17124 |
| 19 | 0–50 | 520 | 463 | 520 | 29417 | 5444 | 33037 | 5194 | 247392 | 49616 | -17124 |
| 19 | 50–100 | 520 | 581 | 656 | 29417 | 5444 | 33037 | 5194 | 247392 | 49616 | -17124 |

For $k\ge20$ take $(x,b,j,\ell,\tau,u,C)=(229,68,343,-8,2301,370,-253)/1000$ throughout and $M=2k/n-.1639$.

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

### Exact sign checks and conclusion

For the 31 rows use $m_p=m_-+(m_+-m_-)p/100$ with the two percentages in the row. Direct rational substitution gives $H_4<0<H_{22}$, $b>0$, $q<1$, $\sigma>0$, $R>0$, $P_3+2P_4M>0$ and all four values $F(m_p,w_\pm(m_p))<0$. To reproduce the arithmetic one may use pairs of integers for fractions, adding by cross multiplication and testing a difference by the sign of its numerator with denominator positive. The bounds for $Q,R_*$ in §4 use the same two endpoints. The subintervals share endpoints and cover the entire interval in each rank.

For all larger ranks make the substitution
$$k=20+z,\qquad a=\frac{5k+1}{3(3k+1)}-\frac{y}{80000(1+y)},\qquad z,y\ge0.$$
This includes every required density by taking $y=80000(a_0-a)/(1-80000(a_0-a))$. Use $m_-,m_+$ themselves for the endpoints. Here are detailed instructions for the polynomial sign check. Form the following thirteen rational functions using the formulas above.

1. Take $-H_4,H_{22},b,1-q,\sigma,R,P_3+2P_4M$.
2. For each $m\in\{m_-,m_+\}$ take $-F(m,w_-(m))$, $-F(m,w_+(m))$ and $17w_-(m)-25B_1(m)$.

For each entry, combine fractions as polynomials in $z,y$, cancel common polynomial factors and clear rational coefficients. Choose the sign making the denominator positive at $z=y=0$. Both numerator and denominator have positive constant term and no negative coefficient. Equivalently the arithmetic test on each reduced polynomial $P$ is

$$
P(0,0)>0,\qquad
[z^i y^j]P\ge0
\quad(0\le i\le\deg_z P,\ 0\le j\le\deg_y P).
$$

There are no poles hidden by cancellation. The original divisions use positive rank factors, $\rho,\kappa,1-t,1+d,2+a,1+x^2,b,\sigma$ and positive constants. In the formal calculation the square is collected in the basis $1,a,a^2,m,w,aw,w^2$ with rank-dependent coefficients. Shorter fractions are checked by cross multiplication and denominator signs are proved. Addition of coefficient arrays and convolution for products preserve polynomial evaluation. Thus the tests concern the full quadrant. The degree-one bound used for the large-rank cubic estimate follows from the last two endpoint comparisons, independently of the four square tests.

In every case convexity now gives $F(m,w)<0$ in contradiction to the nonnegative square. This rules out the trimmed counterexample. Together with the finite rows, propagation and the constructions in §1 it proves the bound in (10) and the attained numerical maximum.
