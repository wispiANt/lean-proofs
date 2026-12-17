# Two restrictions for three-wise intersecting families

We prove that one real $c>0$ works for every positive $n$ in
$$
|A|\le 2^{n-c n^{1/21}}
$$
for regular increasing three-wise intersecting families and for symmetric three-wise intersecting families. See [the source statements](README.md). All triples allow repetitions.

## A moment criterion

On $G=\mathbb F_2^n$ use uniform averages, $a_X=E1_X$, $\mu_X=1_X/a_X$ for nonempty $X$, and
$(u*v)(x)=E_y u(y)v(x+y)$. Write $M_p(u)=E u^p$. For even $p\ge100$ call $X$ flat if
$M_p(\mu_X*\mu_X-1)\le 1024^{-p}$.

For any integer $j\ge0$ and independent uniform shifts $z_1,\ldots,z_j$, put
$U(z)=E_y\prod_i u(y+z_i)$ and define $V(z)$ similarly for $v$.
Then $M_j(u*v)=E_z U(z)V(z)$. Indeed, on expanding the latter product and averaging the shifts for fixed $y,w$, each factor averages to $(u*v)(y+w)$. Consequently self-convolutions have nonnegative integer moments, and Cauchy–Schwarz gives
$$
M_p(u*v)^2\le M_p(u*u)M_p(v*v).
$$

Suppose $a_X\ge2^{-p}$ and flatness fails. Write $H=\mu_X*\mu_X$. Since $H-1=(\mu_X-1)*(\mu_X-1)$, the quantities $T(j,k)=E(H-1)^jH^k$ are nonnegative for $k=0$. The recursion
$T(j,k+1)=T(j,k)+T(j+1,k)$ gives nonnegativity and monotonicity in $k$. Summing 8192 steps shows $T(j,k+8192)\ge8192 T(j+1,k)$. Iterating with $q=8192p$ gives $E H^q\ge 8^p$.

Put $b=1/32768$, $S=\{H\ge1+b\}$ and $s=1-524288\,1_{G\setminus S}$. Since $(1+b)^{8192}\le e^{1/4}\le2$, we have $E H^q s\ge8^p-524288\cdot2^p\ge1$.
Intersect $q$ independent uniform translates of $X$ to form $M$. Each pair $y,w$ lies in $M$ with probability $(a_X^2 H(y+w))^q$. Hence the average over the shifts of
$E_x(1_M*1_M)(x)s(x)$ is at least $a_X^{2q}$. Choose an outcome attaining at least this value. Its score is at most $a_M^2$, giving $a_M\ge a_X^q$. Dividing the score by $a_M^2$ shows that $\mu_M*\mu_M$ puts mass at least $1-1/524288$ on $S$.

Apply [PaperLib's finite-field almost-periodicity theorem](https://github.com/google-deepmind/formal-papers/blob/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Combinatorics/Additive/AlmostPeriodicity.lean#L228-L242) with both sets $M$, density threshold $2^{-pq}$, test set $S$ and error $1/524288$. It supplies a subspace $W$ of codimension at most $Kp^8$ for an absolute $K\ge1$, since $\lceil C(pq+1)^4\rceil\le(C\,8193^4+1)p^8$. Now $P=\mu_W*(\mu_M*\mu_M)$ puts mass at least $1-1/262144$ on $S$. Thus
$$
\max_x (\mu_W*\mu_X)(x)\ge E PH\ge (1+b)(1-1/262144)>1+1/65536.
$$
The first inequality follows by shifting convolution factors in the average, leaving an average of $\mu_W*\mu_X$ against probability densities. A coset therefore raises the relative density of $X$ by a factor at least $1+1/65536$.

## Regularity and restriction

Keep every section on $G$. Write $x[I=s]$ for replacing the bits of $x$ on $I$ by those of $s$, and $X_{I=s}$ for the preimage of $X$ under this operation. For increasing $X$ set
$\beta_i(X)=E_x\mu_X(x)(2x_i-1)$, interpreting bits as integers. For $F=\mu_X$ put $e_I(F,s)=E_x|F(x[I=s])-F(x)|$.
Resampling gives
$$
E_s e_I(F,s)\le\sum_{i\in I}\beta_i(X).
$$
For one coordinate, either fixed value costs half the difference of the two conditional means by monotonicity. This equals the bias. Replace coordinates one at a time and use the triangle inequality. Each intermediate vector is uniform, as swapping the corresponding bits of two independent vectors is a bijection.

Let $L=10^6 K$. For $R\ge p^8$, maximize $a_{X_{I=1}}\exp(-|I|/(LR))$ over $I$. The maximizing section $Y$ has $a_Y\ge a_X$ and $|I|\le LR(-\log a_X)$, with natural logarithms. Comparison with $I\cup J$ gives
$a_{Y_{J=1}}\le a_Y\exp(|J|/(LR))$.
In particular $\beta_i(Y)\le e^{1/(LR)}-1\le 2/R$.

For any subspace $W$ of codimension $r$, select at most $r$ standard unit vectors whose images form a basis of $G/W$. Write $J$ for their coordinates. Every vector agrees off $J$ with some vector of $W$, by subtracting a combination of these units. Thus every coset projects uniformly onto all the remaining bits, since the projection is a surjective affine map. Increasingness bounds its relative density by $a_{Y_{J=1}}$. If $r\le Kp^8$, the ratio to $a_Y$ is at most $e^{10^{-6}}<1+1/65536$. The moment criterion forces flatness whenever $a_X\ge2^{-p}$.

## Two patterns

Take $A$ regular, increasing and nonempty, with density $a$. Complement pairing gives $a\le1/2$ since a complementary pair violates intersection. Put $d=-\log a\ge1/2$. All biases equal some $\beta$. For $S(x)=\sum_i(2x_i-1)$, independence yields $E e^{tS}=\cosh(t)^n\le e^{nt^2/2}$. Jensen on $A$ at $t=\beta$ gives $n\beta^2\le2d$.

Set $p=2\lceil1500Ld\rceil$. Then $100\le p$ and $3000Ld\le p\le4000Ld$. Suppose $n\ge p^{21}$. Thus $\beta\le2/p^{10}$, $a/2\ge2^{-p}$ and $L(-\log(a/2))\le p/1000$.

Restrict $A$ at $R=p^9$ to obtain $B=A_{I=1}$ with $|I|\le p^{10}/1000$. The mean cost of resampling $I$ in $F=\mu_A$ is at most $1/100$. By averaging the sum of the errors at $s$ and $1-s$, choose $s$ with both errors at most $1/50$. Hence $A_{I=s}$ has density at least $a/2$. Restrict it at $R=p^8$ to get $C=(A_{I=s})_{J=1}$ with $|J|\le p^9/1000$. Both $B$ and $C$ are flat.

Write $Q(x)=F(x[I=1-s])$. For uniform $t$, compare $Q(x[J=t])$ to $F(x)$ through $F(x[J=t])$. The first mean cost is at most $1/50$ by uniformity of the resampled vector. The second costs at most $1/100$. Also $E_t e_J(\mu_B,t)\le 1/100$ by the bias bound for $B$. Complementing $t$ in the comparison for $Q$ preserves the mean. Thus some $t$ has $e_J(\mu_B,t)\le1/10$ and $D=(A_{I=1-s})_{J=1-t}$ of density at least $a/2$.

## The contradiction

Set $f(x)=\min(\mu_B(x),\mu_B(x[J=t]))$. Its mean is at least $1/2$, and $0\le f*f\le\mu_B*\mu_B$. For $0\le u\le v$, splitting at $v=2$ gives $u^p\le2^p(1+(v-1)^p)$. Thus $M_p(f*f)\le4^p$. With $w=\mu_C-1$ the moment inequality gives
$$
M_p(f*w)^2\le (4/1024)^p.
$$
If there were no $x\in D,y$ with $y[J=t]\in B$ and $x+y\in C$, then $f*\mu_C$ would vanish on $D$. There $f*w=-Ef$, giving $M_p(f*w)^2\ge(1/16)^p$ since $a_D\ge2^{-p}$. This is impossible.

Lift such a pair through the sections. On $I$ the members from $C,D$ have complementary assignments. On $J\setminus I$ those from $B,D$ have complementary assignments. Elsewhere the three bits have even parity. The triple has no common point, a contradiction.

Therefore $n^{1/21}\le4000Ld$. Since $\log 2\le1$, taking $c=1/(4000L)$ proves the asserted bound. The empty family is immediate. For a symmetric family, take its upward closure. Three witnesses inside the three supersets have a common point, and each automorphism still preserves the closure. Transitivity bijects the point stars, proving regularity. Applying the same bound to the closure proves the second assertion with the very same constant.
