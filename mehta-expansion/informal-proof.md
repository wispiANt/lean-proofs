# Why the ratio has order 1/n

Let A be a nonnegative real n × n matrix with every row and column sum equal to 1, where n ≥ 2. For a set S of size s with 0 < 2s ≤ n, write

$$
F(S)=\sum_{i\in S}\sum_{j\notin S} A_{ij},\qquad
\phi(A)=\inf_S F(S)/s.
$$

Delete one copy of 1 from the complex characteristic roots. Let g be the smallest remaining value of $1-\operatorname{Re}\lambda$. We consider the quotient $\phi(A)/g$ only for g > 0. The infimum of these quotients is Γ(n).

## 1. A stochastic witness

Follow [Mehta, Construction 4.27 and Theorem 4.30](https://arxiv.org/pdf/2301.08181v1), with m = n−1 and indices 0 through m. We use the [Chet proof](https://github.com/wispiANt/lean-proofs/blob/bc850a113f23b1bee551d18dce51ab2cd98e88b1/chet/informal-proof.md) included as Lean source in this package. It provides a sequence h with $r=h_0>0$ and $r^m=1/n$. For i < m, row i contains $h_j$ at column $i+1-j$ for $0\le j\le i$. Column zero receives the balance $b_i=1-\sum_{j=0}^i h_j$. This uses the summation index in the border formula on p. 79, as required for the row sum. The last row reflects the first column about the opposite diagonal, with corner $1-\sum_{i<m} b_i$.

Write $D=z\,d/dz$, so $D$ multiplies coefficient $k$ by $k$. With $a=1/r$ the library constructs series $S,G$ with constant terms 1 and $G_i<0$ for $0<i<m$. The equation $mS\,DG=-G\,DS$ through degree $m-1$ makes $D(SG^m)$ vanish to that order. Hence $SG^m=1$ through degree $m-1$. The other equation, through degree $m$, is

$$
(m-D)S=\frac{m(1-azG)}{(1-z)^2}.\tag{1}
$$

For $1\le m<128$ continuity gives the positive root of $r^m=1/(m+1)$, so $a^m=m+1$. Both series equations determine coefficients recursively up to degree $m-1$. Kernel-checked integer intervals at scale $2^{256}$ bracket $a$ and certify positive lower bounds for $S_i$ and $-G_i$ for $0<i<m$. The root condition supplies the last degree of (1) via the coefficient identity below. For $m\ge128$ the construction instead varies one initial coefficient in a recursion that clips each subsequent value to a prescribed interval. The bounds within these intervals ensure the required signs. Hitting either endpoint propagates to the corresponding endpoint at each later step, forcing opposite signs of the final residual at the two extremes. Continuity gives a zero of the residual where no clipping occurred. This gives (1) through degree $m$ and recovers the root condition.

Take $H=r/G$ through degree $m-1$ with $H_m=0$ and set $h_i=H_i$ for $i<m$. Recursion in $HG=r$ gives $h_i>0$ from the signs of $G$. We have $H^m=r^m S$ through degree $m-1$. Define an auxiliary series $U$ by $(H-z)U=H-DH$. Then $U_0=1$, and for $t>0$,

$$
[z^t]H^t U=[z^t] (H^t-H^{t-1}DH)+[z^{t-1}]H^{t-1}U.
$$

The power rule makes the first term zero, so the left side is always 1. Multiplying (1) by $r^m$ gives $(m-D)H^m$ on the left since $m-D$ kills the degree-$m$ discrepancy. Divide by $m(1-z/H)$ to obtain $H^mU=r^m/(1-z)^2$ through degree $m$. This step is reversible because the divisor has nonzero constant term. At degree $m$ the resulting equation is precisely $1=(m+1)r^m$.

To check the borders, set $W=z(aG-1)/(1-z)$. Equation (1) gives $mW_m=S_{m-1}>0$, and $W_{i+1}-W_i=aG_i<0$ for $1\le i<m$. Thus $b_i=[z^{i+1}]HW>0$ for $i<m$. Writing $b_m$ for the corner, summing the borders and using $H_m=0$ gives $b_m-b_{m-1}=[z^m] (H-z)/(1-z)^2$. By (1) and the power rule this equals $[z^m]H^{m+1}\ge0$.

For $0\le s\le t\le m$, the sum of columns $s$ through $m$ in the first row of $C^t$ is $[z^{t-s}]H^tU$. For $s=0$ this follows from row normalization and the coefficient identity. For $s>0$, the previous row of the walk is supported through $t-1$. From each index $i$ there the mass sent to columns at least $s$ is the sum of $h_j$ with $j+s\le i+1$. Interchanging sums gives convolution with $H$, proving the formula by induction. At $t=m$ the sums are $(m+1-s)r^m$. Consecutive differences give a constant row.

The ordinary rows sum to one. The corner makes the first column sum to one, and reflection gives the other column sums and the final row sum. Thus C is admissible once its gap is known. At n = 2 the trace recursion has no steps and every entry equals 1/2.

## 2. The spectrum and the cut

Form P with row i equal to the first row of $C^i$. Each step advances by at most one column. Reaching column i in i steps requires i superdiagonal moves, each of weight r. Hence P is lower triangular with diagonal $r^i$ and is invertible. Its last row is uniform, so the column sums make this row stationary. Therefore $PC=TP$, where row i of T is the unit row at $\min(i+1,m)$. T is upper triangular with m zeros and a final one on its diagonal. The characteristic polynomial of C is $X^m(X-1)$. Removing one root 1 leaves m zeros, giving g = 1.

The same shift shows that every positive power of C has trace one. To identify the parameters with Mehta’s recursion, truncate to the coefficients and borders with indices below $k$, giving a matrix $T_k$ for $1\le k<m$. Telescope $C^k-T_k^k$ and cycle each product under the trace. In each of the $k$ terms only the $m-k$ entries $h_k$ can contribute from $C-T_k$, since the other $k-1$ factors advance by at most one each. Their product on the required superdiagonal is $r^{k-1}$. Consequently $1-\operatorname{tr}(T_k^k)=k(m-k)r^{k-1}h_k$, which determines the coefficients successively.

Take $k=\lfloor n/2\rfloor$ and $S=\{0,\ldots,k-1\}$. Only the entry from k−1 to k can cross the cut, and it equals r. For both parities Bernoulli gives

$$
r^m=1/n=1-m/n\le(1-1/n)^m.
$$

Taking positive roots gives $nr\le n-1\le 2k$. Thus $\phi(C)\le r/k\le2/n$. This proves the upper bound and supplies an element of the set defining Γ(n).

## 3. The trace of a shifted inverse

Now take any admissible A with g > 0. Put $d=g/(4n)$, $x=1+d$ and $p(X)=\det(XI-A)$. The all-ones vector shows that 1 is a root. Every other root has real part at most $1-g$, so $p(x)\ne0$ and $B=(xI-A)^{-1}$ exists.

The polynomial identity $p(x+X)=\det(I+XB)p(x)$ follows by multiplying matrices. Differentiating at zero gives $\operatorname{tr}B=p'(x)/p(x)$. Splitting p over the complex numbers expresses this quotient as the sum of $1/(x-\lambda)$ with multiplicity, even when A has no eigenbasis. One term equals 1/d. Each remaining term has real part at most 1/g since for $a\ge g$,

$$
\operatorname{Re}(a+ib)^{-1}=a/(a^2+b^2)\le 1/g.
$$

Summing and using the upper bound n for the number of remaining terms gives $\operatorname{tr}B\le 1/d+n/g$.

## 4. Turning the trace bound into expansion

The two inverse identities imply that every row and column of B sums to 1/d. The maximum M of column j is positive by the column sum. If it occurs at $i\ne j$, then $(1+d)M=\sum_k A_{ik}B_{kj}\le M$, a contradiction. Hence $B_{ij}\le B_{jj}$.

For an admissible S put $z_i=\sum_{j\in S} B_{ij}$, $t=\sum_{j\in S}B_{jj}$ and $y_i=t-z_i$. Applying the diagonal bound first to S and then to its complement gives

$$
0\le y_i\le\operatorname{tr}B-1/d\le n/g.
$$

The mean of $dz_i$ is $s/n\le1/2$ by the column sums. Any two values differ by at most $dn/g=1/4$, so each is at most 3/4. On S the inverse equation gives $(Ay-y)_i=1-dz_i\ge1/4$. Sum over S. The contribution of columns in S to $\sum_{i\in S}(Ay)_i$ is at most $\sum_{j\in S}y_j$ by nonnegativity and the column sums of A. Outside S the contribution is at most $F(S)n/g$. Consequently $s/4\le F(S)n/g$.

## 5. Both infima

Singletons give admissible cuts even for n = 2. Taking the infimum over S gives $\phi(A)\ge g/(4n)$. Applying this to C proves the two-sided witness statement. The set of positive-gap quotients is nonempty by C and bounded below by nonnegativity. Dividing the general inequality by g and taking its infimum gives $1/(4n)\le\Gamma(n)$. Weakening 4 to 15 recovers the lower constant of Mehta’s Lemma 4.2. Together with the prefix cut this answers Question 2 up to absolute constants.
