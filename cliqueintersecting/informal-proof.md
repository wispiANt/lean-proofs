# A Fourier witness for clique intersections

Let $E$ be the set of $k$-subsets of $[n]$, and let $C_A$ consist of the $L=\binom tk$ edges in a $t$-set $A$. Call $S\subseteq E$ small if it lies in some $C_A$, equivalently if at most $t$ vertices occur in its edges. We adapt the graph argument of [Fang and Huang, §§2–5](https://arxiv.org/pdf/2611.27793v1). The projection estimate uses large differences between cliques. The coloring calculation must allow a single repeated color to destroy a hyperedge.

## The criterion and its equality case

Write $D=2^{|E|}$ and $\chi_T(S)=(-1)^{|T\cap S|}$. We seek a real function $f$ with
$$
f(\varnothing)=2^L-1,\qquad
f(S)=-(-1)^{|S|}\quad(S\text{ small and nonempty}),\qquad
|f(S)|<1\quad(S\text{ not small})
$$
whose raw Walsh sum $\sum_S f(S)\chi_T(S)$ vanishes whenever $T$ contains a clique.

For $H(S)=\sum_{G\in F}\chi_G(S)$, orthogonality gives $\sum_S H(S)^2=D|F|$. Indeed the sum of $\chi_G\chi_J$ over all subsets of $X$ is $2^{|X|}$ if $G\cap X=J\cap X$, and zero otherwise, by pairing subsets at a differing coordinate. Each ordered pair $G,J$ agrees on a set containing $G\cap J$. The character of this agreement set is $(-1)^{|S|}\chi_G(S)\chi_J(S)$. Summing the vanishing equations therefore yields
$$
D|F|-2^L|F|^2=\sum_{S\text{ not small}}(1+(-1)^{|S|}f(S))H(S)^2.
$$
This proves the bound, and equality forces $H$ to vanish off the small inputs.

At equality choose a least-cardinality member $M$. Sum the inversion identity $D1_F(R)=\sum_S H(S)\chi_S(R)$ over $R\subseteq M$ with weight $\chi_M(R)$. The left side is $D(-1)^{|M|}$ since only $M$ contributes. On the right only $S\supseteq M$ survive. Thus $M$ is small. The pair $(M,M)$ forces a whole clique inside $M$, so $M$ equals that clique. Every member contains it by intersection with $M$. There are exactly $2^{|E|-L}$ possible supersets, hence all occur. Conversely this full family has the required size and intersection property.

## Construction on a finite vertex set

Now work on $N=L^8$ vertices with $q=\binom Nt$ patterns. Put $d=\binom{t-1}{k-1}$. Distinct patterns intersect in at most $L-d$ edges. We use
$$
4q^3L^5\le 2^d.
$$
In fact $L\ge\binom t2>t$ by symmetry and unimodality. The left side is at most $L^{25t}$ since $q\le L^{8t}$. For $t\ge4096$, $t^{200}\le2^t$ by induction from $4096^{200}=2^{2400}$, using $(t/(t+1))^{200}\ge1-200/(t+1)\ge1/2$. Choose $r$ with $L\le t^r$ and $rt^2\le8d$. At $k=3$ or $t-2$ take $r=3$ using $d\ge\binom{t-1}2$. In the interior take $r=k$ using $L\ge\binom t3\ge t^3/8$ and $td=kL$. Raising $L^{25t}$ to the eighth power now suffices.

Let $B$ be the small inputs and $J$ the union of all frequency sets $J_A=\{T:T\cap C_A=\varnothing\}$. Write
$$
K(S,R)=D^{-1}\sum_{T\in J}\chi_S(T)\chi_R(T),\qquad
Pu(S)=\sum_{R\in B}K(S,R)u(R).
$$
Here $D$ refers to the finite model. By orthogonality, on $J$ the transform of $Pu$ is that of $1_Bu$. Consequently $P$ preserves the space $U$ of functions summing to zero on each cube of subsets of $C_A$. Indeed each such sum depends only on frequencies in $J_A$, and the mask leaves the cube unchanged.

Replacing $J$ by $J_A$ gives the kernel $2^{-L}1_{S\setminus C_A=R\setminus C_A}$. The sum of these kernels differs from $K$ entrywise by at most $q^2 2^{-L-d}$, since repeated frequencies are bounded by pair overlaps and $|J_A\cap J_{A'}|\le D2^{-L-d}$ for distinct patterns.

Suppose $u\in U$ and $|u(R)|\le b(1+2^L1_{R=\varnothing})$. A zero outside part gives a zero fiber sum. For a nonempty outside part and each other pattern, at most $2^{L-d}$ choices of the inside part remain. Thus all individual kernels together cost at most $q^2 b2^{-d}$. As $\sum_B |u|\le(q+1)2^Lb$, the discrepancy costs at most $q^2(q+1)b2^{-d}$. Hence $|Pu|\le b/L^5$.

This makes $I-P$ injective on $U$, hence surjective. The seed $s=2^L1_{\varnothing}-1$ belongs to $U$. Solve $y=P(s+y)$ there. Taking $b=1+\max|y|$ shows $\max|y|\le2/L^5$. The function $1_B(s+y)-y$ has zero transform on $J$, agrees with $s$ on $B$ and equals $-y$ outside. Multiplication by $(-1)^{|S|}$ complements frequencies. This gives the desired finite witness $f_N$ with off-cube magnitude at most $2/L^5$.

## Coloring and interpolation

For $1\le j\le L$ put $a_j=\lfloor N/j^2\rfloor$, $x_j=1/a_j$. Lagrange weights $w_j$ at zero reproduce every polynomial of degree below $L$. As in Fang and Huang's Lemma 4.1, $a_j\ge L^6$ and $\sum|w_j|\le4L$. The ideal absolute weight is
$$
\prod_{i\ne j}\frac{i^2}{|i^2-j^2|}=\frac{2(L!)^2}{(L-j)!(L+j)!}\le2
$$
by factoring the differences. In the actual product $\prod_{i\ne j}a_j/|a_j-a_i|$, flooring decreases numerators and loses at most one from gaps initially at least $L^4$. Each gap retains at least a fraction $1-1/(2L)$, so their product retains at least half by Bernoulli's inequality.

For independent uniform vertex colors in $[a]\subseteq[N]$, form $Q_c(S)$ from the distinct images of size $k$. Define $f(S)=\sum_jw_j\mathbb E_{a_j}f_N(Q_c(S))$. Expand $f_N$ by Walsh inversion. For a contributing frequency $T$, only input edges mapping into $T$ matter. If these contained a clique on $A$, every pair of vertices in $A$ could be extended to one of its edges. The colors on $A$ would be distinct, and every $k$-subset of its image would lie in $T$, a contradiction. Toggling a missing edge therefore cancels at each forbidden input frequency. This works even when duplicate images merge.

For an ordered list $F$ of distinct vertices use the state
$$
u_\phi(S,F)=\mathbb E[\phi(|Q_c(S)|)1_{c\text{ injective on }F}].
$$
Write $R_Hu$ for the sum over positions $j<i$ of $u(S^{ij},H_{<i})$, where $S^{ij}$ identifies vertex $H_i$ with $H_j$, discarding collapsed edges and merging duplicates. A first repeat at $i$ matches just one earlier position. Overwriting its color with that earlier color costs $x=1/a$ by counting the $a$ possible old colors. The prefix is unaffected. Further coloring commutes with the quotient since lost vertices cannot be recovered. Thus the repeat contribution on $H$ is $xR_Hu_\phi$.

For small $S$ take $H$ listing its active set and $F$ inside that set. With $b=\phi(|S|)$,
$$
u_\phi(S,F)=b+x(R_Hu_{\phi-b}-R_Fu_\phi).
$$
Each child can drop the overwritten vertex. Induction gives a polynomial of degree below $L$ with constant $b$, since the active set starts with at most $t<L$ vertices. Every image is small, so using the finite witness prescription as $\phi$ and interpolating gives the required small values.

For $\phi(r)=1_{r=0}$ call this state $d_a$. Take $H$ listing one edge if possible, and empty otherwise. An empty quotient forces a repeat on that edge. Hence
$$
d_a(S,F)=1_{S=\varnothing}+x(R_Hd_a-R_Fd_a).
$$
Start at polynomial zero and iterate this recurrence $L$ times. For $|F|\le k$ each step multiplies the error by at most $2k^2/a$, starting from at most one. For nonempty $S$ and empty $F$ this gives a polynomial of degree below $L$ with zero constant, so its weighted contribution cancels.

Finally choose a minimal subfamily of edges of a nonsmall input spanning more than $t$ vertices. It spans $v\le t+k\le2L$ vertices since deleting one edge suffices. Injective coloring there prevents a small quotient. The probability of a collision is at most $v^2/a$. After subtracting the empty-quotient polynomial times $2^L-1$, the absolute error per node is at most
$$
2/L^5+v^2/a+(2^L-1)(2k^2/a)^L\le10/L^4.
$$
Here $a\ge L^6$ and $k\le L$, so the last term is bounded by $(4/L^4)^L$. The weighted sum has magnitude at most $40/L^3<1$, completing the criterion.
