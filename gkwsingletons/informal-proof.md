# The singleton contribution to binary cube partitions

The limit is the binary edge-and-square case of [Agent 100, §1 (A), December 8, 2026](https://github.com/FlareZ123/sniper/blob/17d399669ec56e15ddc8cba0430f8ad9f49ce40e/problems/subcube-tiling-second-order/im-results/refined-monomer-constant-agent100.md). See the [comparison with earlier arguments](README.md#problem-and-prior-mathematics). We use conditional matching probabilities to obtain the lower estimate.

Let $N=2^d$, $n=N/2$, $y=\sqrt3-1$ and $\alpha=(1-y)/2$. Use natural logarithms. Fixing all coordinates except the first gives a partition into parallel edges whenever $d\ge1$, so $R_d>0$. We work with $d\ge2$ below.

Give a tiling with $u$ singletons weight $t^u$, for $0\le t\le1$. Only singletons, edges and coordinate squares are allowed. Write $W_t(A)$ for the sum of weights on the complement of a hole $A$, and $W_t=W_t(\varnothing)$. In particular $W_0=R_d$ and $W_1=Z_d$. Let $q(A)=W_t(A)/W_t$. By permutations of coordinates and flips, a hole consisting of a single face of dimension $j$ has a common ratio $q_j$.

## Reflection and incidence

Cut along one coordinate. For the sections $A_0,A_1$ let $A_b^*$ repeat section $b$ in both halves. Then
$$
q(A)^2\le q(A_0^*)q(A_1^*).
$$
This specializes Deng, [Lemma 2.2](https://arxiv.org/pdf/2612.24354v1#page=4). For a fixed disjoint family of crossing faces, all its weights are one. The remaining tilings of the two halves can be chosen separately. Assign a half sum of zero if its holes meet the crossing family. The full sum is the inner product of these two lists of half sums, indexed by the entire family. In particular two parallel crossing edges are distinguished from a crossing square with the same union. Reflection identifies the two squared norms with the two doubled sums. Cauchy–Schwarz proves the inequality.

Thus $q_0^2\le q_1$. Splitting by the unique block containing a fixed vertex gives
$$
tq_0+dq_1+\binom d2 q_2=1.
$$
Write $x=\sqrt d\,q_0$, $e=dq_1$, $s=d^2q_2$ and $c=\binom d2 q_2$. In particular $0\le x\le\sqrt e\le1$. Marking a singleton yields the polynomial identity $W_t'=N W_t q_0$, including at zero. Marking a square and one of its four vertices shows $c=4\mathbb E_t[\#\text{ squares}]/N$.

## Uniform concentration

The counting inputs are the Lean4Human arguments for Guo, Kuang and Wang's estimates. Put $L_d=\log d-1-\log y-\alpha$. For each fixed $0<\delta\le1$, writing $m$ for the square count, the number of tilings satisfying $|m-\alpha n|\ge\delta n$ or having at least $\delta n$ singletons is eventually at most $\exp(n L_d-\rho n)$ for some $\rho>0$ by `CubeTypical.small_bad_count`. Also `CubeLower.from_few_singletons` gives $\log R_d\ge nL_d-O(nd^{-1/3}(\log d)^{4/3})$. The latter error is $o(n)$.

Each weight is at most one and $W_t\ge R_d$. Thus the exceptional probability is at most $\exp(-\rho n/2)$ eventually, uniformly even at $t=0$. Since $0\le m/n\le1/2$, its mean tends uniformly to $\alpha$. It follows that $c\to1-y$, $e=1-c-tx/\sqrt d\to y$ and $s=2dc/(d-1)\to2(1-y)=y^2$.

## Deletion on the residual graph

For $t>0$, fix the **entire** square family. The remaining vertices induce a simple graph with cube edges. A completion is exactly a matching with weight $t$ per unmatched vertex. For any induced graph $G$ let $p_i(G)$ denote the probability of leaving $i$ unmatched, extended by zero outside $G$. For present $i$ the empty matching gives strict positivity.

Deleting one vertex changes this vector by at most one in the sum of absolute values. To see this, induct on the number of vertices. On coordinates other than $i$ the law is a mixture of the law on $G-i$ with weight $p_i(G)$ and the laws on $G-i-k$ with weights equal to the probabilities of matching $ik$. The induction hypothesis bounds the latter distances from the vector for $G-i$ by one. Their weights sum to $1-p_i(G)$ and coordinate $i$ contributes $p_i(G)$. This also handles isolated vertices.

Replacing a matched edge $ij$ by two singletons multiplies weight by $t^2$. Consequently
$$
p_i(G)\sum_{j\sim i}p_j(G-i)=t^2(1-p_i(G)),\qquad
\frac{t^2}{p_i(G)}\le t^2+1+\sum_{j\sim i}p_j(G).
$$

## A mixed event

Let $I$ indicate that $i$ remains after removing squares, so $a=\mathbb E_t I=tq_0+e$. For a neighbour $j$,
$$
B_j=\mathbb E_t[I p_j(G)] = \Pr_t(I=1,\ j\text{ singleton}).
$$
Two singletons contribute $t^2q_1$. Each other possibility uses an edge $ik$ in a different direction and contributes $tq(\{i,j,k\})$. Reflection along $ij$ doubles the section containing $i,k$ to a square, and the section containing $j$ to an edge. Therefore $B_j\le t^2q_1+dt\sqrt{q_1q_2}$, using $d$ as an upper bound on the number of other directions.

Multiply the deletion bound by $I$ with the quotient defined as zero when $I=0$. Cauchy–Schwarz gives $a^2\le\mathbb E_t[p_i]\mathbb E_t[I/p_i]$. Since $\mathbb E_t[p_i]=tq_0$, summing the mixed events gives
$$
t\sqrt d\,a^2\le x\left((t^2+1)a+t^2e+t\sqrt d\sqrt{es}\right).
$$
The square family has been averaged with its actual weight throughout. For fixed $0<\eta<1$ and $\eta\le t\le1$, use $e\le a\le1$ to get
$$
\frac{e^2}{3/(\eta\sqrt d)+\sqrt{es}}\le x\le\sqrt e.
$$
Both bounds tend uniformly to $\sqrt y$.

## The endpoint and scale

The derivative of $\sqrt d\log W_t/N$ is $x$. On $[0,\eta]$ the increment lies between zero and $\eta$. On $[\eta,1]$ it tends to $(1-\eta)\sqrt y$ by the mean value theorem. Letting $\eta$ decrease to zero gives $\sqrt d\log(Z_d/R_d)/N\to\sqrt y$. Since $N=2n$, the constant on the requested scale is $2\sqrt y$. It lies strictly between 1 and 2, proving the eventual weak bounds with those constants.
