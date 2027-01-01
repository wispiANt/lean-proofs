# Interpolation along Boolean cube edges

Let $n,d$ be natural numbers with $2d\le n$. Let $F$ be an antichain of subsets of an $n$-point set, with no shattered $(d+1)$-set. Write $h=n-d$ and $m(k)=\max(h,k,n-k)$. We prove
$$
\sum_{A\in F} m(|A|)\le h\binom nd,
\qquad |F|\le\binom nd.
$$
The second inequality is Frankl's conjecture as stated by Frankl and Wang (Conjecture 4.8). The first is a strengthening. All declaration names below are in the namespace `Frankl` of [Solution.lean](Solution.lean).

## 1. Prescribe both differences and values

`Vertex` and `Family` use finite sets, with points numbered from zero. The cap `weight` is $m$. Write $P_k$ for rational polynomials of degree strictly less than $k$, including zero. In `Cube`, each vertex $A$ receives $p_A\in P_{m(|A|)}$. The spaces `Edges` and `Data` record one rational per edge and one allowed polynomial per member of $F$ respectively.

Use the rational label $\lambda_i=i$ in direction $i$. The labels are distinct by `injLabel`. For a set of at most $k$ nodes, `fit` uses the Lagrange polynomial of degree less than the number of nodes, hence in $P_k$. Its values are the requested ones by `fit_eval`. Empty input gives zero.

The linear map `observe` returns all differences
$$
 e(A,i)=p_A(\lambda_i)-p_{A\setminus\{i\}}(\lambda_i)\quad(i\in A)
$$
and all $p_A$ for $A\in F$. Addition and scaling preserve both components. Setting all differences to zero recovers the space of edge-agreeing assignments. We prove surjectivity for arbitrary differences and arbitrary family data simultaneously.

## 2. Two interpolation orders

First `descend` takes prescribed polynomials on $F$. At each other vertex $A$, for every $i\notin A$ it fits the value
$$
p_{A\cup\{i\}}(\lambda_i)-e(A\cup\{i\},i).
$$
This recursion decreases $n-|A|$ and fits at most $m(|A|)$ values. It defines a provisional assignment on the entire cube.

Keep these values only on $K$, the subsets of members of $F$ (`lower`). Elsewhere `ascend` recurses on strictly smaller sets and fits
$$
 e(A,i)+p_{A\setminus\{i\}}(\lambda_i)\quad(i\in A).
$$
There are $|A|\le m(|A|)$ nodes.

To verify `onto`, take an edge with upper endpoint $A$. If $A\in K$, its erasure lies in $K$ and cannot be prescribed, since it is strictly contained in a member witnessing $A\in K$. The descending equation at that erasure therefore holds, and reinsertion recovers $A$. Values provisionally computed outside $K$ cannot affect the required value at this node. If $A\notin K$, the ascending equation gives the difference directly. Every member of $F$ lies in $K$ and keeps its data. This includes the case $F=\varnothing$.

## 3. Missing traces give kernel vectors

For each $S$ of size $s>d$, choose $T(S)\subseteq S$ absent among $S\cap A$ for $A\in F$ (`Missing`). The choice is made in `weighted`. If $S$ were shattered, any $(d+1)$-subset of it would be shattered by intersecting the same witnesses again. On smaller sets the choice is immaterial.

In `Coeff`, take $c_S\in P_{g(s)}$ independently, with `gap` equal to $g(s)=h-s$ for $d<s<h$ and zero otherwise. A polynomial of degree below zero vanishes (`zeroGap`), so nonzero coefficients require $d<s<h$ (`large`). The summand `term` is
$$
 [S\cap A=T(S)]\,c_S(z)Q_S(z),\qquad Q_S(z)=\prod_{i\in S}(z-\lambda_i).
$$
The polynomial $c_S$ groups all powers $z^j$ for $0\le j<h-s$. The degree of $Q_S$ is $s$, so the product has degree below $h$ whenever nonzero (`allowed`). The map `columns` sums over $S$ at each vertex, linearly in the coefficients. In direction $i\in S$ both endpoint evaluations vanish, and for $i\notin S$ erasure leaves the trace unchanged. On $F$ the trace is absent whenever the coefficient is nonzero. Thus the map lands in the kernel of `observe` (`inKernel`).

## 4. Extract a coefficient

For any $S$, sum values at $A\subseteq S$ with sign $(-1)^{|A|}$. This is multilinear coefficient extraction up to an overall sign. If $S\nsubseteq R$, choose $i\in S\setminus R$. The two halves of the powerset obtained by omitting or inserting $i$ cancel for the summand indexed by $R$ (`cancel`).

Suppose the image under `columns` is zero but some $c_S$ is nonzero. Choose such an $S$ of maximum size. Apply the signed sum to the zero assignment and interchange the two finite sums. Every other nonzero coefficient has index $R$ unable to contain $S$, by maximal size and distinctness. Only $R=S$ survives. For $A\subseteq S$, the condition $S\cap A=T(S)$ selects exactly $A=T(S)$. The sum is therefore $(-1)^{|T(S)|}c_S Q_S$, nonzero since $Q_S$ has degree $s$ and rational polynomials form an integral domain. This contradiction proves injectivity (`independent`).

## 5. Count dimensions and telescope

The first $k$ coefficients identify $P_k$ with $\mathbb Q^k$ (`dimP`). In `count`, injectivity bounds the kernel dimension below by the coefficient dimension. Surjectivity identifies the range with the entire product of edge and family data. Rank-nullity and dimensions of finite products give
$$
 \sum_A |A| + \sum_{A\in F}m(|A|)+\sum_S g(|S|)\le\sum_A m(|A|),
$$
where unrestricted sums use the full cube. In particular, the cost of the edge equations is exactly one dimension per edge.

For $k\le d$, $d\le k\le h$, and $k\ge h$, the maximum is respectively $n-k,h,k$. Thus `weighted` splits $m(k)$ as $k+[k\le d] · (n-2k)+g(k)$. All subtractions agree with truncated natural subtraction on their active ranges. The lemma `layers` groups the middle term by size, removes the zero tail, and counts the $k$-subsets. The lemma `telescope` proves by induction
$$
 \sum_{k=0}^d \binom nk(n-2k)=(n-d)\binom nd.
$$
The base is $n$. At the next step replace the previous total $(n-k)\binom nk$ by $(k+1)\binom n{k+1}$ and add the next summand. Cancelling the common edge and coefficient sums proves the weighted inequality.

## 6. Cardinality and endpoints

In `frankl`, if $n=0$ then $d=0$ and the cube has a single vertex. Otherwise $h>0$, and replacing each weight by its lower bound $h$ allows cancellation. For $d=0$ only the initial layer contributes to the telescope. For $h\le d+1$, including $n=2d$, every coefficient space has dimension zero.

Both inequalities are sharp on the full $d$-layer. Equal sizes exclude proper containment. Every trace on a fixed $d$-set can be completed to size $d$ using its complement, and no larger set can occur as a full trace. Every weight is $h$. This example illustrates the statements and is independent of the two target proofs.
