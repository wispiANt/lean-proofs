# A uniform bound on the total missed multiplicity

**Theorem.** There are a finite set $F$ of real numbers and a natural number $C$ such that every finite tree has a vertex signing whose switched adjacency matrix has all its non-main eigenvalues in $F$, with total algebraic multiplicity at most $C$.

This is a partial answer to the tree part of Akbari, Kumar, Mohar and Pragada, [Problem 1.6](https://arxiv.org/pdf/2609.27046v1#page=5). The problem asks for zero misses at order at least three. The argument also covers the two smaller nonempty orders.

## 1. What a signing has to do

Let $A$ be the adjacency matrix. A signing $s$ hits a subspace if some vector in it has nonzero dot product with $s$. With $D=\operatorname{diag}(s)$, the signs on edges of $DAD$ are the products of their endpoint signs. Since $D^2=I$, multiplication by $D$ carries the eigenspaces of $A$ bijectively to the corresponding switched eigenspaces. The coordinate sum of $Dx$ is $s^Tx$. Similarity preserves the characteristic polynomial. Thus we can work on $A$ throughout and charge a missed eigenspace its entire root multiplicity.

For clarity, the equality of geometric and algebraic multiplicities used here follows also by putting $T=A-λI$. If $T^2x=0$, then $\|Tx\|^2=x^TT^2x=0$. Induction collapses every generalized eigenspace to the ordinary one. See `missed_eq_nonMain`, `root_count` and `missed_count`.

## 2. A weighted estimate for trees

Select any finite set of distinct real eigenvalues, called labels. Choose one eigenvector at each label $λ$. A vertex is active for that label when the entry there is nonzero. Write $S_λ$ for this support and $w_λ=λ^2$. We prove

$$
\sum_{λ,μ:\ S_λ\cap S_μ\ne\varnothing}w_λw_μ
\le 8\sum_λ w_λ|S_λ|. \tag{1}
$$

The pairs are ordered, including the diagonal. Root the tree. One can choose a parent by decreasing distance to the root. The chosen edges are distinct and exhaust the edges by the tree edge count. The root has no parent edge.

### Arbitrary cuts

At a vertex $v$ write $a,c,s,α$ for the weights active there, active only at its parent, active only there relative to its parent, and active at both, respectively. Thus $a=s+α$. Let $h$ count children. At an inactive vertex the sum of neighbour entries vanishes. An active neighbour forces another. In particular an active parent forces an active child. Let $z$ count by weight those labels inactive both here and at the parent with some active child. Each such label has at least two active children. The weight of inactive labels with an active neighbour is $c+z$.

Put $b=2h+c+z-s$. Every subset $H$ of vertices satisfies

$$
0\le\sum_{v\in H} b_v+
\sum_{j\notin H,\ p(j)\in H} α_j . \tag{2}
$$

To see this, fix a label and its vector $x$. Use variables $y$ on $H$, extended by zero elsewhere. Let $m$ count active vertices in $H$ without an active parent. Use one constraint at each of the other $|H|-m$ vertices. At an inactive vertex impose $y_i=0$. At an active one with active parent impose $x_{p(i)}y_i=x_i y_{p(i)}$. This includes edges entering $H$. On each of the $q$ edges leaving $H$ toward an active child with active parent, impose zero at the parent. Finally impose the induced eigenvector equation at each of the $k$ inactive vertices in $H$ having any active neighbour in the original tree.

All solutions satisfy the induced equation everywhere. At an active vertex multiply the desired equation by $x_i$ and use the edge equalities to replace $x_i y_j$ with $x_j y_i$ for every neighbour, then use the original equation. An inactive vertex without active neighbours has only zero terms. Rank-nullity now gives

$$
m\le \dim\ker(A_H-λI)+q+k.
$$

No independence of rows or connectivity of $H$ is necessary. Multiply by $λ^2$ and sum over the labels. The spectral contribution is at most $\operatorname{tr}(A_H^2)$ by real symmetric diagonalization. This trace counts internal edges twice and is at most $2\sum_{v\in H}h_v$. Rearranging proves (2). See `cut_rank`, `spectral_budget`, `trace_budget` and `weighted_cut`.

### From cuts to vertex inequalities

Work from the leaves up. Define $U_v=\min(α_v,b_v+\sum_j U_j)$ over children $j$. If $U_v<0$, include $v$ and follow precisely the children with $U_j<α_j$, recursively. The selected set has no vertex above $v$. Every outgoing child contributes its cap. Summing the uncapped equalities cancels all selected terms except $U_v$, giving the cut cost in (2), a contradiction. Thus $K_v=s_v+U_v$ satisfies

$$
s_v\le K_v\le a_v,\qquad K_v\le c_v+z_v+\sum_j U_j+2h_v.
$$

At the root $K=a$. This is the recursion in `Rooted.branch` and `Rooted.costs`.

### First appearances and the potential

List on each incoming edge the labels active at either endpoint. The root list contains just its active labels. At child $j$ of $v$, split the labels active at $j$ but inactive at $v$ into those active at the parent of $v$ and the rest. Write $r_j,e_j$ for their weights. Then $s_j=r_j+e_j$, $r_j\le c$, $\sum r_j\ge c$, and $\sum e_j\ge2z$.

Every pair in (1) occurs on a list. Take one of minimum depth. Outside the root it contains a fresh member of weight class $e_j$. Pairs with a partner active at $v$ cost at most $2az$ across all children together. Other new pairs cost at most $2r_je_j+e_j^2$ per child. Thus the charge at $v$ is bounded by
$$
Q_v=2az+\sum_j (2r_je_j+e_j^2).
$$

Use $P(t,k)=t^2-(t-2k)_+^2$ and $D(B,x)=B_+^2-(B-x)_+^2$, where $u_+=\max(u,0)$. For nonnegative increments $D$ increases in each variable, is at most $2B_+x$, and satisfies
$D(B,x+y)=D(B,x)+D(B-x,y)\le D(B,x)+D(B,y)$.
Monotonicity in $B$ follows from the successive formulas $0,B^2,2Bx-x^2$.

Write $U=\sum_jU_j$. The bounds on $K$ give
$$
P(a+c,K)\le4ac+D(a-c,2z+2U)+8ah.
$$
Indeed for $c\ge a$ use $K\le a$. Otherwise first take increment $2z+2U+4h$ and bound the last drop by $8ah$. On a child the list weight is $a+r_j+e_j$. Expanding $P$ there, replacing $(a-r_j)^2$ below by $(a-r_j)_+^2$ and using $r_j\le c$ gives
$$
P_j\ge4ar_j+2ae_j+2r_je_j+e_j^2+D(a-c,e_j+2U_j).
$$
Summing the drops bounds $D(a-c,2z+2U)$ from above. Hence $P_v+Q_v\le8ah+\sum_jP_j$. Summing over vertices leaves the root potential $a_{\rm root}^2$, exactly enough for the root pairs.

For each label the children of active parents inject into active vertices. An active child maps to itself. An inactive child maps to one of its active children. The parent of the image distinguishes the two cases and identifies the preimage. Thus $\sum_v a_vh_v\le\sum_λ w_λ|S_λ|$, proving (1). See `local_potential`, `Rooted.charge`, `Rooted.cover`, `slots` and `ordered_pairs`.

## 3. Grouping roots and bounding the small factors

For rational $v$, detection of the $λ$-eigenspace by $v$ is equivalent to strict decrease of the multiplicity of $λ$ under $A\mapsto A+vv^T$. If $v$ misses, the old eigenspace survives. If $v^Tx\ne0$ for an old eigenvector, pairing the updated equation for $y$ with $x$ gives $(x^Tv)(v^Ty)=0$. Every updated eigenvector at $λ$ therefore belongs to the proper subspace of the old eigenspace perpendicular to $v$.

Multiplicity in each of these two rational characteristic polynomials is constant on conjugates, since vanishing of each derivative is determined by divisibility by the minimal polynomial. Apply this to signs and coordinate vectors. Conjugate roots are hit together and have identical eigenspace supports. One eigenvector realizes the entire support by successively adding multiples of vectors nonzero at each desired coordinate and avoiding finitely many forbidden scalars. See `detects_iff_drop`, `conjugate_count`, `conjugate_hits`, `conjugate_support` and `full_support`.

For a monic rational irreducible factor $i$ let $W_i$ be the sum of squares of its distinct real roots and $S_i$ their common support. For any subfamily $I$, let $N_i$ consist of the other members whose supports meet $S_i$. Grouping (1) gives `grouped_pairs`
$$
\sum_{i\in I}\left(W_i^2+W_i\sum_{j\in N_i}W_j\right)\le8\sum_{i\in I}W_i|S_i|. \tag{3}
$$
The first term includes all ordered pairs within one factor.

For each natural $L$ a fixed finite set $F(L)$ contains every root with factor weight less than $L$. Include zero. The integer adjacency matrix gives algebraic integrality. The minimal polynomial has integer coefficients, divides the characteristic polynomial after mapping to the reals, splits there and has simple roots. For a nonzero root the product of all squared conjugates is at least one by the integer constant term. AM–GM bounds the degree by $W$. For $W<L$ each absolute root is at most $L+1$. Multiplying successive linear factors bounds every absolute coefficient by $(L+2)^L$. Only finitely many coefficient tuples occur. Take the union of their real root sets and include zero. See `root_data`, `degree_le_energy`, `product_coeff` and `finite_low`.

## 4. One signing

Put $F=F(32)$, $t=|F|$, $M=4t$, $D=F(8M+1)$ and $R=M|D|+t+1$. Demand one hit per factor with $W_i\ge32$, called high. Reserve the union $B$ of the high supports of size at most $M$. By (3) on a singleton, $W_i\le8|S_i|$ for high factors. Each reserved factor has its own representative in $D$, so $|B|\le M|D|$.

For each root in $F$ of multiplicity at least $R$ also demand a hit by a witness vanishing on $B$. There are at most $t$ such demands. They are feasible together. Take each new vector to vanish on $B$ and on all earlier pivot coordinates. Dimension leaves a nonzero vector and hence a fresh pivot. Assign signs in reverse order, choosing between the two pivot signs to make the current dot product nonzero. Later assignments leave that dot product unchanged. See `reserve_bound` and `pivot_signing`.

Suppose the combined demands fail. Keep the second list fixed and choose a smallest failing high subfamily $I$. It is nonempty. Delete $i$ and choose a successful signing for the rest. Freeze the signs outside $S_i$. For each of the $d_i=|N_i|$ touching high demands take a linear form nonzero at this signing. Include witness forms for the second list unless $S_i\subseteq B$, when all those witnesses vanish on $S_i$. Write $q\le t$ for the number included.

Their product $g$ has degree at most $d_i+q$ and is nonzero at the chosen signing. Wherever it is nonzero, all demands except $i$ hold, so $i$ fails. Flipping any coordinate of $S_i$ then hits $i$ and must kill the product. Consequently $\langle g,Tg\rangle=0$ for the sum $T$ of the coordinate flips on $S_i$, using the counting inner product.

Each flip is a self-adjoint involution. A product term odd in exactly $k$ of the free signs is a $T$-eigenfunction of eigenvalue $|S_i|-2k$. Group terms by $k$. Different groups are orthogonal. If $|S_i|>2(d_i+q)$, every contributing eigenvalue is positive and at least one group is nonzero, contradicting the zero inner product. This local version of the cube argument is proved in `Cube.low_independent` and `cube_bound`.

Thus $|S_i|\le4d_i$. Indeed $q=0$ for $|S_i|\le M$, and otherwise $2q\le2t<|S_i|/2$. Now $8|S_i|\le32d_i\le\sum_{j\in N_i}W_j$. In (3) the ordered off-diagonal sum alone covers the right side, leaving no room for the strictly positive diagonal. This proves feasibility.

The resulting single signing hits every root outside $F$ and every root in $F$ of multiplicity at least $R$. The missed multiset therefore has cardinality at most $C=t(R-1)$. See `combine`, `of_grouped`, `of_cube`, `count_misses` and the final declaration in [Solution.lean](Solution.lean). [The project notes](README.md) identify the precursor arguments and give verification instructions.
