# Why three extra columns suffice

## 1. From triangles to rows

OpenAI’s Theorem 1.1, linked in the [README](README.md), gives a power improvement for every sufficiently large size. We use the sequence supplied by `OAI.Problem355.heilbronn_power_lower_bound`. For a fixed $\eta>0$ and arbitrarily large $N$, there are $N$ points $p_i=(u_i,v_i)$ in the unit square whose triangles all have area at least $a=N^{-2+\eta}$. Numbering the finite set by a bijection preserves distinctness, as checked by `heilbronnPowerBound`.

Take $N=n+3$ with $n\ge1$. The three vectors $1,u,v$ have a common orthogonal complement of dimension at least $n$. Use $n$ orthonormal vectors from it as the rows of $F$. Then $FF^T=I$. Applying Bessel’s inequality to each coordinate vector gives the column norm bound (`exists_orthonormal_kernel`, `exists_matrix_of_points`).

## 2. Recovering the missing coordinates

Fix any $n$ indices $S$. For $x\in\mathbb R^n$ let $y=F^Tx$ and $r=\sum_{s\in S}y_s^2$. Thus $\|y\|=\|x\|$ and $r=\|F_S^Tx\|^2$. Exactly three indices $i,j,l$ are missing. Since $y$ is orthogonal to $1,u,v$, the missing coordinates solve a system with columns $(1,u_h,v_h)^T$ for $h=i,j,l$. Its right sides are $-\sum_{s\in S}b_s y_s$ for $b=1,u,v$. Each square is at most $Nr$ by Cauchy–Schwarz since $0\le b_s\le1$.

The determinant $D$ has magnitude twice the triangle area, hence $2a\le |D|\le 2$ by expanding in coordinate differences. Each cofactor lies in $[-1,1]$ as a difference of products in $[0,1]$. Expanding the determinant for the first coordinate gives $Dy_i$ as a sum of three terms of magnitude at most $\sqrt{Nr}$. Permuting the indices gives the other two estimates. Consequently
$$
4a^2(y_i^2+y_j^2+y_l^2)\le27Nr,\qquad
a^2\|y\|^2\le(27/4+1)Nr\le8Nr,
$$
where $a^2\le1\le N$. This is `core_bound`, using `sq_sum_mul_le` and `cramer_sq_le`.

## 3. Passing to the least singular value

For $M=F_S$ we have $\|M^Tx\|\ge d\|x\|$ with $d=a/\sqrt{8N}>0$. This makes $M^T$ injective and thus surjective. Take a unit vector $z$ attaining $\sigma_n(M)=\|Mz\|$, obtained from a least eigenvector of $M^TM$. The eigenbasis expansion gives the matching lower bound on all unit vectors. In Lean the last index is $n-1$, also valid for $n=1$.

Write $z=M^Tw$. Then $d\|w\|\le1$ and
$1=\langle w,Mz\rangle\le\|w\|\sigma_n(M)$, so $\sigma_n(M)\ge d$. This is `le_sigmaLast_of_transpose`. Taking the infimum over the finite nonempty family gives $\tau(F)\ge d$ (`exists_tau_eq`, `exists_matrix_of_points`).

## 4. Defeating every fixed log power

For any threshold $m$, choose $N\ge m+4$. Then $n=N-3\ge m$ is positive and $n\le N\le4n$. Bounding the two factors of $N^{-5/2}N^\eta$ separately yields
$$
\tau(F)\ge \frac{4^{-5/2}}{\sqrt8} n^{-5/2+\eta}.
$$
Thus $C(3,n)$ would have to dominate $c n^\eta$ along an unbounded sequence for $c=4^{-5/2}/\sqrt8$. Yet every $O((\log n)^q)$ function for fixed $q>0$ has absolute value at most $(c/2)n^\eta$ eventually. This proves the journal conjecture false at three and hence in general. A constant satisfies the growth condition with $q=1$, so the preprint conjecture fails too (`exists_large_tau`, `not_polylogBoundAt_three_of_heilbronn`, `ArxivConjectureAt.polylog`).
