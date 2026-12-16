# Why a row bound forces coordinatewise expansion

Let $A$ be a real $n\times n$ matrix with $n\ge2$. Call a nonzero real vector $x$ a **weak witness** for $A$ if $|(Ax)_i|\ge |x_i|$ for every $i$. We seek one whenever all squared row lengths are at least $m=n-1$. The key is to turn the absence of a witness into strict **column** bounds after multiplying each row by a positive weight. Summing then contradicts the row bounds. Keeping track of equality will determine the exceptional matrices.

## 1. Positive multipliers for each choice of signs

Assume there is no weak witness. For $s\in\{-1,1\}^n$ write $T=\operatorname{diag}(s)$. The image of
$$x\longmapsto ((TA-I)x,(TA+I)x)$$
misses the probability simplex in $\mathbb R^{2n}$. Indeed, a point of intersection would have a nonzero preimage with $TAx\ge |x|$.

Separate this subspace strictly from the compact simplex. The separating functional vanishes on the subspace by linearity and is positive at every coordinate vertex. Writing its two blocks as $a,b>0$ gives $A^TT(a+b)=a-b$. Normalize their combined sum to one. Thus for each $s$ we have
$$z(s)=a+b>0,\quad \sum_i z_i(s)=1,\qquad
u_j(s)=\sum_i z_i(s)s_i A_{ij},\qquad |u_j(s)|<z_j(s).$$

## 2. Choosing a distribution on signs

For a probability distribution $p$ on the sign vectors, define
$$d_i=\sum_s p_s z_i(s),\qquad q_i(s)=p_s z_i(s)/d_i,\qquad
X_{ij}=\sum_s q_i(s)s_i s_j.$$
Each $d_i$ is positive, $\sum_i d_i=1$, and each $q_i$ is a probability distribution. We will choose $p$ so that $X+X^T=2I$.

Put $H=X+X^T-2I$. It is symmetric with zero diagonal. Define continuous costs
$$g_s(p)=\sum_i\frac{z_i(s)}{d_i}s_i(Hs)_i,\qquad E=\sum_s p_s g_s(p).$$
There exists a $p$ for which $E\le g_s(p)$ for every $s$. Indeed, set $h_s=\max(0,E-g_s(p))$ and $L=\sum_s h_s$. The continuous map $p\mapsto(p+h)/(1+L)$ takes the compact convex probability simplex into itself. Brouwer’s fixed-point theorem gives a point with $h_s=Lp_s$. There
$$\sum_s h_s^2=L\sum_s p_s(E-g_s(p))=0,$$
which proves the assertion.

At this $p$, minimize $s^THs$ over signs. Flipping coordinate $i$ changes the value by $-4s_i(Hs)_i$, so every summand of $g_s(p)$ is nonpositive at a minimizer. Hence $E\le0$. But
$$2E=2\sum_{ij}X_{ij}H_{ij}=\sum_{ij}H_{ij}^2.$$
This proves $H=0$. In particular $X=I+K$ with $K^T=-K$, and
$$\|Xv\|^2=\|v\|^2+\|Kv\|^2.$$
Consequently $X$ is injective and hence onto.

## 3. The column inequality and the weak witness

Suppose $n\ge3$. Fix column $j$, write $c_i=d_i A_{ij}$, let $w=Xv$ and put $b_s=v\cdot s$. Direct expansion gives $c\cdot w=\sum_s p_s u_j(s)b_s$. For $a=md_j>0$ we have
$$2a u_j(s)b_s< z_j(s)(a^2+b_s^2)$$
by $|u_j(s)|<z_j(s)$ and $2a|b_s|\le a^2+b_s^2$ (for $b_s=0$ the right side is positive). Average and divide by $d_j$ to obtain
$$2m c\cdot w < m^2 d_j^2+\mathbb E_{q_j} b_s^2. \tag{1}$$

Write $x=v_j$, $y=w_j-x$. Apply Cauchy–Schwarz to the $m$ terms in $b_s-xs_j$ and use $\mathbb E_{q_j}s_j b_s=w_j$. Then
$$\mathbb E_{q_j}b_s^2\le m\|v\|^2-(m+1)x^2+2xw_j.$$
Thus the loss $D=m\|w\|^2-\mathbb E_{q_j}b_s^2$ satisfies
$$D\ge m\|w-v\|^2+(m+1)x^2-2xw_j
\ge (m-1)x^2-2xy+my^2.$$
The last expression equals
$$\frac{(mx-(m+1)y)^2}{2m+1}+
\frac{m^2-m-1}{2m+1}(x+y)^2.$$

Set $\gamma=m(2m+1)/(m+1)^2>1$. The coefficient of $(x+y)^2$ is $m(1-1/\gamma)$. Choose $w_i=c_i$ off $j$ and $w_j=\gamma c_j$, possible by surjectivity. Writing $W=\sum_{i\ne j}c_i^2+\gamma c_j^2$, we get $c\cdot w=W$ and $\mathbb E_{q_j} b_s^2\le mW$. Inequality (1) gives $W<md_j^2$. Summing over columns yields
$$\sum_i d_i^2\left(\gamma A_{ii}^2+\sum_{j\ne i}A_{ij}^2\right)<m\sum_i d_i^2.$$
This contradicts the strengthened row hypothesis, which follows in particular from the ordinary one.

For $n=2$ write the rows as $(a,b),(c,d)$, swapping both indices if necessary so $|a|\ge|d|$. If $|a|\ge1$ take the first unit vector. Otherwise $b\ne0$ and both $b^2$ and $c^2$ are at least $(1-|a|)(1+|d|)$ by the row bounds. So is $|bc|$. Choose $y$ of magnitude $1-|a|$ with the sign of $a$ (positive at zero). For $(b,y)$ the first output has magnitude $|b||a+y|=|b|$, and the second has magnitude at least $|bc|-|d||y|\ge|y|$.

## 4. From strict expansion on a support to strict expansion everywhere

Assume henceforth $n\ge3$ and the ordinary row bound. Say a nonzero vector has **gain** if $|(Ax)_i|>|x_i|$ wherever $x_i\ne0$.

First, a matrix of order $r\ge1$ with every squared row length greater than $\max(1,r-1)$ admits gain. This is immediate for $r=1$. Otherwise multiply the matrix by a scalar just below one, keeping all squared lengths at least $r-1$. A weak witness for the scaled matrix gives gain for the original.

Suppose $A$ admits gain. Choose a set $S$ of maximum size for which a vector supported in $S$ satisfies the strict inequalities on all of $S$. The gain witness makes $S$ nonempty. Every such vector has zero output outside $S$, since a nonzero output there would allow us to enlarge $S$. Small perturbations along each coordinate in $S$ preserve the strict inequalities by continuity. Subtracting the original output from the perturbed one shows $A_{ij}=0$ for $i\notin S$, $j\in S$.

If the complement has size $r>0$, its principal submatrix therefore retains squared row lengths at least $n-1>\max(1,r-1)$. Extend its gain vector by zero and add a sufficiently small positive multiple to our vector. This preserves strictness on $S$ and adds the new support, a contradiction. Thus $S$ is the whole index set.

## 5. Equality forces the entry magnitudes

Assume strict expansion fails. By §4 there is no gain, so $tA$ has no weak witness for $0<t<1$. Apply §§1–3 to $tA$. The weights $d$ and the distributions $q_i$ lie in a finite product of compact simplices. Along a sequence $t\uparrow1$ take a convergent subsequence. In the limit $X+X^T=2I$ and (1) holds with $\le$ for every $j,v$, by continuity. The distributions $q_i$ have been retained separately, so no division by a possibly zero limiting weight is needed.

For each column now choose $w=c$. The loss estimate in §3 gives
$$D\ge \|c-v\|^2+(2v_j-c_j)^2.$$
Indeed the difference between the first lower bound for $D$ and this right side is
$$(m-2)(\|c-v\|^2+v_j^2)+\|c-v\|^2-(c_j-v_j)^2\ge0.$$
By (1), $m\|c\|^2+D\le m^2d_j^2$. Summing $\|c\|^2\le md_j^2$ over $j$ gives equality because each squared row length is at least $m$. Hence each column has $\|c\|^2=md_j^2$ and $D=0$. This forces $v=c$ and $c_j=0$.

Now $\mathbb E_{q_j}(c\cdot s)^2=m\|c\|^2$. Each summand before averaging is bounded above by this value by Cauchy–Schwarz on the $m$ other coordinates. At some sign of positive mass equality holds, so all $c_i s_i$ for $i\ne j$ coincide. Thus
$$d_j A_{jj}=0,\qquad (d_i A_{ij})^2=d_j^2\quad(i\ne j).$$
Choose $k$ maximizing $d_k$. It is positive since the weights sum to one. Row $k$ gives
$$m d_k^2\le\sum_{j\ne k} d_j^2\le m d_k^2.$$
All weights are therefore equal and positive. The diagonal vanishes and every other entry has magnitude one.

## 6. The signs and the converse

Independent row and column sign changes preserve gain and strict expansion. Row signs preserve output magnitudes, and column signs can be absorbed into the input. Fix an index $o$ and use these changes to make $B_{oi}=1$ and $B_{io}=-1$ for every other index $i$.

* If $B_{ij}=B_{ji}=a$ for distinct $i,j$ away from $o$, put $(-a,1,1)$ on $(o,i,j)$ and zero elsewhere. Output magnitudes there are $(2,2,2)$, giving gain. Thus $B$ is skew-symmetric.
* Direct an edge from $i$ to $j$ when $B_{ij}=1$. A three-cycle cannot contain $o$. On a three-cycle put ones at its three vertices, two at $o$ and zero elsewhere. The two triangle contributions cancel at each vertex, leaving output magnitude two. At $o$ it is three. Again we have gain.

The resulting orientation is transitive, since a violation of transitivity would give a three-cycle. Ordering the indices gives the staircase matrix $S$ with ones above the diagonal and minus ones below.

Rump cites [Lemma 5.7 of his 1997 paper](https://www.tuhh.de/ti3/paper/rump/Ru97.pdf#page=29) for the known direction, that the staircase matrix admits no strict expansion. To verify this directly, put $y_0=\sum_k x_k$ and $y_i=y_0-2\sum_{k\le i}x_k$ in this order, starting at index one. Then
$$y_{i-1}y_i=(Sx)_i^2-x_i^2.$$
If all inequalities were strict, successive terms would have the same nonzero sign, impossible since $y_n=-y_0$. This proves both directions, as simultaneous reindexing preserves the inequalities. The vector $(1,-1,0,\ldots,0)$ attains equality in every coordinate for $S$.
