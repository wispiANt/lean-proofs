# Exact size and equality in rank five

## 1. The construction

For $n\ge0$ let $P(n)=\prod_{j=0}^4\lfloor(n+j)/5\rfloor$. We prove that every cancellative family of five-subsets of an $n$-set has size at most $P(n)$, with equality exactly for the complete balanced five-partite family. This is the rank-five case of the closing conjecture on p. 24 of [Bollobás (1974)](https://doi.org/10.1016/0012-365X%2874%2990105-8).

Write $n=5q+r$ with $0\le r<5$. Take $5-r$ classes of size $q$ and $r$ of size $q+1$. Picking one point per class gives $P(n)$ distinct transversals. Two different transversals have a symmetric difference containing two points of one class, so no transversal contains that difference. This proves cancellation and attainment of the proposed value. Below five vertices both the family and the set of transversals are empty. At five vertices there is just one possible edge. These cases are covered by `ExactBasic`, including the equivalence between the indexed disjoint union and the whole vertex set.

## 2. Why a strict inequality implies uniqueness

For a family $H$ put $H(a)=\sum_{E\in H}\prod_{i\in E}a_i$. Say that $H$ satisfies **U4** if distinct edges meet in at most three vertices. The key assertion, `StrictAt n`, is

> If $H$ is cancellative with U4 on $t\ge6$ vertices and the $a_i$ are positive integers summing to $n$, then $H(a)<P(n)$.

To deduce the upper bound, maximize over valid families on $n$ labels and nonnegative integer weights summing to $n$, breaking ties by smallest positive support. Every pair of positive vertices occurs in a common edge. Otherwise no monomial uses both, so moving their combined weight to the vertex with larger partial derivative cannot decrease the value. This would shrink the support. On restricting to the support, U4 holds. Two edges meeting in four points would have a two-point difference covered by an edge of the ambient family. Terms lost in this restriction are zero.

If the optimum reaches $P(n)$, strictness leaves at most five positive weights. At most one monomial contributes, bounded by the balanced product. Indeed, moving one unit from $p$ to $q$ when $p\ge q+2$ increases their product by $p-q-1$. Apply this weighted upper bound to all weights one and use the construction (`Reduction`).

Now suppose $|H|=P(n)$ and $n>5$. Call vertices equivalent if they coincide or occur in no common edge. To prove transitivity suppose $i\sim j\sim k$ with an edge containing distinct $i,k$. Starting from ones, consider three weightings. Move both outside weights at $i,k$ to $j$, or move the one unit at $j$ to either $i$ or $k$. Across these three weightings every edge contributes at least three and the witnessing edge contributes four. This contradicts the weighted upper bound summed three times (`Together.trans`).

Repeat the support minimization on this fixed family, requiring every vertex to have an equivalent representative in the support. Consolidating a nonadjacent pair preserves that condition by transitivity. Thus at most five representatives suffice. Coloring by representatives is injective on each edge. Every edge is therefore a transversal of the five color classes. Their product is at least $P(n)$ and balancing forces their sizes to be the prescribed ones, up to permutation. Inclusion and equal cardinality give **every** transversal. This argument in `Representatives`, `SortParts` and `Classification` keeps the original family throughout.

## 3. The integer lemma through order fourteen

Assume the hypotheses of strictness. On six or seven vertices two distinct edges must cover the ground set, so cancellation excludes a third. If the family is empty, $H(a)=0<P(n)$ because $n\ge t\ge6$ makes every factor positive. One edge leaves a positive weight unused. Adding it to a factor increases the product. For two edges the three common factors multiply a sum $ab+cd<(a+c)(b+d)$, again giving strictness by balancing.

On eight points suppose five edges survive. For any one edge $E$, its unions with the other four are distinct and each has size at least seven. Only three seven-sets contain $E$. Thus exactly one partner completes the eight-set. Partnership is symmetric and has no fixed points, impossible for five edges (`CancellativeFive.Weighted.eight`).

For $0\le j\le5$, bound the degree of any $j$-set on $t$ points by $D_j(t)$. At eight points use $(4,4,4,2,1,1)$, since pairs extending a triple form a matching by U4. For $t>8$ delete a point outside the fixed set. Each edge survives $t-5$ deletions, giving
$$D_j(t)=\left\lfloor\frac{(t-j)D_j(t-1)}{t-5}\right\rfloor.$$
Expand $a_i=1+b_i$. The degree-$j$ contribution is at most $D_j(t)e_j(b)$, where $e_j$ denotes an elementary symmetric sum. Choosing objects from distinct groups of sizes $b_i$ gives $e_j(b)\le\binom{n-t}{j}$. The private lemma `table` in `SmallTable` checks
$$\sum_{j=0}^5D_j(t)\binom{n-t}{j}<P(n)$$
for all $8\le t\le n\le14$ by kernel reduction. The indices are $t-8,n-8$ in `Fin 7`. Positivity of the weights ensures $t\le n$, so these are all remaining cases.

## 4. Concentration and local maxima

For the rest of the proof let $x$ be nonnegative with sum one, $\lambda=H(x)$ and $X_E=\sum_{i\in E}x_i$. We will show that $3125\lambda\ge19/20$ forces some edge with outside mass $z\le1-3125\lambda$.

Fix an edge $E$. Each outside set determines at most one edge, by cancellation with $E$. U4 excludes exactly one outside point. AM–GM on inside factors and $e_k(x|_{E^c})\le z^k/k!$ give
$$
3125\lambda\le(1-z)^5+3125\left(
\frac{(1-z)^3z^2}{54}+\frac{(1-z)^2z^3}{24}+\frac{(1-z)z^4}{24}+\frac{z^5}{120}\right).
$$
For $0\le z\le3/50$ this polynomial is at most $1-11z/10$ by `barrier_arithmetic`. Hence it suffices to exclude a large value when every edge has mass at most $47/50$.

Maximize on this closed subset of the simplex. At a value at least $c/3125$, where $c=19/20$ or $379/400$, the preceding bound makes every constraint slack. Restricting to positive coordinates gives a local maximum on a simplex of size $t\ge6$, since an edge cannot carry all the mass. Write $d(S)$ for the sum of the products on $F\setminus S$ over edges $F$ containing $S$. Transfers and homogeneity give $d(i)=5\lambda$, hence $x_i\le1/5$. Summing the derivatives counts each four-set at most once. Thus
$$5t\lambda\le e_4(x)\le\binom t4/t^4.$$
At $c=19/20$ this excludes $t\ge20$ by expansion at $20$. Also every edge has mass below $87/100$. Indeed, at an outside vertex the same outside-set argument bounds its derivative by
$B^3z+B^2z^2/2+Bz^3/6+z^4/24$, where $B=\max x_i$. At $B\le1/5$ and $z\le13/100$ this is below $5\lambda$ even for the smaller threshold.

## 5. Excluding supports through seventeen

Use $L=(379/400)/3125$ and suppose $\lambda\ge L$. Sample $E$ with probability $\prod_{i\in E}x_i/\lambda$. Write $X=X_E$, $s=\sum x_i^2$, $r=\sum x_i^3$, $v=r-s^2$, $\mu=5s$, $e_j=e_j(x)$. The marginal inclusion probability is $5x_i$, so $\mathbb E X=\mu$ and $1/17\le s\le0.174$. The second variation along $x_i(1+ua_i)$ with $\sum x_i a_i=0$ gives
$$\mathbb E\left(\sum_{i\in E}a_i\right)^2\le5\sum_i x_i a_i^2.$$
In particular $\operatorname{Var} X\le5v$.

Put $A_j=\sum_{S\subseteq E,\ |S|=j}d(S)$. For pairs and triples $\mathbb E A_j\ge100\lambda/e_j$. In fact the mean sum of reciprocal degrees on those ten subsets is at most $e_j/\lambda$, by interchanging sums. Completing a square gives the stated bound. The sampled edge contributes $e_2(E)$ to $A_3$ and other contributions use distinct outside pairs. Thus $A_3\le e_2-X+X^2$, giving
$$\tag{G}100L/e_3\le e_2-\mu+\mu^2+5v.$$

For $s\le0.077$ we need a second inequality. For each outside triple, at most three more edges fit in its union with $E$. Weight by the product on that triple and sum. Edges meeting $E$ in two vertices contribute their outside products. For intersection three the outside pair can be extended by any remaining outside point. On averaging, the weight of an ordered pair is proportional to the product on its union, so its two edge masses are interchangeable. With $O=E^c$ this yields
$$\mathbb E[A_2+(1-2X)A_3]\le\mathbb E[3e_3(O)+e_3(E)+(1-2X)e_2(E)].$$
Set $h=1-2\mu>0$. For each triple degree $d$ complete the square $((h-(X-\mu))d-ha)^2\ge0$ with $a=10\lambda/e_3$. Sum, use the reciprocal bound and $A_3\le5s$ from the matching of extensions. The left side is at least $100L/e_2+100hL/e_3-25sv/h$.

For the right side put $Y=\sum_{i\in E}x_i^2$, $Z=\sum_{i\in E}x_i^3$. Newton's identities give the integrand $3e_3-3e_2X+2X^2-4X^3/3+Y-XY-2Z/3$. Apply the second variation also to $a_i=(x_i-s)^2-v$. The variance of $Y-2sX+5s^2$ is at most $5(1/5-s)^2v$. Completing a square against $X-\mu$, using $X(X-\mu)^2\ge0$ and $\mathbb E Z\ge5s^3+10sv$, gives
$$\tag{J}
100L/e_2+100hL/e_3-25sv/h\le
3e_3-3e_2\mu+2\mu^2+5r-39\mu^3/25+(11-340s/3)v.
$$

To eliminate $r$, if $B\le b$ expand $\sum(b-x_i)(x_i-u)^2\ge0$ after padding to 17 entries, with $u=(b-s)/(17b-1)$. If $B\ge b$, use the link at a largest coordinate. In each four-element link edge double one factor and omit another. The twelve products average at least the original product and U4 prevents repeated triples with the same doubled vertex. Summing and bounding fourth powers by $B$ times cubes gives
$60\lambda\le(s-B^2)(e_2-B+B^2)-(1-2B)(r-B^3)$.
The right side decreases in $B$ using $r\le s/5$. The respective upper bounds are
$$p_b=bs-\frac{(b-s)^2}{17b-1},\qquad
q_b=b^3+\frac{(s-b^2)(e_2-b+b^2)-60L}{1-2b}.$$

Both inequalities remain necessary on increasing $r$ in their ranges, using $e_2=(1-s)/2$ and $e_3=(1-3s+2r)/6$. With $b=47/400$, the five sign certificates in `Signs` show that on $[1/17,0.077]$ one has $q_b<p_b$ and (J) fails at $p_b$. On $[0.077,0.09]$ (G) fails at both bounds. On $[0.09,0.174]$ (G) fails at the unconditional $p_{1/5}$. Each sign follows by an exact polynomial identity in the nonnegative distances to the endpoints. This proves the smaller threshold on supports through seventeen.

## 6. Missing four-sets and the last support size

Return to $3125\lambda\ge19/20$. Only $t=18,19$ remain. The second variation in direction $\mathbf1_D-4x$ for a four-set $D$ gives $\sum_{P\subset D,\ |P|=2}d(P)\le160\lambda$. In $\mathbb E A_3$ the diagonal contribution is at most $10s^2$ by the variance bound. Two distinct edges meeting in three points have a symmetric difference $D$ contained in no edge. For an ordered split of $D$ into two pairs the common completion triples have total weight at most the first pair's degree. Summing over the six splits uses the second variation bound. By U4, deleting the marked vertex from each marked edge gives an injection into the four-sets contained in edges. The image has weight $\sum_i d(i)=5t\lambda$. Since all weights are nonnegative, the missing four-sets have total weight at most $e_4-5t\lambda$. Thus
$$600\lambda\le100\lambda/e_3\le10s^2+160(e_4-5t\lambda),$$
using $e_3\le1/6$. Newton's identity gives $24e_4\le1-6s+3s^2+8r$. To bound $r$, expand
$\sum x_i(x_i-1/19)^2\le\sum(x_i-1/19)^2/5$.
After substitution the necessary quadratic inequality fails throughout $[1/19,1/5]$ for $t=19$ and $[0.068,1/5]$ for $t=18$, as checked in `missing_numeric` by the nonnegative product of the two endpoint distances.

So $t=18$ and $s<0.068$. The link estimate above gives $B<1/9$ since otherwise $s^2\le r\le q_{1/9}<s^2$. If a weight $\alpha\le7/450$ existed, delete it and normalize by $1-\alpha$. All surviving edge masses remain below $0.87/(1-7/450)<0.94$. Stationarity makes the new scaled value
$$3125\lambda\frac{1-5\alpha}{(1-\alpha)^5}>379/400,$$
contradicting the seventeen-point result after constrained maximization.

Write $u_i=18x_i-1$, $w=\sum u_i^2$. Then $\sum u_i=0$, $-18/25\le u_i\le1$ and $w=324s-18<4.032$. For $F(z)=H(\mathbf1+zu)$ stationarity gives $F'(1)=0$. Expanding $F(1)-F'(1)/4$ cancels the degree-four terms. Collecting lower degrees over the ten triples of each edge yields
$$18^5\lambda=\sum_{E\in H}\sum_{T\subset E,\ |T|=3}f(u|_T)-H(u)/4,$$
where $f(a,b,c)=1/10+(a+b+c)/8+(ab+ac+bc)/6+abc/4$.

The useful bound is $f+(a^2+b^2+c^2)/250\ge0$. Replace squares by their tangents at $-2/5$. The resulting separately affine polynomial is a positive combination of the eight box interpolation weights (`box18`). Each triple has degree at most seven by the matching property. Sum seven times the corrected polynomial over all triples. Using $e_2(u)=-w/2$, $e_3(u)=\sum u_i^3/3\le w/3$ and the 136 triples through each point bounds the double sum by $2856/5-4w$.

Finally $\sum|u_i|\le9$ by Cauchy, so $e_3(|u|)\le122$. Each matching of extensions has total absolute pair weight at most $w/2$. Counting each edge ten times gives $20|H(u)|\le122w$, hence $H(u)\ge-7w$. It follows that $18^5\lambda\le2856/5<18^5(19/20)/3125$, a contradiction. This completes concentration.

## 7. Back to integers

For $n\ge15$ put $R=3125P(n)/n^5$. In each residue class write $n=5k+15+j$, $0\le j<5$. Expand $20\cdot3125P(n)-19n^5$ and $3125P(n)-n^5+n^4$ as polynomials in $k$. Their coefficients are nonnegative and their constants positive (`rounding_differences`). Thus $R>19/20$ and $R>1-1/n$.

Apply concentration to $x_i=a_i/n$. Below the threshold $3125H(x)<R$ already. Otherwise some edge leaves mass at most $1-3125H(x)$ outside. There is an outside vertex and its weight is at least $1/n$. Hence $3125H(x)\le1-1/n<R$. Homogeneity gives strictness for the integer weights. Combining this with section 3 proves the assertion used in section 2, so the construction and classification settle both directions at every order.
