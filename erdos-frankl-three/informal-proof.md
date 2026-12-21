# Three-wise intersection in the Boolean cube

Claude Opus 5.5, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon collaborated on the mathematical research, formalization, and verification.

Theorem 1 answers the [Erdős–Frankl question](https://arxiv.org/pdf/2612.26851v1#page=2) at multiplicity three. Theorem 2 supports the proof. In Lean, the second argument of `D` is t. Here it is u = n − t. Section 3 follows Lean's greedy proof of the suffix bound.

In Section 5 the formal proof uses a finite unequal-layer contraction. [Charge.lean](ThreeWise/Charge.lean) bounds δ_j³ + δ_b³ by (δ_j + δ_b)³ and obtains the rational coefficient 10/27 in (9) using wᵢq/(1−q) ≤ 5/18 and (4/3)³ ≥ 11/5. The final comparison is 2·10/27 < 3/4. In Section 6 weak comparisons of successive ratios bound the two intermediate products by the larger endpoint. For equality we apply the shifted product classification to three identical families and recover equal caps from their common ball.

## 1. Statement and strategy

Write $[n]=\{1,\ldots,n\}$ and $S_n(k)=\sum_{j=0}^k\binom nj$, with an empty sum equal to zero. All choices of members allow repetitions.

**Theorem 1.**
Let $1\le t\le n$, $u=n-t$ and $\mathcal F\subseteq 2^{[n]}$. If every three members of $\mathcal F$ have at least $t$ common points, then

$$
 |\mathcal F|\le D(n,u):=\max_{0\le 3a\le u}2^{u-3a}S_{t+3a}(a),
$$

where $a$ ranges over integers. Equality holds precisely for the families of all sets omitting at most $a$ points from a fixed block of size $t+3a$, for a maximizing $a$.

For $u>0$ the equivalent union question appears in Cambie, Girão and Kang [Conjecture 3.1](https://arxiv.org/pdf/1808.02352v2#page=4). Frankl, Wang, Yang and Zhang [in their paper](https://arxiv.org/abs/2612.26851v1) prove the intersection theorem for multiplicity at least five. Their reflection and missing-set arguments in Section 4 motivate the estimates below. We include the arguments needed here.

Taking complements gives the condition that every three members have union size at most $u$. The claimed examples become balls on the block with all remaining points free. They plainly work. For the upper bound call three nonempty families $\mathcal G_i\subseteq 2^{[n]}$ admissible if

$$
 |G_1\cup G_2\cup G_3|\le u\qquad(G_i\in\mathcal G_i).
$$

A family is right-shifted if any element of a member may be replaced by a larger unused label. A downset contains every subset of every member. Put

$$
 M(n,u)=\max_{0\le l\le u}8^l\prod_{i=1}^3 S_{n-l}(a_i),
 \qquad \sum a_i=u-l,\quad \max a_i-\min a_i\le1,
$$

using nonnegative integer caps. Each term is attained by giving all three families the same $l$ free labels and respective caps $a_i$ on the remaining labels.
**Theorem 2.**
For $0\le u<n$ every admissible triple satisfies $\prod_i|\mathcal G_i|\le M(n,u)$. Equality holds precisely for the triples just described with a maximizing $l$. For right-shifted families the free labels are the last $l$ labels.

The product accommodates asymmetric sections in an induction. For $3\mid u$ we will bound the product by $D(n,u)^3$ and analyze equality for three copies of one family. For the two other residues we use a separate deletion argument.

## 2. Reduction to a small coordinate frequency
Taking downward closures preserves admissibility. Shift all three families simultaneously from $i$ to $j>i$, moving a set containing $i$ and missing $j$ only when its replacement is absent. This preserves size and downclosure. Indeed the two singleton sections on $\{i,j\}$ become their intersection at $i$ and union at $j$, between the unchanged double and empty sections. A new violating union using moved sets can be pulled back by undoing the moves. The size could drop only if $i$ is present in an unchanged set and $j$ is present only via moves. In that case the unchanged set containing $i$ also had its replacement available, so use that replacement. This recovers the size. Iteration terminates by the increase in total label sum. We first prove Theorem 2 for right-shifted downsets. We undo the shifts for equality in Section 7.

For a uniform member of the ball of radius $a$ on $m$ labels write

$$
 z_{m,a}=\frac{S_{m-1}(a-1)}{S_m(a)},\qquad \beta_{m,a}=a-mz_{m,a}.
$$

These are the frequency of a given label and the mean distance below the cap. We record a few facts. Frequency is nondecreasing in $a$ because the added layer has rank at least the old mean. Also

$$
\tag{1}
 z_{m,a}\le\frac am,\quad
 \frac{S_m(a)}{S_m(a+1)}=\frac{z_{m,a+1}}{1-z_{m,a}},\quad
 \beta_{m,a}\le\frac{a}{m-2a+3}\quad(2a\le m).
$$

The ratio identity follows by conditioning on one label. For strict balancing, [Balance.lean](ThreeWise/Balance.lean) compares successive binomial increments with their partial sums. The ratios $\binom m{i+1}/S_m(i)$ strictly decrease for $0\le i<m$ by induction after cross multiplication, using the recurrence for consecutive binomial coefficients. Consequently $S_m(i+1)/S_m(i)$ strictly decreases, so any caps summing to at most $u-l$ give a product bounded by the balanced one after increasing and balancing.

For the last bound let $R$ be the distance below the cap. Using consecutive binomial coefficients to shift the sum by one gives

$$
 \mathbb E[R(m-a+R)]=\mathbb E[(R+1)(a-R)].
$$

Thus $(m-2a+1)\beta_{m,a}+2\mathbb E R^2=a$, and $R^2\ge R$.

For $1\le a<m$, $z_{m,a}/a$ is nonincreasing in $a$. Assign a random member of the ball of radius $a+1$ to $a+1$ slots, one point per occupied slot. Delete a uniformly chosen slot. The mean remaining size is $ma z_{m,a+1}/(a+1)$. At rank $r\le a$ the weight is proportional to

$$
 (a+1-r)\binom mr+(r+1)\binom m{r+1}=(m+a+1-2r)\binom mr .
$$

The decreasing multiplier can only decrease the mean relative to the ball of radius $a$, proving the assertion.

Among right-shifted downsets take a violation of Theorem 2 with least $u$, counting a wrong equality case as a violation. Write $N_i=|\mathcal G_i|$ and $N=\prod N_i\ge M(n,u)$. Clearly $u>0$. Let $p_i$ be the frequency of $n$ in family $i$, its most frequent coordinate by shifting. Put $p=\max p_i\le1/2$ by downclosure. Use the section containing $n$ in a maximizing family $i$ and the sections avoiding $n$ in the other two, erasing $n$. If the upper section is empty the product is zero. Otherwise apply induction to this admissible triple at $(n-1,u-1)$. Since adding a common free label gives $M(n,u)\ge8M(n-1,u-1)$, we obtain

$$
 p(1-p)^2\le p\prod_{j\ne i}(1-p_j)\le M(n-1,u-1)/N\le1/8.
$$

If $p=1/2$, equality throughout makes $n$ free in every family by downclosure. The smaller triple has equality, giving the required form here as well. For $p<1/2$, factor $8p(1-p)^2-1=(1-2p)(6p-4p^2-1)$. The second factor is positive at $.191$ and increasing up to $1/2$. Thus

$$
\tag{2}
 p<\rho:=.191 .
$$

All terminating decimals in this proof denote exact rationals.

## 3. Three witnesses

Let $I_h$ denote the last $h$ labels, taking $I_h=[n]$ if $h>n$. For any choice of members there is some $0\le h\le n$ such that

$$
\tag{3}
 h+\sum_i |G_i\setminus I_h|\le u.
$$

We follow the greedy induction in [Prefix.lean](ThreeWise/Prefix.lean). Write $U=G_1\cup G_2\cup G_3$ and let $c(h)$ denote the left side of (3). Induct on the nonnegative deficit $u-|U|$. If the union fills $[n]$, take $h=n$. Otherwise let $p$ be the largest label missing from $U$. The suffix strictly above $p$ is full. If the three sets are pairwise disjoint outside that suffix, then $c(n-p)=|U|\le u$.

Otherwise some label $i<p$ occurs in at least two sets. Let $j$ be the least vacant label above $i$, which exists since $p$ is vacant. Replace $i$ by $j$ in just one of the sets containing $i$. Right-shifting permits this move. Another set still contains $i$, so the new union is $U'=U\cup\{j\}$. Admissibility gives $|U'|\le u$, and the deficit has decreased by one. Thus this case cannot arise at deficit zero. By induction some cut $h$ has new cost $c'(h)\le u$.

If $i,j$ are both inside $I_h$ or both outside it, then $c(h)=c'(h)$. The only other possibility is $i\notin I_h$ and $j\in I_h$. Extend the suffix leftwards through $i$, to length $r=n-i+1$. Every label in $I_r\setminus I_h$ belongs to $U'$ because $i$ is still present and every label strictly between $i$ and $j$ was occupied. The extension adds $r-h$ to the suffix length but removes at least $r-h$ occurrences from the outside count. Both $i$ and $j$ now lie inside the suffix, so

$$
 c(r)=c'(r)\le c'(h)\le u.
$$

This proves (3) for the original triple.

Call a set $b$-sparse if $|G\cap I_h|<h/b$ for every $1\le h\le n$. Write $K_i,J_i$ for the maximum ranks of $4$-sparse and $3$-sparse members of $\mathcal G_i$, respectively. Both exist since the empty set qualifies. Thus $K_i\le J_i$, $4K_i<n$, $3J_i<n$ and, applying (3) to three witnesses,

$$
 \sum_i K_i\le J:=\sum_i J_i\le u.
$$

We show that both inequalities are equalities.

### The last-coordinate count.

In any nonempty layer without a $b$-sparse member, $b\in\{2,3,4\}$, the frequency of $n$ is at least $1/b$. Partition by the largest $l\ge1$ with $|G\cap I_{bl}|\ge l$. Such an $l$ exists by failure of sparsity. There are at least $l$ points in this interval by definition. Within a class, shifting a member to the right inside the window preserves the class. The smaller suffixes do not affect maximality and larger suffix counts stay fixed. Thus the last coordinate has maximum degree in the window. The degrees sum to at least $l$ times the class size, so their maximum is at least the class size divided by $b$. Sum over the classes.

Suppose all ranks above $k$ in family $i$ lack a $b$-sparse member, with $bk<n$. Write $z_k=z_{n,k}$ and $S_k=S_n(k)$ for this section. At rank $r\le k$ the frequency of $n$ is at least $r/n$ by shifting. Summing size minus $b$ times the number containing $n$ over all layers gives

$$
\tag{4}
 N_i\le S_k W_b(z_k),\qquad W_b(x)=\frac{1-bx}{1-b\rho}.
$$

Indeed the upper layers contribute at most zero and the lower ones at most $\sum_{r\le k}(1-br/n)\binom nr$. For $k=0$ we have $N_i\le 1/.236<5$, so the frequency bound forces the integer degree of $n$ to vanish. By shifting, the total degree is at most $n$ times this degree, hence zero. Only the empty set can belong to the family. Nonemptiness gives $N_i=1$.

### A numerical inequality.

Put $f_{bc}(x)=xW_b(x)W_c(x)^2/(1-x)$. On $0\le x\le1/b$ we have

$$
\tag{5}
 f_{33}(x)<1/2,\qquad f_{43}(x)<4/5,\qquad f_{42}(x)<1/2
$$

on the respective domains. [Scalars.lean](ThreeWise/Scalars.lean) clears the positive denominators and verifies the three resulting quartic inequalities by square certificates. In each case subtract the scaled numerator from $1-x$. The difference is a positive constant plus nonnegative multiples of a squared quadratic and a squared linear polynomial. For instance, for $2f_{33}$ the two squares use $(x-447/5000)(x-2053/5000)$ and $x-447/5000+4952731/44631240000$. The declarations scalar43 and scalar42 give the other two pairs.

### Excluding a deficit.

Suppose $\sum K_i<u$. If $J<u$, take caps $a_i=J_i$ and apply (4) with $b=3$ to all. If $J=u$, relabel so $K_1<J_1$ and take $(a_1,a_2,a_3)=(K_1,J_2,J_3)$, using $b=4$ for the first family and $3$ for the others. In this second case $K_1>0$ by the zero-cap observation. Put $a=\min a_i$, $x=z_a$. Since one can increase a smallest cap,

$$
\tag{6}
 1\le \frac{N}{M(n,u)}\le
 \frac{z_{a+1}}{1-x}\prod_i\frac{N_i}{S_{a_i}} .
$$

If $a=0$, set $y=z_1=1/(n+1)$. A zero cap has relative size one, and for positive caps we can bound the relative size by $W_b(y)$ using monotonicity. Thus use $\max(1,W_b(y))$ for each factor. If $y\le\rho$, the first factor is at most $W_4(y)$ and the others at most $W_3(y)$. Now (6) would give $1\le yW_4(y)W_3(y)^2$, whereas scalar43 gives an upper bound strictly below one. If $y>\rho$, every maximum is one and (6) would give $1\le y<1$.

Hence $a>0$. By the slot deletion estimate $z_{a+1}\le(1+1/a)x$. If $J<u$, the bound in (6) is at most $2f_{33}(x)<1$. If $J=u$ and $a\ge4$, it is at most $(5/4)f_{43}(x)<1$.

It remains to treat $J=u$ and $1\le a\le3$. For $i=2,3$ with $j=J_i\le3$, any member $H$ of rank $j+s$, $s\ge1$, together with the other two $3$-sparse witnesses gives by (3) some $h>0$ with $l=|H\cap I_h|>s+h/3$. Thus $h\le3l-3s-1\le2l$ since $l\le3+s$. We may use $W_2(z_j)\le W_2(x)$ for such a family. If both ratios for $i=2,3$ are at most $W_2(x)$, use $2f_{42}(x)<1$. Otherwise a ratio exceeding $W_2(x)$ comes from some $J_i\ge4\ge a+1$. With $y=z_{a+1}$ that ratio is at most $W_3(y)$, so $W_3(y)>W_2(x)$ and both ratios are at most $W_3(y)$.

Slot deletion gives $x\ge y/2$. The bound in (6) is now at most
$y(1-4x)(1-3y)^2/[(1-x)\cdot.236\cdot.427^2]$.
After dividing the numerator by $1-x$ we get at most

$$
 y\frac{1-2y}{1-y/2}(1-3y)^2
 < .236\cdot.427^2.
$$

The last inequality follows after multiplying by $1-y/2>0$. The square certificate raw23 in [Scalars.lean](ThreeWise/Scalars.lean) uses the squares of $(y-241/2500)(y-913/1875)$ and $y-241/2500-4420327/23143320000$. This contradicts (6). We have proved

$$
\tag{7}
 \sum_i K_i=u.
$$

## 4. Reflection and the largest rank

Fix $i$, write $k=K_i$ and call a member $H$ of rank $k+s$, $s\ge1$, an extra set. Let $E_{i,s}$ count these sets. Apply (3) to $H$ and the two other $4$-sparse witnesses. By (7) some $h>0$ has $2|H\cap I_h|-h>2s$. Toggle membership in the shortest suffix where this walk hits $2s+1$. This sends $H$ injectively to rank $k-s-1$ since the same suffix is recovered at the first hit of $-2s-1$. Thus

$$
\tag{8}
 E_{i,s}\le\binom n{k-s-1},\qquad N_i\le S_n(k)+S_n(k-2),
$$

with negative lower indices interpreted as zero.

Put $K=\max K_i\ge1$. Suppose $n<5K$ and write $r=5K-n$, so $1\le r<K$ by sparsity. Use a common lower bound $d$ for both denominators in the two downward binomial ratios. Choose

$$
(d,v)=
\begin{cases}
(4K,(K-1)/(16K))&r=1,\\
(3K,1/9)&r\ge2.
\end{cases}
$$

In either case $d\le n+1-K$ and $K(K-1)\le vd^2$. Applying the two ratios to the reflected layers in (8) bounds each relative size by $1+v$. The product of the three relative sizes is at least one. Thus the family attaining $K$ has relative size at least $(1+v)^{-2}$. Its mean rank is at most $np$. Sum $K-|G|$ over it, discard negative terms and include all sets of rank at most $K$. Using (1) and (2) gives

$$
 K-.191n<\beta_{n,K}(1+v)^2,\qquad
 (.045K+.191r)(3K-r+3)<K(1+v)^2.
$$

The obstruction inequality in [Rank.lean](ThreeWise/Rank.lean) gives the reverse weak inequality by separating $r=1$ and $r\ge2$ and substituting the respective bounds on $v$. For $r=1$, use $(1+v)^2\le1+3v$ and $16Kv\le K-1$. The remaining difference is bounded below by $.135K^2-.5245K+.5695$, positive by completing the square. For $r\ge2$, use $(1+v)^2\le(10/9)^2$. The right side exceeds or equals its value at $2$ because the difference is $(r-2)(528K-191r+191)/1000\ge0$, and the value at $2$ bounds $K(10/9)^2$ from above. This contradicts the strict estimate above, so $5K\le n$.

## 5. Paying for extra sets with missing sets

Let $C_i=\binom n{K_i}$, $w_i=C_i/S_n(K_i)$, and let $\delta_i$ be the missing fraction of the $K_i$-layer of family $i$. We will prove

$$
\tag{9}
 \frac{\sum_{s\ge1} E_{i,s}}{S_n(K_i)}
 \le \frac{10}{27}(\delta_j+\delta_b),
 \qquad \{i,j,b\}=\{1,2,3\}.
$$

Fix $k=K_i$. By (8) it suffices to consider $k\ge2$ and $1\le s<k$. Put $q=k/(n-k)\le1/4$, $c=1-1/k$ and $B=11/5$. In the comparison from (8), bound the first $s$ downward binomial ratios by $q$ and the last by $(k-s)/(n-k+s+1)\le(k-1)/(n-k)=cq$. Thus

$$
\tag{10}
 E_{i,s}/C_i\le c q^{s+1}.
$$

### Two restricted layers.

Outside an extra set $H$ there are $v=n-k-s$ points. The $K_j$-layer of $\mathcal G_j$ and $K_b$-layer of $\mathcal G_b$ restricted to these points are cross-intersecting, since a disjoint pair would give union size $u+s$. Write $f,g$ for their densities in the two respective uniform layers on these points. Put $a=\max(K_j,K_b)$ and $r=a/(v-a)$. Since $n\ge5K$, we have $v>3a$ and

$$
 r\le 1/(3-s/k).
$$

Indeed $n-k\ge4a$ and, more precisely, $n-k-s\ge (4-s/k)K$. We claim

$$
\tag{11}
 fg\le r^2(1-f)(1-g).
$$

Work directly on the two uniform layers, even when their ranks differ. Let $T$ average over disjoint sets in the second layer for a fixed set in the first. Reversing the two roles gives its adjoint by counting disjoint pairs. Filter each space by the spans of the indicators $\mathbf1_{D\subseteq X}$ with $|D|\le h$. On the degree-$h$ part modulo lower degrees, disjoint averaging acts by a signed binomial ratio, since expanding $\mathbf1_{D\cap X=\varnothing}$ leaves the sign $(-1)^h$ on the top term. For input rank $K_b$ and output rank $K_j$ the coefficient is $(-1)^h(K_b)_h/(v-K_j)_h$ in falling factorials for $h\le K_b$. Each factor in absolute value is at most one and the first is at most $r$. Reverse the ranks for the adjoint. Above the smaller rank the corresponding degree contributes zero. For $h\ge1$ their product is at most $r^2$ because both ranks are at most $a$.

The self-adjoint composition $T^*T$ preserves each filtered subspace and hence the orthogonal difference from the preceding one. Its action there is determined by the quotient. The finite orthogonal projections in [Filtration.lean](ThreeWise/Filtration.lean) therefore give a nonnegative quadratic form for $r^2I-T^*T$ on mean-zero functions. Apply this contraction to the centered second indicator and pair with the centered first indicator. Their disjoint-pair probability before centering is zero by cross-intersection. Cauchy–Schwarz gives $(fg)^2\le r^2 f(1-f)g(1-g)$. If $fg=0$ the claim is immediate. Otherwise divide by $fg$ to get (11).

Truncate both densities at $1/3$, obtaining $F,G$ still satisfying (11). Since $(1-3F)(1-3G)\ge0$,

$$
 3(F+G)\le1+9FG\le1+\frac{9r^2}{1-r^2}(1-F-G).
$$

Consequently, writing $x=s/k$ and $y_+=\max(y,0)$,

$$
\tag{12}
 (1-3f)_++(1-3g)_+\ge\frac{1-4r^2}{1+2r^2}
 \ge\frac{(1-x)(5-x)}{(3-x)^2+2}\ge\frac{1-x}{B}.
$$

### Three independent draws.

First sample three independent uniform $K_j$-sets on $[n]$. Then choose a uniform $(k+s)$-set $H$ outside their union, possible since $v>3a$. In [Sampling.lean](ThreeWise/Sampling.lean), `avoid_marginal` shows that averaging a uniform draw from a fixed pool after excluding a random set leaves the draw uniform on that pool. Induct on the ambient set, splitting according to whether the excluded set contains a chosen label outside the pool. When the pool is the entire ambient set, count disjoint pairs. Fix the first sample and apply this identity twice, averaging out the third sample and then the second. Reverse the order of averaging over the disjoint first sample and $H$. Thus $H$ is uniform and the first sample is conditionally uniform outside it. Swapping the samples gives the other two marginals. For $H$ extra, the conditional probability that all three sets are missing from $\mathcal G_j$ is at least $(1-3f)_+$ by the union bound. The unconditional probability is $\delta_j^3$. Repeat the experiment using $b$ instead of $j$. The two laws of $H$ coincide, so summing over extra $H$ and using (12) yields

$$
 \delta_j^3+\delta_b^3\ge \frac{E_{i,s}}{\binom n{k+s}}\frac{1-s/k}{B}.
$$

Put $d=\delta_j+\delta_b$. Bound the sum of cubes above by $d^3$. Using the upward binomial ratios we obtain

$$
\tag{13}
 E_{i,s}/C_i\le (B/c)d^3 q^{-s}.
$$

Here is the upward ratio estimate in [Ratios.lean](ThreeWise/Ratios.lean). Write $U_s=\binom n{k+s}q^s/C_i$. The binomial recurrence gives $(k+s+1)U_{s+1}\le kU_s$. Through $s=k-2$ induction yields $(k-1/2)U_s\le k-s$. Check $s=0,1$ when in range, then use $k(k-s)\le(k-s-1)(k+s+1)$ for $1\le s\le k-3$. For the last step $(2k-1)U_{k-1}\le kU_{k-2}$. Since $k(k-1)\le(k-1/2)^2$, this gives $(k-1)U_{k-1}\le1$. Thus $cU_s\le1-s/k$ throughout the required range.

### Summation.

Only finitely many ranks contribute. For $s=h+1$, put $e_h=E_{i,s}/C_i$. By (10) and (13), $e_h\le Aq^h$ and $e_h\le B'q^{-h}$ with

$$
 A=cq^2,\qquad B'=Bd^3/(cq),\qquad C=(4/3)dq.
$$

Then $A^2B'\le C^3$ since $cB\le (4/3)^3$. For every finite length $m$, [Geometric.lean](ThreeWise/Geometric.lean) proves

$$
\tag{14}
 (1-q)\sum_{h=0}^{m-1} e_h\le C.
$$

Induct on $m$, starting with the empty sum. If $A\le C$, sum the descending bound. If $C<A\le2C$, bound the first term by $B'$ and the tail by the descending series. The result follows from $(1-q)B'+Aq\le C$, using $A^2B'\le C^3$ and $q\le1/4$. For $A>2C$ we have $B'\le C/4$. Apply induction to the tail with $Aq,B'/q,2C/3$, which satisfy the same cubic constraint since $q\le1/4<(2/3)^3$. The first term and tail together cost at most $C/4+2C/3\le C$.

For normalization keep the top two layers, so $S_n(k)\ge C_i(1+4q/5)$. Since $q\le1/4$, this gives $w_iq/(1-q)\le5/18$. Multiplying (14) by $w_i/(1-q)$ now proves (9), with coefficient $(4/3)(5/18)=10/27$.

For each $k=K_i$, induction gives $(3/4)S_n(k)\le\binom nk$. The case $k=0$ is immediate. For $k>0$, use the induction hypothesis and $\binom n{k-1}\le\binom nk/4$ since $5k\le n$. Thus $w_i\ge3/4$, and $2(10/27)<3/4$. Hence

$$
 \sum_i\frac{N_i}{S_n(K_i)}
 \le3-\sum_i w_i\delta_i+\sum_i\frac{\sum_s E_{i,s}}{S_n(K_i)}
 \le3,
$$

strictly if any $\delta_i>0$. Write the relative sizes as $x,y,z$. Their product is at least one because $N\ge M(n,u)\ge\prod_i S_n(K_i)$. Thus $4\le4xyz\le(x+y)^2z\le(3-z)^2z$, giving $(z-1)^2(4-z)\le0$. Since $z\le3$, we have $z=1$, and then $xy\ge1$ and $x+y\le2$ force $x=y=1$. With all deficits zero, (9) rules out extras. Inclusion in the ball and equality of cardinalities give the full ball. Strict log concavity forces balanced radii, contradicting the supposed violation. This proves Theorem 2 for right-shifted downsets.

## 6. Returning to one family

### When $3\mid u$.

We first prove $M(n,u)\le D(n,u)^3$. Consider three successive increments of $l$, beginning with caps $a,a,a$ on $m=t+3a$ labels, $a\ge1$. At each step lower one of the largest caps by one. By conditioning on the newly free label, the three ratios of successive products, each divided by eight, are

$$
\begin{aligned}
 &z_{m,a}(1-z_{m,a})^2,\\
 &z_{m-1,a}(1-z_{m-1,a})(1-z_{m-1,a-1}),\\
 &z_{m-2,a}(1-z_{m-2,a-1})^2 .
\end{aligned}
$$

The comparisons in [Successive.lean](ThreeWise/Successive.lean) are weak. Put $T=z_{m,a}$, $E=z_{m-1,a}$ and $F=z_{m-1,a-1}$. Conditioning on another label gives $F\le T\le E\le 1/2$. Since $z(1-z)$ increases on $[0,1/2]$ and $1-T\le 1-F$, we have

$$
 T(1-T)^2\le E(1-E)(1-F).
$$

For the second comparison put $d=m-2\ge3a-1$, $A=z_{d,a}$, $B=z_{d,a-1}$, $C=z_{d,a-2}$, with $C=0$ if $a=1$. Conditioning again gives

$$
 E=z_{m-1,a}=\frac A{1+A-B},\qquad
 F=z_{m-1,a-1}=\frac B{1+B-C}.
$$

For $1\le j\le a$ we have $1/2\le d(z_{d,j}-z_{d,j-1})\le1$. The lower bound holds because adding rank $j$ raises the mean by its new weight times at least one. This weight is at least $1/2$ since $j/(d-j+1)\le1/2$. The upper bound follows from slot deletion and $z_{d,j}\le j/d$, directly also for $j=1$. Thus $B-C\le 2(A-B)$, also when $a=1$ since then $B=C=0$. Using $F\le B\le 1/2$ gives

$$
 B-F=F(B-C)\le 2B(A-B)\le (1-B)((1+A-B)^2-1).
$$

Hence $1-F\le (1-B)(1+A-B)^2$. Since $1-E=(1-B)/(1+A-B)$, this gives the second comparison

$$
 E(1-E)(1-F)\le A(1-B)^2.
$$

Write $P_0,P_1,P_2,P_3$ for the four products and $r_i=P_i/P_{i-1}$ for the actual ratios, restoring the common factor eight. We have $r_1\le r_2\le r_3$. If $r_2\le1$, then $P_2\le P_1\le P_0$. Otherwise $P_1\le P_2\le P_3$. Thus each intermediate product is at most $\max(P_0,P_3)$, as in [Divisible.lean](ThreeWise/Divisible.lean). Since $3\mid u$, these groups cover all balanced choices up to permutation. The endpoints are cubes of the single-family values at radii $a$ and $a-1$. All these cubes are bounded above by $D(n,u)^3$. For $u=0$ there is just the radius-zero term.

The empty family satisfies the bound strictly. For a nonempty family apply the shifted case of Theorem 2 to three copies of a right-shifted downset $\mathcal G$ satisfying the union condition. Then

$$
 |\mathcal G|^3\le M(n,u)\le D(n,u)^3.
$$

If $|\mathcal G|=D(n,u)$, both inequalities are equalities. The shifted product classification expresses the three copies as balls on the same initial block of size $n-l$ with caps $a_1,a_2,a_3$ summing to $u-l$. Each cap is less than $n-l$ since $u<n$. The balls coincide because the families are identical. If one cap were larger than another, a subset of the block of that larger size would belong to only one of those two balls. Thus the caps are equal, say to $a$. The block has size $n-l=t+3a$, and $|\mathcal G|=2^{u-3a}S_{t+3a}(a)=D(n,u)$ shows that $a$ maximizes the single-family value.

### The remaining residues.

We prove the symmetric union statement for right-shifted downsets by induction on $n$ at fixed $t$. The preceding argument covers $u=0$ and all multiples of three. Otherwise write $A,B$ for the sections avoiding and containing $n$, respectively, with $n$ erased. Then $B\subseteq A$, and $P=A\setminus B$ consists of maximal elements of $A$. Indeed a proper subset of a member of $A$ can acquire $n$ by deletion and shifting.

Any three members of $A$ with union size $u$ belong to $P$, since otherwise one could add $n$. They are pairwise disjoint, since a repeated label could be shifted to $n$ in one of the sets. Their sizes therefore sum to $u$ and cannot all lie on the same side of $u/3$. Partition $P$ into the ranks below and above $u/3$. Deleting either part from $A$ gives a three-wise $(u-1)$-union family. Both are right-shifted downsets by maximality of $P$ and shift closure of $A,B$. Their sizes sum to $|A|+|B|$, so induction gives the bound $2D(n-1,u-1)=D(n,u)$.

At equality both reduced families are canonical, with initial blocks. If their caps differ, say $a$ and $a+c$ with $c\ge1$, the first minus the second contains a comparable pair. Take $a$ labels from the first $t+3a$ and adjoin nested subsets of sizes $c+1,c+2$ from the next $3c$ labels. This contradicts that their difference lies in the antichain $P$. Thus the two families coincide, $P$ is empty and $n$ is free, giving the claimed form.

## 7. Undoing shifts

We give the argument for triples, extending the single-family unshifting step used in [Frankl et al., Theorem 2.1](https://arxiv.org/pdf/2612.26851v1#page=3). An extremal triple already consists of downsets since downward closure preserves admissibility. Suppose one simultaneous shift $x\to y$ gives canonical families with a common block $C$, respective caps $a_i$, and $l$ free labels. Thus $|C|=t+\sum a_i$ and $u=l+\sum a_i$. With the labels outside $\{x,y\}$ fixed, only the two singleton choices can change. A change requires the image to allow $y$ alone among those two choices, forcing $x\in C$ and $y\notin C$.

In family $i$ the fibers allowing exactly one singleton choice in the image have an $a_i$-set $D_i$ in $C\setminus\{x\}$ and arbitrary other free labels. In the predecessor each such fiber chooses exactly one of $x,y$. For fixed $D_i$ this choice is independent of the other free labels by downclosure, using the fiber with all those labels. Whenever $D_1,D_2,D_3$ are pairwise disjoint the three choices agree, since otherwise using all other free labels gives union size $\sum a_i+2+l-1=u+1$.

There are at least $\sum a_i$ labels in $C\setminus\{x\}$. If any cap is zero, its unique empty block part forces all choices since each other block part extends to a disjoint triple. Otherwise, take any two $a_i$-sets differing in one point. There is an $a_j$-set in another family disjoint from both since the remaining cap is positive. Each pair can be completed to a disjoint triple, so the original two choices agree. Single-point exchanges connect all $a_i$-sets. Thus the choices are constant within each family and agree across families. The predecessor is the image or its common transposition. Reversing all shifts proves Theorem 2. An extremal single family is likewise a downset. Its shifted image was classified in the preceding section. The reversal argument applies to three identical copies since it requires only admissibility, downclosure and a canonical image at each step. Complementing proves Theorem 1.
