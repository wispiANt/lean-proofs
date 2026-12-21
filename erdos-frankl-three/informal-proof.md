# Three-wise intersection in the Boolean cube

Claude Opus 5.5, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon collaborated on the mathematical research, formalization, and verification.

Theorem 1 answers the [Erdős–Frankl question](https://arxiv.org/pdf/2612.26851v1#page=2) at multiplicity three. Theorem 2 supports the proof. In Lean, the second argument of `D` is t. Here it is u = n − t. In Section 5 the formal proof uses a finite unequal-layer contraction. [Charge.lean](ThreeWise/Charge.lean) bounds δ_j³ + δ_b³ by (δ_j + δ_b)³ and obtains the rational coefficient 10/27 in the analogue of (9) using wᵢq/(1−q) ≤ 5/18 and (4/3)³ ≥ 11/5. The final comparison is 2·10/27 < 3/4. In Section 6 only weak monotonicity of the three ratios is needed.


## 1. Statement and strategy

Write $[n]=\{1,\ldots,n\}$ and $S_n(k)=\sum_{j=0}^k\binom nj$, with an empty sum equal to zero. All choices of members allow repetitions.

**Theorem 1.**
Let $1\le t\le n$, $u=n-t$ and $\mathcal F\subseteq 2^{[n]}$. If every three members of $\mathcal F$ have at least $t$ common points, then

$$
 |\mathcal F|\le D(n,u):=\max_{0\le 3a\le u}2^{u-3a}S_{t+3a}(a),
$$

where $a$ ranges over integers. Equality holds precisely for the families of all sets omitting at most $a$ points from a fixed block of size $t+3a$, for a maximizing $a$.

The equivalent union question appears in Cambie, Girão and Kang [Conjecture 3.1](https://arxiv.org/pdf/1808.02352v2#page=4). Frankl, Wang, Yang and Zhang [in their paper](https://arxiv.org/abs/2612.26851v1) prove the intersection theorem for multiplicity at least five. Their reflection and missing-set arguments in Section 4 motivate the estimates below. We include the arguments needed here.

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

The product accommodates asymmetric sections in an induction. For $3\mid u$ we will show that its maximizers have equal caps. For the two other residues we use a separate deletion argument.

## 2. Reduction to a small coordinate frequency
Taking downward closures preserves admissibility. Shift all three families simultaneously from $i$ to $j>i$, moving a set containing $i$ and missing $j$ only when its replacement is absent. This preserves size and downclosure. Indeed the two singleton sections on $\{i,j\}$ become their intersection at $i$ and union at $j$, between the unchanged double and empty sections. A new violating union using moved sets can be pulled back by undoing the moves. The size could drop only if $i$ is present in an unchanged set and $j$ is present only via moves. In that case the unchanged set containing $i$ also had its replacement available, so use that replacement. This recovers the size. Iteration terminates by the increase in total label sum. We first prove Theorem 2 for right-shifted downsets. We undo the shifts for equality in Section 7.

For a uniform member of the ball of radius $a$ on $m$ labels write

$$
 z_{m,a}=\frac{S_{m-1}(a-1)}{S_m(a)},\qquad \beta_{m,a}=a-mz_{m,a}.
$$

These are the frequency of a given label and the mean distance below the cap. We record a few facts. Frequency increases strictly with $a\le m$ since mean size does. Also

$$
\tag{1}
 z_{m,a}\le\frac am,\quad
 \frac{S_m(a)}{S_m(a+1)}=\frac{z_{m,a+1}}{1-z_{m,a}},\quad
 \beta_{m,a}\le\frac{a}{m-2a+3}\quad(2a\le m).
$$

The ratio identity follows by conditioning on one label. In particular $S_m$ is strictly log concave, so any caps summing to at most $u-l$ give a product bounded by the balanced one after increasing and balancing.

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

Among right-shifted downsets take a violation of Theorem 2 with least $n$, counting a wrong equality case as a violation. Write $N_i=|\mathcal G_i|$ and $N=\prod N_i\ge M(n,u)$. Clearly $u>0$. Let $p_i$ be the frequency of $n$ in family $i$, its most frequent coordinate by shifting. Put $p=\max p_i\le1/2$ by downclosure. If $p=0$ all three sizes are one, impossible. Use the section containing $n$ in a maximizing family $i$ and the sections avoiding $n$ in the other two, erasing $n$. These form an admissible triple at $(n-1,u-1)$. Since adding a common free label gives $M(n,u)\ge8M(n-1,u-1)$, we obtain

$$
 p(1-p)^2\le p\prod_{j\ne i}(1-p_j)\le M(n-1,u-1)/N\le1/8.
$$

If $p=1/2$, equality throughout makes $n$ free in every family by downclosure. The smaller triple has equality, giving the required form here as well. The other root of $p(1-p)^2=1/8$ in $[0,1/2]$ is irrational. Thus

$$
\tag{2}
 p<(3-\sqrt5)/4<\rho:=.191 .
$$

All terminating decimals in this proof denote exact rationals.

## 3. Three witnesses

Let $I_h$ denote the last $h$ labels, taking $I_h=[n]$ if $h>n$. For any choice of members there is some $0\le h\le n$ such that

$$
\tag{3}
 h+\sum_i |G_i\setminus I_h|\le u.
$$

Indeed match individual occurrences of labels in the three sets to distinct labels at least as large. By the bipartite matching and vertex cover theorem the maximum matching size is the minimum of the left side over $h$. Each $h$ gives a cover, and if a cover omits any occurrence, its smallest omitted label forces all labels from there onward into the cover. If none is omitted use $h=0$. Delete unmatched occurrences and move matched ones to their assigned labels, in decreasing order of the original labels within each set. The resulting union has the matching size, proving (3).

Call a set $b$-sparse if $|G\cap I_h|<h/b$ for every $1\le h\le n$. Write $K_i,J_i$ for the maximum ranks of $4$-sparse and $3$-sparse members of $\mathcal G_i$, respectively. Both exist since the empty set qualifies. Thus $K_i\le J_i$, $4K_i<n$, $3J_i<n$ and, applying (3) to three witnesses,

$$
 \sum_i K_i\le J:=\sum_i J_i\le u.
$$

We show that both inequalities are equalities.

### The last-coordinate count.

In any nonempty layer without a $b$-sparse member, $b\in\{2,3,4\}$, the frequency of $n$ is at least $1/b$. Partition by the largest $l\ge1$ with $|G\cap I_{bl}|\ge l$. Such an $l$ exists by failure of sparsity. There are exactly $l$ points in this interval by maximality. If $n$ is absent, moving any of those points to $n$ stays in the same class. Each resulting set has at most $(b-1)l$ preimages. This proves the count.

Suppose all ranks above $k$ in family $i$ lack a $b$-sparse member, with $bk<n$. Write $z_k=z_{n,k}$ and $S_k=S_n(k)$ for this section. At rank $r\le k$ the frequency of $n$ is at least $r/n$ by shifting. Summing size minus $b$ times the number containing $n$ over all layers gives

$$
\tag{4}
 N_i\le S_k W_b(z_k),\qquad W_b(x)=\frac{1-bx}{1-b\rho}.
$$

Indeed the upper layers contribute at most zero and the lower ones at most $\sum_{r\le k}(1-br/n)\binom nr$. For $k=0$ we have $N_i\le 1/.236<5$, so $N_i=1$, since any nonempty member forces the singleton $\{n\}$, contradicting (2).

### A numerical inequality.

Put $f_{bc}(x)=xW_b(x)W_c(x)^2/(1-x)$. On $0\le x\le1/b$ we have

$$
\tag{5}
 f_{33}(x)<1/2,\qquad f_{43}(x)<4/5,\qquad f_{42}(x)<1/2
$$

on the respective domains. To see this, bound $(1-bx)/(1-x)$ by its tangent $A-Dx$ at $v=.08$, where $D=(b-1)/(1-v)^2$ and $A=1+Dv^2$. By AM–GM,

$$
 x(A-Dx)(1-cx)^2\le x\left(\frac{A+2-(D+2c)x}3\right)^3
 \le\frac{(A+2)^4}{256(D+2c)}.
$$

Dividing by $(1-b\rho)(1-c\rho)^2$ gives bounds below $.496,.795,.481$, respectively.

### Excluding a deficit.

Suppose $\sum K_i<u$. If $J<u$, take caps $a_i=J_i$ and apply (4) with $b=3$ to all. If $J=u$, relabel so $K_1<J_1$ and take $(a_1,a_2,a_3)=(K_1,J_2,J_3)$, using $b=4$ for the first family and $3$ for the others. In this second case $K_1>0$ by the zero-cap observation. Put $a=\min a_i$, $x=z_a$. Since one can increase a smallest cap,

$$
\tag{6}
 1\le \frac{N}{M(n,u)}\le
 \frac{z_{a+1}}{1-x}\prod_i\frac{N_i}{S_{a_i}} .
$$

If $a=0$, a zero cap contributes one. If all caps vanish then $N=1<M(n,u)$. Otherwise choose a positive cap with $b=3$ in the first case or the first cap with $b=4$ in the second. With $y=z_1=1/(n+1)$ the right side is at most

$$
 \frac{y(1-by)}{(1-b\rho)(1-3\rho)}\le\frac1{4b(1-b\rho)(1-3\rho)}<1.
$$

Hence $a>0$. By the slot deletion estimate $z_{a+1}\le(1+1/a)x$. If $J<u$, the bound in (6) is at most $2f_{33}(x)<1$. If $J=u$ and $a\ge4$, it is at most $(5/4)f_{43}(x)<1$.

It remains to treat $J=u$ and $1\le a\le3$. For $i=2,3$ with $j=J_i\le3$, any member $H$ of rank $j+s$, $s\ge1$, together with the other two $3$-sparse witnesses gives by (3) some $h>0$ with $l=|H\cap I_h|>s+h/3$. Thus $h\le3l-3s-1\le2l$ since $l\le3+s$. We may use $W_2(z_j)\le W_2(x)$ for such a family. If both ratios for $i=2,3$ are at most $W_2(x)$, use $2f_{42}(x)<1$. Otherwise a ratio exceeding $W_2(x)$ comes from some $J_i\ge4\ge a+1$. With $y=z_{a+1}$ that ratio is at most $W_3(y)$, so $W_3(y)>W_2(x)$ and both ratios are at most $W_3(y)$.

Slot deletion gives $x\ge y/2$. The bound in (6) is now at most
$y(1-4x)(1-3y)^2/[(1-x)\cdot.236\cdot.427^2]$.
After dividing the numerator by $1-x$ we get at most

$$
 y\frac{1-2y}{1-y/2}(1-3y)^2
 \le y(1-1.5y)(1-3y)^2
 \le y(1-2.5y)^3\le\frac{27}{640}.
$$

This is below $.236\cdot.427^2$, a contradiction. We have proved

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

Put $K=\max K_i\ge1$ and

$$
 V=\frac{K(K-1)}{(n-K+1)(n-K+2)}.
$$

Each $N_i/S_n(K_i)\le1+V$ by two downward binomial ratios, so each is at least $(1+V)^{-2}$ since their product is at least one. In a family attaining $K$, the mean rank is at most $np$. Sum $K-|G|$ over it, discard negative terms and include every set of rank at most $K$. This gives

$$
 K-.191n<\beta_{n,K}(1+V)^2 .
$$

In fact $n\ge5K$. Otherwise write $r=5K-n$, so $1\le r<K$ by sparsity. By (1),

$$
 (.045K+.191r)(3K-r+3)/K<(1+V)^2.
$$

The left side increases on $1\le r\le K$. For $r\ge2$ it is at least $(.045K+.382)(3+1/K)>(10/9)^2$, impossible since $V<1/9$. For $r=1$ we have $V\le(1-1/K)/16$. Subtracting $1+3V\ge(1+V)^2$ from the left side gives at least

$$
 .135K+.5695/K-.5245>0
$$

by AM–GM. This proves $K\le n/5$.

## 5. Paying for extra sets with missing sets

Let $C_i=\binom n{K_i}$, $w_i=C_i/S_n(K_i)$, and let $\delta_i$ be the missing fraction of the $K_i$-layer of family $i$. We will prove

$$
\tag{9}
 \frac{\sum_{s\ge1} E_{i,s}}{S_n(K_i)}
 \le \frac3{11}(11/5)^{1/3}(\delta_j+\delta_b),
 \qquad \{i,j,b\}=\{1,2,3\}.
$$

Fix $k=K_i$. By (8) it suffices to consider $k\ge2$ and $1\le s<k$. Put $q=k/(n-k)\le1/4$, $c=1-1/k$ and $B=11/5$. From (8), retaining the numerator $k-1$ in the second downward ratio,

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

If $a=0$ at least one layer is empty. Otherwise take all $a$-supersets of the smaller rank sets. This preserves intersection and cannot reduce density by uniform sampling of a subset. Thus it suffices to prove the inequality at equal rank $a$.

On the uniform $a$-sets, let $T$ average over disjoint $a$-sets. This operator is self-adjoint and has norm at most $r$ on mean-zero functions. Indeed filter by the spans of the indicators $\mathbf1_{D\subseteq X}$ with $|D|\le d$, from constants to the whole space. For $|D|=d$ the image is $\binom{v-a-d}{a-d}/\binom{v-a}a$ times $\mathbf1_{D\cap X=\varnothing}$. Expanding this last indicator gives the scalar $(-1)^d\binom{v-a-d}{a-d}/\binom{v-a}a$ modulo the preceding span. The orthogonal differences are invariant, and these scalars have magnitude at most $r$ for $d\ge1$. Apply the norm bound to the centered indicators of the two layers. Their disjoint-pair probability is zero, so $fg\le r\sqrt{f(1-f)g(1-g)}$, giving (11).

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

First sample three independent uniform $K_j$-sets on $[n]$. Then choose a uniform $(k+s)$-set $H$ outside their union, possible since $v>3a$. By symmetry $H$ is uniform and, conditional on $H$, each sampled set is marginally uniform outside $H$. For $H$ extra, the conditional probability that all three sets are missing from $\mathcal G_j$ is at least $(1-3f)_+$ by the union bound. The unconditional probability is $\delta_j^3$. Repeat the experiment using $b$ instead of $j$. The two laws of $H$ coincide, so summing over extra $H$ and using (12) yields

$$
 \delta_j^3+\delta_b^3\ge \frac{E_{i,s}}{\binom n{k+s}}\frac{1-s/k}{B}.
$$

Using the upward binomial ratios we obtain

$$
\tag{13}
 E_{i,s}/C_i\le (B/c)(\delta_j^3+\delta_b^3)q^{-s}.
$$

Here we used $(1-s/k)\prod_{h=1}^s(1+h/k)\ge c$. To check this, the expression is nondecreasing from $s=1$ through $k-2$ since $(s+1)(k-s-1)\ge k$ for $1\le s\le k-3$. At $s=1$ it is $1-1/k^2$. For $k\ge3$ the last step, from $k-2$ to $k-1$, multiplies by $1-1/(2k)$. Thus every value is at least $(1-1/k^2)(1-1/(2k))\ge c$.

### Summation.

For $d\ge0$ we have

$$
\tag{14}
 \sum_{s\ge1}\min\{cq^{s+1},(B/c)d^3 q^{-s}\}
 \le d(cB)^{1/3}\frac q{1-q}.
$$

For $d>0$ divide by $d$. Between successive breakpoints $d_m=(c^2q^{2m+1}/B)^{1/3}$, $m\ge1$, the quotient has the form $Ad^2+D/d$ with nonnegative coefficients, hence is convex. It decreases above $d_1$. At $d_m$, summing the two geometric series gives the ratio of the left side to the right side as

$$
 q^{(m-1)/3}(1+q-q^m).
$$

This is one at $m=1$ and at most $4^{-1/3}(1+1/4)<1$ for $m\ge2$. The case $d=0$ is immediate.

Split the minimum of (10) and (13) using $\min(X,Y+Z)\le\min(X,Y)+\min(X,Z)$ and use (14) for each missing fraction. To normalize, note that

$$
 \frac{w_i}{1-q}\le
 \frac{1}{(1-q)(1+k/(n-k+1))}
 \le\frac{1}{(1-q)(1+8q/9)}\le\frac{12}{11},
$$

since $n-k\ge4k\ge8$. With $q\le1/4$ this proves (9).

Finally $w_i\ge1-K_i/(n-K_i)\ge3/4$ for every $i$ by geometric decay, and $(6/11)(11/5)^{1/3}<3/4$. Thus

$$
 \sum_i\frac{N_i}{S_n(K_i)}
 \le3-\sum_i w_i\delta_i+\sum_i\frac{\sum_s E_{i,s}}{S_n(K_i)}
 \le3,
$$

strictly if any $\delta_i>0$. By AM–GM and $N\ge M(n,u)\ge\prod_i S_n(K_i)$ there must be equality. Downclosure fills each ball and (9) forbids extras. Strict log concavity forces balanced radii, contradicting the supposed violation. This proves Theorem 2 for right-shifted downsets.

## 6. Returning to one family

### When $3\mid u$.

We prove $M(n,u)=D(n,u)^3$, with only equal caps maximizing. Consider three successive increments of $l$, beginning with caps $a,a,a$ on $m=t+3a$ labels, $a\ge1$. At each step lower one of the largest caps by one. By conditioning on the newly free label, the three ratios of successive products, each divided by eight, are

$$
\begin{aligned}
 &z_{m,a}(1-z_{m,a})^2,\\
 &z_{m-1,a}(1-z_{m-1,a})(1-z_{m-1,a-1}),\\
 &z_{m-2,a}(1-z_{m-2,a-1})^2 .
\end{aligned}
$$

They increase strictly. Indeed $z_{m,a}$ is a strict mixture of $z_{m-1,a}$ and $z_{m-1,a-1}$ by conditioning on another label. This proves the first comparison because $z(1-z)$ increases on $[0,1/2]$.

For the second put $d=m-2\ge3a-1$, $A=z_{d,a}$, $B=z_{d,a-1}$, $C=z_{d,a-2}$, with $C=0$ if $a=1$. Conditioning again gives

$$
 E=z_{m-1,a}=\frac A{1+A-B},\qquad
 F=z_{m-1,a-1}=\frac B{1+B-C}.
$$

For $1\le j\le a$ we have $1/2\le d(z_{d,j}-z_{d,j-1})\le1$. The lower bound holds because adding rank $j$ raises the mean by its new weight times at least one. This weight is at least $1/2$ since $j/(d-j+1)\le1/2$. The upper bound follows from slot deletion and $z_{d,j}\le j/d$, directly also for $j=1$. Thus $B-C\le2(A-B)$ and $B<1/2$ give

$$
 B-F\le 2B(A-B)<(1-B)((1+A-B)^2-1).
$$

Equivalently $E(1-E)(1-F)<A(1-B)^2$, as required. In each group of three steps neither internal value can maximize. This proves the claim, including the trivial case $u=0$.

Apply Theorem 2 with three copies of a right-shifted downset. We obtain the asserted size and all shifted equality cases for these $u$.

### The remaining residues.

We prove the symmetric union statement for right-shifted downsets by induction on $n$ at fixed $t$. The preceding argument covers $u=0$ and all multiples of three. Otherwise write $A,B$ for the sections avoiding and containing $n$, respectively, with $n$ erased. Then $B\subseteq A$, and $P=A\setminus B$ consists of maximal elements of $A$. Indeed a proper subset of a member of $A$ can acquire $n$ by deletion and shifting.

Any three members of $A$ with union size $u$ belong to $P$, since otherwise one could add $n$. They are pairwise disjoint, since a repeated label could be shifted to $n$ in one of the sets. Their sizes therefore sum to $u$ and cannot all lie on the same side of $u/3$. Partition $P$ into the ranks below and above $u/3$. Deleting either part from $A$ gives a three-wise $(u-1)$-union family. Both are right-shifted downsets by maximality of $P$ and shift closure of $A,B$. Their sizes sum to $|A|+|B|$, so induction gives the bound $2D(n-1,u-1)=D(n,u)$.

At equality both reduced families are canonical, with initial blocks. If their caps differ, say $a$ and $a+c$ with $c\ge1$, the first minus the second contains a comparable pair. Take $a$ labels from the first $t+3a$ and adjoin nested subsets of sizes $c+1,c+2$ from the next $3c$ labels. This contradicts that their difference lies in the antichain $P$. Thus the two families coincide, $P$ is empty and $n$ is free, giving the claimed form.

## 7. Undoing shifts

We give the argument for triples, extending the single-family unshifting step used in [Frankl et al., Theorem 2.1](https://arxiv.org/pdf/2612.26851v1#page=3). An extremal triple already consists of downsets since downward closure preserves admissibility. Suppose one simultaneous shift $x\to y$ gives canonical families with a common block $C$, respective caps $a_i$, and $l$ free labels. Thus $|C|=t+\sum a_i$ and $u=l+\sum a_i$. With the labels outside $\{x,y\}$ fixed, only the two singleton choices can change. A change requires the image to allow $y$ alone among those two choices, forcing $x\in C$ and $y\notin C$.

In family $i$ the fibers allowing exactly one singleton choice in the image have an $a_i$-set $D_i$ in $C\setminus\{x\}$ and arbitrary other free labels. In the predecessor each such fiber chooses exactly one of $x,y$. For fixed $D_i$ this choice is independent of the other free labels by downclosure, using the fiber with all those labels. Whenever $D_1,D_2,D_3$ are pairwise disjoint the three choices agree, since otherwise using all other free labels gives union size $\sum a_i+2+l-1=u+1$.

There are at least $\sum a_i$ labels in $C\setminus\{x\}$. If any cap is zero, its unique empty block part forces all choices since each other block part extends to a disjoint triple. Otherwise, take any two $a_i$-sets differing in one point. There is an $a_j$-set in another family disjoint from both since the remaining cap is positive. Each pair can be completed to a disjoint triple, so the original two choices agree. Single-point exchanges connect all $a_i$-sets. Thus the choices are constant within each family and agree across families. The predecessor is the image or its common transposition. Reversing all shifts proves Theorem 2. An extremal single family is likewise a downset. Its shifted image was classified in the preceding section. The reversal argument applies to three identical copies since it requires only admissibility, downclosure and a canonical image at each step. Complementing proves Theorem 1.
