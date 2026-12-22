# Common-bias intersection above one half

## Statements

Fix integers $r\ge3$, $1\le t\le n$ and real $1/2<p<1$. Let $q=1-p$ and $w=q/p$. Give a family $F$ of subsets of $[n]$ mass
$$\mu(F)=\sum_{X\in F}p^{|X|}q^{n-|X|}.$$
A tuple is cross if every choice of a member from each row has intersection of size at least $t$. One family must satisfy this for the constant tuple, so choices may repeat. Empty rows are allowed.

Write $S_m(a)=\sum_{j=0}^a\binom mjw^j$, $W(m,a)=p^m S_m(a)$ and $B(C,a)=\{X:|C\setminus X|\le a\}$. For each $t\le m\le n$ let $a=\lfloor(m-t)/r\rfloor$, $h=(m-t)\bmod r$ and
$$P(m)=W(m,a)^{r-h}W(m,a+1)^h.$$
Write $u=n-t$, $k=\lfloor u/r\rfloor$ and $V(i)=W(t+ri,i)$ for $0\le i\le k$.

1. **Feasibility.** Every size admits a common $m$-set $C$ with rows $B(C,a_j)$, the caps summing to $m-t$ and differing by at most one. Every such tuple is cross and has product $P(m)$. Every indicated single-family model $B(C,i)$ with $|C|=t+ri$ exists, is feasible and has mass $V(i)$.
2. **Product.** For $rq\ge5/2$ the maximum product is $\max_m P(m)$, attained exactly by those tuples at maximizing sizes.
3. **Models.** For $rq\ge5/2$ the sequence $V$ strictly increases to a maximum at one index or two adjacent indices, then strictly decreases. At most two sizes maximize $P$. Each is $t+ri$ for a maximizing $i$, or $n$ with $r\nmid u$. For $u\ge r$ the star ($m=t$, $i=0$) wins in each comparison iff
   $$t\le T=((1+w)^r-1)/w-r.$$
   Below $T$ it wins uniquely. At equality only the star and the block $m=t+r$, $i=1$ win. For $u=0$ there is only the star. For $0<u<r$ the sole single-family candidate is the star and $P(n)=P(t)[p^r(1+nw)]^u$. Each endpoint wins iff its score is at least the other's.
4. **Complete winner.** For $rq\ge5/2$, if some maximizing size is $t+ri$, the maximum single-family mass is $\max_i V(i)$. Equality holds iff the family is $B(C,i)$ for a maximizing $i$ and some $(t+ri)$-set $C$.
5. **Divisible cutoff.** The same single-family conclusion holds for $rq\ge5/2$ and $r\mid u$.
6. **Short cutoff.** It also holds for $rq\ge5/2$ and $u<r$.
7. **All residues.** For $rq\ge5$ the single-family conclusion of Statement 4 holds for every $u$.

Statements 2 and 7 address the product questions and Tokushige's weighted conjecture, respectively, in the ranges described in the [source notes](README.md). Statements 1 and 3–6 give constructions, comparisons and special cases. Since $q<1/2$, Statements 2–6 require $r\ge6$ and Statement 7 requires $r\ge11$.

## Complementation and reversal

Count omissions instead of inclusions. Each complementary row has weight $N_i=\sum_G w^{|G|}$, which becomes its original probability after multiplication by $p^n$. Every transversal has union size at most $u$. Counting the omitted points proves feasibility, and free labels contribute $(1+w)^{n-m}$ to each weight. Strict log concavity of the partial binomial sums balances the caps at fixed sum.

Downward closure preserves the union condition and strictly increases any changed row's weight. Simultaneous right shifts replace a label by a larger one when the new set is absent. They preserve weights and downward closure. A newly forbidden union would lose the smaller label from a moved row but retain it in a stationary row. Move that stationary set instead and restore the moved rows to obtain a forbidden original union. The label sum increases until the rows are shifted.

To undo one shift giving common balls, only the two exchanged labels can change roles. A nontrivial choice remains only on fibers using exactly the cap on the rest of the block. Oppositely oriented singletons on disjoint cap sets in two rows extend to a forbidden union by filling the other caps disjointly and using the free labels. The exchange argument in [Reversal](Many/Reversal.lean) connects the choices through a third row, forcing one orientation throughout. Thus the old tuple also has one common block, possibly with the two labels swapped.

## Product proof

Work by induction on dimension with product at least the model maximum. Positive weight in every row follows. Let $x$ be the greatest relative weight using the last label. Taking the containing section there and avoiding sections elsewhere gives $x(1-x)^{r-1}\le qp^{r-1}$ by induction and the free-label model. Downward closure gives $x\le q$. At equality with $q$ all sections coincide in pairs and one lifts the smaller cover. Otherwise [Frequency](Many/Frequency.lean) separates the small root, $x<\rho=0.27/r$.

Every shifted transversal admits a suffix of length $h$ such that $h$ plus the sum of the ranks outside it is at most $u$. Indeed, failure allows more than $u$ occurrences to be assigned distinct labels weakly to their right. Call a set $c$-sparse if every nonempty suffix of length $h$ contains fewer than $h/c$ of its labels. Let $K_i$ be the largest $2r$-sparse rank. The suffix inequality gives $\sum K_i\le u$. When $ck<n$ and there is no $c$-sparse set above cap $k$, last-label counting and shadows give
$$N_i(1-c\rho)\le S_n(k)(1-cz_k),$$
where $z_k$ is the one-label omission probability in the truncated ball. The required strict inequality follows from $c\le2r$ and $2rK_i<n$ for the sparse witness. If $K_i=0$, downward closure and the frequency bound force row $i$ to consist only of the empty set.

If the slack $d=u-\sum K_i$ is positive, put $D=\min(d,r)$. When $d<r$, at most $d$ rows have larger $2(d+1)$-sparse witnesses. Otherwise take $d+1$ of those and ordinary witnesses elsewhere. Together they use at most the length of every suffix, contradicting the union budget. Designate $D$ rows covering these exceptions, or all rows if $D=r$. Raising each designated cap by one costs at most the slack. The bound with $c=2r$ and $z_{k+1}\le2z_k$ gives $4N_i<S_n(k+1)$ at positive caps. At zero the new ball exceeds six times the trivial weight when a positive cap exists. All-zero caps lose against the star. Elsewhere use $c=2(D+1)$, giving total factor at most $(1-0.54(D+1)/r)^{-(r-D)}\le4^D$ when $D<r$. At least one designated row improves strictly, so balancing contradicts maximality. Hence the slack vanishes.

For a rank $k+s$ above cap $k$, the suffix bound with sparse witnesses elsewhere forces a crowded suffix. Reflection bounds the count $E_s$ by $\binom n{k-s-1}$, with zero count for $s\ge k$. If the largest cap $K\ge2$, summing these bounds on other rows and using the last-label mean on a largest row gives $n>3.2rK$ ([Rank](Many/Rank.lean)). Write $\delta_j$ for the missing fraction of cap layer $j$ and $D_i=\sum_{j\ne i}\delta_j$. For a fixed extra set some other row lacks a sparse witness on its complement. Restricted layer counting and three independent draws, followed by a uniform set outside their union, give $E_s/\binom n{k+s}\le16D_i^3$. The draws are marginally uniform on the complement conditional on the final set.

With $x=k/(n-k)$, the weighted excess divided by $\binom nk w^k$ is bounded by the sum of $\min(x^{s+1},16D_i^3 x^{-s})$ over positive $s$. The geometric estimate bounds this by $(63/25)D_i x/(1-x)$. The top layer accounts for at least $1-x/w$ of its ball. Summing normalized gains therefore costs strictly less than the normalized missing weight if any deficit is positive. AM–GM rules this out. Small caps have no excess. Positivity forces entire balanced balls. Reversal completes Statement 2.

## Model comparisons and the product corollaries

Adding $r$ points when raising the single cap gains exactly when there is one extra old omission and no new ones. It loses when there are $a-j$ old omissions and at least $j+2$ new ones. This counts the same difference that [Gain](Many/Gain.lean) computes one label at a time. Write $m=t+ra$, $g_j=\binom{m+j}{a}/\binom ma$ and $L_0=C_0=0$. Pascal's rule gives $L_{j+1}=(1+w)L_j+g_j$ and $C_{j+1}=C_j+wL_j$. After division by the old top-layer probability and $p^r$, the gain is $w(t+(r-1)a)/(a+1)$. The normalized loss $wC_r$ starts with $wT$ and its remaining terms are nondecreasing by consecutive binomial ratios. Since $T>r-1$, this gives the stated single crossing, including the initial tie.

Between two complete sizes, consecutive product ratios strictly increase. [WeightedBlocks](Many/WeightedBlocks.lean) proves this by conditioning one label at a time. The needed comparison of consecutive increments of the truncated mean uses $f_{a-1}/f_a=f_{a-1}+1/L$, where $f_j=\binom mjw^j/S_m(j)$ and $L$ is the ratio of the rank-$a$ weight to its predecessor. This follows by expanding $S_m(a)$. Together with slot deletion and $(r-1)w\ge2$ it bounds the previous increment by twice the next in the required dimensions. Strict log convexity excludes interior maxima. Comparing a final incomplete interval to its hypothetical extension excludes an extra winner when two complete sizes already tie. Direct evaluation gives the short formula.

A complete winner has product $V(i)^r$. Apply Statement 2 to identical rows. Identical omission balls on the same block force equal caps, since adding any rank through the block size strictly enlarges the ball. This proves Statements 4 and 5. If $u<r$, more than $u$ labels in the support of the complement would already be covered by at most $u+1$ members. Hence the original family lies in a star and strict positivity settles equality.

## The incomplete diagonal case

Consider a shifted downset matching or exceeding all feasible single models. Each member first reaches a prefix of length $m=t+ri$ with exactly $i$ omissions. This follows by repeating it in the suffix criterion. The last occupied first-hit class carries at least two thirds of the mass. Here are details of the estimates used in [Concentration](Many/Concentration.lean).

For a tail with $d$ repeated copies, the probability that some prefix of length $z$ satisfies $a+d|Y\cap[z]|\le z$ is at most $v^a$ if $1+wv^d\le(1+w)v$, $v>0$. Induct on the remaining finite labels, splitting on the first label. Group earlier classes by the largest excess $s\ge1$ of a later member on their prefix. Mixing $\lfloor r/2\rfloor$ earlier copies with $r-\lfloor r/2\rfloor$ copies of that later member bounds the occupied fraction of their cylinders by $0.12^s$. Grouping at the earliest prefix in each group and applying the full-slope walk bound gives total cylinder weight at most the family weight times $\sum_{j=0}^s(9/8)^j$. The sum of these products over $s\ge1$ is at most $1/3$. At the last index $k$, comparison with the preceding model yields $19rk<m=t+rk$, since first hits at $k>0$ already have all $k$ omissions by $m-r$. For $k=0$ use $t>0$.

Let $\delta\le1/3$ be the missing fraction of the full rank-$k$ cylinder, averaged over tails. Take $b=\lfloor2\delta/q\rfloor+1$. Then $bq\le7/6$. A minimum-loss tail avoiding the walk at slope $r-b$ and intercept $b$ has loss $\tau$ with $\tau[1-(1-0.96q)^b]\le\delta$. The numerical estimates give $\tau<0.84$ and, when $b=1$, $q\tau\le2\delta$. Thus a rank-$k$ witness on this tail fits every block suffix at density at most $1/(3r)$ by restricted counting.

Mix $r-b$ copies of this witness with $b$ copies of an active excess set of size $k+s$. The walk exclusion forces the prefix before $m$. The suffix bound now forces some $1\le d\le k$ for which the last $\lfloor3bd/2\rfloor$ block labels contain at least $s+d$ points of the excess set. With $x=k/(m-k)$ the count divided by $\binom mk$ is therefore at most
$$\sum_{d=1}^k\binom{\lfloor3bd/2\rfloor}{s+d}x^d.$$
For $b\ge2$ sum in $s$ with weight $w^s$ and generating parameter $v=7/(3b)\ge w$. Each term after summation is at most $(w/v)(34x/v)^d$ since $e^{7/2}\le34$. Now $34x/v\le1/5$ and $w/v\le7\delta/2$.

For $b=1$ only $d\ge2s$ contributes, giving at most $2(9x^2)^s$. For $s<k$, on the complement of an extra set the witness layer has density at most $1/4$, again by the suffix criterion. Three draws bound the same normalized count times $x^s$ by $4\tau^3$. Combining two copies of the first bound and one of the second gives at most $3\tau(1/32)^s$. The case $s\ge k$ has zero count.

Freeing tails only increases excess weight. In both cases it is at most $7/8$ of the missing top-layer weight, contradicting comparison with the ball unless both vanish. All lower layers must then be present as well. Undoing shifts proves Statement 7.
