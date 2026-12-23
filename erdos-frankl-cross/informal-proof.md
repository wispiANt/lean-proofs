# Products of cross-intersecting families in the Boolean cube

## Statements

Throughout, $r\ge3$ is an integer. Use $n$ labels and put $u=n-t$ for integers $1\le t\le n$. A tuple of families is cross $t$-intersecting if every choice of one member from each has at least $t$ common labels. A single family meets the condition when its constant tuple does. Choices may repeat.

For $0\le\ell\le u$, write $u-\ell=ra+h$ with $0\le h<r$. Choose a block $C$ of size $n-\ell$ and give $h$ families cap $a+1$ and the others cap $a$. A **block tuple** consists of the families $\{X:|C\setminus X|\le a_i\}$ for these caps $a_i$. A **single block** of radius $a$ consists of the sets omitting at most $a$ labels from a fixed block of size $t+ra$. All parameters counting labels are integers.

Define the three scores used in [the statements](EF/Challenge.lean) by

$$
S_m(a)=\sum_{j=0}^a\binom mj\lambda^j,\qquad
f(\ell)=(1+\lambda)^{r\ell}\prod_i S_{n-\ell}(a_i),\qquad
g(a)=(1+\lambda)^{u-ra} S_{t+ra}(a).
$$

Write $M_\lambda$ for the maximum of $f$ on $0\le\ell\le u$ and $D_\lambda$ for the maximum of $g$ on $0\le a\le\lfloor u/r\rfloor$.

1. **Counting product** (`EF.product_theorem`). The maximum product of sizes over cross $t$-intersecting tuples is $M_1$. Equality holds precisely for block tuples at a maximizing free count $\ell$.
2. **Counting one family** (`EF.single_theorem`). The maximum size under the single-family condition is $D_1$. Equality holds precisely for single blocks at maximizing radii.
3. **Common bias** (`EF.biased_theorem`). For $0<p\le1/2$, give a set $X$ probability $p^{|X|}(1-p)^{n-|X|}$ and sum over members to get $\mu_p$. Put $\lambda=(1-p)/p$. The product of the measures is at most $p^{nr}M_\lambda$ and the single-family measure is at most $p^n D_\lambda$, under the respective intersection conditions. The same two equality descriptions hold using the scores at this $\lambda$. The [attainment lemmas](EF/Bias.lean) supply the witnesses.
4. **Optimizers** (`EF.optimizers`). In the same bias range, let $A$ be the maximizing radii and $L$ the maximizing free counts. The sequence $g$ increases strictly to its peak and decreases strictly afterwards. The peak $A$ consists of one index or two adjacent indices. There are at most two elements of $L$. Each is $u-ra$ for some $a\in A$, except that $0$ is also a possible candidate when $r\nmid u$. For $u\ge r$, write
   $T=((1+\lambda)^r-1)/\lambda-r$.
   Then $u\in L$ and $0\in A$ are each equivalent to $t\le T$. Below $T$ the maximizers are $L=\{u\}$ and $A=\{0\}$. At $T$ they are $L=\{u,u-r\}$ and $A=\{0,1\}$. At $p=1/2$ the threshold is $2^r-r-1$.
5. **Symmetric differences** (`EF.vc_theorem`). For any $0\le u<n$, take all symmetric differences of choices from the $r$ families. Suppose every set $U$ on which these differences realize all traces has size at most $u$. The maximum product of family sizes is $M_1$ with $t=n-u$.

## Proof outline

### From intersection to weighted union

Complement every set. Each transversal now has union size at most $u$. Probability becomes $p^n$ times the weight $\lambda^{|G|}$ of the complement $G$. Counting uses weight one. A block tuple becomes a product of balls on a common block with $\ell$ free coordinates. Its union uses at most $\ell+\sum_i a_i=u$ labels, and counting by rank gives $f$. Equal caps give $g$ for one family. This proves attainment.

The bound is positive, so a tuple competing with the constructions has no empty family. Taking downward closures preserves the union constraint and strictly increases weight if it changes a family. Shift the families simultaneously to the right, moving a set only if its replacement is absent. This preserves weight and downclosure. A violating union could be pulled back through a shift. If undoing all moves loses the target label while the source label was already present, an unchanged member with the source label has its replacement available. Using that replacement recovers the lost label. Total label sum increases at each changing step.

It suffices to cover each competing shifted tuple by balls on one block with caps summing to $u-\ell$. Positive weights then force fullness at equality. Moving one unit from a larger cap to a smaller one strictly improves the product whenever they differ by at least two. Indeed the frequency $z_a$ of a fixed label in a weighted ball increases with radius by symmetry and increasing mean rank. Conditioning on this label gives $S_m(a)/S_m(a+1)=z_{a+1}/(\lambda(1-z_a))$, hence strict log concavity. See [WeightedBalance](EF/WeightedBalance.lean) and [WeightedCover](EF/WeightedCover.lean).

### A free label or small frequencies

Induct on $n$ at fixed $t$. At $u=0$ only the empty complement is possible in a nonempty tuple. Let $\alpha$ be the largest weighted frequency of the last label among the families. Shifting makes it a most frequent label, and downclosure gives $\alpha\le\lambda/(1+\lambda)$. In a family attaining it use the section containing the label and in the others use the absent sections. Erasing the label divides the first weight by $\lambda$ and reduces the union budget by one. The smaller optimum lifts by making that label free in every family. Comparing products yields

$$
\alpha(1-\alpha)^{r-1}\le\lambda/(1+\lambda)^r.
$$

If $\alpha=\lambda/(1+\lambda)$, all frequencies must equal it. Each present section coincides with its absent section and induction applies. Otherwise the inequality forces the smaller range of frequencies. For example, at $r\ge4$ we have $\alpha<1/(3\cdot2^{r-2}\lambda)$, and for $r=3$ we have $\alpha<0.191$. See [WeightedFrequency](EF/WeightedFrequency.lean), [Roots](EF/Roots.lean) and [FourRoots](EF/FourRoots.lean).

### Why the caps use the whole budget

For the suffix $I_h$ of length $h$, every transversal satisfies

$$
h+\sum_i |G_i\setminus I_h|\le u
$$

for some $0\le h\le n$. As in [Prefix](EF/Prefix.lean), induct on $u-|U|$, where $U=\bigcup_i G_i$. Take the longest suffix contained in $U$. If no label outside it occurs at least twice, the left side equals $|U|$. Otherwise choose a repeated label $x$ outside it. There is an unused label above $x$. Move one occurrence of $x$ to the least such label $y$. Right shifting permits this move, which preserves each set size and enlarges the union by one. This case is impossible when $|U|=u$.

Apply induction to the new transversal. Its suffix works unchanged for the original transversal if it contains both $x$ and $y$ or neither. If it contains $y$ but misses $x$, extend it down to include $x$. Every added label occurs in the new union by the choice of $y$ and the remaining copy of $x$. Thus the outside sum drops by at least the increase in suffix length. The extended suffix contains both labels, so undoing the move preserves the inequality. Compare [Tokushige, Claim 2](https://arxiv.org/pdf/2203.17158v2#page=8).

Set $b=2(r-1)$. Let $K_i$ be the largest size of a member satisfying $b|G\cap I_h|<h$ for every positive $h$. For the suffix given by the inequality, these witnesses have at most $h$ occurrences inside it since $b\ge r$. Adding the outside counts gives $\sum K_i\le u$. The quantitative step is to exclude slack.

In a layer with no such witness, the last label has frequency at least $1/b$. Group members by the largest $j$ with at least $j$ points in the final $bj$ positions, taking the entire ground set if necessary. There are exactly $j$ such points. Each member missing the last label gives $j$ moves to it, with at most $(b-1)j$ preimages per image. Below or at $K_i$ the last-label frequency at rank $j$ is at least $j/n$. Subtracting $b$ times the weight containing that label from the family weight $N_i$ therefore gives

$$
(1-b\alpha)N_i\le S_n(K_i)(1-bz_{K_i}).
$$

If there were slack, raising a smallest cap by one and balancing would give another feasible comparison product. The layer bounds make the ratio to this comparison strictly less than one. [WeightedCompare](EF/WeightedCompare.lean) reduces the estimates to counting by increasing the mean rank and decreasing the cost ratio $S_n(a)/S_n(a+1)$ as the weight increases. [WeightedExhaust](EF/WeightedExhaust.lean) and [WeightedGap](EF/WeightedGap.lean) carry out the inequalities, using additional sparsity widths at $r=3$. Thus $\sum K_i=u$.

### Excluding sets above a cap

Fix $k=K_i$. A member $H$ of size $k+s$, $s>0$, paired with the other witnesses gives $u+s$ occurrences. The suffix inequality puts at least $h+s$ of them in $I_h$, so $h>0$. The other $r-1$ witnesses contribute strictly fewer than $h/2$ there. Hence $2|H\cap I_h|-h>2s$. Toggle the shortest suffix reaching $2s+1$. The inverse uses the first hit of $-2s-1$. Thus the number of these members is at most $\binom n{k-s-1}$, interpreted as zero for negative lower index. This already settles $k\le1$.

For larger caps, [WeightedMoments](EF/WeightedMoments.lean) and [RankData](EF/RankData.lean) compare the mean rank with the maximum cap $K$. The mean in that family is at most $n\alpha$. The total deficit below $K$ is at most that of the full ball, while reflection bounds the excess weights in all other families. The product lower bound then controls the denominator when taking the mean. The resulting bounds on $n/K$ leave room for the following sampling argument.

Write $\delta_j$ for the missing fraction of layer $K_j$ in family $j$. Outside $H$ the other cap layers cannot have disjoint representatives, since the union would have size $u+s$. Restrict these layers to the remaining labels. For a neighbor $j$, sample independent uniform $K_j$-sets, then choose a uniform $(k+s)$-set outside their union. This last set is uniform by symmetry. Given it, each draw is marginally uniform on its complement. A union bound thus gives a lower bound for all draws to miss family $j$ in terms of its restricted density. Before conditioning, that probability is $\delta_j$ raised to the number of draws.

[LayerControl](EF/LayerControl.lean) combines these counts across the neighbors. For $r\ge4$ a restricted suffix count forces a low density. For three families the proof uses the ThreeWise spectral estimate, with three draws and coefficient $11/5$ at low odds and four draws at high odds, splitting at $\lambda=3/2$. Summing the better of the sampling and reflection bounds over the extra ranks gives constants $w,c$ with $w>(r-1)c$ and

$$
N_i/S_n(K_i)\le 1-w\delta_i+c\sum_{j\ne i}\delta_j .
$$

The three coefficient checks are in [PriceFour](EF/PriceFour.lean), [PriceLow](EF/PriceLow.lean) and [PriceHigh](EF/PriceHigh.lean). The product of these relative weights is at least one by comparison with the feasible balls. Their sum is therefore at least $r$. Summing the displayed bounds forces every deficit to vanish. The sampling bound now excludes every extra set. This completes the cover argument with $\ell=0$. The separate [counting proof](EF/Uniform.lean) uses [ThreeWise directly](EF/Three.lean) at $r=3$.

### Choosing the block

Group active block sizes between successive equal-cap sizes $t+ra$ and $t+r(a+1)$. Removing a label and reducing one cap changes the corresponding ball sum by a factor $z/\lambda$ and each unchanged ball sum by $1-z$ with its own frequency. The free-label factor is $(1+\lambda)^r$. [WeightedBlocks](EF/WeightedBlocks.lean) shows the successive ratios strictly increase, using the slot deletion estimate $az_{a+1}\le(a+1)z_a$. Thus no interior point wins in a complete group.

For equal caps put $m=t+ra$. Compare $p^ng(a+1)$ with $p^ng(a)$ by adding $r$ labels. Gain requires exactly $a+1$ old omissions and no new ones. Loss requires $a-j$ old omissions and at least $j+2$ new ones. Dividing the difference by $p^{m+r}\binom ma\lambda^a$ gives

$$
\lambda\frac{t+(r-1)a}{a+1}
-\sum_{j=0}^{r-2}\frac{\binom m{a-j}}{\binom ma}\lambda^{-j}
\sum_{d=j+2}^r\binom rd\lambda^d .
$$

The loss starts with $\lambda T$ at $j=0$, and each remaining binomial ratio is nondecreasing in $a$ by its falling product. If $t\le r-1$, the gain is always below $\lambda T$. Otherwise it decreases strictly. Hence the initial sign is that of $t-T$, with at most one zero and a single peak allowing an adjacent tie. Lean computes the comparison recursively in [Gain](EF/Gain.lean) and [Signs](EF/Signs.lean).

Complete a truncated final group by adding free labels, preserving probabilities. If the next equal-cap value is no larger, all interior products lose. Otherwise the last feasible radius is the unique best feasible radius and only the truncated endpoint can challenge it. This proves Statement 4.

### The diagonal and equality

If $r\mid u$, complete groups give $M_\lambda=D_\lambda^r$ with only equal caps at equality. Apply the product theorem to the constant tuple. Otherwise let $A,B$ be the absent and present sections of a shifted complement family with the last label erased. Then $B\subseteq A$ and $P=A\setminus B$ consists of maximal elements of $A$ by right shifting. A choice in $A$ with union size $u$ uses only members of $P$ and is disjoint, since otherwise one could add the last label or shift a duplicate to it. It therefore uses ranks on both sides of $u/r$.

Deleting either side of $P$ gives two smaller admissible families with budget $u-1$. They both contain $B$, and their weights sum to $W(A)+W(B)$. By induction each weighs at most the smaller optimum $D'$. Thus $W(A)+\lambda W(B)\le(1+\lambda)D'=D_\lambda$. Equality forces both deletions to maximize. Different radii would put a comparable pair in their difference, contradicting the antichain property of $P$. Different blocks at equal radii conflict with the rank split, as shown in [Rigidity](EF/Rigidity.lean). Hence the sections coincide and the last label is free.

Finally [Reversal](EF/Reversal.lean) undoes a changing shift from a capped label to a free label. With all other labels fixed, a fiber allowing exactly one singleton choice must choose one orientation before the shift. Downclosure removes dependence on the other free labels. Disjoint cap-sized block parts force agreement across families, since mixed orientations would use $u+1$ labels. A zero cap fixes the common choice. Otherwise single-point exchanges connect each layer, using a disjoint witness in another family and the spare capacity from a third. Thus each reversal preserves the construction up to a common transposition.

### VC dimension

Apply [simultaneous downward compression](EF/Compression.lean) as in [Cambie, Girão and Kang, Lemma 2.1](https://arxiv.org/pdf/1808.02352v2#page=3). It preserves sizes. A shattered set containing the compressed label remains shattered in the original tuple because each trace with odd parity there uses a member whose fiber originally contained both choices. Toggling that choice recovers either parity. Other labels are unchanged.

In the resulting downsets every union of chosen members is shattered. Assign each point to one member containing it and retain only assigned points in the desired trace. Their symmetric difference realizes the trace. The union bound follows, so Statement 1 in complement form applies. For sharpness use the **union-side balls**. Every symmetric difference is contained in its union and has size at most $u$. This gives Statement 5 without classifying the tuples before compression.
