# Why the same block works at every dimension

Take $r ≥ 2$, $n ≥ r+1$ and $1/r ≤ p ≤ 1/2$. Put $q=1-p$.
Every choice of $r$ sets in the family $A$ has a common element.
The intersection of the whole family is empty. Choices can repeat.

## 1. The half endpoint

We prove the cardinality part of Brace–Daykin, quoted as Theorem 1 on
[p. 2 of Tokushige](https://arxiv.org/pdf/2203.17158v2#page=2).
Take a smallest subfamily $B$ whose complements cover all labels.
Its size $k$ exceeds $r$, since we could repeat rows of a smaller cover.
Assign every label to one member of $B$ that omits it.

Fix a set $X$. For each subset of $B$, flip membership in $X$ on all
labels assigned to the selected members. Call the subset a successful
mask if the result lies in $A$. Any two successful masks have Hamming
distance at most two. On all blocks where they differ, the two results
have opposite bits. Their complements therefore cover those blocks.
Replacing the corresponding members in $B$ by these two results cannot
reduce the size of the cover.

There are at most $k+1$ successful masks. This follows from a radius-one
ball if all distances are at most one. Otherwise take two masks differing
at positions $i,j$. Each other mask agrees with each of them in exactly
one of these positions. If both mixed patterns occur, masks with opposite
patterns must coincide elsewhere. This leaves at most four masks altogether.
If only one mixed pattern occurs, the remaining $k-2$ bits can change
in at most one place from the first mask, giving at most $k-1$ additional
masks. Here $k ≥ 3$.

For each fixed mask, flipping permutes the cube. Summing over $X$ gives
$2^k |A| ≤ (k+1)2^n$. Since $(k+1)/2^k$ decreases with $k$, this proves
$2^{r+1}|A| ≤ (r+2)2^n$. For $r=2$ one can also pair each set with its
complement, at most one of which belongs to $A$.

## 2. Comparing two biases

Suppose $H$ is increasing and every pair shares at least $s$ labels.
For $0<u≤v$ and $u+v≤1$ we show
$\mu_u(H)/u^s ≤ \mu_v(H)/v^s$.

Inside any fixed $U$ of size $m$, the number of members of size $k$
is at most the number of size $m+s-k$ when $s≤k≤(m+s)/2$.
Indeed the complements in $U$ of the first layer are $l=m-k$ sets
with intersections of size at least $l-d$, where $d=k-s$.
Their shadow on $d$-sets (the $(l-d)$-shadow in Theorem 2.10) is at least as large by [Katona’s intersection shadow theorem](https://arxiv.org/pdf/1604.02160v4#page=12). Complementing that shadow gives members of the second layer.

Here is the linear argument for the shadow count. Weight the $l$-sets so
that the total weight over supersets of each $d$-set vanishes. Descending
one degree at a time by summing over one-point extensions shows the same
for every smaller set. Fix a row $B$. Multiply each weight on row $Y$ by
$|B∩Y|-(l-d)$. The new weights have vanishing sums up to degree $d-1$,
and each surviving row now meets $B$ in at least $l-d+1$ places.
Iterating leaves only $B$ with a nonzero multiplier. Thus its original
weight was zero. The incidence rows are independent, so elimination gives
the claimed count.

Pair levels $k,m+s-k$ in the sum of
$v^{k-s}u^{m-k}-u^{k-s}v^{m-k}$. The contributions per set are opposite,
and the negative one has no larger multiplicity. Now sum over every $U$
with multiplier $(1-u-v)^{n-|U|}$. For each $X$ of size $k$ the sum of
$v^{|U|-k}(1-u-v)^{n-|U|}$ over its supersets is $(1-u)^{n-k}$.
This gives the comparison, including $u+v=1$.

## 3. The finite upper bound

Assume $r≥3$. Pass to upward closure and shift left until stable.
The complements form a downward closed family under simultaneous right
shifts. These preserve downward closure, the union bound and each level
size. All singletons remain present on the complement side, so nontriviality
survives. The initial closure can only increase mass.
Any $k$ rows for $1≤k≤r$ share at least $r-k+1$ points. Otherwise omit
each common point with one further row and repeat rows as needed.

If all pairs share at least $r$ labels, take $s=r$, $u=p$, $v=1/2$
in the comparison. Part 1 gives at most $p^r(r+2)/2 ≤ p^r(r+1-rp)$.

Otherwise choose a pair whose intersection $C$ has size $r-1$ and
minimum label sum. Moving a common later point to an absent earlier
one in each row lacking the earlier point shows $C$ is initial.
Triples share at least $r-2$ points, so each member misses at most one
label of $C$.

Write $D$ for the section containing all of $C$, and $B_i$ for the
section omitting just $i$. Sections ignore the input core bits.
For the largest label $j$ of $C$, shifts give $B_i⊆B_j=B$ for $i<j$.
Every tail in $D$ meets every tail in $B$, by the pair lower bound.
Thus $\mu_p(D)≤1-\mu_q(B)$ by complementation.
Every pair in $B$ shares at least two tail labels, since shifting
one common tail label into the hole gives a member of $D$.

For $i<j$ every triple in $B_i$ shares at least two tail labels.
Move $j$ into the hole $i$ in the first row. Leave the second row alone.
If the three tails shared exactly one point, move it into the third hole.
With zero shared tail points no third move is needed. Either case would
leave at most $r-3$ common labels, impossible. The diagonal bound of
EF.biased_theorem with EF.optimizers at multiplicity three and intersection
two gives $\mu_p(B_i)≤p^2$. Radius zero is optimal since
$((1+q/p)^3-1)/(q/p)-3≥2$. If $n<5$ it is the only radius.

Put $x=\mu_p(B)$, $y=\min(x,p^2)$ and $λ=q/p$. Compare at $p,q$ with
$s=2$ to obtain $\mu_q(B)≥λ^2x$. Partitioning by the core trace gives

$$
\frac{\mu_p(A)}{p^{r-1}}
≤ 1+(λ-λ^2)x+(r-2)λy
≤ 1+λ(r-1-λ)y
≤ 1+λ(r-1-λ)p^2=p(r+1-rp).
$$

The two replacements use $1≤λ≤r-1$. Both endpoints are included.

## 4. Attainment and the limit

Require at least $r$ of $r+1$ specified labels. Any $r$ rows miss at most
$r$ of these labels in total. Each label can be avoided by a co-singleton.
The probability is $p^{r+1}+(r+1)p^rq=p^r(r+1-rp)$.
This proves the witness and determines the finite maximum. The inserted
zero in its definition is harmless since the witness has nonnegative mass.
For fixed $r,p$ these maxima are eventually constant in $n$, which gives
[Conjecture 2, §6.1, p. 26](https://arxiv.org/pdf/2203.17158v2#page=26).
