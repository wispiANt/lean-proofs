# Counting missing sets in the complementary layer

## The two targets

Use the hypotheses in [the statement](README.md#results). The first claim bounds the family by the size of a pair star. The second identifies every family attaining that size, including the converse.

## Reduction to one dimension for each complementary rank

For \(k\le3\), two distinct members intersect in exactly two points if they exist. Apply the triple condition to those members and any third member. The common pair lies in every member. A singleton can also be put in a pair star, and equal size forces the whole star. The empty family cannot attain the positive bound.

For larger ranks, complement every member. The resulting family \(H\) has rank \(d=n-k\), and every three members have union of size at most \(n-2\). The proposed bound is \(\binom{n-2}d\). The strict range condition gives \(d\ge2\). The binomial comparison is equivalent to the inequality
\[
 P(d,k)=2(k-2)^2-(3d-1)(k-2)-(d-1)(d-2)\le0,
\]
with zero exactly at a tie. For \(k\ge2d+1\) the polynomial is at least \(d^2-1>0\), so \(k\le2d\). Hence only finitely many dimensions occur at fixed \(d\). Choose the largest integer \(0\le\ell<d\) with \(P(d,d+\ell+1)\le0\). The value \(\lfloor(7d-2)/9\rfloor\) qualifies. The endpoint dimension \(2d+\ell+1\) is at least as large as the original one. Here \(1\le\ell<d\le2\ell\) and \(25(d-\ell)\ge7\ell+4\).

Why does this suffice? In one extra dimension keep the old sets and adjoin the new point to each member of the lower shadow. This preserves the three-union condition. Kruskal–Katona and Pascal’s identity propagate any strict excess. If the original family attained the bound below the endpoint, even the first lift cannot exceed the next bound. Equality in the shadow estimate forces the original family to be a complete layer on all but two points. Its complements form a pair star.

## The endpoint count

Shift the complementary family to the right. Each shift preserves size and the three-union condition. Put \(q=d+\ell\) and remove the first two points to form the tail. Let \(S\) consist of the tails of members containing just the second point, and \(D\) the tails of members containing both points. Write \(M\) for the number of missing tail sets of size \(d\). Shifting bounds the first-only section by the second-only section, so
\[
 |H|+M\le\binom{n-2}d+2|S|+|D|.
\]

Call a set legal if it is contained in a member of \(H\) lying entirely in the tail. For \(x\in S\), take the complement of \(x\) in the tail, a set \(Q\) of size \(q\). Inside \(Q\), the complements of legal subsets form an increasing intersecting family. Indeed, two legal sets covering \(Q\) would give three members covering at least \(n-1\) points. Write \(a_j\) for its density on rank \(j\) and \(b\) for the density of sets of size \(\ell+1\) whose every immediate subset belongs to the family. Define
\[
 \phi(Q)=2(1-a_\ell)-b+
 \sum_{j=\ell+1}^{d-1}\frac{d-1}{j(j-1)}(a_j-a_\ell).
\]
The missing-set count gives \(M\ge(q/d)\sum_{x\in S}\phi(Q)\). For each forbidden (nonlegal) \((\ell+1)\)-set, split the rest of the tail into two ordered parts of size \(d-1\) and count incidences with \(S\). If both parts belong to \(S\), the overlap contributes to the configurations counted by \(b\). Subtracting this correction gives a lower bound. Equality requires at least one part in \(S\) for every such partition.

At each higher rank, mark a point whose removal takes a forbidden set back to a legal one. For a fixed marked set the residuals left after removing that set and a disjoint single tail form an intersecting family. Erdős–Ko–Rado bounds their number. Dividing by layer sizes and summing these first failures yields the weighted differences in \(\phi\). The normalized slack cannot decrease, so equality at rank \(d\) still implies the partition condition.

## Paying for the two sections

The local score is \(2-\phi(Q)\). The proof bounds it by \(2\ell/q\) using weighted averages over deletions and a second shifting argument. It handles \(\ell\le2\) directly. For \(\ell\ge3\) there are two cases. When \(d=4\) and \(\ell=3\), a seven-point calculation pairs exceptional triples with excluded triples.

Otherwise \(d\ge5\). Start with a left-shifted family, as the legal complements already are. Remove the last supporting point. For traces whose membership depends on that point, average over choices of which traces to retain. One choice preserves intersection and closure under supersets without lowering the score. Shift again and repeat until the rule depends on just five points. If the final score equals the original score, membership of every \(\ell\)-set agrees with the rule on its five-point trace. Counting members rank by rank then bounds the score of a shifted intersecting family on five points. When \(d\ge6\) and the family has no one-point member, the comparison is with the sets meeting a fixed triple in at least two points, whose score is at most \(2\ell/q\) by the quadratic inequality. Equality requires a tie and this two-of-three rule, which therefore transfers back to the original \(\ell\)-layer. The remaining five-point cases are strictly below \(2\ell/q\). Hence every surplus \(\phi(Q)-2d/q\) is nonnegative.

For each double tail, let \(D'\) be its complement in the tail, a set of size \(q+1\), and consider all deletions of one point from it. Each deletion corresponds by shifting to a single tail extending the double tail. The complements in \(D'\) of legal sets are pairwise 2-intersecting. Adjoining a new point to those of size \(\ell+1\), and adding the sets of size \(\ell+2\) whose every immediate subset belongs to the family, gives a pairwise 3-intersecting layer.

For \(t=2,3\), a deletion argument bounds a pairwise \(t\)-intersecting family of \((\ell+t-1)\)-sets on \(q+t-1\) points by one of the threshold families of sets meeting \(t+2i\) fixed points in at least \(t+i\), with \(0\le i<\ell\). The proof uses induction on the support of the upward closure. After shifting, average over ways to resolve traces when deleting the last point. If no trace contributes a positive loss, some deletion preserves or increases the count. Otherwise the support has size \(t+2(i+1)\) for an index \(i\), and a deletion loses at most the gain from model \(i\) to model \(i+1\). The earlier models are bounded by model \(i\), so induction on the smaller support suffices.

Relative to the index-zero density, every model with \(0\le i<\ell\) has ratio at most \(1+c_t\ell/(\ell+2)\), where \(c_2=1/4\) and \(c_3=9/10\). Index zero has ratio one. For \(i>0\), if \(i(d-\ell+t-1)\ge(t-1)\ell\), the density is at most the preceding model's by counting gains and losses from adding two points. Otherwise the endpoint gap forces \(i\le3\) for \(t=2\) or \(i\le7\) for \(t=3\), and \(\ell\) is at least the starting value of the corresponding polynomial row.

In these remaining cases, termwise monotonicity in the falling-product sum reduces the estimate to \(d=(32\ell+4)/25\). Clearing denominators gives a polynomial of degree at most \(2i+1\). For each of the ten rows Lean checks positivity of the forward differences of orders \(0\) through \(2i+1\) at the starting value by integer reduction, 88 checks in all. Higher differences vanish, so the forward difference expansion gives positivity at every larger integer.

To sum over deletions, average the rank densities and bound the mean of \(b\) using the two layers above. Katona’s intersection shadow inequality, applied to the legal \(d\)-sets in \(D'\), bounds the averaged density differences in \(\phi\) from below. Together with ratio estimates for the threshold families, this gives a sum of surpluses strictly greater than \(d(d-1)/q\) over these deletions. Each single tail has at most \(d-1\) possible predecessors. Summing therefore gives total surplus at least \(d|D|/q\), strictly so if \(D\) is nonempty. Multiplying by \(q/d\) in the missing-set count gives \(M\ge2|S|+|D|\), as required.

## Equality and attainment

Equality forces \(D\) empty, the base count exact and every single-tail surplus zero. If \(S\) is empty, all members avoid the first pair and size forces the whole layer. Otherwise each active section attains the local bound. Local equality gives either all \(\ell\)-sets through one initial point, possible only when \(d-\ell=1\), or all \(\ell\)-sets meeting an initial triple in at least two points, possible only at a tie.

In the one-point case for \(x\in S\), remove that point from the tail and partition the rest into three blocks of size \(d-1\), each meeting \(x\) in at most one point. Adjoining the point to each block gives a forbidden set, since otherwise two legal sets could cover \(Q\). Thus none of the blocks can be in \(S\), contradicting the partition condition applied to the first forbidden set.

In the triangle case exchanges force the same initial triple \(W\) of the tail for every \(x\in S\). Count forbidden \(d\)-sets meeting \(W\) in two or three points by counting outside traces disjoint from at least one member of \(S\). The tie identity and \(M\le2|S|\) force equality in the disjoint-pair density bound. Thus \(S\) contains every \((d-1)\)-set outside \(W\) in the tail. Together with the first two points this gives a five-set met at most once by every complementary member, and the comparison must be a tie. Equal cardinality gives the full model.

To undo a shift, examine exchanged pairs with exactly one set in the shifted model. Opposite choices on compatible pairs would allow three members to cover at least \(n-1\) points. A third pair links neighboring choices, and single exchanges connect the layer of outside sets. Thus all choices agree, preserving the model up to swapping the two labels. Induction reverses all shifts.

Complementing gives precisely the two families stated in the README. A pair star shares its pair and has the required size by choosing its remaining points. In the five-point model each member misses at most one of the five, so three members share at least two. Counting choices that take exactly four or all five gives the left side of the comparison, with no all-five term at rank four. At a tie this also attains the bound.
