# Counterexamples via groups of five

## One triple and a forced singleton

Use k+2 disjoint groups of five points. Label each group by the residues
modulo five. Choose a distinguished group and a triple in it, then take
one singleton in each remaining group. Score a singleton by its label and
a triple by the negative of the sum of its labels. This equals the sum
of the two omitted labels because all five labels sum to zero modulo five.

Require the total score to vanish. Reserve one fixed group other than
the distinguished one for the last singleton. Its label is forced by the
other scores. The triple group, triple and k free singleton labels can
all be read back from the resulting edge. Thus the construction gives
(k+2)·10·5ᵏ distinct edges of size k+4 on 5(k+2) points, even when k=0.

## Why the checksum prevents a collision

Suppose A ∪ B = A ∪ C. In each group, the disjoint differences B ∖ C
and C ∖ B lie in A. Their combined size is even since the two local
sizes are odd. Outside the triple group of A this leaves room for
zero differences. In the remaining group the sizes of B and C agree
by uniformity, and their scores agree by the checksum.

If the two selections there differ, each difference has size one,
since together they occupy at most three points. Removing the common
labels from the equal sums leaves equal exchanged labels. This contradicts
disjointness. Hence B = C. The formal proof also recovers equal parameter
choices, so taking an image after relabeling the points preserves the count.

## Adding a part

At k=4 the count is 6·10·5⁴ = 37,500. At n=4r−2 the first two factors of
P(r,n) are three and all others are four. Thus P(8,30) = 9·4⁶ = 36,864.
Adding a disjoint group of four points and taking one of them in every
extended edge multiplies both counts by four. A union collision restricts
to a collision on the old points and one on the new singletons. Both
restrictions cancel, and induction proves the first result.

## All sufficiently large orders

At k=5 there are 218,750 nine-sets on 35 points. Replace each point by
m copies and lift each edge by independently choosing one copy per point.
Projecting a union collision shows that the second and third edges project
to the same edge. If their lifts disagree at any point, the first lift
must contain two copies of that point, which is impossible. Each edge
therefore contributes m⁹ distinct lifts. Extra points may remain isolated.

For each rank r ≥ 9 and fixed integer d ≥ 0, we prove that for all
sufficiently large integers q and every n ≥ rq we can exceed (q+d)ʳ.
For r=9 take m = ⌊9q/35⌋. Then 35m ≤ n. For q ≥ 350d+1365 the inequality
35m ≥ 9q−35 gives 39m ≥ 10(q+d). Since 39⁹ < 218750·10⁹, the count
218750·m⁹ exceeds (q+d)⁹.

To pass from r to r+1, reserve q+d new points. From n ≥ (r+1)q,
at least r(q−d) points remain. Apply the induction hypothesis with
parameter q−d and margin 2d, taking q large enough for that threshold
and q>d. The family has more than (q+d)ʳ edges. Appending one of the
reserved points multiplies its size by q+d and preserves cancellation.

Finally take d=1 and q=⌊n/r⌋. Every factor of P(r,n) is at most q+1.
Once n is at least r times the threshold for q, the constructed family
strictly exceeds this product.
