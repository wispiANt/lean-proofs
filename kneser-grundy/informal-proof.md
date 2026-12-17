# Grundy domination of Kneser graphs

For r ≥ 2 and n ≥ 3r we prove that the greatest legal length and the ordinary Grundy domination number are both C(n−1,r−1).

Write S = C(n−1,r−1) and M = C(2r,r). Fix a point x. Each member of the star through x witnesses itself in any enumeration, since earlier members intersect it and are distinct. For an outside vertex choose r−1 points outside it and x, then adjoin x. This is a disjoint star member. In any simple graph a maximum legal sequence dominates, since an uncovered vertex could witness itself at the next step.

For each play Aᵢ select a newly covered Bᵢ. At equal indices the sets coincide or are disjoint. For i < j, Aᵢ and Bⱼ are distinct and intersect. Both lists are injective.

## Prime powers

Suppose pᵃ ≥ r divides d = n−2r with p prime. Over the field of p elements index the coordinates by the (r−1)-sets off x. A star member has its own unit vector after deleting x. For an outside set use the indicator of coordinates disjoint from it. Dot products involving a star member have the required support of equality or disjointness.

Two outside sets meeting in i points have dot product C(d−1+i,r−1) modulo p, by counting coordinates outside their union. For 0 < i ≤ r this equals C(i−1,r−1), because Lucas's theorem lets us discard a multiple of pᵃ in the top index when the bottom index is smaller than pᵃ. For i = 0 Pascal's identity and C(d,j) = 0 modulo p for 1 ≤ j < pᵃ give successive values C(d−1,j) = (−1)ʲ modulo p. Thus pairing the plays against the witnesses gives a triangular matrix with nonzero diagonal. The play vectors are independent and there are only S coordinates. This proves the stated part of Bhattacharjee's Theorem 4.4.

For r = 2 use any prime divisor of d. For r = 3 a prime divisor other than 2 suffices. If 2 divides d, take a prime divisor of d/2 ≥ 2. If this divisor is also 2, use 4.

## A uniform bound for n ≥ 4r+2 and r ≥ 4

Suppose the sequence has length greater than S. Frankl's skew set-pairs theorem bounds the number of disjoint pairs by M. Hence the intersecting family F of diagonal pairs has size greater than S−M.

Put C = C(n−1−2r,r−1). Then C ≥ C(2r+1,r−1) > M, since the latter binomial divided by M is r(2r+1)/((r+1)(r+2)) > 1. If every point misses at least one member of F, the diversity bound at u = r gives |F| ≤ S+1−C(n−r−1,r−1) ≤ S−M. Thus some x belongs to every member of F.

There must be indices i ≤ j with both Aᵢ and Bⱼ outside the star through x. Otherwise take the plays up to but excluding the first outside play, and the witnesses from then on. All are in the star and distinct, contradicting the length. This argument also covers the case with no outside play.

At least C members of the star avoid Aᵢ ∪ Bⱼ. None can occur on a diagonal. A diagonal before j meets Bⱼ. A diagonal at or after j meets Aᵢ if its index exceeds i, and at i the outside play cannot be in the star. Consequently |F| ≤ S−C, a contradiction.

## A cut through a putative longer sequence

It remains to consider r ≥ 4 and 3r ≤ n ≤ 4r+1. Assume again that m > S and take the diagonal family F as above. For an integer 3 ≤ u ≤ r write D = C(n−u−1,n−r−1). Whenever M + D ≤ C(n−u−1,r−1), the Kupavskii–Zakharov diversity theorem gives a point x missed by d < D diagonals. Indeed, otherwise |F| ≤ S + D − C(n−u−1,r−1) ≤ S−M.

Count outside plays in a prefix and outside witnesses in the complementary suffix. As the cut moves right the first count increases and the second decreases, each by at most one per step. They meet at k, or pass each other by a step affecting both. In the latter case include the transition index on both sides. Let δ be 1 for this doubled index and 0 otherwise. Both endpoints at a doubled index are outside. The two sides now have k outside sets each, with 2k ≤ M+d+δ since each contributing index is disjoint or an outside diagonal.

Delete x from the ground set, leaving N = n−1 points. Write L and R for the outside sets on the two sides. The remaining m+δ−2k endpoints are distinct star members by the strict cross condition. Every (n−r)-set containing some member of L and some member of R excludes one further star member, its complement in [n]. Indeed a kept play must meet the indicated later witness, and a kept witness must meet the indicated earlier play. Hence the number H of these common upper sets satisfies

    H + δ < 2k.

In particular k ≥ 2. For k = 1 the two sets have at least one completion. When δ = 0 they intersect, leaving at least r points off x outside their union and at least r completions. An ordinary cut with unequal counts a,b likewise requires H < a+b.

## Counting common upper sets

Order the N points, allowing a restriction of L to the first t. Shift L to the left and R to the right simultaneously for each pair of points. A set moves only if its replacement is absent. Upper sets after a shift lie in the corresponding shift of the upper family, by swapping back a new witness. On each two-element swap orbit opposite shifts can only decrease the intersection of the two upper families. The sum of the left labels and reflected right labels decreases at each nontrivial step. This terminates and preserves the restriction to t.

For a left-shifted family on t points, every prefix of s points contains at least as many members as it does for the initial lex segment of the same cardinality. Here is the shadow argument. Reverse the labels and split each missing set into a high part (the original prefix) and a low part. If the shifted family has more missing high-only sets, let T be the first high-only r-set in colex present in the lex segment. For each fixed nonempty low part of size b, the high parts missing from the lex segment precede T in colex. Each extends to an r-set at most T by filling from T, reserving the largest differing point when necessary. Thus they lie in the b-fold shadow of the closed segment through T. This segment has at most as many members as the missing high-only sets of the shifted family. Kruskal–Katona bounds its shadow by theirs, and the shift property puts this latter shadow in the corresponding missing fiber. Summing contradicts equal total sizes, since the empty low part gives strict inequality.

Reflect the right family and apply the prefix comparison on both sides. Let h(t,r,a,i) count members of the first a lex sets with one-based maximum i. For a separated pair with left maximum i and reflected right maximum j, choose n−3r points in the gap. The first and last r points of the result recover the pair, so no completion is counted twice. The weight is nonincreasing in each maximum. Summation by parts thus gives the lower bound

    H ≥ Σ_{i+j ≤ 3r−1} h(t,r,a,i) h(N,r,b,j) C(N−i−j,n−3r).

For t = N call the sum B(n,r,a,b). The histogram recursion first takes the block containing the first point, then continues on the remaining alphabet. Each entry is nondecreasing in the segment size.

## The finite strip

For 4 ≤ r < 64 there are 2,130 parameter pairs. In 2,121 cases the certificates give u as above and prove B(n,r,k,k) ≥ 2k for 2 ≤ k and 2k ≤ M+D. This contradicts the cut inequality. Seven cases use the prime-power proof, namely (12,4), (13,4), (15,5), (19,6), (21,7), (24,8) and (27,9).

For a k interval [a,b] the checker proves a bound of 2b at a. For an n interval [l,m] use histogram counts at m and binomial weights at l. Enlarging the alphabet can only move a fixed set later in lex order, and the weight increases by binomial symmetry. Use the parameter min(r,n−l+u) for a starting parameter u at l. For ranks through 30 the checker sums the triangle. For larger ranks it bounds a rectangle by the product of two prefix counts and the smallest weight there. Full blocks are evaluated by binomial coefficients. Lean verifies all interval coverage and inequalities.

For (16,5) take u = 4, so d ≤ 10 and k ≤ 131. Balanced counts suffice except at k = 64,65,66. Walk the ordinary cut backwards from counts (k,k) or (k−1,k) until a = 60 or b = 67. In the first case B ≥ B(16,5,60,60) = 126 if b ≤ 66. In the second B ≥ B(16,5,60,67) = 146. Both contradict H < a+b.

## The projection for (18,6)

Here M = 924 and u = 4 gives d ≤ 77. Thirteen outside diagonals would give thirteen complements of size eleven on the seventeen points. The initial colex segment includes all eleven-subsets of twelve points and the first ten points with the thirteenth. By Kruskal–Katona at least C(12,5)+C(10,4) = 1002 five-sets occur in the sixfold shadow. Adjoining x gives star members absent from F, yet at most 924+77−1 = 1000 are absent. Thus d ≤ 12 and k ≤ 468.

The ordinary balanced estimate works through ten. At eleven and twelve walk backwards to a = 9 or b = 13. The bounds at (9,11) and (9,13) are 21 and 26, sufficient as before. For 13 ≤ k ≤ 468 the projected estimate uses t = 12, a = k−6 and b = k. Kernel calculations and monotonicity give at least 2k throughout.

To justify this projection, at most thirteen outside diagonal occurrences lie on the two sides combined, counting the possible shared index twice. On one side discard at most six to retain only disjoint pairs. Make this the left side, interchanging plays and witnesses and reversing time if needed.

Represent the seventeen points by coordinate vectors over the rationals and the six-sets by basis wedges. Apply a Vandermonde transformation on the left and its inverse transpose on the right, preserving the induced pairing in every exterior degree. Truncating the left moment vectors to twelve coordinates is injective on the transformed six-wedge span. Indeed, wedge against the six moment vectors of each original partner and take determinants, assigning all eighteen labels distinct rational parameters, including x. The diagonal determinants are nonzero by disjointness and Vandermonde, and strict forward intersection makes the entries above the diagonal zero.

Take leading positions in colex on the left and the opposite order on the right. Their numbers equal the span dimensions by elimination. Truncation kills every wedge using a later coordinate, so all left pivots lie within twelve points. Each pivot extends to any containing twelve-set by wedging with the added coordinates. Surviving terms retain their order and the resulting vectors belong to the transformed upper spans. Common lifted positions give a triangular pairing with nonzero diagonal. In the original coordinates this pairing factors through the common upper sets, hence its rank is at most H. The two pivot families therefore have at most H common upper sets. Applying the restricted lex bound proves the projected estimate.

## The uniform strip for r ≥ 64

Take u = min(r,n−2r−2). Then D ≤ C(2r+1,2) ≤ M/2 and C(n−u−1,r−1) ≥ C(2r+1,r−1) ≥ 3M/2 by binomial ratios. Thus the budget holds and k ≤ M.

For k ≤ C(n−r+1,2), remove the first r−2 forced points, leaving pairs on q = n−r+1 points. The lex row recurrence gives at least x = min(k,t+1) pairs inside the first t+2 points, and the actual count y also satisfies y q(q−1) ≥ k(t+2)(t+1).

* At n = 3r take t = ⌊(r−1)/2⌋. The square contributes at least y² with y ≥ min(k,32) and y ≥ k/16. Use the first bound through 512 and the second thereafter.
* At n > 3r take t = ⌊(r−16)/2⌋. Each entry has weight at least 16. Now y ≥ min(k,24) and y ≥ k/81. Switch at 1024.

Both give at least 2k. Otherwise let j ≥ 2 be least with k ≤ C(N−r+j,j). We have 3 ≤ j ≤ r−12 since C(3r−13,r−12) ≥ M. The preceding block of size C(N−r+j−1,j−1) is full. Removing its first r−j+1 fixed entries and twice applying the negative binomial convolution gives

    B(n,r,k,k) ≥ C(N−2(r−j+1),r−1) ≥ 2 C(N−r+j,j).

For the second inequality the ratio increases with N, so set n = 3r. The ratio becomes C(r+2j−3,r−1) / C(2r+j−1,j). Its successive difference has the sign of

    D(j) = −4rj² + (r²+5r−4)j + (r−1)(r−2).

Since (j+1)D(j) > jD(j+1), the minimum occurs at an endpoint. The inequalities at 3 and r−12 and the block size comparison above hold at r = 64 by direct calculation. Growth.lean propagates them by consecutive binomial ratios, clearing positive denominators. This yields H ≥ 2k in the last range, completing the contradiction.
