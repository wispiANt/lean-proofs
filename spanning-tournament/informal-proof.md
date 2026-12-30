# Choosing a tournament that survives every small vertex deletion

## 1. What has to survive

Let D be a loopless semicomplete digraph with n ≥ 2k+1, k ≥ 1. Assume D remains strongly connected after deletion of any fewer than 2k−1 vertices. Keep each arc whose reverse is unavailable. On each remaining pair, called a digon, choose one of its two arcs. The task is to make these choices simultaneously so that fewer than k deleted vertices can never destroy strong connectivity.

In a tournament T an obstruction consists of disjoint nonempty sets X and Y with every arc between them pointing from X into Y and

    |X| + |Y| + k > n.

The remaining vertices form the separator S. Deleting S leaves no path from Y to X. Conversely, after a failed deletion take the vertices reachable from an unsuccessful starting point as Y and the other survivors as X. This proves the cut criterion in [Cuts](Spanning/Cuts.lean). The list implementation stores each vertex at most once. The [Bad predicate](Spanning/Blocks.lean) can omit explicit disjointness because a shared vertex would require a loop.

Write d = n−2k. The following partition describes the proof in [Spanning.lean](Spanning.lean). Some auxiliary results cover overlapping ranges.

| Range | Construction |
|---|---|
| k ≤ 17 | Degree minimization, small-side repairs and insertion |
| k ≥ 18, 5k ≤ 2n, n ≤ 3k | Degree bound followed by cut elimination |
| k ≥ 18, n > 3k | Two separate balanced orientation problems followed by cut elimination |
| k ≥ 18, 2n < 5k, d ≤ 8 | Insert a pair at a time |
| 19 ≤ k ≤ 25, 9 ≤ d < k/2 | Insert pairs with individual degree requirements |
| k ≥ 26, 9 ≤ d < k/2 | One balanced orientation satisfying both directions |

At k = 18 an integer d below k/2 is already at most eight. The two last rows exhaust the remaining orders.

**Sharpness (background, outside the Lean theorem).** In a k-strong tournament each vertex has at least k successors and k predecessors. Otherwise deleting the smaller neighborhood isolates the vertex in one direction while at least one other vertex survives. These two neighborhoods are disjoint, so n ≥ 2k+1. The complete bidirected digraph on 2k vertices is (2k−1)-strong and cannot contain such a tournament.

For k ≥ 2 take the construction of Bang-Jensen and Jordán in [Bang-Jensen and Havet, p. 45](https://doi.org/10.1007/978-3-319-71840-8_2). Use two complete bidirected blocks U and W of size 2k−2. Direct a perfect matching from U to W and every other cross pair from W to U. Add any nonempty tournament C with all arcs from W to C and from C to U. Fewer than 2k−2 deletions leave a matching edge and a vertex in each block. If C survives, it gives a return path. Otherwise there is still a reverse cross arc, since the two blocks have at least 2k−1 survivors in total. Thus the digraph is (2k−2)-strong. Yet in any spanning tournament some vertex of U has at most k−2 internal wins by averaging, and only one external win. For k = 1, a transitive triangle fails as soon as the input need no longer be strong.

## 2. Degree control and the order of repairs

Among all choices minimize the sum of the squared indegrees. Call a chosen arc flexible when the other orientation is also allowed. If a flexible directed path runs from u to v, reverse a simple such path. Only u and v change indegree, by +1 and −1 respectively. Minimality gives

    indeg(v) ≤ indeg(u) + 1.

The same tournament minimizes the outdegree objective since the two degrees at each vertex sum to n−1 and the total is fixed. In particular, the reasoning applies after reversing all arcs.

A set reachable by flexible paths contains all the heads of flexible arcs leaving its vertices. Consequently it keeps every host arc entering from outside. If the starting indegree is below k, the path bound puts every reachable vertex at degree at most k. For a set of size r the sum of its internal indegrees is r(r−1)/2. Each host vertex has at least 2k−1 predecessors, since deleting fewer would isolate it. For r < 2k the internal sum plus the required external entries contradicts the upper bound with a deficient start. At r = 2k use the external entries guaranteed by connectivity, and above 2k the internal sum alone suffices. [Low](Spanning/Low.lean) and [Semidegree](Spanning/Semidegree.lean) give both minimum degrees at least k.

A minimum side in a bad cut therefore contains at least three vertices. More generally if both degrees are at least k+l, summing indegrees over X and using |S| ≤ k−1 gives

    (k+l)|X| ≤ |X|(|X|−1)/2 + (k−1)|X|,

so each side has at least 2l+3 vertices. [MiddleDegree](Spanning/MiddleDegree.lean) strengthens the reachability count to give the degree hypothesis for 4l+1 ≤ k and 2(k+l)+1 ≤ n ≤ 4k−4l−1. In the middle range use l = ⌊(k−1)/4⌋.

For the next operation, suppose every bad side has size at least a and |X| = a ≤ |Y| = b. A nonempty subset L of X has at least min(b,k−a+|L|) vertices y in Y with an available arc y → x for some x in L. Otherwise deleting the complement of L and the unreachable part of Y would contradict the host cut criterion. This is [available](Spanning/SelectEdge.lean).

Let p count wins of x inside X and q losses of y inside Y. When 2a ≥ k+2 and 2n ≥ 5k, the internal score sums and the preceding reachability bound give an available reversal with

    k < b+p,    k < a+q,    and either k ≤ 2q+1 or b ≤ a+q.

For example, a group of vertices winning at most g times has at most 2g+1 members. Equality uses up all of their wins inside that group. On the minimum side a proper equality group would leave a smaller bad side. Apply this observation to g = max(0,k−b), then choose a vertex losing at least the average within the reached heads.

The reversal destroys this cut. In a new bad cut U → V it must be y in U and x in V. Set A = X ∩ U and B = Y ∩ V. Counting survivors gives a+q ≤ |A|+k, b+p ≤ |B|+k and |B|+q+1 ≤ b. Every vertex of A beats Y ∪ V. Since 0 < |A| < a, minimality gives

    |A| + b + |V| + k ≤ n + |B|.

If |B| < a there is a dual inequality. Adding them contradicts the two bad-cut size inequalities. When |B| ≥ a the extra score condition rules out a new cut of minimum size at most a. See [SafeFlip](Spanning/SafeFlip.lean). [Priority](Spanning/Priority.lean) eliminates the finite list of ordered obstructions of each size, retaining all earlier exclusions. The degree objective need no longer be minimal. This proves the middle case by [Descent](Spanning/Descent.lean).

## 3. Small connectivity parameters

At one, remove one direction of a digon while preserving strong connectivity. If both directions were indispensable, each would be the unique exit of a cut. Their union and intersection have no exit, so the union is universal and the intersection empty. A third vertex then violates semicompleteness with an endpoint. Iteration gives [One](Spanning/One.lean). At two the degree bound, a cut refined to have internal wins and the degree difference across flexible arcs force two distinct available exit heads to beat each other. See [Gap](Spanning/Gap.lean) and [Two](Spanning/Two.lean).

For three choose a secondary minimum of failed reachability tests among degree minimizers. A cross matching gives three disjoint reversible pairs. The tight case forces a cyclic configuration with one internal win at the chosen tail and one internal loss at its head. Reversing the edge preserves the degree objective. Each previously successful route that used the old edge can be rerouted through an internal neighbor. When both such neighbors are deleted, the remaining bridge through the separator supplies a route. [LastPath](Spanning/LastPath.lean) proves the replacement even in this last case. The reversal restores a failed test, contradicting the secondary minimum.

At four and order nine, regularity forces any obstruction into three directed triangles with cyclic orientation between blocks. One can choose a vertex per block so the crossing triangle is reversible. After relabeling, reversing that triangle gives the fixed tournament in [NineModel](Spanning/NineModel.lean). For every missing directed arc the model contains four paths with disjoint interiors, so three deletions cannot block them all. At larger orders use four reachable heads, one losing at least twice internally. In the tight case a fourth head and a separator vertex supply the last replacement path. Induction on the number of deletions justifies using connectivity after a smaller deletion in [LastBridge](Spanning/LastBridge.lean).

The subsequent cases refine the same two operations. For a chosen reversible x → y, every internal win of x and every internal loss of y supplies a two-edge replacement. These intermediate vertices are distinct. If their number reaches k, the reversal preserves all earlier successful reachability tests. When the number falls just short, the matching, the separator and the degrees of other heads constrain the remaining paths. A cycle reversal preserves every degree. Where the proof uses the cut priority instead, it checks new cuts by intersections before changing the orientation.

| Parameters | Where the smaller sides are settled |
|---|---|
| 5–6 | [Five](Spanning/Five.lean) and [Six](Spanning/Six.lean) use the spare-head and tight-path arguments. [TightRepair](Spanning/TightRepair.lean) supplies the last route when the simple paths are exhausted. |
| 7–9 | [Seven](Spanning/Seven.lean), [Eight](Spanning/Eight.lean) and [NineStrong](Spanning/NineStrong.lean) count the flexible closure, its entry heads and the separator. [Order22](Spanning/Order22.lean) handles the near-regular exception. [OddCentre](Spanning/OddCentre.lean) allows two reversals. |
| 10–12 | [Ten](Spanning/Ten.lean) eliminates triangles using saturation. [Twelve](Spanning/Twelve.lean) uses a neutral flip or a triangle on uniform sides, charging forced wins at the separator against their tails. |
| 13–14 | [Fourteen](Spanning/Fourteen.lean) uses the four-cycle repair and separates six-vertex sides with a vertex of indegree k from the case of higher minimum degree. [SixUpperArithmetic](Spanning/SixUpperArithmetic.lean) checks the remaining integer inequalities. |
| 15–17 | [Sixteen](Spanning/Sixteen.lean) counts the qualifying heads and the vertices unsuitable for a replacement path. [SevenAudit](Spanning/SevenAudit.lean) checks the resulting inequalities. [Seventeen](Spanning/Seventeen.lean) handles the last eight-vertex side via [EightSideFinish](Spanning/EightSideFinish.lean). |

The small numeric checks range over bounds proved from the actual cuts. They never enumerate only a sample of digraphs. The proofs that translate the bounds back to arbitrary vertex lists are part of the same Lean modules.

## 4. Inserting two vertices

Removing x and y decreases the guaranteed host connectivity by at most two. The remaining graph therefore meets the hypothesis at k−1 and has the same d. For an available x → y, place a core vertex z on either x → z → y or y → z → x whenever possible. A conflict occurs when forced arcs make z lose to both endpoints or beat both. Each vertex has at most d forced neighbors in each direction. For fixed x, counting shared forced neighbors over the n−1 partners gives at most

    (d−1) × (number of forced arcs incident with x)

conflicts in total, counted with multiplicity. Thus one can select a partner with at most the integer average. In the earliest cases the equality obstruction to finding a conflict-free pair forces 39 forced arcs at order 13. Counting the unique common witnesses on those arcs gives an odd total, whereas each transitive triangle contributes twice. See [Conflict](Spanning/Conflict.lean) and [Parity](Spanning/Parity.lean).

Use the mandatory choices first, then fill to the required number of paths in each direction. With both endpoints alive, an intact path from y to x closes a cycle and every surviving ordinary vertex joins its strong component. If an endpoint was deleted, at most k−2 other deletions hit the core. The core is strong and any surviving endpoint attaches in both directions. This argument underlies [FiveSmall](Spanning/FiveSmall.lean), [SixOrders](Spanning/SixOrders.lean) and [PairMore](Spanning/PairMore.lean). The latter two carry extra degree requirements at conflicts.

For 19 ≤ k ≤ 25 and 9 ≤ d < k/2 prescribe minimum indegree and outdegree k+M(v). Start with M identically zero. Choose an endpoint of maximum prescription r. The two alternating path families in [ShortChoice](Spanning/ShortChoice.lean) have at least k+e+1 and k+e+2 members, where e = max(0,r−2). The direct endpoint arc supplies the extra neighbor on the first side. The maximum possible number c of conflicts obeys

    c ≤ floor((2d − 2·[r>0])(d−1)/(2k+d−1)).

Indeed a marked vertex previously lost at least two forced incidences when its two endpoints were removed. [ShortLimits](Spanning/ShortLimits.lean) checks 2e+c+5 ≤ d and d+e+c+4 ≤ k. The first inequality gives space for the paths even after excluding the conflicts. The second bounds the forbidden choices, at most 2d in either direction.

Increase the core requirement by one at each conflict to compensate for the reduction from k to k−1. Among three conflicts at least one new prescription must reach two. If all were unmarked give one of them an additional unit. Four conflicts can occur only when all prescriptions vanish, and then all four receive two. If both endpoints survive and some conflicting vertices fail to attach, a nonempty set of them has all its remaining predecessors inside that set, or dually all its successors there. Each needs at least one such neighbor and a vertex of prescription two needs at least two. For sizes one and two this already exceeds the internal arc count. For size three the requirement is at least four, and for size four at least eight. This proves [ShortExtension](Spanning/ShortExtension.lean).

For clarity, [ShortLedger](Spanning/ShortLedger.lean) records an upper bound A(l) on the sum of any at most l prescriptions, constant from l = 5, and a further bound W on the total if all prescriptions are at most one. Once a maximum r is removed, the sum on l remaining vertices is at most the minimum of lr and A(l+1)−r, also at most W−1 when r = 1. An ordinary increment adds at most min(l,c). When the triple gets an extra unit, j marked positions in the chosen set had old value zero. Charge j+1 and use the preceding bound on l−j positions. Four conflicts cost at most twice min(l,4). In a set whose new prescriptions are all at most one, the increase is at most two. These are exactly the alternatives proved in [ShortBump](Spanning/ShortBump.lean). The kernel checks the transition inequalities for each d from nine to twelve and 2d < k ≤ 25. Lengths above ten reduce to ten because all the sum bounds have stabilized. [ShortTransfer](Spanning/ShortTransfer.lean) transports the estimates through the relabeling of the core.

At k = 2d and n = 5d the resulting maximum is at most three. The total is at most eight, except at d = 10 where ten is allowed and every three prescriptions sum to at most eight. Start with a near-regular tournament. The minimum side bound from Section 2 applies, with [a separate repair at order fifty](Spanning/ShortBaseFifty.lean). During the sweep keep internal wins on a small source Z at most |Z|−⌊(d−1)/2⌋−2, and keep the dual bound on sinks. To protect the prescribed degrees require b+p > k+M(x) and a+q > k+M(y). Sum the scores over X, bounding the qualifying tails by the cap and the others by k−b+M(x). Let g count the qualifying tails. If g = 0, taking the head list empty already gives a contradiction from the tail inequality and the prescription bounds. Thus g > 0 and at least min(b,k−a+g) heads are reachable. If none of these heads qualifies, their internal losses within the reached set sum to at most the sum of k−a+M(y) over those heads. [ShortBaseEdge](Spanning/ShortBaseEdge.lean) checks that these two bounds cannot accommodate the internal arcs, using disjointness to charge a prescription only once. The overlap inequalities preserve the caps. [ShortBase](Spanning/ShortBase.lean) thus closes the induction.

## 5. Counting choices with prescribed balance

First consider the local problem. All flexible edges have both ends in a set P. At each vertex of P there are at least 2k−2 available incoming arcs. The number of available incoming arcs plus the number of permanent incoming arcs is at least 2k. Call this sum the weight. Add an auxiliary vertex joined to every vertex of odd flexible degree. All resulting degrees are even. At a vertex of degree 2h, choose h incident ends to be incoming, consistently choosing one end of each edge. Discarding the auxiliary edges gives indegree at least k by the weight inequality.

Here and below fractions abbreviate inequalities between integer counts. [HalfPairs](Spanning/HalfPairs.lean) sums over choices of one end per pair, retaining multiplicity. Even two ends at the same vertex remain distinct. At a site with 2h ends, separate the loops. Each loop gives two choices and contributes exactly one incoming end. From the remaining incident pairs one must select exactly half the ends at the site. Pair the chosen ends with the unchosen ones. For every selection of j out of 2j positions there are equally many compatible pairings, namely j factorial. Thus a comparison true for every pairing of the surviving ends holds for the conditioned sums. [EulerContract](Spanning/EulerContract.lean) proves this by counting choices of an opposite partner, including the case j = 0.

Repeat outside a test set X of size a, leaving the internal edges of X untouched. The surviving pairs are independent binary choices before imposing balance on X. For h ≤ H, the fraction surviving a balance constraint is at least

    C(H)/4^H,     C(H) = binom(2H,H).

The central fraction decreases with H, as follows from (h+1)C(h+1) = 2(2h+1)C(h). The last vertex is automatically balanced because the total number of chosen ends is half the total incidence count. Consequently balance exists and costs at most the factor (4^H/C(H))^(a−1) in a failure bound. [EulerExpose](Spanning/EulerExpose.lean) transfers each uniform estimate to the original experiment without assuming the exterior pairings are equally likely.

## 6. A fixed source side

We test sets X contained in P with 1 ≤ a = |X| ≤ k. Both applications use this range. In particular, when L ≤ k−1 the quantity 2k−1−a−L is nonnegative.

A bad X has at most k−1 external predecessors. Singletons and pairs are impossible by the degree guarantee. Each vertex in X has at most k+a−2 predecessors in total, so h ≤ k+a−1 is necessary for failure. There are L exterior vertices that send a permanent arc to X. Unless L ≤ k−1 we are done. Group the other available exterior incidences by sender. Let u count the missing internal digons among the unordered pairs of X. Of the a(2k−2) available entries guaranteed by the hypothesis, at most a(a−1)−u are internal and at most aL come from permanent senders. At least

    a(2k−1−a−L)+u

free incidences remain. A failure allows hits in at most k−1−L of their groups. [EulerMass](Spanning/EulerMass.lean) proves this subtraction for the actual lists.

After the exterior choices, balance fixes every internal indegree. Hold all edges outside a star fixed. Each leaf then forces the direction of its star edge. A star of size r therefore saves a factor 2^r. A vertex of at least average degree supplies such a star in the internal flexible graph. This is the internal count in [EulerForestCount](Spanning/EulerForestCount.lean).

**Triples.** Summing the three indegrees gives at least 3k. Exactly three arcs are internal, so all k−1 possible senders have to beat the entire triple. In particular, an active free group must be hit uniformly. To count choices, fix a reference failure. Record the labels hit by the reference and the free labels of mixed pairs, meaning pairs with exactly one free end. A pair with two free ends has one label hit by the reference. Its bit is determined once the status of that label is known. Any still undetermined group that can be hit must occur at least twice among the mixed pairs. If w = k−1−L and there are m mixed pairs, at most w+⌊m/2⌋ label bits suffice. Pairs without free ends remain arbitrary. Writing F for the number of free ends, the square of the fraction passing the exterior test is at most 2^(2w−F). [EulerTriple](Spanning/EulerTriple.lean) proves the distinguishing-label argument. Combining F ≥ 3(2k−4−L)+u with a star of size at least min(2,3−u) gives a joint failure and balance fraction at most 2^(−⌊3(k−2)/2⌋).

**Sizes a ≥ 4.** Weight each missed group by 2^a and each hit group by one. A specified collection of misses with t incidences costs a factor at most 2^(−t). Two opposite ends of one pair cannot both miss, and otherwise t separate bits are fixed. Expand the product of the factors 1+(2^a−1)·[miss]. The expected product is bounded by the product of 1+(2^a−1)2^(−s) over group sizes s. This proof [uses no independence assumption between groups](Spanning/EulerHits.lean).

Holding the total fixed, moving a unit from a smaller positive group to a weakly larger one increases this last product until one empties or the other reaches a. Thus one may pack the incidence lower bound into full groups and a single remainder. Write b = 2k−1−a−L. With u = 0 take b full groups and a star of size a−1. With 0 < u < a take b full groups, a remainder u and a star of size at least a−u. With u ≥ a take b+1 full groups. Comparing with the minimum possible weight when at most k−1−L groups are hit yields the joint bound in [EulerLargeCount](Spanning/EulerLargeCount.lean),

    2^(2k−1−a) / 2^(a(k−a)+a−1).

This accounts for the loss of flexible internal edges even when the internal graph is empty.

## 7. Large orders

For k ≥ 18 and n > 3k put m = ⌈k/2⌉ and K = k+m−1. In a degree minimizer let P consist of the vertices reachable by flexible arcs from a vertex of indegree below K. Every vertex of P has indegree at most K, so |P| ≤ 2K+1 ≤ 3k. All available entries from outside P are retained. In the reverse tournament obtain Q in the same way. The two sets are disjoint since n−1 > 2K.

Freeze the choices outside P and consider only digons inside it. Each vertex of P still has at least 2k−1 available entries. A deficient vertex, of weight 2k−1, has no permanent entry. Vertices of weight greater than 2k can give up one unit. [EulerMenger](Spanning/EulerMenger.lean) obtains a system of disjoint transfers from donors to deficient vertices via bipartite matching. To see the cut condition, suppose fewer vertices W than the number of deficient vertices B separate these two classes in the digon graph. Let U include all of B and the components reached from surviving members of B. Every vertex there has weight at most 2k. If |U| < 2k, deleting W and the nondeficient members of U costs fewer than 2k−1 vertices. A surviving deficiency cannot receive an entry from outside U and W, because it would have to be permanent. This contradicts connectivity. For |U| ≥ 2k, sum the internal weights and external entries. Internal pairs alone contribute |U|(|U|−1). The external entries from connectivity, together with the deficit on B, exceed the remaining capacity, with the boundary case treated in [EulerCorrectionCut](Spanning/EulerCorrectionCut.lean).

Fix the transfers. An incoming fixed arc increases the weight by one and an outgoing one decreases it by one. Internal vertices of the transfer paths have zero net change. A vertex loses at most one available entry. This proves both hypotheses of Section 5.

For a = 3 through m multiply the corresponding bound in Section 6 by

    binom(3k,a) · (4^(k+a−1) / C(k+a−1))^(a−1).

This pays for the choice of the set and the balance constraints. [EulerStep](Spanning/EulerStep.lean) shows that the product is nonincreasing in k for each a, using the binomial recurrences. At k = 18 the bounds for a = 3 through 9 in thousandths are respectively 100, 650, 30, 5, 3, 5 and 30. At (k,a) = (19,10) the bound is 10 thousandths. [EulerDiagonal](Spanning/EulerDiagonal.lean) proves at least a factor of two decrease when moving from (2a−1,a) to (2a+1,a+1) for a ≥ 10. Thus the finite sum is below 843 thousandths. The integer form in [EulerSchedule](Spanning/EulerSchedule.lean) uses common denominator 1000·2^m. A positive number of balanced choices survive all the exclusions.

The local repair can raise degrees above K. [EulerRestore](Spanning/EulerRestore.lean) uses strong induction on the degree potential. It stops as soon as the cap holds. Otherwise it produces a local repair of lower potential that preserves expansion. Use the changed arcs whose heads have reached K. If an overfull vertex cannot be reached from a vertex below K, the unreached set has gained total indegree without gaining an entering arc. Along a resulting path the reversal lowers the potential. Every affected old head retains degree at least K, enough to guarantee k external predecessors for any set of at most m vertices containing it. Thus the cap can be restored.

Repeat in the other direction on Q. Each vertex outside P now has indegree at least K, and dually each outside Q has outdegree at least K. Hence no side of size at most m can be bad. [EulerSplit](Spanning/EulerSplit.lean) combines these conclusions with the cut sweep to finish.

## 8. Short orders with k ≥ 26

For 9 ≤ d < k/2 use every vertex in the same experiment. The incoming and outgoing weights at a vertex sum to 2(n−1). [ShortWeight](Spanning/ShortWeight.lean) sums the weights to show that each direction has at least d+1 surplus vertices and at least as many surplus as deficient vertices. In a bipartite graph of possible tails and heads allow any pair with no deficiency to correct. If either endpoint needs correction, require a digon and surplus in the donating directions. A cover of fewer than n vertices would leave an uncovered pair unless one uncovered class consists entirely of deficient vertices. In that case the surplus counts and host connectivity give an uncovered digon to a donor. [ShortMatching](Spanning/ShortMatching.lean) therefore gives a perfect matching. Retain the pairs that correct deficits. This simultaneously gives the two degree guarantees in both directions.

Now put m = ⌊(n−k+1)/2⌋. Replace 3k in the subset count by n and use H = ⌊(n+1)/2⌋ for the balance bound, since the auxiliary graph is simple. For a uniform estimate put

    N = ⌊(5k−1)/2⌋,   M = ⌊(N−k+1)/2⌋,   H₀ = ⌊(N+1)/2⌋.

Replacing n by N and H by H₀ only increases the bound. For every 3 ≤ a ≤ M the cost is at most 1/(2M+3). [ShortNumeric](Spanning/ShortNumeric.lean) verifies k = 26, 27, 28, 29 by exact recurrences. Increasing k by four adds ten to N, five to H₀ and three to M. [ShortBudget](Spanning/ShortBudget.lean) compares each old size with the same size and each newly admitted size with the size three less. The additional powers of two saved by Section 6 pay for the changes of all the other factors.

Reversing every edge complements the selected ends and preserves balance. The same count therefore bounds failure in the reverse direction on the very same space of choices. The sum in both directions is at most 2(m+1)/(2M+3) < 1, even charging the unused sizes. [ShortReverse](Spanning/ShortReverse.lean) gives a single tournament satisfying both requirements.

Finally, [ShortLarge](Spanning/ShortLarge.lean) rules out a bad cut X → Y. If |Y| ≤ m, reverse expansion excludes the cut. Otherwise keep Y and take the first min(m,|X|) vertices of X. This nonempty source still forms a bad cut because its size plus |Y| is at least n−k+1. That contradicts forward expansion. All branches produce a spanning tournament before the deleted set is chosen.
