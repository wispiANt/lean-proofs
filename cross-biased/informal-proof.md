# Why the finite table suffices

## 1. Attainment and the lower bound

All families are finite. The pair with each row consisting of the full set alone is feasible since t ≤ n. Its positive product forces both winning masses to be positive. Every atom has positive weight. Hence each winning row contains every set compatible with the opposite row and is increasing.

In a block of size t+i+j the two omission budgets leave at least t common labels. Write H(L,p,i) for the probability of at most i omissions among L independent labels. Count by the number present, including the endpoints. H vanishes at negative budgets. A block scores H(t+i+j,p,i) H(t+i+j,q,j).

For an extra entry take L core labels and d ordered tail labels, all distinct. For tail traces X,Y require at least L−f(X) and t+f(Yᶜ) core labels respectively. Along a cube edge the increment of f is zero or one. Thus f(X)−f(Yᶜ) ≤ |X∩Y|, which compensates for any shortfall inside the core. Conditional on the traces we have the two binomial tails in the statement. The complement of the second trace has bias 1−q. Summing gives exactly `extra`. Unused labels sum out to one. Every listed entry is feasible and the table is finite since L+d ≤ n and all heights lie in [−t,L].

## 2. The case t = 1

Induct on the number of labels, separating each family into its absent and present sections. The absent section of either family is cross-intersecting with both sections of the other. First prove the bound by the curve
pq(1−x)/(pq+(1−p−q)x) for the opposite mass at mass x. Then induct on the product bound and its equality condition using this curve. The empty ground set permits only zero product.

For absent masses x ≤ p and v ≤ q use the inductive curve bounds on the present sections. Clear the positive denominators in the two mixtures. The polynomial comparison in Curve separates a square and terms nonnegative on the rectangle. If x > p, use the product estimate on the opposite section. After multiplication by x the remaining quadratic is concave on the interval from p to the present mass. The left endpoint follows from the rectangle comparison and the other uses the inductive equality condition. Interchange the rows to handle v > q. Tracking equality joins equal section stars or forces the singleton on the separated label. Thus precisely the two copies of a common star win with product pq. In particular any block attaining that product wins.

## 3. Compressing a winner

For t ≥ 2 simultaneously shift each row toward earlier labels whenever the moved set is absent. This preserves sizes within each rank and the cross condition. The sum of the label indices decreases at every effective step. Take a shifted winner. Let S consist of every label that can replace any present label whenever missing, in both rows. Shiftedness and maximality put the first t labels in S. Each core label is active, since otherwise replacing a point in a smallest member and then deleting the inactive label would give a smaller member. Order the remaining active labels as the tail. A label is active if toggling it can change membership in either row.

Write L = |S|. For a tail trace X take f(X) to be the minimum of L and the quantities |(S ∪ X) ∩ y|−t over y in B. Delete the inactive labels. For x in A and y in B, move a shared point of x to a core position missing from both sets. This removes one vacancy and reduces the intersection by one, since y retains the old point. Induction gives |x∩y| ≥ t+|S∖(x∪y)|. Adding the core positions missed by x but present in y gives |(S∪x)∩y| ≥ t+|S∖x|. Thus A can omit at most f(X) core positions. The definition also gives B's complementary threshold. The layout from §1 contains both rows, so maximality forces equality. Heights increase by at most one on insertion and cannot decrease when replacing a tail label by an earlier one.

An empty tail yields a block. For a non-block winner the first tail label must have a flat edge at an interior height, since otherwise the label could join S. If it were the only tail label, that edge would make the height constant and the label inactive. Thus there are at least two tail labels. Record its lower endpoint. Connect recorded endpoints of equal height differing in one label. Let ρ count the resulting components.

## 4. Restrictions on the heights

Lower all the recorded heights of one component by one, or raise the heights at their first-label partners by one. Equal-height flat neighbors propagate within a component. At the boundary, replacing a later label by the first tail label cannot decrease height. Together these properties preserve the cube increment rule. Both new layouts are feasible. At an extreme height a change would add sets without a loss, so recorded heights lie between 0 and L−t. For a recorded height k write l = L−t−k. Compare the products before and after each change by summing the lost and gained boundary layers. The ratios of consecutive binomial terms cancel the common slice weights. The resulting losses are at least (t−1)μₚ(A)/(L−k) and (t−1)μ_q(B)/(L−l).

At any active label the present section has strictly greater mass than the absent section in each row. Pair the present section of one row with the absent section of the other. Both pairings are feasible. Comparing their products with the winning product gives conditional inclusion at least 1−q in A and 1−p in B. Each change retains the sets containing the first tail label in the losing row. This bounds the losses above by qμₚ(A) and pμ_q(B), respectively. Since p,q < 1/2, the lower and upper bounds force k,l ≥ t−1. Consequently L ≥ 3t−2 and m = L+d ≥ 3t.

For any s labels containing S and contained in the active set, write M for the weighted sum of the number present on those labels in a row. On the core, exchange a present label with the first tail label. The boundary sets lost on distinct components have disjoint traces. Summing the exchange inequalities gives an additional t−1 for each component in both conditional means. Thus M/μ is at least sp+D in A and sq+D in B, where D = sδ+ρ(t−1) and δ = 1−p−q.

For D > 2 take E = sδ+t−1, a = ⌊sp+E/2+1⌋ and b = s+t−a. The cutoffs a,b form a feasible block. At least one cutoff row has mass no greater than the corresponding winning mass. For that bias z and cutoff k, the cutoff row maximizes M−kμ by taking exactly the nonnegative summands. With r = D/2−1 the binomial recurrence and a telescoping potential containing a square give the following bound on this row.

    (k−sz+z+(8r+1)/3)(M−kμ) ≤ (z(s−k)+4r²/3)μ.

Since sz ≤ k ≤ sz+D/2+1, comparison with the winning mean gives 7sD(D−2) ≤ 3(s−D)². For D ≤ 2 this holds directly. Using s ≥ L ≥ 4 and D ≤ s, the cutoff argument gives both 7(D−1)² < 3s and

    sδ + ρ(t−1) ≤ 3s / (√(21s+7) − 4).

Using 7(D−1)² < 3s with s = m and ρ ≥ 1 gives m < 3/(7δ²) and t < 2+3/(28δ). These are the remaining tests of Allowed and exclude the large-t range.

## 5. The two bias ranges

Either bias condition gives δ ≥ 1/10. The preceding bounds and the integer cutoff test force t = 2 and m ≤ 42. Put k = ⌊m/2⌋. Apply the mean bounds on 2k labels and majorize the excess above k or k+1 by its positive part under the binomial law. Compare with the six-label block requiring four labels in each row.

When p ≤ 2/5, the two estimates give strict factors (20/3)(1−2p) and 3/(20(1−2p)) relative to the two six-label masses. Their product is one. Swap rows for small q. When both biases exceed 2/5 and their sum is at most 7/8, each is at most 19/40. The sharper size cutoff gives k ≤ 15. For bias z the comparison uses h(z) = c(16z−7) with c equal to 5, 7, 9 or 12 for k equal to 3, 4, 5 or larger. The factors involving (32+h)/(32−h) have product at most one since h(p)+h(q) ≤ 0. The two cross factors involving 1+k(1−2z) cancel. In both cases the winning product would be strictly below the six-label product.

Poly parametrizes the intervals with linear factors and clears denominators. A strict constant coefficient and weak coefficient inequalities prove the comparisons. Lean checks every integer k from 3 through 21 for the first two comparisons and through 15 for the last. Eval proves the Horner evaluation agrees with the binomial expressions for every real bias in the intervals.

## 6. All ties and support

Each shifted winner is now a listed block or layout. Together with §1 this proves both bounds. Start from all entries at the greatest value, with arbitrary allowable placements. To undo a shift from v to u, require u < v and both rows already stable for this shift. A vertex in a row is a base S avoiding both labels with S+u present and S+v absent. Flip selected vertices by moving their u copy to v. Between opposite rows join vertices whose bases meet in t−1 points. Only such pairs could lose a required common point, and they do so exactly when one endpoint flips. Hence the choices must agree along every edge. This test is sufficient, and reversing any actual shift satisfies it. Finite chains, including length zero, give exactly the winners. For a block and t ≥ 2 the boundary choices are linked by common neighbors between the two ranks. Reversing a shift therefore preserves block form up to relabeling.

Finally shifts preserve both the masses and the whole-ground-set first moments. Inactive coordinates contribute zero to the centered moments. If the unshifted winner has N active labels, the single-coordinate bounds transport an excess of at least Nδ to the shifted non-block on m labels. The shifted bound already applies to E = mδ+ρ(t−1) ≥ mδ+1. If Nδ ≤ E it bounds Nδ as well. Otherwise the transported inequalities permit the same cutoff with D = Nδ because D > E ≥ mδ+t−1. Splitting the integer cases m ≤ 10 and m ≥ 11, with δ < 1/8, gives N < 1/(2δ²). This last bound applies even after all inverse shifts.

## 7. Why blocks alone fail

**The construction.** Write C = t−1 and take m ≥ C of the same parity as C. Set h = (m+C)/2. Use m core labels and two more labels. Both rows accept above h core points and reject below h. At h, require at least one more label in A and both in B. For t = 2 this takes the two tests of Bulgakov, Kozachinskiy and Vyalyi (arXiv:2102.10277v1, pp. 5–6) with m = 2k+1 and drops the fixed ranks. Two boundary sets meet in at least 2h−m = C core labels and at least one extra label. Otherwise the core alone supplies t.

**Exact comparison.** Take m = 21, t = 2, p = 14/29 and q = 4999999/10000000. For a bias a/b multiply each row mass by b²³. The weight of a set of size k becomes the integer aᵏ(b−a)²³⁻ᵏ. Group the sets by the two counts, choosing core and extra points independently. For a block of length L use its binomial sum and multiply by b^(23−L) to account for the free labels. The common positive denominator cancels. The kernel checks strict inequality for i from 0 through 21 and j from 0 through 21−i. These 253 ordered budget pairs cover every length L = 2+i+j ≤ 23. The finite maxima exist by §1, so the best block falls strictly below the optimum.

**A benchmark for fixed t ≥ 2.** Now take p = 1/2−(2C+1)/(4m) and q = 1/2−(2C−1)/(4m). Eventually both are strictly between zero and one half. Write T(x,k) for the probability of at least k successes among m labels at bias x, and b(x) for the probability of exactly h. The benchmark B = T(p,h)T(q,h+1) is a block since the thresholds sum to m+t. Its modification has score

    W = (T(p,h)−R)(T(q,h+1)+A),    R = b(p)(1−p)²,    A = b(q)q².

Let c = √(2/π). Wallis bounds the fair central atom for both parities. Comparing neighboring atoms and bounding the tilt from half gives √m b(x) → c and m(b(x)−b₀) → 0, where b₀ is the fair atom at ⌊m/2⌋, for x = p,q. Differentiating the binomial sum telescopes to one boundary term. The mean value theorem between p and q gives √m (T(q,h)−T(p,h)) → c/2. Thus m(A−R) → 0 and √m R, √m A → c/4. Expanding,

    W−B = T(p,h)(A−R) + R(b(q)−(T(q,h)−T(p,h))−A).

Multiplication by m gives the limit (c/4)(c−c/2−c/4) = 1/(8π).

**Optimizing over every block length.** For fixed biases put u = max(p,q). Weight each binomial sum by powers of (1−u)/u. Since the two thresholds sum to L+t, their tail product is at most (4u(1−u))^L. It decays to zero, so a positive best value is attained at a finite length. Choose maximizing lengths L and thresholds r,s for each m. Their products P are at least B.

Suppose the asserted eventual comparison or error bound fails arbitrarily far out. Take an ultrafilter concentrating on those failures and tending to infinity. B tends to 1/4. Bounded L would allow a constant choice of L,r,s along the ultrafilter, whose fair product is strictly below 1/4 by balancing and t ≥ 2. Hence L tends to infinity. Write z = √(L/m). An unbounded z is also impossible. For any fixed D ≥ 1 and sufficiently large z, raise both biases to 1/2−D/√(Lm). Balancing at this common bias and estimating the median tail by its derivative gives √m(P−1/4) ≤ −Dc/4, contradicting the finite first-order benchmark limit for large D. Thus z has a finite limit along the ultrafilter.

Comparing adjacent tails by pairing their binomial terms allows the thresholds to move toward each other without decreasing the product until their difference is bounded. The bound uses bounded L/m. Select a fixed integer difference d = r−s along the ultrafilter. For bounded |2k−L| and L(1−2x), reflection at half, central atom ratios and the mean value theorem give, for the length-L tail,

    √L (T_L(x,k)−1/2) = −c((2k−L−1)/2 + L(1/2−x)) + O(1/L).

With a = cC/2, multiplying the expansions gives

    L(P−1/4) + √L a(1+z²) = a²(1+z²)² − c²(d+z²/2)²/4 + o(1).

The benchmark has z = 1 and d = −1. Comparing first-order terms on the √L scale gives 1+z² ≤ 2z in the limit, forcing z → 1. At second order the length penalty √L a(1−z)² is nonnegative and every integer d satisfies (d+1/2)² ≥ 1/4, attained by −1. Consequently 0 ≤ L(P−B) → 0 and m(P−B) → 0. Subtracting from the benchmark gap gives m(W−P) → 1/(8π). Its positivity and the prescribed error tolerance contradict the chosen failures. Since the unrestricted maximum dominates every fitting block, Theorem 1 must select an extra entry in these instances.
