# Counting by a central point

## The value to attain

Write $M_j(\pi)$ for the number of monotone sets of $j$ positions, and
$F_k(n)$ for the proposed minimum of $M_{k+1}$. Write $n=kq+r$ with
$0\le r<k$. The formula is

$$F_k(n)=(k-r)\binom q{k+1}+r\binom{q+1}{k+1}.$$

[Myers](https://doi.org/10.37236/1676) gives the construction on p. 2.
In [Statement](Myers/Statement.lean), group the labels $0,\ldots,n-1$
by residue modulo $k$. Order the groups one way in the position order
and the other way in the value order. Within each group keep the same
increasing order in both. Ranking the labels produces a permutation.
A decreasing subsequence uses at most one label per group. An increasing
one lies in one group. The first $r$ groups have size $q+1$ and the
others size $q$, giving equality. This exchanges the two directions of
Myers' construction. Empty groups cause no problem. For $k=1$ every
pair counts, and for $n\le k^2$ the displayed formula vanishes.

## From a curve to lines

For integers $p\ge k$, let $D=\binom pk$ and $S=\binom{p+1}{k+1}$.
The useful lower bound is

$$M_{k+1}(\pi)+k^2 S\ge nD.$$

Indeed $x\mapsto\binom x{k+1}$ has successive differences
$\binom xk$, which increase weakly. The line joining the values at $p$
and $p+1$ therefore lies below every integer value. Its intercept is
$-kS$. Summing over the $k$ groups gives the displayed bound for
$F_k(n)$, with equality when $p=\lfloor n/k\rfloor$. Thus it suffices
to establish the lines for $n\ge kp$. Conversely a proved minimum
supplies every line for every subset of a permutation, by ranking the
induced orders. See [Supporting](Myers/Supporting.lean),
[Chains](Myers/Chains.lean) and [Base](Myers/Base.lean).

## Triples and quadruples

Color a pair red for increasing values in position order and blue for
decreasing values. A monochromatic clique is exactly a monotone set.
For triples, the middle vertex determines the count as a sum of products
of left and right neighbor counts of the same color. Expanding the products
also expresses twice that count through the position ranks, value ranks
and products of the two color degrees. Both rank lists are permutations
of the same interval. Summing the pointwise estimate and separating odd
and even orders gives $F_2(n)$ plus a sum of nonnegative corrections.
[Two](Myers/Two.lean) retains these corrections for later use.

For $k=3$, [Small](Myers/Small.lean) and the small-order estimates use
the four directions of the position and value orders. At an exceptional split, the two adjacent sides
that share a singleton quadrant are bounded together. The integer checks settle the exceptional splits. This covers
$n\le36$. For a first failure at a larger order, deleting a point leaves
at least the proposed minimum. Summing those inequalities counts each
quadruple $n-4$ times and rules out $3\mid n$. Reflect values if necessary
so that at most half the distinct pairs are red.

Orient blue pairs in position order. The proof bounds the possible
numbers of minimal and maximal elements by counting paths through the
middle set. In particular, counting a blue quadruple at its middle pair
gives the product of the available predecessor and successor counts.
[Boundary](Myers/Boundary.lean) and [Triangle](Myers/Triangle.lean)
convert the resulting restriction into a relation between blue triples
and quadruples.

Now sample independently with replacement, coloring a repeated pair red.
Let $P$ denote red pair probability, $R,T$ the red and blue triple
probabilities, $A,B$ the corresponding quadruple probabilities and
$t=1/n$. Counting by the number of distinct draws recovers the contributions
of repeated vertices. Two four-point inequalities and integer rounding
give $P\ge1/3$. The reflection above and $n\ge37$ give $P\le13/25$. [Failure](Myers/Failure.lean) derives

$$
 A+B-1/27-B/8
 -t\left(6(R-1/9)+(2/9-T)/2\right)
 +t^2\left(7/10+11(P-1/3)\right)<0.
$$

Failure also implies

$$
 A+B-1/27-6t(R-1/9)+t^2\left(11(P-1/3)-4/9\right)<0.
$$

[Eight](Myers/Eight.lean) rules out these simultaneous inequalities.
For $P\le19/50$, the first four rows use a square bound and, when
needed, interpolation between $t=1/120$ and $t=1/37$. For
$19/50\le P\le21/50$, rows five and six also force the first expression
to be nonnegative. For $21/50\le P\le13/25$, rows seven and eight
force the second expression to be nonnegative.

[Sampling](Myers/Sampling.lean) gives equal draws distinct roles using
extra finite tags. The estimate controls collisions and recovers the
unrestricted average. For distinct roles the proof reduces to six-point
patterns. It checks the multiplicities in the average over all $720$
assignments and uses symmetry to reduce the patterns to $230$
representatives per row. Nonnegative quadratic forms are certified
by fraction-free integer elimination. The orbit inequalities check the residuals.
[Certify](Myers/Certify.lean) combines these bounds with the four-point
and structural estimates. [ThreeFinal](Myers/ThreeFinal.lean) discharges
all eight premises, contradicting strict negativity.

## The induction

Write $k=2s$ or $2s+1$, with $s\ge2$, and put $h=p-k$. At a vertex
let $a,b$ count the two colors of chains of $s$ predecessors and $c,d$
the corresponding chains of $k-s$ successors. The sum of $ac+bd$ counts
each desired set once at its $(s+1)$st point. The induction hypotheses
are the lines for $s$ and, in the odd case, also for $s+1$.

For $R_i=\binom{s+i}s$ and $[z]_+=\max(z,0)$, define the costs

$$
 H_e(x,y)=\sum_{i=0}^h\binom{s-1+h-i}{s-1}[R_i-x-y]_+,
$$
$$
 H_o(x,y)=\sum_{j=0}^h\binom{s-1+h-j}{s-1}
 \left[\sum_{i=0}^j[R_i-x]_+-y\right]_+.
$$

[Reduction](Myers/Reduction.lean) bounds the sum over vertices of
$H(a+b,0)+H(0,c+d)+H(a,d)+H(b,c)$ by $k^2 S$.
The key is to apply the smaller lines to subsets singled out by the
positive parts. Reversing one color realizes the two mixed directions.
The four bounds have coefficients $s^2,(k-s)^2,s(k-s),s(k-s)$.
It remains to show that the four costs together with $ac+bd$ reach
$D$ at each vertex, or to cover any deficits in the sum.

## Reducing the number of variables

Put $m_i(x)=\min(x,R_i)$, $m_{-1}(x)=0$. In the even case set
$Z(x,y)=\sum_{i=0}^h(m_i(x)-m_{i-1}(x))m_{h-i}(y)$.
In the odd case replace the difference by $m_i(x)$. Write
$U(x)=Z(x,R_h)$ and $A(x,y)=U(x)-Z(x,y)$.
[Kernel](Myers/Kernel.lean) bounds the positive parts by linear
expressions with coefficients clipped to their allowed intervals.
Choosing the three arguments $t,a-t,b-t$ cancels the successor terms
against $ac+bd$. It suffices to find a rational $0\le t\le\min(a,b)$ with

$$U(t)+A(a-t,b)+A(b-t,a)\ge U(a+b).$$

[ScalarRanges](Myers/ScalarRanges.lean) partitions the parameters.
After the initial orders, let $m=\lfloor h/2\rfloor$. For $s\ge29$,
[Dense](Myers/Dense.lean) handles $sm\ge23(s+m)$ and
[Sparse](Myers/Sparse.lean) handles $s\ge16m$. If both fail, $s\le383$
and $m$ is bounded for each such $s$. For $2\le s\le28$, a separate
cutoff leaves finitely many orders below it.

For the finite range, [RectFinite](Myers/RectFinite.lean) joins adjacent
ranges of orders. After symmetry and the outer estimates the remaining
domain is covered by rectangles. Each lattice split
includes the integer midpoint on the left and starts the right child
at the next integer. Real intervals share their midpoint.
Monotonicity, chords and tangent bounds permit a single rational test to
cover a region. The checker proves the implication for every point in
the region before the generated tests are applied.

For the unbounded orders with small $s$, [Continuum](Myers/Continuum.lean)
compares the scaled sums with continuous areas. Product estimates control
the normalization error. Even mixed terms use monotonicity up to the
boundary and continuity there. Odd terms use convex interpolation.
[LimitJoin](Myers/LimitJoin.lean) combines the small-argument and tail
bounds with two tests on the remaining domain. Root brackets are checked
by integer powers. [LimitRectSound](Myers/LimitRectSound.lean) proves
that each successful tree covers the stated domain. The two parities and
27 values of $s$ give 54 comparisons.

## Paying for exceptional vertices

For $k=4$ and $2\le h\le4$, [KFour](Myers/KFour.lean) uses four scans
to pay for negative pointwise contributions. The local checks bound the
deficits, and the triple estimates bound the total cost in each scan.

For $k=5$ and $1\le h\le12$, the available surplus depends on the
order of the vertices. [Five](Myers/Five.lean) uses local bounds on the
amount owed by each profile, then proves the total fits the four scan
budgets. The triple and quadruple results are both needed.

The search here must cover arbitrary input lengths. In a scan, record
the other coordinate as a word of distinct letters. The triple bound
applied after ranking gives a threshold inequality on every such word.
[WordGreedy](Myers/WordGreedy.lean) selects letters at successive thresholds.
The low-surplus condition and threshold inequality bound the selected
lengths. Relative ranks preserve the comparisons. The insertion search
enumerates admissible ranks. It can prune a branch when an endpoint
count exceeds its cap or when the surplus already suffices even after
allowing the maximum credit for all remaining insertions. [WordThreshold](Myers/WordThreshold.lean) proves that
a successful search implies its terminal test for every eligible
selection. [PaymentAll](Myers/PaymentAll.lean) supplies the computed
checks. Thus neither the generation of the candidate words nor an
assumption about the maximum input length is needed in the proof.

Finally [Induction](Myers/Induction.lean) takes the line at contact in
each parity and applies strong induction on $k$. Combining this lower
bound with the ranked construction gives [the exact minimum](Solution.lean).
