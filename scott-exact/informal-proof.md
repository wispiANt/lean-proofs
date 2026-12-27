# Why the two internal counts can be bounded together

This outline follows the existence argument in Lean. For each rank the input is a weighted trace inequality. The rank coverage is recorded in [Solution](Solution.lean).

## 1. From traces to a partition when one degree is large

Fix $r\ge4$ and a positive degree fraction $\rho$. Suppose a vertex has degree greater than $\rho m$. Take the set $D$ of vertices above a smaller fixed degree cutoff $\delta m$. Since the sum of degrees is $rm$, the size of $D$ is bounded in terms of $r$ and $\delta$. Delete the edges contained in $D$. Simplicity bounds the number deleted by $2^{|D|}$, so for large $m$ at least $\rho m/2$ surviving edges still contain the chosen vertex.

The trace of a surviving edge is its intersection with $D$. Every trace has size less than $r$. Color $D$ integrally and give the remaining vertices one common probability $p$ of red. For a trace $S$, the probability of an entirely red edge is the product of its red indicators times $p^{r-|S|}$. The blue formula uses complementary indicators and $1-p$.

Group the surviving edges by trace. If $w$ is their empirical distribution and $\Gamma$ the probability that two independent draws intersect, then $\Gamma\ge(\rho/2)^2$. The two draws are with replacement. [Saving](Saving.lean) rescales the weighted inequality to give the factor $1-\Gamma/256$ in both bounds. [ExactLowInput](ExactLowInput.lean) uses the weaker $1-\Gamma/2560$ with common weights. [ExactTrace](ExactTrace.lean) converts the probabilities back to ordered intersection counts. The empty family is handled separately.

This leaves a saving linear in $m$. For the original family, first bound the fractional contribution of each deleted edge by one. [Balance](Balance.lean) then rounds with a quadratic penalty for deviations in the two loads. The cost depends on the sum of squared degrees outside $D$, at most $\delta r m^2$. [ExactHubs](ExactHubs.lean) chooses $\delta$ small enough that restoring the deleted edges and rounding fit inside the saving. Both counts are then at most $m/2^r$.

## 2. Two paths when all degrees are small

Write $D^2=\sum_i d_i^2$, $W^2=\sum_{|J|=2}d_J^2$ and $B=D^2/m$, where $d_J$ counts edges containing $J$. Here $D^2$ is degree notation independent of the vertex set in Section 1. Suppose there is no good split. After multiplication by $2^r$, the larger count exceeds $m$ by an integer of at least one for every coloring.

[Pivotal](Pivotal.lean), [Path](Path.lean) and [Counts](Counts.lean) generalize the pivotal-vertex argument of Yang and Zeng. Under a product sign law, move the coordinate means along $t+(1-t^2)a_i$ for $-1\le t\le1$, with $|a_i|\le1/4$. Integrating the pivotal inequality over the two halves gives
$$1\le \operatorname{midpoint}(a)+\operatorname{remainder}(a).$$
The midpoint uses the part invariant under exchanging the colors. The remainder integrates a sign-dependent correction.

* For independent uniform signs $x_i$, set $a_i=x_i/4$. The midpoint has mean zero. Its degree-two coefficients detect pair degrees. The moment estimates and expansion give $W^2\le1024\cdot9^r(\mathbb E|\operatorname{remainder}(a)|)^2$ under failure. [Conditional](Conditional.lean) factors the joint law into the coloring law with common mean $t$ and a product law for the signs conditional on that coloring. [ExactProof](ExactProof.lean) bounds the mean absolute remainder by $C_rB$. Thus $W^2\le K_rB^2$.
* Set all $a_i=0$. The midpoint vanishes. Subtract the linear contribution $(3-r)$ times the nonnegative area term from the correction and call the sum of the two remaining integrals $I$. The sign of $3-r$ and the area lower bound from [Linear](Linear.lean) force $B<64\cdot9^r4^r I$ by [Reduction](Reduction.lean).

[Correction](Correction.lean) cancels the constant and linear projections of the higher correction. [Shift](Shift.lean) changes one coordinate mean at a time and controls mixed differences by pair degrees. [Variance](Variance.lean), [Tail](Tail.lean) and [ExactEnvelope](ExactEnvelope.lean) control sign disagreements by moment bounds and integrate the resulting estimates. For any fixed $K_r$, [Higher](Higher.lean) gives $64\cdot9^r4^r I\le B$ when $W^2\le K_r B^2$ and $D^2\le\eta m^2$ for sufficiently small $\eta>0$.

Take $\rho=\eta/r$. If Section 1 does not apply, $D^2\le\max_i d_i\sum_i d_i\le\eta m^2$. The two inequalities for $I$ contradict each other. Lean adds one to the large-degree threshold to ensure a nonempty edge family. This choice works uniformly over finite vertex types. [Solution](Solution.lean) divides the natural-number bounds by the positive real $2^r$.

## 3. How the trace input is checked

[Weighted](Weighted.lean) allows two nonnegative trace weights. The allowed sum of their products discounts intersecting pairs by a factor $1-1/128$. A greedy random order makes provisional decisions. Comparing runs with one trace held fixed bounds the charge for a refusal and the cost of rounding a fractional decision. [Expectation](Expectation.lean) and [Main](Main.lean) sum the estimates for individual traces. [Joint](Joint.lean) selects an outcome satisfying the mean bound and derives the weighted inequality. [Tests](Tests.lean) and [SingleTest](SingleTest.lean) reduce the estimates to inequalities involving one intersection and several intersections, with separate early and late contributions.

The finite witnesses give clock parameters, mesh cells, interval bounds and subdivisions. The mesh tests bound whole cells. The row checks include the initial segment and a separate check for index zero. Thus sampling a few points on the clock would not suffice.

For price bounds proved by subdivision, [Compact](Compact.lean) reads two bits per node. A node either ends with an ordinary estimate, invokes a separately proved bound near the origin, or splits a rectangle along one of its two coordinates. Both children must pass. Their closed intervals share the cut, so induction gives a bound on the entire parent rectangle. Even a prematurely terminated tree needs a valid leaf estimate. [FastPrice](FastPrice.lean) proves that success of the integer computation implies the corresponding tree checks. The search can therefore choose the tree without having to certify its search strategy.

Some cells and even whole blocks use an entropy estimate. [BlockPrice](BlockPrice.lean) checks rational bounds on the trial count, odds and fee. A lower bound for the exponential establishes the logarithmic inequality. [MeshPrice](MeshPrice.lean) transfers the result to every point of the cell. Ranks 100–101 use this route throughout their block and need no subdivision tree.

For cells using interpolation, [PriceAtlas](PriceAtlas.lean) checks the endpoint inequalities and coverage of the interpolation bands. [BlockCertificate](BlockCertificate.lean) combines mesh, row, initial and zero-index checks into the weighted conclusion for every integer in a closed interval. At rank four [ExactLowCertificate](ExactLowCertificate.lean) uses the three-trial variant. A successful search need only produce one witness per interval. Lean verifies its inequalities and coverage with exact arithmetic, independently of the search code.

[LowerRanks](LowerRanks.lean) dispatches individual small ranks, including the separate [rank six proof](SixTable.lean) that joins 28 pieces and verifies the endpoints. [UpperRanks](UpperRanks.lean) joins 30–49, 50, 51–93 and the range from 94 onward. [FiniteRanges](FiniteRanges.lean) joins 130 closed intervals from 94 to 29,999 by checking successive endpoints. [Large](Large.lean) uses analytic estimates starting at 29,929, overlapping the finite range.
