# The limiting product at the critical sum

## Statements

Take $r\ge2$ rows with $0<p_i<1$, $q_i=1-p_i$, $\sum_i q_i=1$ and
$\sigma_i=\sqrt{p_i q_i}$. A family is any collection of subsets of
$[n]$. The weight of $X$ in row $i$ is $p_i^{|X|}q_i^{n-|X|}$.
Every choice of one set per row, allowing repetitions, must have at least
$t$ common labels. Write $M_n$ for the greatest product of the row masses.
The maximum exists by finiteness. Free extension preserves the masses,
so $M_n$ increases weakly to $M=\sup_{n\ge t}M_n$. A row may be empty,
in which case the constraint holds vacuously and the product vanishes.

**Statement 1** (Critical.large). Let $t\ge r$. With $\Phi$ the standard
normal CDF,
$$
 M=G=\max_{\sum_i c_i=0}\prod_i \Phi(c_i/\sigma_i).
$$
The maximizing vector $c$ is unique. Every feasible positive product
in dimension $n\ge t$ has row masses $0<x_i<1$ satisfying
$\sum_i\sigma_i\Phi^{-1}(x_i)<0$, and $M_n<G$. Along any feasible
sequence with products converging to $G$ the individual masses tend to
$\Phi(c_i/\sigma_i)$. Integer caps $a_i=nq_i+c_i\sqrt n+O(1)$ with
$\sum_i a_i=n-t$ exist for all sufficiently large $n$. Allowing at most
$a_i$ omissions in row $i$ gives products converging to $G$ for every such choice.

**Statement 2** (Critical.all). Let $t\ge1$ and $k\ge0$.
On the first $k$ labels write $A_i$ for the omission pattern of row $i$.
Assign to each pattern a score in the extended reals. Whenever fewer than
$t$ head labels lie outside the union of the $A_i$, require either some
score to be negative infinity or all scores to be finite with nonpositive
sum. Thus negative infinity takes precedence over positive infinity.
Use the masses $0,\Phi(c_i(A_i)/\sigma_i),1$ at negative infinity, a
finite score, and positive infinity respectively. Average each row over
its $q_i$-biased patterns. Write $L_k$ for the maximum product of those
averages. It is attained, $L_0=G$, and $L_k$ increases weakly to $M$ with
$$
 L_k\le M\le L_k+\min_i W_{r-1}(k,q_i),
 \qquad W_s(k,q)=\sup_{j\in\mathbb Z}
 \Pr(j\le\operatorname{Bin}(k,q)<j+s).
$$
The error is $O_{r,p}(k^{-1/2})$ for positive $k$. Every feasible table
gives finite feasible families in every tail dimension, with convergence
of each mass and the product as the tail length grows.

## 1. Ranks and sections

Complement all sets. The condition becomes a bound of $n-t$ on the
union of any transversal of omissions. Passing to subsets preserves this
bound and increases masses weakly. Simultaneous right shifts preserve
both admissibility and each row mass. A strictly increasing bounded
integer potential terminates the shifts. These operations are in Shift
and Reduction.

In Beta, Integer, Order and Regular the upper tail at $q$ of the beta
law of shapes $u+1,n-u$ interpolates the probability of at most $u$
omissions at integer $u$. Call it $F_{n,q}(u)$ and assign values zero
and one at $-1,n$. The beta recurrence gives Pascal's identity. Strict
increase and continuity on the closed interval give an inverse rank.
An empty section has rank $-1$.

The key finite bound for nonempty rows when $t\ge r$ is
$\sum_i F_{n,q_i}^{-1}(x_i)\le n-t$. Equality holds exactly for balls
of omissions with integral caps summing to $n-t$. Here is the induction
used by RankTheorem. In dimension $n+1$, let $a_i$ be the rank of the
section omitting no last label, and $d_i$ its excess over the rank in
the section omitting that label. Downclosure, nonemptiness and the union budget give
$0\le a_i\le n-1$. The last-coordinate comparison in Last, Deficit
and Unit gives $0\le d_i\le1$ for every nonempty shifted downset.
It compares the deficit of the size sum relative to a ball at
adjacent cutoffs. Equality forces the whole row to be a ball. An empty
second section has rank $-1$ and hence drop exactly one. If all are empty, right shifts
force all rows to contain only the empty omission.

Otherwise choose a nonempty second section of minimum drop $1-h$.
Use this section and the first sections of the other rows in the
induction hypothesis. Their union budget falls by one, giving
$\sum a_i\le n+1-t-h$. For $h=0$ Pascal's identity gives the bound
and the unit-drop equality case. For $h>0$ replace each second-section
rank by $a_i-1+h$, an upper bound. Let $u_i$ be the resulting rank in
dimension $n+1$. The pooling estimate gives
$$
 u_i-a_i < \int_0^h
 \operatorname{logistic}((1-s)\operatorname{logit}(b_i)
                  +s\operatorname{logit}(q_i))\,ds,
 \quad b_i=(u_i+1)/(n+1).
$$
When the $b_i$ sum to at most one, the integrands sum to at most one.
Indeed, normalize the other rows by the two complements and apply
weighted arithmetic-geometric mean to each pair of normalized entries.
Vary the pooling parameter continuously from $0$ to $h$.
If the sum of pooled ranks reaches $n+1-t$ at $v\in(0,h]$,
the corresponding $b_i$ sum to at most one since $t\ge r$.
The summed increment would be strictly smaller than $v\le h$,
whereas the child bound requires at least $h$.
At dimension $t$ all omissions must be empty.
Undoing the reductions preserves the equality classification because
balls contain whole layers and every atom has positive weight.

## 2. The analytic comparison

For $0\le u\le n$ normalize the increment of $F$ from $u-1$ to
$u-1+v$ by its full unit increment. The resulting fraction $B$ increases
with $u$ for $0<v<1$. Spacing and Compare prove this by differentiation
in the cutoff. After multiplication by a positive kernel the sign test
for a level of the normalized difference reduces to an affine function
minus a strictly concave geometric mean. Comparing two positions uses
a midpoint kernel vanishing at both endpoints and the mean-value tests
in Crossing.

For $0<u<n$ and $0<v<1$, $B$ lies strictly below
$(e^{Lv}-1)/(e^L-1)$, interpreted as $v$ at zero, where
$L=\operatorname{logit}(q)-\operatorname{logit}((u+1)/(n+1))$.
Chord and Barrier differentiate the kernel-weighted difference.
The second-order remainder quotient of $y^v$ at one is increasing
by its integral formula. Substituting $y=(u+1)(1-q)/((n-u)q)$ makes
the derivative change sign only from positive to negative as $q$ increases. Both end
values vanish, giving the strict comparison. Pooling integrates the
logistic interpolation by differentiating $\log(1-b+be^{Ls})$,
whose derivative is $L$ times the integrand. For $L=0$ the integrand
is constant. Applying the chord comparison to the Pascal mixture
gives the strict bound of Section 1.

## 3. Gaussian limit and strictness

Binomial, Normal and Limits identify the law of the count, use the
characteristic-function central limit theorem and bracket inverse ranks
between integer cutoffs. At fixed interior mass $x$ the rank is
$nq+\sigma\sqrt n\,\Phi^{-1}(x)+o(\sqrt n)$. Free extension of a fixed
tuple and the rank bound now give a nonpositive sum of weighted quantiles.
Interior masses follow from the
union constraint and positive weights.

For strictness let $e_n$ be $n-t$ minus the sum of inverse ranks of the
fixed masses in dimension $n$. Strict and Marginal use pooling with
$h=1$ and bound the change in one summand of its integral. Eventually
$e_n>0$ and, with $m=n+1$, one has
$e_m-e_n\ge e_m/(2(m+C\sqrt m))$ for a fixed $C>0$.
Thus $e_n/(\sqrt n+2C+1)$ is eventually nondecreasing and positive.
Its limit forces a strictly negative quantile sum.

Increase offsets to reach sum zero for the upper bound. Conversely, for sufficiently large $n$, subtract $t$
from each real cap before rounding down, then add the whole bounded remainder to
one fixed row so the caps sum to $n-t$. A union bound proves feasibility and the moving
cutoff limit gives the product. Large bounds the offsets of any maximizing
sequence in a box using the positive product and their sum constraint.
Compactness gives attainment. Strict log concavity of the normal CDF
in Unique gives uniqueness. The same subsequence argument for feasible
near maximizers forces each mass to converge to its stated value.

## 4. Tables and the window

Given head patterns and a tail of length $l$, allow at most
$lq_i+\sqrt l\,c_i(A_i)-t/r$ tail omissions in a finite cell. Use no
sets or every set for the two corresponding infinite endpoints. A
constrained tuple of nonempty cells has finite scores. Their caps sum
to at most $l-t$, as the $q_i$ sum to one. An empty cell precludes that choice.
For an unconstrained tuple the head already
supplies $t$ points. This proves feasibility even for $l=0$.
Split and Lift sum the conditional probabilities and apply the moving
cutoff limit separately in each cell.

Ignoring an extra head label gives monotonicity. At depth zero the only
positive feasible tuples have finite scores of nonpositive sum. Raising
scores to sum zero identifies the optimum with $G$. Cone works on the
compact cube of cell probabilities. Test each constrained tuple against
every vector of finite offsets whose normal masses are strictly below its
entries. The sum of those offsets must be nonpositive. Failure is open.
A zero entry makes the test vacuous. Otherwise the test excludes entries equal to one.
If the weighted quantiles sum to $S>0$, subtract $S/(2r)$ from each. The test
vector sums to $S/2>0$, a contradiction. The continuous objective attains its maximum.

For the reverse bound shift the omission downsets and expose $k$ labels.
Use at least $r$ free tail labels if needed. In a constrained head tuple
with total size at least $k+r-t$, a repeated head occurrence can be moved
to a tail hole by a right shift. Repeating this argument gives the bound
$k+l-t$ on the sum of head sizes plus the tail union. The tail sections
therefore satisfy the $r$-intersection condition. Statement 1 puts their
mass vector in the closed cone. Spare proves this counting argument.

Choose a row and replace each conditional probability by its maximum over
extensions of the pattern by $r-1$ head labels, using zero if impossible.
The downset condition makes this a decrease. A constrained head tuple
already has at least $k-t+1$ occurrences, so a maximizing extension meets
the spare condition, or the new cell is zero. Every resulting constrained tuple
passes the cone test. Counting nested pairs of subsets compares averages
at levels $j$ and $j+r-1$. The decreases telescope against the binomial
law. Each successive difference is charged to at most one window of
$r-1$ consecutive counts and the differences sum to at most one.
Thus the loss in the row, and hence in the product, is at most its
window bound. Minimize over rows and pass to the limit. Rate bounds
each atom by a constant times $k^{-1/2}$. At $k=0$ the window bound
continues to hold directly.

## 5. Further finite estimates and limiting profiles

The rest of the library supplies refinements. The following map identifies
where to find them and how their arguments fit together.

* [Sandwich](Critical/Sandwich.lean) places the finite maximum between
  maxima of the product of interpolated binomial tails over integral and
  real caps of sum $n-t$, for $n\ge t\ge r$. Differential inequalities
  for the beta hazard give strict midpoint concavity of the log tail.
  Hence the real optimizer is unique. Equality in the upper bound forces
  equality in the rank theorem, so it occurs precisely at integral
  optimizers and the extremal rows are the corresponding balls.
* [Edge](Critical/Edge.lean) obtains a uniform expansion at bounded
  standardized offsets by comparing the beta differential operator with
  the normal one. A polynomial correction bounds the residual on both
  sides of the cutoff. [Correction](Critical/Correction.lean) applies
  this to log probabilities. The common derivative at the optimal offsets
  cancels the linear terms from redistributing the caps. Midpoint
  comparisons outside the bounded range force bounded displacement
  and rank slack of order $n^{-1/2}$. The corrected log value has error
  $O(1/n)$, including for rounded blocks with a fixed rounding bound.
* [Compact](Critical/Compact.lean) describes the closure of conditional
  masses of shifted downsets. The arrays obey monotonicity, consistency
  under averaging and the cone constraint with spare occurrences.
  Conversely trim a level and subtract the head size in the lift to
  preserve shifts between head and tail. Compact limits recover every
  fixed level. A Boolean level fixes its descendants by consistency with
  positive weights. A violating tuple at that level would violate the
  spare constraint after adding repeated occurrences. Thus finite
  attainment is equivalent to a maximizing array with a Boolean level.
* [Threshold](Critical/Threshold.lean) compares the two sections in a
  single coordinate. The first is bounded by the previous intersection
  problem and the second by the Gaussian value. A product interpolation
  contracts the excess over $G$. Above the first equality every maximizing profile is constant,
  finite attainment is impossible and the no-omission
  section gives the [pivotal estimate](Critical/Pivotal.lean).
  [One](Critical/One.lean) uses a fixed point or a complementary pair of
  downsets and rows omitting nothing on the same labels to beat $G$ when
  $r\ge3$ and $t=1$. [Pair](Critical/Pair.lean) handles two rows by
  excluding complements, with equality at $t=1$ for two dual downsets of mass $1/2$.

## 6. Finite tests and intermediate sections

[GridRule](Critical/GridRule.lean) combines a finite grid, the binomial
window bound and the error of the finite lift. The binomial estimate uses
summation by parts for the normal Stein equation. The error is uniform
in the cutoff, so it also controls the jump at an integer. Rounding
thresholds down maintains admissibility.

For at least three rows, [Expansion](Critical/Expansion.lean) bounds
deficits of sections in a covering tuple by conditioning on successive
labels. [Round](Critical/Round.lean) chooses a small threshold and
mixes a deterministic deletion of a cover with cuts at a variable
threshold. The gain controls the mean distance to Boolean values, up to
the cost of the cover. Thus a non-Boolean maximizer has an intermediate
covering tuple. [Certificate](Critical/Certificate.lean) retains rounded
monotone grid tables with this witness. A strict gap excludes such a
maximizer. Conversely the closed witness condition and compactness
give a uniform gap if all maximizers are Boolean at the given depth.
[FaceTransfer](Critical/FaceTransfer.lean) treats a limiting support
of at least three rows with every maximum Boolean at depth $d$. A uniform
lower cutoff and the reverse deficit bound on a surviving row force the
same Boolean condition nearby.
Outside rows must keep every label on which a surviving winner depends.

[Terminal](Critical/Terminal.lean) takes almost sure and integrable
limits of prefix martingales. In [Contact](Critical/Contact.lean),
first variations of the normal scores identify equal row intensities.
If they are positive, separation of a finite convex hull gives exact
couplings of prefix marginals. Compactness passes to infinite tuples.
Scaling all scores forces equality in the cone constraint almost surely.
Clearing one bit preserves absolute continuity and proves the
removable-label assertion. [LatticeContact](Critical/LatticeContact.lean)
uses simultaneous approximation of the fractional parts of finitely
many caps. Signed integer corrections on tight tuples and the first
correction to their masses give a necessary second-moment inequality.

## 7. Near two-row faces

For $r\ge3$ and $t=1$ let two omission probabilities be $x,1-x-\varepsilon$
with $x$ bounded away from zero and at most $1/2$. The rest sum to
$\varepsilon$. [FaceTheorem](Critical/FaceTheorem.lean) reduces the optimum
for small positive $\varepsilon$ to a complementary pair of downsets.
The other rows must omit nothing on the support. All winners are obtained
by common relabeling and free extension. For
$k_0=\log(1/\varepsilon)/(2\log(1/x))$ it suffices to search up to
$\lceil2k_0\rceil$ labels. Every winning size is at most
$(1+o(1))k_0$, with asymptotic equality when $x$ is the reciprocal
of a fixed odd integer at least three.

A downset close to half mass supplies a comparison product. Select a
small head and use conditional random allocations of the remaining
labels. [TailGap](Critical/TailGap.lean) gives a uniform deficit bound.
For a short head of size $k$, each head atom under the first principal row’s
$x$-biased law has mass at least $x^k$, forcing small minority mass in each cell.
For a long head, its cost leaves little room for imbalance between the principal rows.
Rounding on the strong labels and forcing the extra rows to keep them
improves the combined product unless both residual losses vanish.
Recovering the unshifted tuples then
gives the classification. [FaceProfiles](Critical/FaceProfiles.lean)
transfers it to the table problem.

At $x=1/3$, [Obstruction](Critical/Obstruction.lean) compares this optimum
with ordinary blocks. A change of measure for the rare omissions excludes
positive extra caps near the optimum. The standardized half-mass offset
has a lattice discrepancy of at least $1/9$ in count units. Balancing
the squared discrepancy with the cost of the extra rows yields deficit
$(1/(6\sqrt\pi)+o(1))\sqrt\varepsilon$. To attain this coefficient take
$m=3k+2\sim1/(3\sqrt{\pi\varepsilon})$, with principal caps $k,2k+1$
and all extra caps zero. The full optimum has deficit of order
$\varepsilon\log(1/\varepsilon)$ and is strictly larger.
