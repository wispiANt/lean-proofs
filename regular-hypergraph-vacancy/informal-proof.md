# A finite counting proof of Lee's Question 9.2

**Source.** Hyunwoo Lee, *Matching statistics in regular hypergraphs and
applications*, arXiv:2611.17197v1 (2026), §9, Question 9.2, p. 56
(https://arxiv.org/pdf/2611.17197v1#page=56): for each fixed k ≥ 3, is
E[|U(H)|] = (1 + o_d(1)) n d^(−1/k) valid uniformly over all n-vertex
d-regular linear k-uniform hypergraphs as d → ∞, with no restriction on n?
Here U(H) is the set of vertices left uncovered by a matching chosen
uniformly among all matchings, the empty one included.

**What the Lean proves.** For every k ≥ 3: `Lee.question_9_2` (the
affirmative answer), `Lee.mean_quantitative` and `Lee.mean_rate` (relative
error O(d^(-1/12) log d) for k = 3 and O(d^(-1/(2k(k−1)))) for k ≥ 4), and
`Lee.weighted_count` and `Lee.weighted_asymptotic` (the weighted count for
every order n, uniformly on compact activity intervals). The definitions are
in `Challenge.lean`, repeated in `Lee/Defs.lean`; the README explains how
they match the question.

**Relation to Lee's proof.** Lee proves the weighted count and the mean
when d ≥ n^ε (Theorems 1.1, 1.6 and 1.7). This proof follows Lee's method:
greedy stages that stop when half the vertices remain, regular completions
(Lee, Section 4), and an upper bound that fixes the uncovered set and then
counts perfect matchings of the rest (Lee, Sections 5 and 6), with the mean
obtained by changing the activity (Lee, Section 7). The random greedy
process, the concentration estimates and the entropy (Shearer) step are
replaced by the deterministic counts below, which carry no dependence on the
order.

Write q = k−1 ≥ 2. The lower and upper arguments use only sums over
finite families. All results used in the proof are proved in the package
or imported from Mathlib.

## Counting good endpoints

Start with N vertices and degree D. After deleting the vertices of an
i-edge matching P, write p = 1−ki/N, c = Dp^q, r_v for the live degree,
δ_v = r_v−c, E = ∑δ_v², h = ∑δ_v and L for the live edge count. Put
L₀ = Npc/k. Then k(L−L₀) = h and h² ≤ NE. Until the half stage ends,
p ≥ 1/2. Thus E ≤ CND implies L ≥ L₀(1−ρ), with
ρ = k 2^k √(C/D). We require ρ ≤ 1/2.

For a live edge e define X(v,e) by summing |(f−{v})∩e| over live f
through v. Linearity makes the summands count distinct vertices, so
X ≤ k. At surviving v every deleted incident edge contributes exactly
one. Consequently the energy after choosing e is bounded above by
∑_v (δ_v+b−X(v,e))² on the old vertex set, where b = c−D(p−k/N)^q.
The sum of X(v,e) over e is ∑_{f∋v} ∑_{w∈f−{v}} r_w. In the cross term
the contribution quadratic in deviations is

    ∑_f ((∑_{v∈f} δ_v)² − ∑_{v∈f} δ_v²) ≥ −DE.

The remaining contribution to ∑_{v,e} δ_v X(v,e) is qc²h + qcE.
Also ∑_{v,e} X(v,e) ≤ LkqD. In `Lee/Loss.lean` these are `Lee.loss_cross`,
`Lee.loss_total` and the resulting energy bound `Lee.energy_sum`.

For s = k/N, induction on q gives

    |p(p^q−(p−s)^q) − q p^q s| ≤ q²s²

(`Lee.power_step` in `Lee/Drift.lean`). This bounds |bL₀−qc²| by
q²kD²/N (`Lee.center_error`). Use bN ≤ qkD, h² ≤ NE, |h| ≤ ND and
D ≤ N in the expansion (`Lee.scalar_drift`). `Lee.drift_sum` in
`Lee/Stage.lean` gives an explicit K (`Lee.drift q`) depending only on q
such that, for X = E + ND and any prefix with E ≤ 2 exp(K) ND and k/N ≤ p,

    ∑_e X(P∪{e}) ≤ L (1+K/N) X(P).

For a fixed m ≤ N/(2k), count all extensions to size m with final X ≤ T,
where T = 2 exp(K) ND. Set C = 2 exp(K). With r steps left, a lower
bound on the count is

    (1 − (1+K/N)^r X(P)/T) ∏_{j=1}^r (L₀(m−j)(1−ρ)/j).

At r = 0 the indicator dominates this expression. If the prefactor is
positive then the parent satisfies the drift and edge-count estimates.
Summing the signed child bounds counts each endpoint exactly r times.
Negative child bounds are allowed. This is `Lee.endpoint_bound` in
`Lee/Endpoints.lean`. At the empty matching the prefactor is at least 1/2,
so the good endpoints number at least half the product (`Lee.good_count`
in `Lee/Good.lean`).

## Lower bound for the partition function

Use the potential

    F(D,z,x) = (1−x)(log z + log D − log(1−x) + 1)/k + x−1−x log x

(`Lee.potential`). For 1/2 ≤ x < 1, take m = floor(N(1−x)/k).
`Lee/Product.lean` telescopes the tangent inequality for x−1−x log x
(`Lee.log_frac`) and bounds log(m!) by m log m−m+1+log m for m ≥ 1. For m = 0 use log(0!) = 0 and take both m log m and log m in the bound to be zero, as in Lean. The rounding
loss for r = N(1−x)/k−m uses r ≤ 1 and r ≤ N(1−x) to bound −r log(1−x)
by log N+1 (`Lee.round_product`). Only an upper bound A on z is needed.
`Lee/PrefixLog.lean` gives a weighted log count of at least N(F−stageCost)
(`Lee.prefix_log`, and `Lee.terminal` for the last stage).

For x < 1/2 split z into a = z/(2(1−x)) and w = z−a. Sum
a^m Z_residual(w) over good half prefixes. For each full matching M
the eligible prefixes are a subset of its powerset, whose total weight
is (a+w)^|M|. This is `Lee.prefix_weight` in `Lee/Prefix.lean`.

Set R = ceil(D/2^q). The good endpoints have total absolute degree
deviation from R of order N√D. Remove an excess set of incident edges
at each vertex. `Lee.prune` in `Lee/Prune.lean` bounds the remaining total
deficit by k+1 times the initial absolute deviation. To complete, take one
copy per point of [R]^q, repeated in independent batches for divisibility.
For each deficit unit at v, add one fresh vertex per coordinate line.
At each point add an edge consisting of that copy of v and the q lines
through the point. Each line has R points. Two points share at most one
line (`Lee.Grid.two_lines` in `Lee/Grid.lean`). `Lee.Completion.regular`
in `Lee/Completion.lean` verifies regularity and linearity.

Per copy there are q/R new vertices per deficit unit. `Lee.Z_union` in
`Lee/Partition.lean` bounds the partition function of a union by the
product of the two partition functions. Cover the extra edges by stars at
new vertices, each contributing at most 1+Rw (`Lee.Z_star`).
`Lee.transfer` in `Lee/Transfer.lean` discards the surplus
order using log Z ≥ 0. It also permits imposing divisibility by 2k at the
start without error. The cost per original vertex of completion is
O_{k,A}((1+log D)/√D).

`Lee.split_potential` in `Lee/Half.lean` verifies
F(D,z,x) ≤ F(D,a,1/2) + F(R,w,2x)/2, and `Lee.half_step` combines one half
stage with the completion. For iteration, D x^q never decreases and
1−log x/log 2 decreases by one. Thus the following bound pays for all
stages, with an explicit increasing fee of order 1+log D for fixed q and A.

    budget = (1−log x/log 2) fee(q,A,D) x / √(D x^q).

Indeed x/√(D x^q) ≥ 1/√D and the factor of two in the next x cancels
the half-order coefficient (`Lee.lower_iteration` and `Lee.lower_finite`
in `Lee/Iteration.lean`). At x = (zD)^(-1/k), D x^q = 1/(zx) tends
uniformly to infinity on compact positive activity intervals. The budget
is O(D^(-3/(2k)) log² D) (`Lee.budget_bound` in `Lee/Rates.lean`) and the
potential is at least the required pressure minus x²
(`Lee.potential_approx`). `Lee.uniform_lower` in `Lee/Count.lean` assembles
the lower bound.

## Upper bound

Fix the uncovered set W. In the graph induced outside W, let P be a
perfect matching of t blocks and L the number of available edges.
The L−t alternatives each meet exactly k blocks. Summing the number of
surviving alternatives over the t possible single-block deletions gives
(t−k)(L−t) (`Lee.alternative_sum` in `Lee/Perfect.lean`). Bernoulli's
inequality implies that the average normalized number of alternatives
after deletion is at most x = (L−t)/t^k (`Lee.normalized_average` in
`Lee/Exposure.lean`). When t = 1 there are no alternatives.

Write C(t,x) = ∑_{j=1}^t log(1+x j^q) (`Lee.cost`). The payment
exp(−C(t,x)) times L is t exp(−C(t−1,x)). By the log and exponential
tangent inequalities this is at most the sum of the child payments
(`Lee.pay_step`). Summing over P and grouping children by the deleted
edge proves by induction that total payment is at most one
(`Lee.perfect_mass`, and its logarithmic form `Lee.log_perfect`). This
direct induction avoids enumerating orders or arbitrary subsets of P.

For r = L/(td) and y = d(j/t)^q use

    log(1+ry) ≤ log y + r−1 + 2 log(1+1/y).

To sum the last term put B = t d^(-1/q). For u ≥ 0 set
f(u) = u log(1+B/u) + 4Bu/(B+u), taking f(0) = 0. `Lee.log_smooth` in
`Lee/LogError.lean` proves log(1+(B/j)^q) ≤ q(f(j)−f(j−1)), with
f(t) ≤ 5B (`Lee.smooth_sum`). The factorial estimate
(`Lee.log_factorial_upper`) gives the bound (`Lee.cost_bound`)

    log #PM ≤ t(log d−k) + L/d + O_k(1+log t+t d^(-1/q)).

The empty matching is treated separately. After weighting by z^t and
extracting the leading factor, the remaining W-dependent term is

    exp(|W|(1+log x) − hits(W)/d),     x = (zd)^(-1/k),

where hits counts edges meeting W (`Lee.fiber_weight` in `Lee/Upper.lean`).
Express it as the product over edges of d-th roots of w(W∩e), with
w(∅) = 1 and w(U) = (exp(1)x)^|U|/exp(1) otherwise. `Lee.binary_holder` in
`Lee/Holder.lean` sums over the two choices at a vertex by normalizing
each incident pair and applying the geometric mean inequality. Regularity
gives exactly d factors. Iteration bounds the sum by

    (1 + ((1+exp(1)x)^k−1)/exp(1))^(n/k).

Its logarithm is at most n(x + exp(1) k x²) for small x
(`Lee.vacancy_sum` in `Lee/VacancySum.lean`; `Lee.weighted_upper`).
Linearity implies n ≥ d for nonempty graphs (`Lee.order_ge`), which absorbs
the logarithmic boundary term uniformly (`Lee.uniform_upper` in
`Lee/Uniform.lean`). `Lee.count` in `Lee/Count.lean` combines both sides
into `Lee.weighted_count`.

## Mean

For real t the uniform law on matchings has log moment generating function
nt + log Z(exp(−kt)) − log Z(1). The exponential tangent inequality bounds
it below by t times the mean (`Lee.tilt` in `Lee/Mean.lean`).
`Lee.quantitative_of_count` applies both signs at |t| = √(B_d d^(1/k)),
for which the activities exp(−kt) eventually lie in [1/2,2], and uses
|exp(t)−1−t| ≤ t². This gives the stated relative error
(`Lee.mean_quantitative`, with closed forms in `Lee.mean_rate`), which
tends to zero independently of the order (`Lee.error_ratio_limit`,
`Lee.asymptotic_of_quantitative`, giving `Lee.question_9_2`).

## Earlier work

- J. Kahn, Asymptotics of hypergraph matching, covering and coloring
  problems, Proc. ICM (Zürich, 1994), Birkhäuser, 1995, 1353–1362,
  doi:10.1007/978-3-0348-9078-6_130; and On some hypergraph problems of
  Paul Erdős and the asymptotics of matchings, covers and colorings,
  The Mathematics of Paul Erdős I, Springer, 1997, 345–371,
  doi:10.1007/978-3-642-60408-9_26. Kahn conjectured that every vertex
  is uncovered with probability (1 + o_d(1)) d^(-1/k) (Conjecture 1.2 in
  Lee's paper).
- J. Kahn and J. H. Kim, Random matchings in regular graphs, Combinatorica
  18 (1998), 201–226, doi:10.1007/PL00009817. Proved the pointwise
  statement for graphs. Lee (p. 5) and Gupta (p. 2) cite p. 204 for
  E|U(H)| = o_d(n) for regular linear hypergraphs, credited to A. Johansson.
- A. S. Asratian and N. N. Kuzjurin, On the number of nearly perfect
  matchings in almost regular uniform hypergraphs, Discrete Math. 207
  (1999), 1–8, doi:10.1016/S0012-365X(99)00127-2. E|U(H)| = o_d(n) also
  follows from this count.
- A. Gupta, A rate for the average vacancy of uniformly random matchings
  in linear hypergraphs, arXiv:2609.26133v1 (2026). For every order,
  E|U(H)|/n ≤ (max{3, k−1} + o_d(1)) log log d / log d.
- H. Lee, Random matchings in linear hypergraphs, Forum Math. Sigma 14
  (2026), e117, doi:10.1017/fms.2026.10253 (arXiv:2406.06421). Disproves
  Kahn's pointwise conjecture for every k ≥ 3; the result proved here is
  about the average only.
- H. Lee, arXiv:2611.17197v1, the source above: the method followed here,
  and the weighted count and mean when d ≥ n^ε.

A manuscript dated December 10, 2026, [Order-uniform sharp matching pressure in low-codegree regular hypergraphs](https://github.com/FlareZ123/sniper/blob/d95f8ec9fb25a0ebc7eca67d1c0cf4bebc1063a4/problems/lee-order-uniform-hypergraph-vacancy/im-results/equal-hazard-pressure-agent81.md#L5-L29), gives a proposed proof of the all-order weighted asymptotic and Question 9.2 by a different method. Its theorem covers maximum pair-codegree at most d^γ for fixed 0 ≤ γ < 1/k. We make no priority claim.
