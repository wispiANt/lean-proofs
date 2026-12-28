# Judicious partitions of uniform hypergraphs

For fixed positive integers $r,k$ and $\varepsilon>0$, seek a threshold beyond which one coloring of any simple $r$-uniform family of $m$ edges leaves at most $m/k^r+\varepsilon m$ edges in each color. This is the uniform problem in [Bollobás and Scott, §3 (14)](https://people.maths.ox.ac.uk/scott/Papers/judprob.pdf#page=11).

## From two parts to many colors

Suppose $h=u+v$ colors remain, with $u,v>0$. Write $a=u/h$ and $b=v/h$. The split we need leaves at most $(a^r+\delta)m$ red edges and $(b^r+\delta)m$ blue edges for any fixed $\delta>0$ and all sufficiently large $m$. Give the parts disjoint palettes so crossing edges can never become monochromatic.

Set $\delta=\varepsilon/2$. For a child with $q$ colors let $M_q$ be its induction threshold at tolerance $\delta$. Require $m$ to exceed the split threshold and both $M_q/\delta$. If the child has fewer than $M_q$ edges, even an arbitrary coloring costs at most $\delta m$ in any color. Otherwise its $m'$ edges give, per color,

$$
\frac{m'}{q^r}+\delta m'
\le \frac{m}{h^r}+\frac{\delta m}{q^r}+\delta m
\le \frac{m}{h^r}+\varepsilon m.
$$

The one-color case is immediate. [Recursion](Recursion.lean) implements this induction. Even $h$ splits equally. For odd $h>1$, taking $v=\lceil h/3\rceil$ confines $a/b$ to $[4/3,2]$. At ranks 4 through 33, [Sparse](Sparse.lean) takes $v=\lfloor 3h/7\rfloor$ instead. The required odds then lie in $[4/3,3/2]$ or equal one of $14/9,8/5,7/4,2$. This saves numerical work.

## Reduce the split to a weighted problem

Write $\eta$ for the desired split tolerance and set $d=(\eta/2)^2/(2r)$. Collect vertices of degree greater than $dm$ in $D$. Counting incidences gives $|D|\le r/d$. There are at most $2^{|D|}$ edges entirely inside $D$ by simplicity. Set those aside at a cost of at most $\eta m/2$ for sufficiently large $m$.

Group the remaining edges by their trace $S=e\cap D$, of size at most $r-1$. Write $w_S$ for the multiplicity and $W=\sum_S w_S$. Give vertex $i\in D$ red probability $x_i$ and every other vertex red probability $p$. We want integral $x_i$ and $0\le p\le1$ satisfying

$$
\sum_S w_S p^{r-|S|}\prod_{i\in S}x_i\le a^r W,
\qquad
\sum_S w_S (1-p)^{r-|S|}\prod_{i\in S}(1-x_i)\le b^r W.
$$

These are the two expected loads. When $W=0$ any assignment works. Restore the omitted edges and round the remaining probabilities one at a time. Each load is affine in the current coordinate. Moving a coordinate from $x$ to $t$ changes the sum of squared deviations from the starting loads by $(t-x)L+(t-x)^2(d_1^2+d_2^2)$, where $L$ is the linear coefficient and $d_1,d_2$ are the load slopes. Take $t=0$ if $L\ge0$ and $t=1$ otherwise. The linear term is nonpositive. Each slope has absolute value at most the degree of the vertex, so the quadratic term adds at most twice its squared degree. The total increase is at most $2dm\sum_i\deg(i)=2drm^2$. Thus each count increases by at most $\eta m/2$. See [Reduction](Reduction.lean) and [Balance](Balance.lean) for this adaptation of the high-degree argument of Bollobás and Scott, Theorem 10.

## Rounding the trace variables

For $W>0$, divide the two sums by $a^rW$ and $b^rW$ and call them $F$ and $G$. [Scaled](Scaled.lean) absorbs the common library's factor $2^r$ into the weights. Let $C$ sum the products of a red summand and a blue summand over trace pairs with nonempty intersection. Only a shared fractional vertex can make such a product positive.

[Criterion](Criterion.lean) gives a sufficient test for rounding. At an interior $p$ require $F\le1$ and $G+KC\le1$, where $K\ge0$ satisfies the one-vertex inequality Ceiling at odds $p/(1-p)$ and slack $1-F$, with positive degree bound $n\ge r-1$. The extra term pays for rounding. [Round](Round.lean) moves two fractional coordinates in opposite directions, canceling the linear change of the red load. The quadratic change is nonpositive. A choice of direction preserves a nonnegative potential tracking the blue budget and red slack while taking a coordinate to the boundary. This develops the pair-rounding argument of [Yang and Zeng, Lemma 2.1](https://arxiv.org/abs/2612.39569v1).

When the slack grows from $f$ to $g$, the required coefficient can be transported to $K/(1+(g-f)K)$. With at most one fractional vertex left, [OneHub](OneHub.lean) uses the ceiling inequality to choose an endpoint, allowing the outside probability to change. The two resulting loads are at most one. For $r\le3$, starting at $x_i=p=a$ gives $F=G=1$ and the cubic estimate permits $n=2,K=0$. This settles all splits in [Assembly](Assembly.lean) for those ranks.

## Equal splits from rank four

[Weighted](Weighted.lean) allows two weight systems $w',z'$ whenever

$$
\sum_{S,U} w'_S z'_U
\left(1-\frac{\mathbf 1_{S\cap U\ne\varnothing}}{128}\right)\le1.
$$

Set both weights to $w_S/W$. The undiscounted sum is one, so the hypothesis holds. Multiplying the conclusion by $W/2^r$ gives the desired common trace bounds. [EqualAll](EqualAll.lean) applies [of_weighted](Weighted.lean) to [weighted_low](LowerRanks.lean) at ranks 4–29 and [weighted_from_30](UpperRanks.lean) thereafter.

This part reuses the [weighted proof from scott-exact](https://github.com/wispiANt/lean-proofs/tree/84d323e8465874e4c10fa6729771c6b25b151dec/scott-exact). It constructs provisional probabilities by random greedy ordering, controls pairs of traces by resampling and pays for the preceding rounding criterion. The finite estimates treat ranks 4–29 individually, with a dedicated rank-six calculation. Separate certificates cover [ranks 30–49](MidBelow.lean), [rank 50](ExactLow50.lean) and [ranks 51–93](MidRange.lean). The [interval calculations](FiniteRanges.lean) cover ranks 94–29999. [Large](Large.lean) supplies the overlapping analytic tail from rank 29929. Only the weighted conclusion is needed here.

## Unequal targets and one common outcome

Take $a>b$. If $w_{\varnothing}\le a^r W$, color all of $D$ blue and take $p=1$. The blue load vanishes because every retained edge meets the outside of $D$. Otherwise choose a clock distribution function $h$ and a red budget $\tau$. For each accepted set $Q$ the [root](Root.lean) $p_Q$ solves

$$
y(p_Q)=\tau(p_Q)(a/p_Q)^r
=\sum_{S\subseteq Q}\frac{w_S}{W h(p_Q)^{|S|}}.
$$

Process vertices in increasing order of independent clock times. [Greedy](Greedy.lean) accepts $i$ when its time is at most $p_{Q\cup\{i\}}$. At the end take $p=p_Q$ and set $x_i=p/h(p)$ on $Q$, zero elsewhere. Substitution gives $F=\tau(p)$. To estimate a trace's contribution, force its vertices into the initial set and expose the other times. Comparing the original run with this forced run bounds the probability of acceptance of the entire trace against the corresponding power of the clock distribution. [Forcing](Forcing.lean) and [Process](Process.lean) give

$$
\mathbb E\left[\frac{\mathbf 1_{S\subseteq Q}}{h(p)^{|S|}}\right]\le1,
\qquad \mathbb E y(p)\le1.
$$

The selection argument needs a common multiplier $H\ge0$ satisfying $H\ge t-(t-1)y(p)$ for $t=a/b$. Hence $\mathbb E H\ge1$. For each blue trace $U$, bound the expectation of $H$ times its normalized blue contribution including the rounding charge by one. Averaging with weights $w_U/W$ gives $\mathbb E[H\,\mathrm{cost}]\le1$. Some outcome with $H>0$ must have cost at most one, since otherwise this expectation would exceed $\mathbb E H$. [Tilt](Tilt.lean) and [JointReduction](JointReduction.lean) turn this single outcome into both bounds.

## Checking the blue contribution

A blue trace can gain when a vertex is refused. Resampling distinguishes intersecting pairs, treated in [Intersections](Intersections.lean), from [disjoint pairs](DisjointCost.lean). For a refusal, compare the roots before and after insertion. The time interval between them is bounded using the weight of traces completed by that insertion. [CorrectedLink](CorrectedLink.lean) uses the known lower bound on the empty trace mass to sharpen this estimate. [Gap](Gap.lean), [Signed](Signed.lean) and [Early](Early.lean) keep the sign of the change before bounding the positive part of the integral. The clock is flat below $a$, so there are almost surely no arrivals in $(0,a)$. This lets the early estimate use the same root information as the later charge. [Combine](Combine.lean) assembles the bounds.

For ranks 4–33 the lowest index is particularly sensitive to separately maximizing the early and late costs. [JoinRow](JoinRow.lean) couples them at the same lower endpoint. [LowGridWalk](LowGridWalk.lean) covers whole cells and partial end cells. Positive indices are bounded separately, with geometric tails where applicable. [LowMany](LowMany.lean) handles the multiple-vertex estimates. For explicit rows [LowCertificate.sound](LowCertificate.lean) applies the common row argument. For truncated tables [LowCertificate.short_sound](LowRows.lean) bounds the remaining sum by twice its first cap and invokes the same argument. [FastQuote](FastQuote.lean) proves that the faster fixed-point checks suffice for the price inequalities. Search programs supply witnesses only. Lean checks the inequalities, interval coverage and passage from the witnesses to the real bounds.

[From34](From34.lean) combines the finite bands through rank 1023 with [LargeDone](LargeDone.lean), which gives the analytic proof from rank 1024. [LargeSum](LargeSum.lean) controls the tail by geometric bounds with ratio $4/5$ after treating exceptional terms. These estimates cover the full interval of unequal odds needed by the recursion.

Finally [AnyFrom34](AnyFrom34.lean), [AnyFrom24](AnyFrom24.lean), [AnyFrom14](AnyFrom14.lean) and [AnyFrom4](AnyFrom4.lean) join successive rank bands. [Solution](Solution.lean) adds the first three ranks and applies [Fidelity](Fidelity.lean) to identify the resulting statement with the independent goal. The argument gives no explicit rate for the sublinear error.
