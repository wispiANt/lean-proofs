# Closed components and deleting targets

Write t for the number of occupied left positions P. A state on P
chooses one edge at each position, with distinct colors and right targets.
A missing color may use any of its edges with a free target. If the left
endpoint belongs to P, replace the occupant there. Otherwise this is an
escape. A closed class is nonempty, admits all the replacements and
allows no escape. Taking the states reachable from one member gives a
closed component. Conversely a closed component is such a class.
For positive d let f(d) be the minimum t with a closed class on t+1
colors of size at least t+d, or infinity when none exists. Set f(0)=0.
Lean writes `Lower d k` for the assertion that the natural number k
is at most f(d). Thus every k qualifies if d>0 and no component exists.

## 1. Maximum and compression

Cardinality is bounded by the number of colors and the empty selection
is valid, so a global maximum exists. We always use a selection attaining
that maximum, with no larger valid selection anywhere on the board. If
it misses a color, keep that color and the represented ones. All states
on the same P using those colors form a closed class. An escape would
increase the maximum. For any missing row at most t edges meet occupied
targets. For rows of size at least t+d, at least d others use distinct positions in P. Thus t ≥ d.

If a color is always present, fix its current edge and restrict to states
keeping it. A move there would omit that color, so the restriction is
stable. Delete that row, left position and right target from the state,
and delete only the right target from the remaining rows. Restoring the
fixed edge lifts moves and rules out escapes, even at the old left position.
Iteration removes b always-present colors and costs at most b edges per row.

Delete targets D free in a state, keeping the original states avoiding D.
Call a color hit if it has an edge outside P ending in D. Original closure
forces every hit color to remain present. If each row retains at least
t+d−L edges, compression therefore gives H(D)+f(d−L) ≤ t, where H counts
hit colors. At a minimum witness every target can be free somewhere.
Indeed, if always used, its initial occupant stays fixed in the subclass
keeping that edge, since replacing the edge would free that target.
Compression would contradict minimality. The same reasoning fixes all
permanently used targets simultaneously. In particular the number w(y)
of exterior occurrences of y is at most t−f(d−1) when d≥2.

## 2. Explicit bound

Induct on d to prove d² ≤ 64f(d). A minimum counterexample has d≥65
and d≤t<d²/64. Taking singleton deletions gives 32w(y)<d.
Let Q be the initial t occupied targets. For row i let Fᵢ be all its
targets, rᵢ their number, and Gᵢ its targets on edges outside P.
At least d targets lie in Gᵢ. Put uᵢ=|Gᵢ∖Q| and vᵢ=|Gᵢ∩Q|.
Double counting gives 32∑vᵢ ≤ td.

For D disjoint from Q consider the sum over rows of

    (t+1) exp(t+d/2−rᵢ+|D∩Fᵢ|) + 1[D∩Gᵢ is empty].

A value at most the independent average with inclusion probability p=5/d
is attained. Lean proves this directly by induction on the available
targets. At each step the product average is a convex combination of
including and excluding the target, so choose the smaller continuation.

Only the qᵢ=|Fᵢ∖Q| eligible targets contribute independent factors.
The first summand has average (t+1) exp(t+d/2−rᵢ)(1+p(e−1))^qᵢ.
Since qᵢ≤rᵢ, this is at most
(t+1) exp(t+d/2−rᵢ)(1+p(e−1))^rᵢ ≤ (t+1) exp(−d/6) ≤ 1/32.
Here e<3, rᵢ≥t+d, t<d²/64 and exp(d/12)≥d for d≥65.
For the last estimate expand at 4 and use exp(4)≥39.
The second average is (1−p)^uᵢ ≤ 1/8+2vᵢ/d. If 2vᵢ≥d the
bound is immediate, otherwise uᵢ>d/2 and exp(5/2)≥8 suffices.
The total is at most (t+1)/4. Hence every row retains strictly more
than t+d/2 edges and at least three quarters of the colors are hit.
Compression with parameter ⌈d/2⌉ and induction give t ≥ 3(t+1)/4+d²/256,
impossible. Taking t=s<n at a maximum gives m−s≤8√s whenever m>s.
This proves the strict explicit threshold.

## 3. Asymptotic constant

For 0<x<1/8 choose a sufficiently large N. Induct to prove

    f(d) ≥ g(d) = (1−8x)d²/2 − Nd.

The estimate is automatic for d≤N. In a minimum counterexample t=f(d)
we have d²/64≤t<g(d), and w(y)≤d by the increment bound
g(d)−g(d−L)≤(1−8x)dL at L=1. Set L=⌊xd/1024⌋. By induction choose
a natural k with `Lower (d−L) k` and g(d−L)≤k. Since t<g(d),
the increment bound gives t−k≤(1−8x)dL. Choose an arbitrary set Fᵢ of t+d targets per row.
A feasible D is free in some state and satisfies |D∩Fᵢ|≤L for every i.
Among feasible deletions minimize

    C(D) exp(−bH(D)),    C(D)=∑ᵢ exp(x|D∩Fᵢ|),    b=x(1+4x)/d.

Comparison with the empty set and H(D)≤t−k give
C(D)≤(t+1)exp(b(t−k))<exp(xL). For the strict inequality take
xd≥2048 and d<(x³d/2048)². Then xL−b(t−k)≥4x³d/2048 and
exp(4z)>d² for z=x³d/2048, using exp(z)≥1+z.
Thus every loss is strictly below L.

Among remaining symbols let C be those freeable while avoiding D.
At most t−k others remain permanently occupied by compression.
There are at least k+1 unhit rows with at least d exterior targets each.
Each permanently occupied symbol costs at most d incidences.
Consequently the sum over y in C of newly hit counts gᵧ is at least
(2k+1−t)d. Every such single addition is feasible. Optimality gives
C(D+y)−C(D)≥bgᵧ C(D), using exp(z)≥1+z. Summed over y the increases
are at most (t+d)(exp(x)−1)C(D) since each tracked row has t+d targets.
Cancellation would give

    b(2k+1−t)d ≤ (t+d)(exp(x)−1).

But t−k≤dL≤xt/16, d≤xt/8 and exp(x)−1≤x(1+2x).
Substitution reverses the strict comparison for 0<x<1/8.
This proves the shifted estimate. For any 0<c<1/2 take x=(1−2c)/16
and absorb Nd for large d. At a deficient maximum put a=√2+ε,
c=1/a² and d=m−s. Then d≥a√n, forcing s≥cd²≥n.

## 4. Two shores

In a stable class take a largest subset W of a reference state such that
restricting to states keeping W preserves stability. Every target outside
the targets of W is free somewhere in that subclass. Otherwise fix its
reference edge as in section 1. On t positions with h≥1 omissions and
a set V already fixed, t≥|V|+(h−1)d+f(d). For h=1 compress V.
Otherwise suppress one missing color and form W in the restricted class.
At least |V|+d edges of the suppressed color avoid the t−|V| other
positions. Their targets must belong to W, since a free one would allow
an escape or displace a fixed edge before suppression. Induct with W.

Suppose s is the global maximum among s+h rows of size at least
s+d, with h≥2 and d>0. Start with a maximizing selection and just one
of the h missing colors. This gives a closed witness, so f(d) is finite. In the splitting above a=s−|W|≥f(d) by compression. Delete the
a+1 colors of this first group and its a left positions. Reverse the shores
and prescribe the |W| remaining right positions. Every remaining row has
at least |W|+d edges. An escape would use one extra right vertex.
Choose the first group's assignment avoiding it, and discard W from that
assignment. Combining gives s+1 distinct representatives, impossible.
Thus |W|≥(h−2)d+f(d). Adding the two bounds gives s≥(h−2)d+2f(d).
Equivalently, Lean proves s≥(h−2)d+2k for each k with `Lower d k`.

When m=n, d=h. With a=1/√2+ε and c=1/(4a²)<1/2, large h give
n≥(1+2c)h²−h≥4ch². For h below a fixed cutoff K the same final
inequality h≤a√n holds once n≥4K². This also covers h=0 and h=1.

## 5. Multiplicity

Fix a real μ≥1. Consider a closed witness on t positions with t+1 rows
of size at least t+d, d≥1, in which each endpoint pair occurs in at most
μ rows. We prove d≤1300 μ log²(2t).
Induct on t. Write L=⌈18 log(2t)⌉≤21 log(2t). The case d≤2L follows
from log(2t)≥1/2. Track t+d targets per row as before.
A stage consists of deletions D with tracked losses at most L and a
closed witness on t−f original positions and t−f+1 original rows after
also deleting a set Z of at most f targets. The parameter left is at least
d−L. If D is empty and f>0, induction at the original parameter suffices.

For fixed D take the largest feasible f. Every symbol can be free in
some state of this witness, since a permanently occupied symbol allows
another compression. Deleting y and compressing the gᵧ rows with an
edge to y outside the remaining positions gives a stage with f+gᵧ
whenever the new tracked losses fit. In particular at D empty an original
exterior frequency at least t/(16μ) immediately gives the required
reduction. Assume all original frequencies are below this threshold.

Choose the stage maximizing (d+f)^16/C(D), now using x=1 in C.
At fixed D this maximizes f. Comparing with the initial stage gives
C(D)≤(2t)^17<exp(L), since d≤t. All single additions fit.
If 16μf<t, count exterior targets over the surviving rows before deleting Z.
Each has at least d+f−L exterior edges. Each target in Z costs at most
t/16 original exterior occurrences and μf further occurrences in the f
removed positions. This is exactly where the multiplicity hypothesis
enters. Thus

    ∑ gᵧ ≥ (t−f+1)(d+f−L)−ft/8 ≥ t(d+f)/3,

summing over y outside D. On the other hand optimality and
(1+u)^16≥1+16u for u≥0 give

    16 gᵧ C(D) ≤ (d+f)(C(D+y)−C(D)).

Summing, the right side is at most (d+f)(t+d)(e−1)C(D),
strictly less than 4t(d+f)C(D). This contradicts the lower bound.
So a stage removes f≥t/(16μ) positions at cost at most L.

Put s=t−f. Since d−L>0 we have s≥1. The log difference
log(2t)−log(2s)≥f/t≥1/(16μ) follows from log u≤u−1 at u=s/t.
The difference of the two bounds 1300 μ log² therefore covers
21 log(2t), closing induction. At a deficient maximum s<n use d=m−s.
Monotonicity gives a contradiction whenever m≥n+1300 μ log²(2n).
This implies both listed multiplicity results, using log(2n)≥1/2
for n≥1. At n=0 the rainbow is empty.
