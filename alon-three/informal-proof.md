# Hitting maximum independent sets in three-colorable graphs

## The cube seed

Join binary words of length $m=2(r+2^{36})$ when their Hamming distance
exceeds $2r$. An independent family therefore has diameter at most $2r$.
Kleitman's diameter theorem gives the size of a largest such family as
$\sum_{j=0}^r\binom mj$, attained by every ball of radius $r$.
Here is the induction used in the proof. At dimension $2r+1$, each
complementary pair contributes at most one word. Radius zero allows
only one word. In higher dimensions, compress toward a zero first bit
by flipping that bit and one other bit whenever the destination is absent.
For each choice of the second coordinate and its starting value, apply
the move simultaneously. A pair whose distance could increase agreed at
both positions. The other word either moves too or has its flipped image
in the old family, so the diameter bound persists. At closure the two
first-bit slices have diameters at most $2r$ and $2r-2$ after removing
that bit. Induction and Pascal's identity give the ball bound.

The ball falls short of half the cube by at most a fixed number of
middle layers. The central binomial coefficient divided by $2^m$ tends
to zero. Choose $r$ so the density exceeds both $c$ and $1/3$.
For any collection of at most 35 forbidden words, group coordinates by
the bits they display across that collection. Choose a center with zeros
and ones as evenly balanced as possible in each group. There are at most
$2^{35}$ groups, so every forbidden word has distance at least
$(m-2^{35})/2>r$ from the center. The resulting optimum avoids them all.
The same dimension and radius work for any positive number of disjoint
copies. Silence costs at least one site per copy.

## Choosing a message

Assume that every nonempty induced subgraph on $U$ contains an independent
set of size strictly greater than $|U|/3$. For the cube, average the
intersections of $U$ with the balls about all centers. By symmetry of
distance each word belongs to as many balls as there are words in a ball.
Thus the average intersection has size greater than $|U|/3$.

Over each vertex put three sites, one per color. Two sites are adjacent exactly
when their base vertices are adjacent and their colors differ.

In an independent set, bases used in multiple colors are independent and have
no neighbors among bases used once. If the latter set is nonempty, an
independent subset of more than a third of it can join the former bases.
Lifting that union in all three colors strictly improves the original choice.
Consequently every optimum is the full lift of a base optimum.

Assume also positive independence number and hitting number at least 36.
Partition a minimum transversal into four parts of at least nine vertices.
To request one part, forbid the other three parts and the projections of
eight or fewer erased sites. Fewer base vertices are forbidden than the
minimum transversal size. A surviving optimum lifts to a witness carrying
only the requested marks. Every optimum reports some message in two colors,
so silence costs at least one site.

## Filling and charging

A frame keeps contacts from the exterior to slots. Its cap bounds the exterior
selection plus arbitrary contact-free subsets of at most the block optimum
size in each slot. Restriction therefore bounds every independent set in the
filled graph. A successful frame witness leaves few enough forbidden sites in
each selected slot for block selection to attain the cap.

Two reporting colors exclude a contradictory assertion of any color. The
same argument excludes star reports when a marked target is occupied.
For a false clause the block is then silent. The checked charging lemma
sums those losses. The installed short-clause tester guarantees enough
false clauses to pay for each active sender's assigned sites.

## One filled rise

An omitted unit has one job per site coordinate. A single retained sender
assigned that job covers the coordinate in every copy of the omitted unit.
Decoding bounds arbitrary independent sets, including those whose records
have high interference. For attainment, pad the units damaged by erasures
or extra deletions to exactly the omission budget. The assignment
gives a record with low interference. Each retained block can then honor
its request while avoiding both erasures and marked sites. Only nonsenders
expose their messages externally, so the silence penalty comes from them.

In the tower after the first rise, sparse allocation marks at most
$500(48v)^2$ sites per retained unit. This
fits the reserve $10^7v^2$. The filled step proves the new optimum and
the precise failure event. The same sender set and tester are retained for opening slots.

## Iterating the rise

For the first rise choose a large $w$ and a prime $2^{16w}<p\le 2^{16w+1}$.
Use a seed made of $H=2^w$ copies, with $a$ sites altogether. Each unit
contains $D=(2^{16w})^{500000}$ copies of that seed. Omit $H$ units.
The starting scale for the later tower is $v=10^7w$.

The seed has reserve four. To meet this tighter constraint, index units by
pairs in the field of order $p$, interpreted as both points and lines
$y=ux+b$ with parameters $(u,b)$. Embed $J=\lfloor p/(2a)\rfloor$
disjoint sets of $a$ horizontal coordinates in the field, one coordinate
per site in each set. Choose one set for each omitted line. Its points
above the chosen coordinates serve as senders for the corresponding sites.
For a given omitted line, at most one choice hits any specified other
line, since two distinct lines intersect at most once.

Among the $J^H$ assignments, at most $2H^2J^{H-1}$ place a sender on an
omitted unit or on another omitted line. Avoiding the latter also prevents
sender collisions. At most $p^2\binom H5 J^{H-5}$ assignments let five
omitted lines send points onto one retained line. For sufficiently large
$w$, each bound is less than half the total, using $a\le 2^{2w}$.
Thus the senders can be distinct and retained with at most four marked
sites per retained line. The first rise produces reserve $\lfloor H/4\rfloor$
and silence penalty $p^2$.

For subsequent rises use $b=500000$ and a fixed sufficiently large scale
multiplier $C$. Start above the desired density. At scale $v$ the margin
over the working density is greater than $2^{-v}$. The drop in the required
margin at scale $Cv$ pays for the omitted units.

Write $T=2^{16v}$, $D=T^b$, $M=\lfloor2^{8v}/4\rfloor$ and
$q(v)=2^{-80(b+1)v}$. At any fixed site rate up to the initial ceiling,
a copy fails with probability at most $q(v)$. A unit fails only if one
of its $D$ copies fails. Distinct units use independent trials. Failure of
the rise requires at least $M+1$ failed units, so a union bound gives
$$
(TDq(v))^{M+1}\le 2^{-vM}\le q(Cv)/4.
$$
The last inequality holds at all sufficiently large scales because $M$
grows exponentially in $v$. Separate trials for exterior sites and whole
slots give the same estimate for an unfilled frame.

A transversal must exceed twice the deletion reserve. This already
implies a power bound at the orders of raised blocks. The linear bound
requires the shared layouts in the descent.

## Descent

Opening a slot converts contacts at promoted sites to edges and preserves
the cap by grouping the physical sites within each opened copy. A
reservation witness lets the inner frame avoid forbidden sites. A shared
placement also respects the cap when each record bundle is contained
in its scheduled copy. The directory assigns physical
names to the marked positions. The tester certifies the allowed schedules.
Within each scheduled copy, disjoint embeddings combine local successes.
The omission quota pays for exceptional units and units without a usable
presentation. Thus failure forces many unusable units in every schedule.
Opening the remaining slots preserves proper coloring and the size bound.

## Erasures

Each physical list receives independent trials. For slots, a trial uses
the filled block or the reopened frame according to the sender set.
A bad trial for either part has mass at most a quarter of the next slot
rate. For exterior sites, restrict independent coins to each color class.
The exponential tail bound and a union bound over sets of lists control
the event that too many lists have excessive losses.

The coupling lemma compares prescribed counts with random counts on common
orderings. If the random counts dominate with probability at least one half
and failure is monotone, the fixed failure probability is at most twice
the random one. To see why domination holds on a unit without excessive
losses, the erasure law gives the first and second moments of the count
on a list. Distinct indicators have zero covariance, so the variance is
at most the list length. On each of the slot list and the three color
lists, the gap below the mean has square at least eight times the length.
The probability of falling short is at most $1/8$ on each list. A union
bound makes the probability of simultaneous domination at least $1/2$.

We bound the failure probability of one fixed layout over all physical outcomes.
Let $Y$ be the child failure exponent, so one unspoiled presentation
fails with probability at most $2e^{-Y}$ over a random ordering. There
are $2^\tau$ units, $2^s$ schedules with $s=\lfloor\tau/v^4\rfloor$,
and a finite menu of presentations for each unit. The scale bounds
make the menu size times two at most $e^{Y/2}$ and the unit count at
most $e^{Y/6}$. Thus the chance that any presentation of a particular
unspoiled unit fails is at most $e^{-Y/2}$.

Set $h_0=2^{\tau-1000v^2}$. Failure requires at least $2h_0$ unsuccessful
units per schedule. Except on the excessive-loss event at most $h_0$
of these can use spoiled lists. Choosing $h_0$ unspoiled units costs at
most $e^{h_0Y/6}$ choices. Conditional on the physical losses, independent
shuffles therefore bound failure by $e^{-h_0Y/3}$ per schedule and by
$e^{-2^s h_0Y/3}$ for all schedules together.

If the child exponent is $Y=N/2^{z'}$ at order $N$, put
$R=2000v^2+\max(0,z'-s)$ and $X=m/2^R$ for the new order $m$.
The order estimate $m\le 2^{\tau+1}N$ gives $2^s h_0Y/3\ge 2X$ at
the chosen scales. The physical list tail bound also gives probability
at most $e^{-2X}$ for excessive loss. Since $X\ge1$, their sum is at
most $e^{-X}$.
Averaging over shuffles then fixes one layout with the required bound on
the probability of failure over physical outcomes. This order of choices
lets the graph be fixed before any hitting set is chosen.

## Every sufficiently large order

Choose an intermediate density strictly between $\max(c,1/3)$ and $1/2$.
Start with $y=\lfloor\log_2 n\rfloor$. At scale $v$, reserve $2^{y-v-2}$
vertices before dividing the target order by $2^τ$ and rounding down.
The invariant allows an order shortfall of $2^{y-v}$ and controls the
loss in the optimum. When $y>v^{10}$ the child has parameters $Cv$ and $y-τ$.
Its height is strictly smaller and remains at least $(Cv)^8$.
The integer potential from Bucić and Codex at twice the growth parameter,
reduced by $v+2$, bounds $R$ above at each step. At $y\le v^{10}$
the recursion stops with disjoint copies of an open frame. A union bound
over these copies fits the terminal exponent allowance. At the root the potential has a bound independent of $n$,
and a single positive erasure rate works for both sites and slots.

Suppose erasing a prescribed set of objects has mass at least $p$ raised
to its size, for $0<p<1$, and failures have mass at most $e^{-an}$ for $a>0$.
The objects belonging to a transversal of size $h$ number at most $h$.
Erasing all of them forces failure, so $p^h≤e^{-an}$ and
$h≥an/(-\log p)$. Padding by joining across colors preserves optima if
every resulting color class is smaller than the old optimum. At most
doubling the order costs at most a factor of two in the exponent.

Hajnal's intersection bound gives a transversal of size at most two at
independence density at least one half. In particular this applies to
bipartite graphs. Once the linear bound exceeds two, a three-colorable
graph satisfying it has chromatic number exactly three.
