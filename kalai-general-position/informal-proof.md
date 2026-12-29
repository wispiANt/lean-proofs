# Dimensions of Tverberg loci in general position

The two numerical parts of the argument concern the **codimension of
a hypothetical deficient cell**. Bounding this parameter suffices in
all ambient dimensions. The sections below follow the files under
[GeneralPosition](GeneralPosition/).

## 1. Reduction to a maximal cell

Write $n=|X|$. A choice of $r$ disjoint parts with a common point in
their convex hulls can be completed to a partition by distributing the
unused points. The common point persists. Thus the definition of $T_r$
agrees with the partition formulation. It is a finite union of convex
polytopes. Its nonempty dimension is the maximum of their dimensions.

First establish nonemptiness for $n\ge(r-1)(d+1)+1$. Homogenize each
point $x$ to $(x,1)$ and use $r-1$ blocks of length $d+1$. The offers of
one point are its homogeneous vector placed in any one block, and
the negative of the vector repeated in all blocks. Their sum is zero.
Colourful Carathéodory chooses one offer per point with zero in the
convex hull. For this lemma, minimize distance to zero over the finite
union of colourful hulls. A positive minimum would give a supporting
hyperplane. An independent positive support in it misses a colour,
and that colour has an offer on the origin side, contradicting minimality.
In the resulting combination of offers, the total homogeneous vector
for each block choice equals that for the negative choice. Last
coordinates give equal positive masses. Division by this common mass
gives the desired point. See Colorful and Tverberg.

At order one an independent subset of size $\min(k,d)+1$ gives a
simplex of the requisite dimension. For larger orders restrict to
exactly $(r-1)(d+1)+\min(k,d)+1$ points, using monotonicity of the locus.
We may now replace $k$ by $\min(k,d)$. The case $k=0$ is settled by
nonemptiness. This also handles ambient dimension zero.

For $x\in T_r$ intersect **all** hulls of subsets of $X$ containing
$x$ in their hull, obtaining $K_x$. This cell is contained in $T_r$
and contains $x$. Only finitely many such cells occur. Choose one of
maximal dimension $a$, and suppose $a<k$. Write $H$ for its direction
space and $m=d-a$. A support is an independent set representing $x$
with strictly positive barycentric coordinates. Choose disjoint supports
$A_i$ maximizing $\sum_i(r+1)^{|A_i|}$. This score prioritizes larger
supports. Put
$$
b_i=d+1-|A_i|,\qquad C=\sum_i b_i.
$$
The unused points number $C-d+k\ge C-m+1$. Keep a pool $U$ of exactly
$N=C-m+1$ of them. These choices constitute the data of Failure. See
Reduction, Cell, Packing, Pool and Failure.

## 2. The determinant constraint

Pass to the space $V=\mathbb R^d/H$. Each row has a quotient map to
the space modulo the direction of $A_i$, of dimension $b_i$, since
$K_x$ lies in its hull. General position implies that up to $b_i$
distinct unused points, translated by $-x$, have independent images
in that row. If a vector has a nonnegative representation in each
row using mutually disjoint sets of unused labels, it is zero in $V$.
Indeed a sufficiently small motion in that direction preserves all
the representations after enlarging the parts. A transverse motion
would give a larger-dimensional patch in $T_r$. See Motion, OffRow,
Failure.no_transverse and Quotient.

The stacked map of $V$ into the direct sum of the rows is injective.
Modding out its image leaves $C-m=N-1$ coordinates. An unused vector
has one offer in each row, with the sum zero in this last quotient.
To work on nearby generic data, first restrict each row to at most
$b_i$ labels. At the original data, the displacement must vanish, and
independence then forces the coefficients in each reduced row to vanish.
A sequence of nearby nonzero solutions, normalized in the joint space
of displacements and coefficients, would have a subsequence converging
to a unit solution at the original data. Finitely many reduced assignments
suffice, so one neighbourhood works for all of them. Conic reduction
on the perturbed data preserves the displacement and disjointness while
reducing any assignment to these sizes. See Stability and Quotient.

Omit one label. For a regular target, sum absolute determinants over
choices of one offer for each remaining label whose positive cone
contains that target. This weight is constant across chambers. At a
facet, fix the other columns. The signed jump is a sum of determinants
linear in the last offer and vanishes because those offers sum to zero.
The argument groups simultaneous crossings and also handles singular
choices. A nonzero basis gives positivity. Approaching the negative of
an omitted offer produces a nonnegative dependence. The no-motion
condition constrains the corresponding row relations. Minimal positive
relations in a row are circuits of size $b_i+1$ by independence.
The circuit existence argument passes back to the original data.
See Chambers, Determinant, Degree, Limit, Deletion and Circuit.

For the joint count, Average sums the column exchange identities over
orders of the unused labels, including the omitted position. Permuting
a chosen slot with that position makes the individual contributions
cancel. This yields a positive weighted relation in $V$ on the generic
data. If $C<2m$, then $N\le m$ and generic independence contradicts
this relation. Thus $C\ge2m$ and $N\ge m+1$.

## 3. Anchors and rank bounds

On a neighbourhood where signs and contributing bases are fixed,
the determinant sums are polynomial along lines. Continue the resulting
identities to specialized coordinates. The weight for an omitted label
is independent of its vector. This permits substitutions even where
the original choice of contributing bases would change.

A blocker meets every positive circuit of a row. The deletion identities
give distinct representatives for small blockers even after deleting
one label. In particular, if $u\ge1$, $|D|\le u$, $qu\le m$ and $q+u\le m$,
fewer than $u$ rows of rank at most $q$ can all be blocked by $D$.
The simultaneous selection result reserves disjoint circuits, called
anchors, on any collection of rows with $\sum_i(b_i+1)\le m+1$.
See Colours, Palette, Anchors and Sparse.

For the rank estimate, expand a determinant in scalar row coordinates.
The ordered substitutions select contributions meeting specified slots.
For a group with a single donor, recolour its circuit and specialize the
row map so that assigned projections agree. A competing deletion of
the same colour would have to cover the chosen colours while avoiding
the vector now projected to zero. The isolation lemma rules this out.
Balance then forces the isolated contribution to vanish unless the
row meets the triangular bound. Counting single donors in a dual basis
shows that among any $m$ slots at least $3m-C$ lie in rows satisfying
$\binom{b_i+1}{2}\ge3m-C$. In particular, for a maximum rank $B$,
$$
C+\binom{B+1}{2}\ge3m,\qquad
C+\binom j2<3m\ \Longrightarrow\ \sum_{b_i\ge j} b_i\ge2m.
$$
See Orders, Saturated, Isolate, Recolour, Donors and Exit.

## 4. From support changes to numerical bounds

A circuit in a row quotient allows an exchange. Start at the old
positive representation and move toward one using the circuit. Stop at
the first zero among the old coefficients. Call the positions lost
there the drops. The endpoint gives a new support. Maximality of the
packing score limits the size of any replacement made with the other
rows fixed. General position makes two distinct supports of $x$ span
the ambient space together. Comparing the normalized coordinates
restricted to $H$ bounds which old positions can drop together.

Two counts are needed. For a row of rank $s$, fix one anchor and test
the other inputs individually. If there are $L$ candidate labels
including the anchor and $t$ old positions available to drop, the
separate-extension hypotheses of Row.group_bound give
$$
s L\le \min\{t(t-1),(m-s)(m-s+1)\}.
$$
With the full unused pool one can use common prices instead. A supporting
linear form interpolates the prices on a tight circuit. Pinning an old
position fixes the correction to this form. Two tight circuits dropping
the same pair would give incompatible interpolations, by general
position. This permits charging distinct ordered pairs. Applied to the
original packing, the result is
$$
s(s+1)(N-s)\le(m-s)(m-s+1).
$$
See Coordinates, Switch, Ties, Pairs, Separate, Interpolate, Pins, Price,
Common and Original.

Combining this inequality for a largest row with the exit bound gives
$1707m<1000(N-1)$ and $500s(s+1)<293m$ for every row. The rank-one
path argument in Ones shows there are fewer than $2m$ rank-one rows.
Since $C\ge2m$, some row has rank at least two. The second inequality
then forces $m\ge11$.

A release at row $i$ has a witnessing packing that frees the chosen
old position and avoids the forbidden labels. It keeps the protected
rows and every row of rank below that of $i$ fixed. Different candidates
can use different witnesses along a path. In a system, each list consists
of $d+2$ points in the allowed ground set and is the union of two
supports of $x$. The lists must all be disjoint at once. A strict
release is a label whose deletion still permits such a system, possibly
with different lists. A floor $c$ requires every support in every
simultaneous disjoint family of supports for these rows in the ground
set to have rank at least $c$. See Paths, Interior and Systems.

For a chosen receiver, keep the paid inputs fixed and rearrange the
other lists. A pin is an old position dropped by a tight change using
the paid inputs. Let $v$ be the number of pins minus the number of
distinct restricted profiles on those pins. For example, two pins with
the same profile contribute one unit of excess between them.
At threshold $j\ge2$ the greedy step either buys an input and increases
this excess by at least $\max(0,c+2-j)$, or bounds $j(j-1)L$ by both
$t(t-1)$ and $v(v+1)$, where $L$ counts candidates and $t$ counts
strictly releasable receiver positions. Summing the costs until the
threshold changes gives the price iteration. Subtract the paid labels
from the budget before the next application. See Receiver, Pairs,
Greedy, Budget and Plan.

## 5. The finite part

For $11\le m\le399999$ the proof uses closed integer intervals
$[a,b]$. The key proposition is Scalar.Excluded: for any $d,r,k$
a failure with $a\le m\le b$ gives a contradiction. Each test uses
bounds valid throughout its interval. For example, the pool size is
at least $a+\lceil707a/1000\rceil+1$, while the rank-$c$ pair capacity
is bounded above by $(b-c)(b-c+1)$ for the relevant ranks.

Starting from a maximum rank bound, descend through bands of high
ranks. Keep an upper bound $T$ on the number of rows above the current
cutoff $e$, an upper bound $P$ on $\sum_i(b_i-e)_+$, and a lower bound
on the unused pool. To justify a proposed count $t$ for the next
band, test what the price iteration would force with too many rows.
Account for the anchor cost and the held labels at each step. Passing
from $e$ to $c-1$ increases the tail bound by $(e-c+1)t$.
The exit inequality supplies the new pool bound. Stages proves the
transition and its iteration, including bands with no rows.

Let $q\le6$ be the final cutoff, $H$ the number of rows above it,
and $n_0$ the certified lower bound on the pool size. Since $N=C-m+1$,
the total rank $D$ of the low rows satisfies
$$
D\ge n_0+a-1-qH-P>0,\qquad 0\le H\le T.
$$
For $i=q,\ldots,1$ choose the larger root in
$$
v_i^2=i\sum_{i\le b_j\le q}v_{b_j}.
$$
If rank $i$ occurs $d_i$ times, this reads
$v_i^2=i d_i v_i+i v_{i+1}^2/(i+1)$ with $v_{q+1}=0$.
Thus an unoccupied rank cannot give a positive maximum. Write
$V=\max_{1\le i\le q}v_i$ and choose an occupied rank $s$ attaining it.
Starting at $q$, bound the rank sum from $i$ through $q$ by a linear
combination of $v_i$ and $V$. At each step the displayed recurrence
lets us absorb $i d_i$ by completing a square. Ideal and Mass give
$D\le\kappa_q V$, with successive constants
$$
1,\quad 3/2,\quad 15/8,\quad 13/6,\quad 1849/768,\quad 2507/960.
$$

With grid scale $S=100000$, choose the certified integer $Z$ with
$\kappa_q Z\le S(n_0+a-1-qT-P)$. Scale sets $z_i=Zv_i/V$.
Then $z_i^2\le Si\sum_{i\le b_j\le q}z_{b_j}$, and at the maximum
$s\sum_{s\le b_j\le q}z_{b_j}=ZV\ge ZD/\kappa_q$.

Depth bounds releases at an unblocked row of rank $i$ from below by
$F_h z_i/S^2$ with at most $h$ protected earlier rows of ranks at most
$i$, and at most $h(i+1)$ forbidden pool labels. Start with factor zero
at the deepest level and descend to $h=1$. A common-price estimate
can suffice directly. Otherwise protect the current row and reserve
its anchor. Apply the next level to unblocked, unprotected rows of
ranks $i$ through $q$. With $u=(h+1)(i+1)$, the exchange estimate
allows losses for at most $h+1$ protected rows and $u-1$ blocked rows.
Each lost weight is at most $z_i$ for the former and
$\sqrt{q/i}\,z_i$ for the latter, by the nested sums. Combining the
remaining weight with the available pool gives a lower bound on the
square of the release count by the pair inequality. The grid tests
certify the desired factor at every rank, checking quadratic inequalities
at the endpoints and, when needed, at the interior minimum.

Finally exchange at the chosen rank $s$. Put $W=F_1 Z/S^2$.
For unblocked high rows use the common-price bound of at least $E$
releases, where $E^2\le(q+1)(q+2)(n_0-s-1-B)_+$ and $B$ bounds
all ranks. Count only $\min(W,E)$ per high row. Mixed charges at most
$(s+1)W$ for the protected row and possible blockers. Using the
maximum-weight inequality above, the pair capacity would require
$$
s n_0+W D/\kappa_q+sH\min(W,E)-s(s+1)W\le(b-s)(b-s+1).
$$
Substitute the lower bound on $D$. The left side is affine in $H$,
so strict failure of this inequality at $0$ and $T$ suffices. First
and Low apply these tests for every possible maximizing rank.

Interval assembles the soundness lemmas. Expand reads integers from
each witness and constructs an application of Scalar.certify with a
proof by reflexivity. Its type requires the Boolean interval test to
reduce to true. Thus even the reconstructed breakpoints must pass the
checks. The generator need only find sufficient witnesses. It has no
role in the proof of coverage. Scalar.join takes exclusions of $[a,b]$
and $[b+1,c]$ to one of $[a,c]$. There are 1,649 interval proofs in
43 Range modules, joined by Finite.

## 6. The unbounded part

Let $m\ge400000$. For a system with $t$ rows and floor $c\ge7$,
assume $ct\le m\le64c^2t$ and at least $2m/c$ spare labels. When
$m>10^{36}c^8$, Tree gives at least $ct^2/16384$ strict releases.
Here is how the estimate avoids dependence on a finite cutoff for $m$.

Choose the least $q\ge8$ with $m\le2^{2^q}$. The width of layer
$\ell$ is
$$
\left\lfloor\frac{t}{2q}\right\rfloor+
\left\lfloor\frac{t}{2^{q-\ell+2}}\right\rfloor .
$$
Their sum is at most $t$. Cut off a layer, leaving the later lists
free to change. A first-layer witness records the row and spare labels
it uses. Bound how many witnesses use any one resource. At the next
layer select two witnesses with disjoint resources and combine them
with a drop in a parent row. Counting incidences with small hitting
sets bounds the exceptions. This gives a new collection of releases
whose witnesses can again be combined. See Ticket, Attach, Prepare
and Extend.

For clarity, let $w$ be a child layer width and $s$ its number of
certified releases per row. Promotion allows the least integer $p$
with $cws\le16p^2$ as the new number per row. LayerSize maintains
$m\le25s^2$. For $j$ remaining levels TreeLoss uses the denominator
$L_j=512\cdot2^j4^{2^j}$. The identity
$L_j^2=16\cdot2^{j+4}L_{j+1}$ and the width lower bound propagate
$ct\le L_j s$. At the top $L_0=2048$ and the width is at least $t/8$.
Multiplying gives the claimed estimate. The real-valued request in
Tree follows by taking $t$ equal to the actual number of rows and
using monotonicity.

Write $P_e=\sum_i(b_i-e)_+$. For $c\ge24$ set
$$
g=1.03\,c^{1/400},\qquad \tau_c=g/(c-7)^2,\qquad t=\tau_c m.
$$
Descend from the maximum rank, maintaining $P_c\le0.08m$. If more
than $12+t$ rows have rank at least $c$, select $\lfloor t\rfloor+13$
of them. Their anchor cost is at most $P_c+(c+1)(13+t)\le0.186m$,
using the rank bound $c\le0.00122m$ from §4 in this range and the
bound on $(c+1)\tau_c$ in Far. This gives lists with floor $c$,
at least $1.51m$ spare labels and at most $m/c$ rows.

Suppose every floor-$c$ system with between $u\ge t$ and $m/c$
rows and at least $p$ spare labels admits at least $yt$ strict
releases. In a system with one more row required and spare budget
$p+m/8$, fix a receiver and apply that estimate to the remaining
system after purchases. The price iteration at threshold $c-6$
costs at most $m/8$ since the excess gain is at least eight. As
$(c-6)(c-7)yt\ge gmy$, each receiver support defining an edge has at least
$y'=\sqrt{gmy}$ strictly releasable positions, and $y'<m$.
Disjointness of the lists now gives at least $y't$ strict releases.
This is the step from Credit to Amplify.

For $m\le10^{36}c^8$, start with $y=1/200$ and $p=m/200$ from spare
labels alone, since $t\le m$. Otherwise use $y=ct/16384$ and $p=2m/c$
from Tree, since $m\le64c^2t$. Starting with $u=t$, the selected system
can afford respectively $l=12$ or $l=10$ steps. Seeds verifies
$m\le y g^{2^l-1}$ for the initial $y$. Each square-root step preserves
this inequality with $l$ decreased by one, forcing the last bound to
reach $m$, a contradiction. Thus at most $12+t$ rows have rank at
least $c$.

To close the induction, put $B=\max(23,\max_i b_i)$ and
$R_c=(400/399)\,1.03\,c^{1/400}/(c-7)$. FarTail starts with $P_B=0$
and uses $R_{c-1}\ge R_c+\tau_c$ to maintain
$P_c\le12(B-c)+mR_c\le0.08m$ down to 23. The rank sum above 23 is at
most $24P_{23}<2m$. The exit estimate in Upper therefore gives
$1000C\ge2999m$ and $1000N\ge1999m$.

For $23\ge c\ge8$ count rows of rank at least $c$. For $c=7$ count
only rank exactly seven. Again suppose the count exceeds $12+t$,
now with $t=\alpha_c m$. Here $\alpha_c=D_c/A_c$ for the entry
$\mathrm{MiddleBound}\ c\ A_c\ D_c\ U_c$ in Plans, where $U_c$ bounds
the excess rank of this group above $c$ in millionths of $m$.
Select $\lfloor t\rfloor+13$ rows.
Plans supplies a sequence of at most twelve steps for each starting
regime. Each step chooses a threshold $j$, certifies the price and
requires the new per-row bound squared to be at most $j(j-1)$ times
the previous total release bound. Ladder sums the costs and Middle
checks the budget and the final bound of at least $m$. Take applies
this contradiction to the selected rows. In particular
$\alpha_8=1/24$ and $\alpha_7=1/16$. Descent adds the count bounds
for $c=23$ through $8$ to the tail at 23, giving $1000P_7\le236m$.
The rows of rank exactly seven and those of rank at least eight
supply two separate groups.
Retain reserves anchors and discards lists meeting protected labels.
Transfer and Groups turn the strict releases into joint supplies
available to the low ranks.

At path depth $K$, let $\ell_i$ be the number of rank-$i$ rows
less $8K$, truncated at zero. From each of the two group sizes subtract
$7K+13+m/3000$, again truncating at zero, to get $u,v$. For ranks one
to six, Two solves in descending order for the larger roots
$$
x_i^2=i\left(16u^2+24v^2+\sum_{j=i}^6\ell_j x_j\right).
$$
The quadratic supply term in `Two.bonus` uses weights 16 and 24.
The coefficient 7 mentioned above that definition belongs to the
linear term $7(u+v)$ in `Two.Bound`. It counts seven units for each
remaining row in either group. The excess rank above seven is accounted
for by $P_7$. The larger roots satisfy $x_i\ge i\ell_i$.
If all six roots are at most $1.001m$, Total contradicts
the lower bound on $C$. Otherwise a largest root occurs at an occupied
rank. Starting there, Flow propagates the release estimate down the
chosen path depth. Rate bounds the loss over that depth. The required
release count exceeds capacity, giving the other contradiction in
LargeLow. This proves Failure.beyond_finite without any upper bound on
$m$.

## 7. Summing the dimensions

The two ranges now exclude every failure. For the sum, let $S_j$ be
the sum of shifted dimensions through order $j$. Induction gives
$S_j\ge\min(n,j(d+1))$. The initial sum is zero. Once the minimum
is $n$, nonnegativity suffices. Otherwise apply Reay at order $j+1$
with $k=n-j(d+1)-1$. The increase is at least $\min(k,d)+1$, exactly
the increase of the minimum. Taking $j=n$ and removing the $n$ shifts
gives Kalai’s inequality, also for $X=\varnothing$. See Cascade and
Solution.
