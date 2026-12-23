# From three cross families to the biased conjecture

For two and three common points the arguments below prove separate
power sums and the sharp product classifications. Their endpoint values
are $(1+√17)/8$ and $(1+√21)/10$ by rationalizing the denominator.

For $t≥4$ the denominator is at least four, so the common bias is at
most half. Apply EF.biased_theorem and EF.optimizers with three rows.
With $q=(1-p)/p$, the threshold is
$T=((1+q)^3-1)/q-3=p^{-2}+p^{-1}-2$.
Since $4T+9=(1+2/p)^2$, comparing positive square roots gives
$t≤T$ with equality exactly at $p=P(t)$. Equivalently
$(t+2)p^2≤p+1$.

Write $u=n-t$. Each maximizing block has $l$ free coordinates and three
balanced omission caps summing to $u-l$. When $u≥3$ the winning free
counts are $u$ alone for $t<T$, and $u,u-3$ at the tie. For $u<3$,
EF.Weighted.peak_sets applies because the last cap index is zero and
the difference there is $t-T≤0$. Its image consists only of $u$.
**Alternative argument (not formalized)**. For $u=1,2$ the exceptional candidate at zero has ratio
$[p^3(1+nq)]^u<1$ since $n<t+3$ and
$p^3(1+(t+3)q)-1=(1-p)((t+2)p^2-p-1)≤0$.

Balanced caps differ by at most one, so totals zero and three force
constant caps zero and one respectively. These give exactly the stated
common blocks. Conversely each is cross because at most three points
of the second block can be missed in total. The star has mass $p^t$
by independence, fixing the optimal product at $p^{3t}$. The second
model has mass $p^{t+3}(1+(t+3)q)$, which ties at the endpoint.
Taking identical rows and using strict increase of cubing on nonnegative
reals gives the single-family statement with both directions of equality.

## A power sum at the critical bias

Write $P=(1+\sqrt{17})/8$, $Q=1-P$ and $m=P^2$. Suppose $n\ge2$.
The measure of a family is the sum of $p^{|X|}(1-p)^{n-|X|}$ over its
members. We first work at $p=P$ with three nonempty families for which
any one member from each row has at least two common elements.

### Change to omissions

Complement every member. The new rows have masses $M_i$ at bias $Q$.
Every cross union has size at most $n-2$. Taking all subsets preserves this
condition and strictly raises the mass of any changed row. Simultaneously
shift from smaller to larger labels in every row, making a replacement
only when the new set was absent. This preserves layer sizes and downward
closure. If the union grows, some row acquired the larger label and a
different row retained the smaller one. The latter row can already supply
the swapped set. Choosing the old set in the first row and this swap in
the second contradicts the old union bound. The sum of all labels in all
members increases with any actual change, so the shifts terminate.

For these rows prove

$$\sum_i (M_i/m)^{b_n}\le3.$$

Use $b_5=47/60$, the intermediate exponents in [Schedule](FW/Schedule.lean)
and $b_n=9/20$ for $n\ge27$. They decrease weakly. The tangent inequality
for $x^{B/b}$ at one shows that a bound at exponent $B$ implies it at
$b\le B$ for positive exponents. Equality at the smaller exponent forces
equality at the larger one.

### A two-row estimate and the base

Put $w_j=\binom njQ^jP^{n-j}$. For two rows the sum of masses is at most
$L_n=\sum_{j=0}^{n-1}\max(w_j,w_{n-1-j})$. In a uniformly sampled disjoint
pair of sizes $j,n-1-j$, both members cannot occur in the respective rows.
Both marginals are uniform by counting completions, so the two layer
densities sum to at most one. The top layer is empty.

At five labels a row's singleton support is a final interval. Order the
three lengths $i\le j\le k$. If $i=0$, the smallest row has mass $P^5$.
If $i=1$, it has mass at most $P^4$. Fixing its last singleton leaves
a two-row bound on four labels for the absent sections, which dominate
the other masses. Concavity gives the strict tests with pairs of equal
masses $L_5/2$ or $L_4/2$ respectively.

Otherwise each set is inside its own support. If $k\le3$, all rows avoid
the first pair. For $k\ge4$ define $E(a,b,c)$ to consist of subsets of
the final $a$ labels whose union with any two singletons from the final
$b$ and final $c$ labels has size at most three. The following triples
of upper families contain the respective rows, by the support inequalities.

| Case | First | Second | Third |
|---|---|---|---|
| $j=2$ | $E(2,2,2)$ | $E(2,2,2)$ | $E(5,2,2)$ |
| $j=3$ | $E(3,2,4)$ | $E(3,2,4)$ | $E(5,2,3)$ |
| $j\ge4$ and $i=2$ | $E(2,2,2)$ | $E(5,2,4)$ | $E(5,2,4)$ |

The [five scalar tests](FW/Five.lean) are all strict. In the remaining case
every row lies in $E(5,3,4)$ and has only sets of size at most one.
Avoiding a fixed pair and allowing at most one omission from five labels
both give mass $m$, since $4P^2=P+1$. Positive weights force full rows
in the two containment cases of equality.

### Sections and the obstruction to equality

Let $U_i,V_i$ be the masses of the absent and present sections at the last
label. Then $U_i\ge V_i$ and $M_i=PU_i+QV_i$. If a present section is
empty its row consists just of the empty set by shifting. The initial
certificate checks $P^{nb}+2(L_n/2)^b<3m^b$, using $n=28$ and the upper
bound 2 for the pair sum in the tail. Here $b=b_n$, $B=b_{n-1}$.

Otherwise one present and two absent sections are admissible one dimension
down. Thus replacing any one $U_i$ by $V_i$ gives a vector with normalized
$B$-power sum at most three. If one row has $U_i=V_i$, the same holds for
the entire upper vector. For a sharp or larger sum all rows must then have
equal sections, by strict increase of powers and nesting.

Suppose instead $V_i<U_i$ for every row. The lower vector has strict
inequality. If the proposed bound fails or ties, interpolate the masses
from $V$ to $M$ until $u_i=(M_i/m)^b$ sum to three, adjusting the upper
sections accordingly. This preserves all section inequalities and keeps
$M_i>V_i$. Define

$$
a_i=QV_i/M_i,\quad X_i=u_i^{B/b},\quad
A(a)=((1-a)/P)^B,\quad T(a)=(a/Q)^B.
$$

The upper and lower section contributions are $X_iA(a_i)$ and $X_iT(a_i)$.
Let $D$ be the sum of the upper contributions minus three. It is positive
by strict increase and power-mean transfer. Each section inequality gives
$D\le X_i(A(a_i)-T(a_i))$. With
$g=\sum_i(X_i-1-(B/b)(u_i-1))$ one has

$$g+\sum_i X_i(A(a_i)-1)=D.$$

### Bounding incidence

Use $d=\min(n,28)$ fixed labels. For a product-measure set the number on
these labels is binomial. Right shifting makes the last degree at least
each chosen degree. Charging a shortfall below rank $k$ to the entire
cube therefore gives

$$
d a_i M_i\ge k M_i-\sum_{j<k}(k-j)\binom djQ^jP^{d-j}.
$$

The left side stays fixed under interpolation and the right side decreases.
For $n<28$ the singleton at the last label also gives $a_iM_i\ge QP^{n-1}$.

At eleven, if at least 30 four-sets occur, keep their contribution above
rank three. For a smaller layer let $x,y$ count four-sets avoiding and
containing the last point. The $4x$ incidences with triples use at most
$y$ distinct triples by shifting. Two distinct four-sets share at most
one triple. Cauchy gives $16x^2\le yx(x+3)$, whence $x\le16$ and
$11y\ge5(x+y)$ when $x+y\le30$. Charge this layer at rate five.
The checker uses the smaller of the two corrected estimates.

### Closed rectangles and exact witnesses

Order the normalized powers from largest to smallest. The largest lies
between one and $m^{-b}$. The smallest lies between $(P^{n-1}/m)^b$ and
one, or has lower bound $3-2m^{-b}$ in the tail. The middle coordinate
follows from ordering and the sum. Each tree bisects a closed interval,
including its midpoint in both children. Empty leaves violate these
constraints. For the other leaves the nearest point to one in each
interval bounds its tangent remainder below by convexity. Upper bounds
on $X_i$ and lower bounds on incidence give an upper bound on $D$.

Choose a grid point $s$ with $0\le s<Q$ and
$D\le X_i(A(s)-T(s))$, allowing zero by monotonicity. If
$0\le t\le1$ and $t(A(s)-T(s))\le A(s)-1$, then
$tD\le X_i(A(a_i)-1)$. For $a_i<s$ use the decrease of $A$.
For $a_i\ge s$, concavity makes $(1-t)A+tT$ at least one between
$s$ and $Q$. Apply the section bound on $D$.
Every score leaf verifies a lower bound on $g/D+\sum_i t_i$ strictly
above one, a contradiction.

The scale is $S=2^{48}$. For exponent $a/b$ the integer witness $t$ at
input $k/S$ satisfies $t^bS^a\le k^aS^b<(t+1)^bS^a$.
Both the input and output round outward. In particular the upper grid
estimate of $T$ uses a ceiling on its input. [Cells](FW/Cells.lean) defines
the tests, [Bounds](FW/Bounds.lean) proves coverage and power enclosure,
and [Rectangle](FW/Rectangle.lean) proves exclusion. The kernel checks
all tree terms, including the one valid for every $n\ge28$.

### Equality and smaller biases

A free coordinate lifts either equality model from the preceding dimension.
Below five, pad by free labels and descend. A padded label cannot belong
to the core since membership can change at every core point. Reversing a
shift preserves a shared core up to exchanging the two labels. In the
ambiguous fibers, disjoint choices of omitted core points leave room for
only one orientation across the rows. Connecting choices by a third row
forces consensus. [Reverse](FW/Reverse.lean) proves this argument for
general omission caps.

AM–GM now gives the product bound at $P$, and equality forces equality
in the power sum. Empty rows give strict inequality. For $p=P^c$ with
$c\ge1$, increase the rows by upward closure. For an increasing family
the measure at $p$ is at most the $c$th power of its measure at $P$.
Induct on sections using convexity of the power function to get
$(1-P^c)x^c+P^cy^c\le((1-P)x+Py)^c$ for $0\le x\le y$.
Equality in the product forces the original rows to equal their closures
and gives a common endpoint model. The five-point mass $5p^4-4p^5$
is strictly below $p^2$ for $0<p<P$. Both stated models meet the
intersection requirement, as three choices can omit at most three core
points in the five-point case. A constant row map gives the diagonal result.

## A fifth-root bound at the transition

Let $P=(1+\sqrt{21})/10$, $Q=1-P$ and $m=P^3$. The identity
$5P^2=P+1$ gives $P^6+6QP^5=m$. We first work at $P$.

Complement every set. Each row now has mass $M_i$ at bias $Q$, and any
three chosen omissions have union of size at most $n-3$. For nonempty
rows we prove
$$
 \sum_{i=1}^3 (M_i/m)^{1/d_n}\le 3,
 \qquad d_6=3,\quad d_7=4,\quad d_n=5\ (n\ge8).
$$
The equality models are three copies of the sets avoiding a fixed triple
or three copies of the sets using at most one of a fixed six-set.
A free coordinate preserves masses and increases the union budget by one.
Thus dimensions below six follow by padding. Each core coordinate changes
membership for some set, so none of the padded coordinates can be in a core.

### Reduction

Close each row downwards. This preserves the union bound and increases
mass strictly whenever a set is added. Shift all rows together to the right.
For $i<j$, move a set using only $i$ of this pair to its mate using $j$
if that mate is missing. The one-label sections become their intersection
and union, so downward closure persists. A violating union after a shift
would still violate on undoing moves unless $j$ disappears while $i$
remains covered by a retained set. That set had its mate present, so use
the mate together with the predecessors to cover both points. This also
contradicts the original bound. Shifts preserve masses and increase the
sum of labels until no effective shift remains.

### Six coordinates

The support of each shifted downset is a final segment. Write their lengths
in order $i\le j\le k$. If $k\le3$, all rows lie in the same three-coordinate
cube. Each mass is at most $m$, and equality requires the entire cube.

If $i\le1$, fix this smallest support as a member. On the remaining
$d=6-i$ points, the other two rows have cross unions of size at most
$r=d-3$. Allowing every extension back to the erased points can only
increase mass. If one projected row has an $r$-set, every such set must
contain the other projected support, of size $s\le r$. The three bounds are
$$
 P^d,\quad P^{d-s},\quad
 \sum_{a<r}\binom da Q^aP^{d-a}+\binom{d-s}{r-s}Q^rP^3 .
$$
There are seven choices of $(d,s)$. Otherwise both ranks are below $r$.
For $d=5$ use the full rank-one bound. For $d=6$ the two rows together
contain at most fifteen pairs, by sampling two disjoint pairs uniformly.
Average the two masses by concavity. The permutation argument below gives
this same bound directly.

For $i\ge2$ and $k\ge4$, test each row against all singleton choices in
the other supports. If $j=2$, the largest row can use at most one of the
first four points. If $j=3$, the only possible two-element member of either smaller row is the pair of last points. The largest row has no two-element member meeting the first three points. If $j≥4$, the only possible two-element member of any row is the pair of last points. If also $i≥3$, even that pair is forbidden. In that case every row is contained in the full
rank-one family of mass $m$, and equality forces all three to be full.

[Six](TT/Six.lean), [Small](TT/Small.lean) and [Base](TT/Base.lean)
verify these containments and the twelve strict comparisons. Each individual
weight uses upper numerators 558258 and 441743 over a million, with lower
numerator 558257 for $P$. Cubing the proposed normalized upper roots checks
them using integers. In the averaged six-point comparison the three bounds
in ten-thousandths are 5583, 12203 and 12203, whose sum is below 30000.

### The last coordinate

Write $d=d_{n-1}$ and $e=d_n$. The sections excluding and including the
last point have masses $U_i\ge V_i$, so $M_i=PU_i+QV_i$.
If some including section is empty, its row contains only the empty set
by shifting. Its mass is $P^n$. The other two rows have union bound $n-3$.

On a uniform permutation take the longest initial segment belonging to
one row and the longest final segment belonging to the other. Their lengths
$i,j$ satisfy $i+j\le n-3$. Each fixed length samples a uniform set.
Thus with $C(r)=\sum_{a<r}\binom na Q^aP^{n-a}$, the sum of the two masses
is at most the maximum of $C(i+1)+C(j+1)$. This follows by averaging
the binomial weights of the occupied ranks along those chains.
[CutoffTable](TT/CutoffTable.lean) verifies bounds .875 at seven, .929
at eight and 1.025 from nine through eighteen. At seven, if neither row
has a four-set the bound improves to .737. Otherwise the partner lies
in a four-coordinate cube of mass $m$. Balance the two masses by
concavity, respecting this cap when applicable. At nineteen and above
use the trivial pair bound two. [Scalar](TT/Scalar.lean) and
[Singleton](TT/Singleton.lean) verify strictness by fourth powers at
seven and fifth powers thereafter.

When all sections are nonempty, induction gives three inequalities
$$
 (V_i/m)^{1/d}+\sum_{j\ne i}(U_j/m)^{1/d}\le3.
$$
If any $V_i=U_i$, the power mean inequality suffices. Equality forces
all sections equal by nesting and strict monotonicity. The coordinate is
free and the induction hypothesis gives the common core.

### Excluding three strict gaps

Suppose all $V_i<U_i$ and the desired sum is at least three. Interpolate
the masses towards $V_i$ until the sum is exactly three. The all-$V$
sum is strictly smaller by the mixed inequalities, so the stopping point
is strictly before the end. This decreases the implied $U_i$ and increases
$a_i=QV_i/M_i$, still below $Q$. Keep the same symbols for the new values.
Set $x_i=(M_i/m)^{1/e}$ and $X_i=(M_i/m)^{1/d}$. Then $\sum x_i=3$
and $\sum X_i\ge3$. Put
$$
 A(s)=((1-s)/P)^{1/d},\quad T(s)=(s/Q)^{1/d},\quad R=A-T.
$$
The mixed inequalities imply
$$
 0<D=\sum X_i A(a_i)-3\le X_j R(a_j)\quad\text{for every }j.
$$
We will force $\sum X_i(A(a_i)-1)>D$, a contradiction.

Order the $x_i$ decreasingly. Write $x=x_1$ and $N=\min(n,9)$.
The last coordinate has the largest incidence by shifting. On a uniform
independent sample of $N$ distinct coordinates the omission count $J$
has binomial law with bias $Q$. The inequality $J\ge k-(k-J)_+$,
restricted to a row and then bounding the shortfall by its unrestricted
expectation, yields
$$
 (k-Na_1)m x^e\le \mathbb E[(k-J)_+].
$$
It persists under interpolation since the incidence numerator is fixed
and mass decreases. When $N=n$, the last singleton has weight $QP^{n-1}$
and all nonempty sets contribute at least one incidence. Combining these
bounds gives $a_i\ge Q/(P+nQ)$.

For each closed interval $[L,H]$ the shortfall test gives $s_1\le a_1$,
hence $D^d\le H^eR(s_1)^d$. Lower bounds for the other two coordinates
are $v_2=(3-H)/2$ and $v_3=3-2H$. For each remaining row use either the
singleton floor when $N<9$, or a positive $v_i$ and
$v_i^e R(s_i)^d\ge H^eR(s_1)^d$. This yields either $s_i\le a_i$
or $D\le X_iR(s_i)$.

Each witness has $0\le c_i\le1$ with
$(1-c_i)A(s_i)+c_iT(s_i)\ge1$. The same inequality holds up to $Q$
by concavity and equality there. Thus $c_iD\le X_i(A(a_i)-1)$
when $s_i\le a_i$. Otherwise use $D\le X_iR(s_i)$ and decreasing $A$.
The three $c_i$ sum to more than one. The contradiction follows.
The files Cells7, Cells8 and Cells9 verify respectively 7, 11 and 10
intervals covering $1\le x$ with $mx^e\le1$. Root brackets are verified
by raising nonnegative rationals to degree 3, 4 or 5.

### Rigidity and smaller biases

Undo each simultaneous shift. Only pairs with exactly one output present
can have changed. In a model allowing $a=0$ or $1$ omissions from a core
of size $3+3a$, such pairs are indexed by $a$ omissions on the rest of
the core and an arbitrary outside tail. Three disjoint omission choices
leave only two common points away from the shifted pair. With two tails
empty the orientations must therefore agree, even for the third arbitrary
tail. For $a=1$ a fresh singleton among the other five points connects
any two choices through another row. All orientations agree, giving the
same common model up to a swap. Strictness of closure removes any additions.

Power means give the fifth-root bound in every dimension. AM–GM gives
the product, and an empty row makes it strictly smaller. To lower the bias,
take increasing closures and write $p=P^c$, $c\ge1$. For section masses
$0\le x\le y$ the weighted power inequality gives
$(1-P^c)x^c+P^c y^c\le((1-P)x+Py)^c$.
Equivalently normalize by $z=(1-P)x+Py$ when positive and apply convexity
of the power to $Py/z=P(x/z)+1-x/z$. Induction gives
$\mu_p(F)\le\mu_P(F)^c$ on increasing families. Product equality forces
unchanged closures and endpoint models. The six-point family has mass
$p^5(6-5p)$, less than $p^3$ for $0<p<P$. The star always attains $p^3$.
Finally take all three rows equal and compare cubes.
