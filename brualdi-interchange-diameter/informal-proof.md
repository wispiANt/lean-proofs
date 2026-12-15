# Interchange bounds and their Lean proofs

The row and column sets are disjoint copies of finite index sets. A simple cycle repeats its first vertex only at the end.

## 1. Finite fractional feedback bound

In any simple bipartite digraph with parts R,C of positive sizes r,c, let L be the total of nonnegative arc lengths for which each directed simple cycle costs at least one. Opposite arcs are allowed and form a cycle. Put
$$
D=\tfrac12\sum_{z\in R\cup C}|\deg^+(z)-\deg^-(z)|.
$$
Then
$$
L+D\ \ge\ \frac{1}{2r}\sum_{x\in C}(\deg^-(x)^2+\deg^+(x)^2).
$$
Exchanging the parts gives the companion inequality. As informal context, by finite LP duality the bound on L holds also for the maximum fractional cycle packing weight with unit arc capacities. Indeed the packing LP has one nonnegative variable per directed simple cycle and one upper bound of one per arc on its total load. Its dual minimizes exactly L. This fractional dicycle-cover formulation is standard; see Borobia, Nutov and Penn [BNP].

### Completing the lengths

Let d(u,v) be the infimum of the set consisting of 1 and the costs of nonempty directed walks from u to v. A nonempty closed walk contains a simple cycle, so d(u,u)=1. Concatenation gives d(u,w) ≤ d(u,v)+d(v,w), since the only nontrivial case has both terms below one and we can approximate each by walk costs. Let
$$
t(u,v)=\min\{1/2,d(u,v)\},\qquad
p(u,v)=1/2+t(u,v)-t(v,u).
$$
Then p is in [0,1], with p(u,v)+p(v,u)=1 even on the diagonal. Also p(u,v) ≤ d(u,v). If t(v,u)=1/2 this is immediate. Otherwise p(u,v) ≤ 1−d(v,u) ≤ d(u,v).

The cyclic sum p(u,v)+p(v,w)+p(w,u) is at least one. If the three forward t values are below 1/2, their sum is at least d(u,u)=1, and each reverse t is at most 1/2. Otherwise rotate to t(w,u)=1/2 and use t(u,w) ≤ t(u,v)+t(v,w), with the other two reverse values at most 1/2. Therefore
$$
s(u,v;w)=p(u,v)+p(v,w)-p(u,w)\ge0.
$$

### Counting slack

Sum s over all arcs u→v and all rows w. For each column x let P be its set of incoming rows and N its set of outgoing rows. Retain only w in P on arcs u→x and w in N on arcs x→v. The first contribution is
$$
\sum_{u,w\in P}(p(u,x)+p(x,w)-p(u,w))=|P|^2/2
$$
by complementarity. The second is
$$
\sum_{v,w\in N}(p(x,v)+p(v,w)-p(x,w))=|N|^2/2.
$$
On the other hand, divide the full sum by r and put M(z) equal to the row average of p(z,w). This gives
$$
\sum_{u\to v}p(u,v)+\sum_z(\deg^-(z)-\deg^+(z))M(z)\le L+D,
$$
since M lies in [0,1] and total positive imbalance is D. This proves the finite theorem.

The first formal assertion is about covers. In `Brualdi.Completion`, the
infimum proof uses two successive lower bounds. In `Brualdi.Feedback`,
each retained square is summed by swapping the indices. Complementarity
makes the two slacks add to one, including on the diagonal. Centering
each witness potential at $1/2$ bounds the gradient term by $D$.

## 2. Girth and sharpness

**Directed girth.** If a balanced bipartite digraph has e arcs and every directed cycle has at least g arcs, for g positive, give every arc length 1/g. Section 1 and Cauchy–Schwarz give e/g ≥ e²/(4rc), hence ge ≤ 4rc. Equality holds for the blown-up 2k-cycle with g=2k. For orientations, density above 1/2 thus forces a directed 4- or 6-cycle. The 8-cycle blow-up witnesses sharpness. Compare [Goya 2016, Lemma 2, p. 257](https://combinatorialpress.com/article/ars/Volume%20128/volume-128-paper-18.pdf#page=3), which gives a sufficient density above 9/16. At girth six the bound ge ≤ 4rc, and biregularity with both part sizes divisible by three at equality, are due to Shen and Yuster [SY, Theorem 1.1], who credit the sharp construction to Brualdi and Shen [BS].

In `Brualdi.Sharp` the row and column classes are indexed cyclically.
All arcs go from row class $j$ to column class $j$ and from there to row
class $j+1$. With class sizes $a,b$ there are $2kab$ arcs and parts
of sizes $ka,kb$. Every pair of steps advances one class, so every
cycle has length divisible by $2k$. This gives equality, with digons
permitted at $k=1$. `Brualdi.Consequences` takes the cycle from `short_cycle_exists`, whose length $n$ satisfies $ne\le4rc$, so
$2e>rc$ forces $n<8$.

## 3. Matrices

A disagreement gives an arc from row to column for a one in the first
board and in reverse for a one in the second. Equal corresponding line
sums make the digraph balanced. There are no digons. If the arc count
$e$ is positive, applying the girth inequality at $g=\lfloor4rc/e\rfloor+1$
gives a simple cycle of length $2k$ with $2ke\le4rc$. This is
`short_cycle_exists` followed by `extract_cycle` in `interchange_step`.

Toggling a simple alternating cycle of length 2k in the current binary matrix takes at most k−1 interchanges, restoring every cell off the cycle. For k=2 this is one interchange. For k>2 join a row to a nonadjacent column of the cycle by a chord. The two odd paths between the endpoints start and end with the same bit on each path, opposite between paths. The current chord bit therefore closes exactly one path into an alternating cycle. Toggle that cycle first by induction. The chord now closes the other path into an alternating cycle. Toggle the second, restoring the chord. Both cycles are shorter and their lengths add to 2k+2, so the costs sum to at most k−1. Other differences are unchanged. Thus a decomposition of the original e differences into q cycles gives i ≤ e/2−q. This proves the needed direction of Walkup directly.

The switch proof splits off a three-edge path. Its rectangle and the
shorter cycle overlap only at the chord, which is flipped twice.
Consequently both margins are preserved and exactly $2k$ disagreements
are removed.

## 4. Simultaneous estimates

Put $M=rc$, $t=e/M$. For an integer $N\ge2$ put $a_j(t)=\min(t,2/j)$ and
$$
 F(t)=a_N(t)^2/8+\sum_{j=2}^{N-1}(a_j(t)-a_{j+1}(t))/(2j).
$$
In the potential module the index is $N-2$. On a step from $t$ down to
$u=t-2k/M$, widths with $j<k$ have zero increment since $t\le2/k$.
Every other width has coefficient at most $1/(2k)$. The quadratic
term contributes at most $(a_N(t)-a_N(u))/(2k)$ by factoring and
using $kt\le2$. The widths telescope, so $M(F(t)-F(u))\le1$.
Thus the budget $e/2-MF(t)$ pays the $k-1$ switches. Taking $k=2$
in the secant inequality proves that the budget is greatest at $t=1$.

Induction on $e$ gives one path of length at most $M(1/2-F(1))$ for
every $N$. At the endpoint,
$$
 F(1)=\sum_{j=1}^{N-1}1/j^2-3/2+1/N+1/(2N^2).
$$
For $N=17$ the bound per cell is $53306658400739/150117385017600$,
strictly less than $3551/10000$. Dropping the two positive corrections
and using Mathlib's Basel sum gives the full $2-\pi^2/6$ bound.
Finally the distance theorem takes the least legal length.

## 5. Fractional packing by separation

[Packing.lean](Brualdi/Packing.lean) depends on `Brualdi.Feedback` and Mathlib. Its generic theorem `packing_of_cover_bound` takes a finite family of incidence vectors, nonnegative capacities and a nonnegative target W. If every nonnegative length function costing at least one on each object has capacity-weighted cost at least W, the theorem produces weights summing to W within every capacity. The zero target uses the zero packing. The argument permits empty types, including an empty family of objects.

For positive W, separate the closed lower orthant below the capacities from the compact convex hull of the scaled incidence vectors. If they were disjoint, the separating functional would be bounded above on all negative coordinate rays, hence have nonnegative coefficients. The origin lies in the orthant, so the strict upper separator u of the orthant is positive. Scaling the coefficients by W/u gives a cover costing strictly less than W. Thus the sets intersect and a convex combination, multiplied by W, supplies the packing.

The specialization `fractional_cycle_packing` uses a variable per distinct arc set of a simple directed cycle. Cycles have length at least two and may include digons. The load bound holds on every ordered pair, with zero load off the graph. The proof extends each nonnegative length function to all ordered pairs and compares its total cost to the sum on the graph. The target is the positive part of the column degree-square bound less the imbalance. The argument includes isolates and acyclic graphs and does not assume balance.

Sections 8 and 9 turn this fractional guarantee into an integral one with a controlled loss.

The packing bound is among the separately compared targets. The underlying separation argument is internal to the Lean development.

## 6. General Eulerian digraphs

Let \(A\) be a loopless relation on \(n\) vertices. Assume every vertex
\(v\) has indegree and outdegree \(d_v\). Opposite arcs are allowed.
Let \(\ell\) assign nonnegative weights to the arcs, with weight at
least one on every directed simple cycle, including every digon.
Write \(m=\sum_v d_v\) and \(L=\sum_{uv\in A}\ell(u,v)\).

The two theorems of `Eulerian.lean` are, respectively,
\[
   \sum_v d_v(d_v+1)\le 2nL,\qquad m^2+nm\le 2n^2L .
\]
These forms include \(n=0\). Their names in namespace
`BipartiteFeedback` are `eulerian_fractional_feedback_bound` and
`eulerian_fractional_feedback_arc_bound`.

Use the completion \(p\) from the simple-cycle constraints, keeping
\(p(v,v)=1/2\). Sum the nonnegative slacks
\(S(u,v;w)=p(u,v)+p(v,w)-p(u,w)\) over arcs and witnesses.
Balance cancels the last two terms in the full sum, leaving
\(n\sum_{uv\in A}p(u,v)\le nL\). For each head \(v\), retain witnesses
in its in-neighborhood and also \(v\) itself. The first set contributes
\(d_v^2/2\) since \(S(u,v;w)+S(w,v;u)=1\). The second is disjoint by
looplessness and contributes \(d_v/2\). Summing proves the first
inequality, and Cauchy–Schwarz gives the second. The second inequality is the
bound of Huang, Ma, Shapira, Sudakov and Yuster [HMSSY, Theorem 1.1] for
integral feedback arc sets, here for fractional feedback.

## 7. Equality at the girth threshold

Let $R,C$ be nonempty parts of sizes $r,c$. Allow at most one arc in
each direction between a row and a column. Suppose indegree equals
outdegree at every vertex and every directed simple cycle has length at
least the positive integer $g$. Write $e$ for the number of arcs.

**Theorem.** We have $ge\le 4rc$. Equality is possible only for even
$g=2k$ with $k\mid r$ and $k\mid c$. The complete list is

* $g=2$ — all pairs joined in both directions.
* $g=4$ — every balanced orientation of the complete bipartite graph.
* $g\ge6$ — partitions $R=\bigsqcup_{j\in\mathbb Z/k} R_j$ and
  $C=\bigsqcup_{j\in\mathbb Z/k} C_j$ with $|R_j|=r/k$ and $|C_j|=c/k$,
  with exactly the arcs $R_j\to C_j\to R_{j+1}$, all possible arcs on
  each indicated link.

The last construction also works for $k=1,2$. For $k=2$ it need not
exhaust equality. For example, on four rows and four columns indexed
modulo four, orient row $i$ toward columns $i,i+1$ and orient the other
pairs toward the rows. All four row out-neighborhoods are distinct.

### The bound and the vanishing terms

Give each arc cost $a=1/g$. A nonempty closed directed walk contains a
directed simple cycle by taking a shortest positive segment with matching
endpoints. Thus every such walk costs at least one. Let $d(u,v)$ be the
minimum of one and all costs of nonempty directed walks from $u$ to $v$.
The minimum exists since all costs are multiples of $a$. We have
$d(u,u)=1$ and $d(u,w)\le d(u,v)+d(v,w)$ by concatenation whenever the
right side is less than one, and trivially otherwise.

Put $t(u,v)=\min(1/2,d(u,v))$ and
$p(u,v)=1/2+t(u,v)-t(v,u)$. Then $p(u,v)+p(v,u)=1$, even for $u=v$,
and $t(u,v)\le p(u,v)\le d(u,v)$. For the upper bound, if $t(v,u)=1/2$
it follows directly, and otherwise $p(u,v)\le1-d(v,u)\le d(u,v)$.
The truncated function $t$ also satisfies the triangle inequality.
The cyclic sum of $p$ on $u,v,w$ is at least one. Indeed, when all
three forward $t$ values are below $1/2$ their sum is at least
$d(u,u)=1$. Otherwise rotate the triple so $t(w,u)=1/2$ and use
$t(u,w)\le t(u,v)+t(v,w)$ and $t(v,u),t(w,v)\le1/2$. Consequently
$$
s(u,v;w)=p(u,v)+p(v,w)-p(u,w)\ge0.
$$

Write $P_x,N_x$ for the sets of rows with arcs to and from column $x$,
respectively, and $d_x=|P_x|=|N_x|$. Sum $s(u,v;w)$ over every arc
$u\to v$ and every row $w$. For each fixed witness $w$ the last two
terms cancel in the arc sum by balance. Retain only witnesses in $P_x$
on incoming arcs at $x$, and in $N_x$ on outgoing arcs at $x$. The
retained sums are
$$
\sum_{u,w\in P_x} s(u,x;w)=d_x^2/2,\qquad
\sum_{u,w\in N_x} s(x,u;w)=d_x^2/2.
$$
In the first sum the terms involving $x$ add to $d_x^2$ by
complementarity. In the second they cancel. In either sum the ordered
row pairs contribute $\sum p(u,w)=d_x^2/2$ before taking the sign.
Hence
$$
\frac{e^2}{4c} \le \sum_x d_x^2
 \le r\sum_{u\to v}p(u,v) \le re/g,
$$
where the first inequality uses $\sum_x d_x=e/2$. This proves the
bound, including the empty graph. It also yields the finite estimate
$$
g\sum_x(2c d_x-e)^2\le c e(4rc-ge)
$$
by expansion, and likewise for row degrees with parts exchanged.

Suppose $ge=4rc$. Then $e>0$ and all the displayed inequalities in
the chain are equalities. In particular all $d_x=e/(2c)$, all row
outdegrees are $e/(2r)$ by symmetry, and every discarded slack is zero.
There must be a cycle of length $g$, for otherwise the same bound with
$g+1$ would give a contradiction. Bipartiteness forces $g=2k$,
so the common column and row degrees in each direction are $r/k$ and
$c/k$, respectively. For $g=2$ the arc count forces all pairs to be
bidirected. For $g=4$ digons are forbidden and $e=rc$, forcing a
complete orientation.

### Columns sharing neighbors when $g\ge6$

Now $p(u,v)=a$ on arcs, since $d(u,v)=a\le1/2$. On nonarcs
$p(u,v)\ge t(u,v)\ge2a$, since a walk needs at least two steps and
$2a\le1/2$. In particular $p(u,v)\le a$ forces an arc.

Suppose columns $x,y$ share a predecessor $u$. For $v\in N_y$ the
path $u\to y\to v$ gives $p(u,v)\le2a$. If $v\notin P_x$, the
discarded slack $s(u,x;v)$ vanishes, giving $p(x,v)=p(u,v)-a\le a$.
Thus $N_y\setminus N_x\subseteq P_x$. Interchanging $x,y$ gives
$N_x\setminus N_y\subseteq P_y$. If the equal-sized sets $N_x,N_y$
differ, choosing one vertex in each difference produces a directed
four-cycle, impossible. Hence $N_x=N_y$.

Suppose instead $x,y$ share a successor $u$. For $v\in P_y$ the path
$v\to y\to u$ gives $p(v,u)\le2a$. If $v\notin N_x$, vanishing of
$s(x,u;v)$ and complementarity give $p(v,x)=p(v,u)-a\le a$.
Thus $P_y\setminus P_x\subseteq N_x$ and symmetrically
$P_x\setminus P_y\subseteq N_y$. Again a difference would force a
four-cycle, so $P_x=P_y$. Since all degrees are positive, either
kind of overlap now implies equality of both neighborhoods.

### Recovering the classes

Choose a length-$2k$ cycle, written $u_j\to x_j\to u_{j+1}$ with
indices modulo $k$. If $N_{x_i}\cap P_{x_j}$ is nonempty then
$j=i+1$ modulo $k$. Indeed a two-step walk from $x_i$ to $x_j$
followed by the cycle segment back to $x_i$ otherwise gives a closed
walk of length at most $2+2(k-2)<2k$, allowing a zero-length return
segment if $i=j$.

Set $R_j=P_{x_j}$. If $R_i$ and $R_j$ overlap, their columns have
identical incoming sets, so $u_i\in N_{x_{i-1}}\cap P_{x_j}$,
forcing $j=i$. The $k$ disjoint sets of size $r/k$ therefore partition
the rows. The same two-step observation forces
$N_{x_i}\subseteq R_{i+1}$ and equality follows by size. For any
column, choosing a predecessor in $R_j$ forces the column to have
incoming set $R_j$ and outgoing set $R_{j+1}$ by the overlap property.
Collect these columns in $C_j$. Every row of $R_j$ has out-neighborhood
exactly $C_j$, so $|C_j|=c/k$.

Conversely the indicated blow-ups are balanced and have $e=2rc/k$.
The class index on the directed $2k$-cycle advances by one per arc,
so every nonempty closed walk has length a positive multiple of $2k$.
The bidirected graph and every balanced complete orientation also
meet their stated bounds by direct arc counts and bipartiteness.

The mechanized version uses an equivalent way to distinguish arcs from nonarcs.
For $g≥6$ assign weight $1/g$ to every arc, $1-1/g$ to the reverse of an arc,
and $1-2/g$ to the remaining distinct pairs. A digon costs at least one.
A longer cycle using an added arc costs at least $1-2/g+2/g=1$.
Completion and complementarity now force the arc costs exactly, and the
cost of a nonarc is strictly larger. This is the input to the same twin argument.

## 8. From fractional to integral cycles

[The transfer modules](Brualdi/Transfer/) work with actual directed simple cycles as finite arc sets. Suppose a bipartite orientation has $e$ arcs, all meeting a set of $b$ active rows. The other rows are isolated. No balance is needed.

For each cycle of positive weight $w$ in a unit-capacity fractional packing, keep its row sequence. Each step between successive rows requests an ordered pair of distinct rows. It originally used a passage $i\to x\to j$ through a column. The matrix at $x$ records the total weight of these passages for each pair. Its line sums are at most one by the arc constraints. The demand and supply agree in every coordinate. The sum $W$ of all passage masses satisfies $2W\le e$ by adding the incoming and outgoing bounds.

Complete each matrix to a doubly stochastic matrix using diagonal blocks of deficits and a transposed copy. Decompose it into permutation matrices and restrict them to obtain a distribution of partial matchings with the correct mean. Every matching in its positive support uses valid passages.

Choose one matching per column and select each original cycle with probability $w$. Every $w$ is at most one because its cycle uses an arc. There is no need to aggregate cycles having the same projection. For the signed demand minus supply vector $Z$, coordinate means vanish and the sum of the coordinate variances is bounded by $2W$. The expected number of selected cycles less the sum of the positive deficits is therefore at least
$$
 \sum w-\tfrac12\sqrt{b(b-1)e}.
$$
Indeed the expected positive part of a centered variable is half its expected absolute value. Cauchy–Schwarz gives the square root. The Lean proof chooses outcomes successively by conditional expectation. It tracks the centered vector, its squared norm and the remaining variance budget, avoiding any independence assumption within a matching.

For each pair mark as many selected cycles using the pair as its positive deficit. Delete the union of the marked sets and assign each surviving pair occurrence injectively to a passage with that label. Matchings keep the resulting closed walks arc-disjoint. Each walk contains a simple cycle, even if an intermediate column is revisited. This proves the rounding bound with active rows of any cardinality, including zero.

## 9. Uniform transfer across all aspect ratios

Let $s$ be the smaller dimension, $t$ the larger, and transpose the boards if necessary. Keep all columns and allocate each of the $s$ rows independently to one of $m$ bins. Each occupied cell remains in exactly one bin. Rows retain both degrees, whereas columns may become unbalanced. Using the bin's active rows as witnesses, apply the fractional argument separately there. Use column witnesses as well and take the larger of the two lower bounds before rounding. Empty bins contribute zero.

For degrees $d_x$ at columns and $b_i$ at rows in the original balanced graph, the sum of these maxima before subtracting imbalances is at least
$$
 Q=\max\left\{\sum_x d_x^2/s,\ \sum_i b_i^2/t\right\}.
$$
The row terms add exactly. For each column use Cauchy–Schwarz with bin sizes as weights, separately on incoming and outgoing counts. Packings in different bins have disjoint arcs.

The expected total imbalance is at most $t\sqrt{s(m-1)}/2$. Indeed the signed entries of each column sum to zero, their squares sum to at most $s$, and a given row indicator has variance $(m-1)/m^2$. The sum of $n_j(n_j-1)$ over bin sizes $n_j$ counts ordered pairs sharing a bin. Its expectation is $s(s-1)/m$. With at most $n_jt$ arcs in each bin, Cauchy–Schwarz bounds the expected sum of rounding losses by $\sqrt{st\,s(s-1)/m}/2$. The formal proof averages over all functions on the finite row set. Some allocation meets the combined budget.

Take $m=\lceil s/\sqrt t\rceil$. Each of the two expectation bounds is at most $st/(2t^{1/4})$, so some allocation has combined loss at most $st/t^{1/4}$. Thus an integral packing of size at least $Q-st/t^{1/4}$ exists. Toggle its cycles by the chord argument in Section 3. A switch may temporarily affect a later cycle, but every cell off the selected cycle is restored. Finish the remaining balanced difference at cost at most half its arc count. Substituting twice the degrees equal to line lengths minus agreement counts gives the explicit bound in the README. The same shortest path satisfies the scalar correction by Cauchy–Schwarz. For $\varepsilon>0$, taking $N=\lceil(1/\varepsilon)^4\rceil$ works whenever $\max(r,c)\ge N$.

## 10. Sharp lower bounds

For $2d\le n$, put ones in each cyclic row of the first board in the $d$ positions starting at the diagonal. Use the $d$ positions immediately before the diagonal in the second. These intervals are disjoint. Both boards have line sums $d$, hence $n-2d$ agreements per line. A legal switch can increase the number of ones strictly below the diagonal by at most one, since the sets of columns below the diagonal in two rows are nested. With zero-based row index $i$, the first board contributes $\max(0,i-(n-d))$ such ones and the second contributes $\min(i,d)$. The sums differ by $d(n-d)$, giving the claimed lower bound.

For rational agreement fraction $p/q$ in $[0,1]$ take $n=2kq$ and $d=k(q-p)$. The lower bound then equals the leading term for arbitrarily large $k$. The compared Lean statement proves the lower bound and path existence.

## 11. Signed and nonnegative rectangle covers

Here the graph is complete and the two boards are complementary. A sign matrix $A$ with zero row and column sums records the arc directions. Let $E_{ix}$ be a unit matrix. A permitted positive generator
$$
 (E_{ix}-E_{iy})-(E_{jx}-E_{jy})
$$
requires $A_{ix}=A_{jy}=1$ and $A_{iy}=A_{jx}=-1$. These conditions force distinct rows and columns. On its support the generator agrees with $A$. Multiplication coordinate by coordinate by $A$ turns it into the ordinary incidence vector of an alternating rectangle and turns $tA$ into the constant vector $t$. Additive submonoid closure means finite sums with repetitions, so membership for $tA$ expresses an exact integral cover with multiplicity $t$. Only the signed theorem enlarges the generating set.

### Signed decomposition

Fix any row $o$. For each row $i$, separately pair positive with negative entries among its agreements with $o$ and among its disagreements with $o$. Both groups balance by adding and subtracting the two row sum equations. If $i$ has signs $+,-$ in paired columns $x,y$, transfer this difference from $o$ to $i$ using the displayed generator with $j=o$. On disagreements this is permitted directly. On agreements column balance provides a row $j$ with signs $-,+$ on $x,y$, since summing the differences of these two columns gives zero. Subtract the generator for $o,j$ from the generator for $i,j$. Only the subtracted rectangle uses a negative coefficient, and it passes through $o$. Summing the transfers gives $A$, since column sums eliminate the correction at $o$.

### Two consecutive nonnegative multiplicities

Suppose there are $2m$ rows, with $m=k+1$ in Lean. A passage is a two-edge directed path through a column, from a positive row to a negative row. If for each pair of rows the counts in opposite directions agree, pair the passages into rectangles. A reverse passage must use a different column. The formal proof uses signed passage functions on columns. The function for rows $i,j$ is $+1$ for the forward direction, $-1$ for the reverse, and zero for absence. Each pair contributes its two-row matrix once, by induction on the row set.

Taking every passage gives multiplicity $m$. Indeed the signed passage function is $(A_{ix}-A_{jx})/2$, so its sum over columns vanishes by row balance and its sum over partners is $mA_{ix}$ by column balance.

For multiplicity $m-1$, first keep just passages whose endpoints both differ from the fixed row $o$. At any column the rows disagreeing with $o$ have $m-1$ partners and the other nonroot rows have $m$. For each $i\ne o$ pair its agreeing columns as in the signed proof. At each such pair $x,y$ choose a common opposite row $j$. In both columns replace the passage between $i$ and $j$ by one between $o$ and $j$. Each removed passage has exactly one endpoint agreeing with $o$, so it is removed only once. The removals and insertions both occur in reversed pairs. The disagreeing rows retain their loads. Each nonroot agreeing row loses one passage and $o$ receives one per nonroot agreeing row. Thus every cell now has load $m-1$.

### All large multiplicities

If $k=0$, repeat the unit cover. Otherwise write $t=qk+s$ with $0\le s<k$. For $t\ge k(k-1)$ one has $q\ge k-1\ge s$, and
$$
 t=(q-s)k+s(k+1).
$$
Add the corresponding covers. This makes no assertion about extracting a unit cover from a higher multiplicity.

## 12. The antipodal equivalence

For complementary boards $A,B$ the entrywise difference $A-B$ is the sign matrix $S$ of $A$. Every switch changes four cells. A path of length $n$ therefore satisfies $4n\ge rc$. If equality holds, every switch removes four mismatches. Each switched cell still has its initial value when used. The difference between two successive boards is consequently an alternating rectangle of $S$. Summing along the path gives a nonnegative integral decomposition of $S$.

Conversely, suppose the current difference $U-B$ is a finite sum of alternating rectangles of $S$. At any cell, all nonzero contributions have the sign of $S$ there. Since $U-B$ has absolute values at most one, each cell is covered at most once. On the first rectangle $U$ still equals $A$, so this switch is legal. It removes exactly four mismatches and leaves the remaining sum. With an empty sum $U=B$. This induction in [Antipodal.lean](Brualdi/Antipodal.lean) yields a path of length $rc/4$ starting from $A$. The equivalence itself needs no margin hypothesis.

## 13. From a multiple cover to a partition

Let $S$ be any sign matrix with a cover of multiplicity $bd$. Label every rectangle occurrence separately, even for repeated identical rectangles. Form one bipartite multigraph per column. Its two classes are the rows with positive and negative entries in that column. Each occurrence using this column gives an edge between its two rows. Every vertex has degree $bd$.

For positive degree $t$, the $t|X|$ edges from a set $X$ on one side end at vertices of degree $t$, so $|N(X)|\ge |X|$. Counting all edges gives equal class sizes. Hall's theorem gives a perfect matching. Choose one edge for each matched pair and remove it. Iteration partitions all edges into perfect matchings, as formalized in [EdgeColour.lean](Brualdi/EdgeColour.lean).

Group the $bd$ matchings into $d$ groups of $b$. Each passage through a column goes to the copy specified by its group. The two columns of an occurrence can make their choices independently, since they were already distinct. The occurrence remains an alternating rectangle and each new cell has load $b$. This is the [column lift](Brualdi/ColumnLift.lean). Transpose and apply it again to obtain a unit cover after making $b$ row copies. Empty repetitions have no cells.

Conversely an alternating rectangle cannot use two copies of the same base row or column. Project each rectangle to the base indices and sum over all copies of each cell. A partition thus gives exactly a cover of multiplicity $bd$. [Blowup.lean](Brualdi/Blowup.lean) proves this equivalence.

For complementary boards with equal margins the sign sums vanish in every line. Apply §11 using either dimension, combine covers by nonnegative addition, then apply the lift. [Repeated.lean](Brualdi/Repeated.lean) reindexes each product by a finite interval and applies §12 to obtain the exact minimum. This works for every sufficiently large repetition product of each fixed pair. The hypotheses do not follow from large board dimensions alone.

## 14. A forest of crossing pairs

Fix a reference column $a$ of a balanced sign matrix $A$. Write $s_i=A_{ia}$ and $B_{ix}=s_iA_{ix}$. Join $x,y$ if all four sign pairs occur in columns $x,y$ of $B$. The hypothesis of [forest_decomposition](Brualdi/Forest.lean) says that every nonempty set of columns contains a column with at most one neighbor in that set. This is exactly the forest condition.

For a set $T$ of columns define
$$
M(T)=\sum_i s_i\prod_{x\in T}B_{ix}.
$$
Balance of column $a$ and of each other column gives $M(\varnothing)=M(\{x\})=0$. If the sign pair $(u,v)$ is absent at $x,y$, each row has
$$
 (B_{ix}+u)(B_{iy}+v)=0.
$$
Hence $K_{xy}=\sum_i s_i B_{ix}B_{iy}$ vanishes off the crossing graph. This includes the diagonal. The matrix $K$ is symmetric, and its row sums vanish because every row of $B$ sums to zero. If $K$ had a nonzero entry, restrict to the vertices incident to nonzero entries. A leaf of this induced forest has precisely one nonzero entry in its row, contradicting the zero sum. Thus every second moment vanishes.

Every set of at least three columns contains a nonadjacent pair. Multiply the missing-pattern identity by $s_i$ and the product on the remaining columns, then sum over rows. The moment on the whole set is a linear combination of three strictly smaller moments. Induction proves that all moments vanish.

Restricting to rows with a prescribed sign at one coordinate preserves vanishing of all moments. Indeed the indicator of that sign is $(1\pm B_{ix})/2$, and repeated factors cancel since $B_{ix}^2=1$. Lean clears the factor two over the integers. Iterating shows $\sum_{i:B_i=p}s_i=0$ for every profile $p$. Pair opposite reference signs within each profile. The two original rows of such a pair are negatives of one another. By row balance, pairing positive and negative columns in the first row gives alternating rectangles covering the two rows. Summing these partitions proves the unit-cover conclusion.

### Scope of the hypothesis

The following small illustrations are separate from the formal proof. Take the five rows

~~~text
+++---
++-+--
++--+-
+-++--
+-+--+
~~~

and their negatives. Numbering columns from one, the crossing graph at reference 1 has just the edges $\{2,4\}$ and $\{3,4\}$. The edge counts at references 1 through 6 are $2,2,2,5,2,2$. After transposition each of the ten references gives twelve edges. Thus the forest criterion can apply even when no reference in either orientation gives an edgeless graph.

Conversely a cycle can defeat the opposite-row conclusion. For each $x,y=\pm1$, take the row $xy(1,-1,x,-x,y,-y)$. These four rows are balanced in both directions. At reference 1 the last four columns give a four-cycle, and all four normalized rows are distinct. There is no opposite pair of rows. The columns themselves come in opposite pairs, so a rectangle partition still exists.

## 15. Relation to earlier work

Brualdi [B] conjectured that the interchange distance is at most $rc/4$. That conjecture remains open; Sections 9 and 10 prove it up to a uniform error $o(rc)$ with a sharp agreement correction, and Section 4 proves $i\le (2-\pi^2/6)rc<0.3551rc$ for all positive sizes. Earlier general diameter bounds include those of Qian [Q99, Q02], $(3+\sqrt{17})rc/16$ by Brualdi–Shen [BS], $5rc/12$ by Shen–Yuster [SY, p. 2] and $115rc/288$ by Goya [G, Theorem 2].

- Section 2: at girth six, the bound and biregularity with divisibility by three at equality are Shen–Yuster [SY, Theorem 1.1], with the sharp construction from [BS]; the identification of every equality case as a uniform blow-up of a directed cycle is not in [SY]. Seymour and Spirkl [SS] study short directed cycles in bipartite digraphs under minimum outdegree conditions, a different hypothesis.
- Sections 1, 5 and 6: the fractional cover formulation is [BNP]; Section 6 strengthens [HMSSY, Theorem 1.1] to fractional feedback.
- Section 5: in the complete balanced case the packing has weight $rc/4$, all on 4-cycles. This recovers the existence conclusion of the fractional theorem of Palomar entry PALOMAR-2026-12-09-000043, which is prior work.
- Section 8: Nutov and Yuster [NY] show that integral and fractional directed cycle packing numbers differ by $o(n^2)$; the rounding here is explicit and finite. For a complete balanced orientation with $0<r\le c$, applied to Section 5 it guarantees at least $(rc/4)(1-2\sqrt{(r-1)/c})$ arc-disjoint directed cycles of unspecified lengths. Entry 000043 guarantees at least $(rc/4)(1-\sqrt{2r/c})$ arc-disjoint directed 4-cycles, the same count at $r=2$ and a larger one for $r>2$.
- Section 9: for complementary boards with equal margins this gives $i\le rc/4+o(rc)$ as $\max(r,c)\to\infty$; the reverse bound $i\ge rc/4$ follows by counting changed cells. Entry 000043 states asymptotic 4-cycle packing and the corresponding distance corollary informally, for growing $\min(r,c)$. It uses [NY] for bounded aspect ratios and its own finite 4-cycle bound for diverging ratios. That finite bound also handles a bounded smaller side, so together its arguments already give this complementary case for growing $\max(r,c)$. Yuster [Y, §1] recorded the asymptotic 4-cycle decomposition question as open.
- Section 11: for $2m$ rows, the construction in entry 000043's proof of Theorem 1(a) already gives the cover of multiplicity $m$: before weighting, each arc lies in exactly $m$ of its 4-cycles. Subtracting the two consecutive covers expresses the sign matrix as an integer combination of rectangles alternating in that matrix; the signed decomposition also confines all negative terms to rectangles through a prescribed row.
- Section 12: the equivalence goes back to Walkup [W] and its use by [BS] and [Y].
- Sections 11–14 and the square case: Del Valle Vega [DVV, Corollary 5.1] claims the 4-cycle decomposition for $K_{2n,2n}$, and Bagga and Beineke [BB, Theorem 20] state it as established. The informal proof of entry 000043 (Section 5) exhibits an explicit example on which the triangle-decomposition inference in the proof of Theorem 5.1 fails. This is a gap in the proof, not a counterexample to the statement. Nothing here depends on the square claim.

Our literature search found no earlier statement of the uniform asymptotic theorem or its agreement correction. It was limited, and this is not a claim of priority.

### References

- [B] R. A. Brualdi, Matrices of zeros and ones with fixed row and column sum vectors, *Linear Algebra Appl.* 33 (1980) 159–231. doi:10.1016/0024-3795(80)90105-6
- [BB] J. S. Bagga, L. W. Beineke, A survey of bipartite tournaments, *Commun. Comb. Optim.* (online 2025). doi:10.22049/cco.2025.30326.2415
- [BNP] A. Borobia, Z. Nutov, M. Penn, Doubly stochastic matrices and dicycle covers and packings in Eulerian digraphs, *Linear Algebra Appl.* 246 (1996) 361–371. doi:10.1016/0024-3795(95)00056-9
- [BS] R. A. Brualdi, J. Shen, Disjoint cycles in Eulerian digraphs and the diameter of interchange graphs, *J. Combin. Theory Ser. B* 85 (2002) 189–196. doi:10.1006/jctb.2001.2094
- [DVV] R. Del Valle Vega, On the balanced case of the Brualdi–Shen conjecture on 4-cycle decompositions of Eulerian bipartite tournaments, *Electron. J. Graph Theory Appl.* 3(2) (2015) 191–196. doi:10.5614/ejgta.2015.3.2.7
- [G] H. Goya, Turán-type problem for a cycle of length 6 in bipartite Eulerian digraph, *Ars Combin.* 128 (2016) 255–262, Lemma 2 and Theorem 2 (p. 257).
- [HMSSY] H. Huang, J. Ma, A. Shapira, B. Sudakov, R. Yuster, Large feedback arc sets, high minimum degree subgraphs, and long cycles in Eulerian digraphs, *Combin. Probab. Comput.* 22 (2013) 859–873. doi:10.1017/S0963548313000394
- [NY] Z. Nutov, R. Yuster, Packing directed cycles efficiently, *Discrete Appl. Math.* 155 (2007) 82–91. doi:10.1016/j.dam.2006.04.033
- [Q99] J. Qian, On the upper bound of the diameter of interchange graphs, *Discrete Math.* 195 (1999) 277–285. doi:10.1016/S0012-365X(98)00187-3
- [Q02] J. G. Qian, The diameter of interchange graphs and the Brualdi's conjecture (in Chinese, English summary; English title per zbMATH), *Acta Math. Sin.* 45(2) (2002) 411–416. zbMATH 1881001
- [SS] P. Seymour, S. Spirkl, Short directed cycles in bipartite digraphs, *Combinatorica* 40 (2020) 575–599. doi:10.1007/s00493-019-4065-5
- [SY] J. Shen, R. Yuster, A note on the number of edges guaranteeing a $C_4$ in Eulerian bipartite digraphs, *Electron. J. Combin.* 9 (2002) #N6. doi:10.37236/1667
- [W] D. W. Walkup, Minimal interchanges of (0,1)-matrices and disjoint circuits in a graph, *Canad. J. Math.* 17 (1965) 831–838. doi:10.4153/CJM-1965-081-0
- [Y] R. Yuster, Packing 4-cycles in Eulerian and bipartite Eulerian tournaments with an application to distances in interchange graphs, *Ann. Comb.* 9 (2005) 117–124. doi:10.1007/s00026-005-0244-0; arXiv:math/0310411
