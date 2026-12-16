# From exact fractional covers to the West bound

## The weighted statement and the dual

Use a finite system of sets of size at most three on $q$ points. An edge
cover is a selection of sets whose union contains every point. Write $\rho$
for its minimum size. An exact fractional cover assigns nonnegative weights
$f(e)$ with sum one at every point. Zero weights are allowed. Discard empty
sets, which can only decrease total weight. Write $p,s$ for the weights of
pairs and singletons, and set
$$
P=\tfrac23p+s,\qquad B=\tfrac32P=p+\tfrac32s.
$$
We prove $2\rho\le q+P$. Counting incidences gives $3|f|=q+p+2s$, so
$\rho\le |f|+q/6-s/6$.

For the original hypergraph take one point per edge **occurrence**. Each
nonisolated vertex supplies the set of its incident indices, of size at most
three, with weight $1/k$. Sum the weights of equal sets. Each point receives
exactly one because its edge has $k$ distinct vertices. Selecting a vertex
for each chosen set gives a transversal. Thus $\tau\le n/k+m/6$, including
isolates and the empty family. The minimum exists since all vertices together
meet every edge. This is the passage in `Dual` and `Main`.

## Matching facts and reduction

The shadow joins two points when a set contains both. Each matching edge
can be covered at the cost of one set. A trace on $K$ intersects sets with
$K$, discards empty intersections and adds weights of coincident images.
Exactness is preserved. Every trace cover lifts at no extra cost, and the
trace shadow is the induced full shadow. Use $P(K),B(K)$ for trace charges.
On an odd set of size $u$, a **saving** means a cover by at most $(u-1)/2$
sets. A graph is factor-critical if deleting any one point leaves a perfect
matching.

Here are the matching facts used throughout. In the Gallai–Edmonds
decomposition, $D$ consists of vertices missed by some maximum matching,
$A$ is its external neighborhood and $C$ is the remainder. The $r$ components
of $G[D]$ are odd and factor-critical. There is a perfect matching on $C$.
Match $A$ into distinct adjacent components. Such a matching exists, and
any such assignment extends to a maximum matching by using a realizing
edge and matching the remainder of each assigned component, then leaving
one point exposed in each unassigned component. The number of missed
vertices is $t=r-|A|$. Every point in $D$ can be exposed and when $t=1$
this leaves its entire complement perfectly matched.

Call a component expensive if $P(K)\ge1$. In the bipartite graph of
components against $A$ write $N(S)$ for the neighbors of a family $S$.
By Hall's theorem the least possible number of missed expensive components
is $d=\max_S(|S|-|N(S)|)$ over expensive families, including the empty
family. Indeed adding $d$ universal neighbors permits saturation. After
removing them, augment to saturate $A$. Augmentation retains all previously
matched components.

It suffices to prove the following local assertion.

> If the full shadow is factor-critical of positive odd order and $P<1$,
> there is a saving.

Indeed in the full shadow a set meeting a $D$-component meets only one,
and all its other points lie in $A$. Restricting it adds at most its weight
to $P$ when it crosses the boundary. Exactness gives
$|S|\le\sum_{K\in S}P(K)\le P+|N(S)|$, hence $d\le P$.
Assigned components together with their assigned vertices and $C$ cost half
their total size. An unassigned expensive component costs at most half
its size plus $1/2$ by covering the exposed point separately. Each remaining
unassigned component saves $1/2$ by the local assertion. Thus
$2\rho\le q+2d-t\le q+d\le q+P$.

Take a least-order counterexample to the local assertion. On one point
exactness forces $P=1$, so $q>1$. The same reduction on any smaller odd
instance with $P<1$ gives a saving by integrality, regardless of its shadow.
In particular every proper odd set with perfectly matchable complement
has $P(K)\ge1$, since a saving would lift. These are the reductions in
`Weight`, `Deficiency`, `Reduction`, `Minimal` and `Induction`.

## Building an ordered graph

We use [Berger and Holzman, Lemma 3.10, p. 18](https://arxiv.org/pdf/2606.16921v1#page=18), in the following form. On more
than one point let an edge-ordered factor-critical graph and a family of
triples be given. Each triple contains at least two graph edges. For some
distinguished point $x$, every graph edge must either touch $x$, lie in
a triple, or satisfy both of the following in the graph of earlier edges.

* $|A|=r-1\ge1$.
* The edge crosses a $D$-component of size at least three avoiding $x$.

Then one triple and disjoint graph edges partition the points. In our
setting this gives a saving. The formal proof of the lemma is included
in the ordered coverability modules.

Call pairs and singletons short. Choose $x$ maximizing the total incident
short weight $b$, so $0\le b\le1$. Start $G$ with every pair inside a
triple and every pair through $x$. Add missing shadow edges only when
both displayed conditions hold. Order the initial graph first in any
order. A factor-critical stage would give the forbidden saving. We prove
that every other reachable stage admits another addition, impossible by
finiteness (`Ordered`, `Sequence`, `Construct`).

## Why the deficiency is one

Decompose the current $G$ using the notation above. All its $D$-components
are proper, since otherwise $G$ is factor-critical. Inexpensive components
have savings by minimality, even though $G$ may omit shadow edges.
The same matching construction gives $2\rho\le q+2d-t$, so $2d>t$.

Write $P_S$ for the **original** penalty on sets meeting the components
in $S$, counting each set once. For any expensive family,
$$
3|S|\le 2|N(S)|+9P_S. \tag{1}
$$
Indeed in $3P$ a triple traced to a pair or singleton costs 2 or 3,
at most twice the number of outside points. These belong to $N(S)$
and the triple meets only one component. A short set costs at most 6
across the traces, at most nine times its original penalty coefficient.
When no set hits two members of $S$, a short set costs at most 3, giving
$$
6|S|\le4|N(S)|+9P_S. \tag{2}
$$
Since $P<1$, (1) implies $d\le2$. If $t>1$ then oddness and $2d>t$
force $t=3,d=2$.

Choose an inclusion-minimal $S$ of deficiency two. By (1),
$|S|+4<9$, so $|S|\le4$. In an assignment saturating $A$ and missing
only two expensive components, all of $N(S)$ must match into $S$.
Fix the outside part. It leaves just one inexpensive component exposed,
which saves $1/2$. Consequently the block formed by $S$ and $N(S)$
cannot be covered at half cost.

If a set hits two members $K,L$ of $S$, the rest cannot be matched
bijectively to $N(S)$. Otherwise use one edge between $K,L$, match
their remainders and attain half cost. By Hall there is a deficient
$U\subseteq S\setminus\{K,L\}$. Some such double hit exists since (2)
on $S$ would imply $9P_S\ge2|S|+8$. Choose a smallest deficient
$T\subseteq S$. Then $1\le |T|\le |S|-2$ and $|N(T)|=|T|-1$.

No set hits both $T$ and $R=S\setminus T$. For such a hit the witness
$U$ just constructed omits one member from each. Deficiency is supermodular
by submodularity of neighborhood size. Thus the deficiencies of $T\cup U$
and $T\cap U$ sum to at least two. The union is proper in $S$ so has
deficiency at most one. The intersection is smaller than $T$ so has
deficiency at most zero. This proves separation and $P_T+P_R\le P$.

If $T$ has no double hit, add (2) for $T$ to (1) for $R$.
Using $|N(R)|\le |S|-2$ gives $9P\ge |R|+8\ge10$.
Otherwise both sides have size two. A double hit in $T$ forces a deficient
subset of $R$, necessarily all of $R$ by minimal size. Each side has
one neighbor, and these neighbors are distinct. Each side together with
its neighbor has odd order and cannot save, since the other side costs
at most half plus $1/2$ by matching its neighbor and exposing one point.
Both block traces therefore have penalty at least one.

For either side $L$, let $\delta$ be the incident mass at its neighbor
outside triples touching $L$. In (1) the neighbor contributes at most
$2(1-\delta)$, so $6\le2(1-\delta)+9P_L$. In the block trace those
triples are internal, short sets meeting $L$ cost at most $3P_L/2$,
and sets hitting the neighbor alone cost at most $\delta$. Hence
$1\le\delta+3P_L/2$. Combining yields $P_L\ge1/2$. The two disjoint
charges contradict $P<1$. This proves $t=1$ (`Partial`, `ClassesCount`,
`Classes` and `Block`).

## The one-component case must precede the crossing test

Suppose $r=1$. Then $A$ is empty, $D$ is a single factor-critical
component and the nonempty even remainder $C$ is perfectly matched.
Every earlier graph has the same edgeless cut between these fixed sets.
Each has deficiency one, so its maximum matchings are perfect on $C$
and near-perfect on $D$. Conversely every near-perfect matching on $D$
extends using $C$. Thus the earlier dispensable vertices, their components
and their external neighbors are preserved on restricting to today's $D$.
Every earlier addition was internal to $D$ because it touched an earlier
dispensable component. All triples meeting $D$ are internal.

If $D=\{v\}$, all incident mass at $v$ is short, so $b=1$. If $v=x$,
only the singleton is possible and $B\ge3/2$. Otherwise the pair $vx$
is absent since the initial graph contains all pairs at $x$. The two
short masses are disjoint, so $B\ge2$.

For larger $D$ keep the induced edge order. If $x\in D$, keep $x$.
Otherwise every initial edge in $D$ lies in an internal triple. With
no additions any distinguished point works. **If there were additions,
choose a point of the $A$-set just before the last addition.** This
set was nonempty by admissibility and lies inside today's $D$. Earlier
dispensable sets are nested because every near-perfect matching remains
maximum as edges are added. The chosen point therefore avoided every
earlier witnessing component. All crossing conditions survive. The
ordered lemma on $D$ now gives a saving there, which extends using $C$.
This proves $r\ge2$ before any further edge is considered (`RepairGE`,
`RepairSeq`, `Repair`).

## If no crossing is available

Now $|A|=r-1\ge1$. Suppose the construction stalls. Every component is
expensive by exposure and minimality. A large component (size at least
three) avoiding $x$ is **closed** in the sense that even in the full
shadow all its external neighbors belong to $A$. Otherwise a missing
pair could be added. If there is a closed large component, $|A|\ge2$,
since deleting a sole neighbor would isolate an odd set in a graph
with a perfect matching.

Let $h$ count all large components, $\ell$ count singleton components
other than $\{x\}$, and $U$ sum the short incidences of those $\ell$
points. Then $U\le\ell b$. We give the charge calculation of `StallEdge`,
`StallSum` and `StallBounds`. For a family $Q$ of components write $h_Q,U_Q$
for the corresponding counts and sums. For the rates below we have
$$
4|Q|-h_Q-gU_Q < 2|A|+3c-db. \tag{3}
$$

Charge each large member three times its trace penalty (at least three).
Charge each singleton four per unit incidence, reduced by $g$ on short
incidences away from $x$. This gives the left side as a lower bound.
Per unit weight, give a set $e$ two units per point in $A$, plus $3c$
times its original penalty coefficient, less $d$ if short and containing
$x$. Summing gives the strict bound on the right because $P<1$.

Here is a check of the per-set comparison. A triple touches at most one
component. It pays 2 or 3 on a large component if one or two points lie
outside it, and 4 on a singleton with both other points in $A$. For short
sets let $L$ denote a closed large member, $X$ a large member containing
$x$, and $v$ an ordinary singleton member. A pair has allowance $2c$
plus its $A$ contribution and the possible deduction at $x$. A singleton
set has allowance $3c$ with the same adjustments.

| Incidences charged | Required comparison |
| --- | --- |
| Pair within a large member, or leaving $L$ for $A$ | $2\le2c$, $3\le2c+2$. A pair leaving $L$ for $x$ requires $1\le2c-d$ when $x\in A$. |
| One $v$, or two distinct such points | $4-g\le2c$, and $8-2g\le2c$ when two exist. A pair $vx$ forces $x\in A$ and needs $2-g\le2c-d$. |
| Member $\{x\}$ | Every incident pair uses $A$. Require $2\le2c-d$ and $4\le3c-d$. |
| Member $X$ | $3\le2c$ for one endpoint, $7-g\le2c$ for an edge to $v$. Pairs through $x$ stay inside $X$ or use $A$, requiring $2\le2c-d$. |
| Singleton sets | Away from $x$, $3\le3c$ or $4-g\le3c$. In $X$ at $x$, $3\le3c-d$. |

In all rows $c\ge1$ and $2c-d\ge0$. These comparisons exhaust the
possibilities because the initial graph includes all pairs through $x$.
Take all components unless an omission is specified.

* **Singleton $\{x\}$.** Rates $(c,d,g)=(2,2,2)$ give
  $h+2\ell-2<2U-2b\le2(\ell-1)b$, impossible for $\ell\ge1$.
  For $\ell=0$, rates $(1,-1,3)$ give $h+1<b$.
* **$x$ outside $D$.** Rates $(1,0,3)$ and $(4,6,0)$ give
  $h+2\ell-1<\min(3\ell b,9-6b)$.
  If $h=0$, then $\ell\ge2$ and $(2,4,2)$ gives
  $2\ell-4<2(\ell-2)b$, impossible. Otherwise $h+\ell\ge3$ by
  closure. Thus $\ell\le1$ fails the first bound. For $\ell\ge3$
  the minimum is at most $9\ell/(\ell+2)\le2\ell$.
  At $\ell=2$ it is at most $9/2$, forcing $h=1$, and the second
  bound gives $b<1$.
* **$x$ in a large component $X$.** Rates $(3/2,1,4)$ and $(3,4,1)$ give
  $h+2\ell+2<\min(9/2-b+4U,9-4b+U)$.
  For $\ell=0$ we need $h\ge3$, since $r\ge2$ and the second large
  component is closed. The first bound excludes this. For $\ell=1$
  omit $X$ and use $(1,2,2)$ to obtain $h-2<2U-2b\le0$.
  Thus $h=1$, so $|A|=1$. The singleton has no incident triple
  and $U=1$. Its short mass is disjoint from that of $x$ because
  every pair through $x$ is present in $G$. This contradicts
  $b+U\le B<3/2$. For $\ell\ge3$ the second bound is at most
  $9+\max(0,\ell-4)\le h+2\ell+2$. At $\ell=2$ the minimum is at
  most $\min(9/2+7b,9-2b)\le8$, forcing $h=1$ and $b<1$.

## Replacing the last two singletons

In both remaining cases there is one large component and two singleton
components $y,z$, distinct from $x$. Write $A=\{a,a'\}$. Each singleton
has positive triple mass since $b<1$. Its only possible triple consists
of that point and $A$. Let $T$ be the sum of these two triple weights,
$w$ the weight of the pair $yz$ (zero if absent), and $s_0$ the singleton
weights at $y,z$ combined. Write $F$ for the weight of pairs from $y,z$
to $A$, and $J$ for pairs from $y,z$ to the remaining points. Then
$$
2=2w+F+J+s_0+T. \tag{4}
$$

On the remaining points after removing $A,y,z$, use the **full** induced
shadow. It has deficiency one by parity and the matchings on the old
large component and $C$. In its decomposition $|A'|=r'-1$. Every new
dispensable component can be exposed. Its complement in the original
shadow has a perfect matching by pairing $y,z$ separately to $A$ and
taking the matches outside the exposed component. It therefore costs
at least $3/2$ in $B$. No dispensable point can be adjacent to $y$ or
$z$. If it were, expose it and use the edge to one singleton and the
other singleton's triple, giving a saving.

A set touching such a component meets no other one, and all its outside
points belong to $A'$ or $A$. Restricting adds at most one unit of $B$
per outside point per unit weight. The two singleton triples and the
pairs counted by $F$ already consume $2T+F$ of the two units at $A$.
Subtract also the original short charges on sets touching $y,z$. Thus
$$
\tfrac32 r'\le |A'|+2-2T-F+B-w-F-J-\tfrac32s_0.
$$
Using $r'\ge1$ and $B<3/2$ gives
$$
2T+w+J+2F+\tfrac32s_0<2,\qquad
3w+J+\tfrac12s_0>2, \tag{5}
$$
where the second form follows by (4). In particular $F<1$ and $w>0$
by (4). No pair in $J$ touches $x$ since every pair through $x$ is in
$G$. Consequently $B\ge b+w+J+3s_0/2$. Also $b\ge1-T/2$ by averaging
at $y,z$. With (4) this gives
$T>1/2+J/2-F/2+s_0>J/2$.

Delete just $y,z$. Keep all sets avoiding them, trace the $F$ pairs to
singletons and replace each $J$ pair with remaining endpoint $u$ by
$ua,ua'$ carrying half its weight each. Add the pair $A$ with weight
$T-J/2$. Drop the other sets touching $y,z$. Coincident images add
their weights. At each point of $A$ the lost triple incidence $T$ is
restored by $J/2+(T-J/2)$. All other surviving incidences are unchanged.
The change in $B$ is
$$
T-J/2+F/2-w-3s_0/2
=2-3w-\tfrac32J-F/2-5s_0/2<0
$$
by (5). The smaller odd instance therefore has a saving.

Lift its cover with at most one extra set. Choose a source for each image.
Ordinary sets and traces lift directly. If a split pair is used, replace
each used split pair by its parent and add the triple at the singleton
opposite the first such parent. This covers both deleted points and
all of $A$, so any added pair $A$ can be dropped. If the added pair
$A$ alone is used among the new pairs, replace it by both triples.
If neither kind is used, add $yz$, available since $w>0$.
In every case the cost is at most $(q-3)/2+1=(q-1)/2$.

This is the contradiction in `Residual`, `Refined`, `Synthetic` and `Last`.
Stalling is impossible. Finiteness now proves the local assertion, and the
matching reduction and dual construction prove the claimed bound.
