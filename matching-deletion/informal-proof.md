# Matching deletion in every rank at least three

Let $r\ge3$ and $C\ge1$ be integers. Put

$$
b=r(C-1)+1,\qquad J=\left\lceil\frac C{r-1}\right\rceil,
\qquad n\ge b+C+J-1.
$$

We will construct one hypergraph with matching number $\nu=n-C$, minimum vertex cover size $\tau=n$ and deletion costs $D(k)=\min(rk,C+k)$ for every $1\le k\le\nu$. A matching consists of pairwise disjoint edges. A vertex cover meets every edge. We count deletions of vertices, removing all incident edges.

## Labels and rows

Arrange $r$ parts of size $n$ in cyclic order. Each of $b$ distinct positive labels occurs once in each of three consecutive parts. Start $C-1$ labels at every part and one extra label at part zero. Assign each label a distinct position in the range of $n$ positions. A position carries its label only in those three parts. All other vertices carry zero. This also works for $C=1$, with just the extra label, and for $r=3$, when every label meets all three parts.

A row selects one vertex from each part. It defines an edge if all its entries are zero or it contains one equal positive pair and zeros elsewhere. A matching is therefore a table of such rows with distinct entries in each column, where a column represents a part and distinctness refers to vertices. The [row conversion](MatchingDeletion/General/Graph.lean) uses a bijection between pairs of indices and the $rn$ vertices.

Every matching leaves at least one vertex of each positive label unused. Two disjoint rows using that label would need four copies. Thus a matching of size $m$ leaves $r(n-m)\ge b>r(C-1)$ vertices unused. This gives $m\le n-C$.

## Assigning holes by Hall's theorem

Take $1\le k\le J$ and suppose that $d<\min(rk,C+k)$ vertices are deleted. Reserve at most $h=C+k-1$ holes in each part. Deleted vertices already occupy holes, and $d\le h$. We want to leave either two or zero available copies of each positive label.

A label with three or one surviving copies needs one more hole, chosen from the parts containing a survivor. In the latter case the choice is forced. A label with two or zero survivors needs none. In each part make one slot for each hole still available. A label may take any slot in one of its eligible parts.

For a set $U$ of $u$ parts, count deleted vertices in $U$ plus the labels that need a slot and have all their choices in $U$. Each such label whose three original positions were not all in $U$ has a deleted copy outside $U$. These charges are distinct across labels. Thus the count is at most $d$ plus the number of labels supported wholly in $U$.

* For the full set the bound is $d+b\le rk-1+r(C-1)+1=rh$.
* For a nonempty proper set, some member has its successor outside $U$. Otherwise following successors would give the full cycle. This member cannot start a triple contained in $U$. For $u\ge2$ at most $(u-1)(C-1)+1\le(u-1)C$ labels lie wholly inside. A singleton contains no triple. The total is at most $h+(u-1)C\le uh$.
* The empty set has no demand because every label needing a slot has a survivor.

To recover Hall's condition, take any collection of requesting labels and let $U$ be the union of their eligible parts. Subtracting the deleted vertices in $U$ from its capacity leaves at least as many slots as labels in the collection. The [assignment](MatchingDeletion/General/Holes.lean) therefore exists. The [cyclic construction](MatchingDeletion/General/Cycle.lean) supplies the bound for proper subsets.

## Filling the table

We now need $m=n-h\ge b$ rows. Assign the $b$ labels distinct row indices. Place both remaining copies of each surviving label in its row. If a part has $s$ available positive copies, these occupy $s$ of the rows in that column. At least $m$ vertices in the part lie outside the holes, so at least $m-s$ available zeros remain. Fill the vacant cells with distinct zeros. The [resulting rows](MatchingDeletion/General/Rows.lean) are disjoint edges avoiding all deletions.

With $k=1$ and no deletions this gives $n-C$ disjoint edges. Together with the upper bound this proves $\nu=n-C$. For every $1\le k\le J$ the table has $\nu-k+1$ rows, so the deletions fail to achieve a drop of $k$.

## Beyond the crossing

For $J<k\le\nu$, we have $(r-1)(k-1)\ge C$. Hence the minimum in the formula is $C+k$ and at the preceding step it is $C+k-1$. Suppose $d<C+k$. If the deletion set is nonempty, temporarily restore one deleted vertex. The induction hypothesis gives $\nu-k+2$ rows since $d-1<C+k-1$. Deleting that vertex again destroys at most one row. For an empty deletion set simply discard one row from the preceding table. This [induction](MatchingDeletion/General/Profile.lean) proves the lower bound through $k=\nu$.

## Attaining the bounds

Delete the vertices of any $k$ rows in a maximum matching. This costs $rk$ and any surviving matching can be combined with those rows, so has size at most $\nu-k$. Alternatively, delete $C+k$ vertices of a single part, leaving only $n-C-k=\nu-k$ vertices in that part. Both costs are attained, including when they tie.

For $k=\nu$ the cost is $n$ because $r(n-C)\ge n$ by the size hypothesis. A full drop means that no edge survives, exactly the definition of a cover. Thus $\tau=n$. More generally [deletion from a cover](MatchingDeletion/General/Cover.lean) retains $\nu-k$ vertices of a minimum cover and deletes the rest. Every surviving matching uses distinct retained cover vertices, giving the familiar upper bound $\tau-\nu+k$.

## The conjecture

[Clow, Haxell and Mohar, Conjecture 4.3](https://arxiv.org/pdf/2505.05339v2#page=13) allow $k(r-1)$ deletions for a drop of $k$. For positive $k$ the term $rk$ exceeds this budget. If $C=(r-2)L+1$, the term $C+k$ fits it exactly when $k\ge L+1$. The [general refutation](MatchingDeletion/General.lean) takes $L=r-1$ and $n=b+C+J+r$, so $\nu\ge r-1$. No allowed choice succeeds on this hypergraph.

At rank three we can take $C=3$, $b=7$, $J=2$ and $n=11$. The 33-vertex example has $\nu=8$, $D(1)=3$ and $D(2)=5$. These costs exceed the respective budgets of two and four.
