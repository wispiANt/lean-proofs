# Why the extremizers are planes

We consider m families of r-element sets, with r,m ≥ 2 unless indicated. Cross-intersection is required only across distinct indices. Let
$t=r-1+1/r$, $N=rt$ and $δ=r-t=(r-1)/r$. We follow the conventions of [Looms, §3](https://arxiv.org/pdf/2309.03735v2#page=6).

## Finite reduction and duality

If each fractional cover costs more than $r-1$, no set of fewer than $r$ points covers a family. For one family, start at the empty set and successively branch on each point of an edge avoiding the current set. Every opposite edge can follow a branch, because it hits that edge. At depth $r$ it equals the set chosen along the branch. Thus all opposite edges lie on at most $r^r r$ points. Two initial families suffice to bound the entire support, even on an infinite ground set (`reduction`). At a common lower bound $b>r-1$, label this support inside a fixed carrier of size $2r^{r+1}$. A cover there pulls back with zero weight elsewhere. For each labeled tuple the set of valid b is closed, being an intersection of closed half-lines. There are finitely many tuples. Adjoining the half-line through $r-1$ therefore captures every limit of feasible bounds, and a supremum above the cutoff is attained (`attainment`).

Weak duality is incidence double counting. For the converse use a nonnegative unknown for each edge and nonnegative slack in each vertex capacity and in the lower bound b on the weight. In the equality form of Farkas's lemma the dual coordinates are nonnegative by the slack columns. If the objective coordinate is positive, dividing the vertex coordinates by it gives a fractional cover, so the dual scalar product is nonnegative. The zero case follows directly. This proves `duality`. For the classification assume every cover in every family costs at least t. Scale feasible matchings down to t and retain positive edges (`normalise`). We write $H_i$ for the resulting families and $w_i$ for their weights.

## Exact edges

First take $m=r+2$. Write $x_i(v)$ for load and $D_i(e)$ for the sum of $1-x_i$ on e. For $e∈H_i$ and $j≠i$ we have

$$\sum_{g∈H_j}w_j(g)(|e∩g|-1)=δ-D_j(e).$$

This is `Data.cross_sum`. In particular every point of e has load at least $1/r$ in j. Applying this again via an incident edge of j gives the same bound in i. Thus every point is either unused or has this lower bound in every family.

Call e exact if it meets every opposite edge just once. At a vertex v, suppose $r-1$ distinct families supply exact edges through v. Three indices A,B,C remain. Take any edges b,c through v from B,C. If an A-edge misses v, its intersections with the chosen edges occupy $r-1$ different points. Neither b nor c can use any of them, so both must use the last point. Consequently $b∩c$ covers A and has size at least r. Thus $b=c$. Keeping c fixed, every B-edge through v equals c, and every B-edge missing v hits c elsewhere. Removing v from c now gives a cover of B of size $r-1$, impossible. This proves `star_bound`. For $r=2$ it rules out all exact edges. Every edge is then shared with another index, so any two distinct edges within a family meet once. The displayed identity bounds each weight by $1/2$. Apply the incidence argument below (`Data.two`).

## Two estimates for ordered pairs

Suppose $r≥3$. Put $a(v)=\sum_i x_i(v)/m$, $V=\sum_v a(v)(1-a(v))$, $S=\sum_{i,v}x_i(v)(1-x_i(v))$, and let $B=δB_0$ where $B_0$ is the total weight of exact edges. In the notation of `LoomMoments.rigidity`, $P=m^2$, $A=m(r-1)$ and $K=mtA$. The load dot product for each pair of different indices is at least $t^2$. Averaging these products pointwise gives at most the square of the mean, so $0≤V≤N-t^2=tδ$. On exact edges all opposite deficits equal δ. Sum those deficits weighted by the exact edges. Allowing all edges gives the first bound below. The star bound gives the second because the exact load at each point totals at most $r-2$, and on active points $1-x_i≤r x_i(1-x_i)$.

$$(m-1)B≤m^2V-S,\qquad (m-1)B≤r(r-2)S.\tag{2}$$

For distinct vertices v,u let $M(v,u)$ be the total weight on edges through both. Set the diagonal to zero and let $E=\sum_{v,u}M(v,u)^2$, $K=m^2t(r-1)$. The row sums are $m(r-1)a(v)$. Expand the square of $M(v,u)-m a(v)a(u)/r$ off the diagonal. In the mixed term use $a(v)a(u)≥a(v)+a(u)-1$. In the fourth-degree term use $\sum a^2=N-V$ and $\sum a^4≥N-3V$, since $a-a^4≤3a(1-a)$. This gives `lower_moment`

$$E≥K-m^2[2-2/r+(1+V)/r^2]V.\tag{3}$$

For an edge e of i, let F be the sum of M over ordered distinct pairs in e. Each edge g contributes its weight times $c(c-1)$ where $c=|e∩g|$. With k the maximum opposite intersection, we claim

$$F≤m(r-1)-(r-1)D_i(e)-2\sum_{j≠i}D_j(e)+2δ\,\mathbf1_{k=1}.\tag{4}$$

For exact e only i contributes, at most $(r-1)(r-D_i(e))$, which gives (4). Otherwise choose opposite f attaining k. For $g∈H_i$, put $u=|(e∪f)∩g|$. We have $u≥1$ even if $c=0$. For $g≠e$, $c≤r-1$ gives $c(c-1)≤(r-1)(u-1)$. For $g=e$ add $r-1$ to this bound. Summing and using capacity on the $r-k$ additional points gives the own-family bound

$$(r-1)(δ+r-k-D_i(e)+w_i(e)).$$

Each other j contributes at most $k(δ-D_j(e))$. Also $(k-1)w_i(e)≤δ$ by applying the first identity to f. Substitute this upper bound and weaken the opposite deficit coefficient to two. The remaining slack is

$$\frac{(r-1)(k-2)(r-k)}{r(k-1)}.$$

Thus at zero deficit tightness forces $k=2$ or $r$ and $w_i(e)=δ/(k-1)$ (`Data.nonexact`). Summing (4) with edge weights counts E and yields `upper_moment`

$$E≤K-2m^2V-(r-3)S+2B.\tag{5}$$

If $V>0$, set $z=S/(m^2 V)$. Combining all estimates gives

$$\frac{2r-1-tδ}{r^2}≤\frac{2\min(1-z,r(r-2)z)}{r+1}-(r-3)z.$$

The right side peaks at $z=1/(r-1)^2$. The left exceeds that peak by $(2r-1)(r^4-3r^3+r-1)/(r^4(r-1)^2(r+1))>0$. Hence $V=0$. Every active load is one, $S=B=0$, and equality of the two estimates forces tightness on each positive edge (`Data.saturation`).

## Recovering every line

An edge of weight $1/r$ with $k=r$ is shared. Apply the first identity to its copy in another family against its own family. The edge itself exhausts δ, so every other edge there meets it once. Two distinct weight-δ edges of one family are disjoint since $2δ>1$. Thus a weight-δ edge with $k=2$ gets only $r(r-1)δ$ within its family and at most $2(r+1)δ$ outside it. This is short of $m(r-1)$ by $(r-1)(r-2)/r$, impossible (`Data.planes`).

Each family now has at least N lines by total weight. The degree of any point is at most r by intersecting its lines with a line avoiding that point. Summing degrees on a line gives r plus the number of other lines, at most $r^2$. Thus there are exactly N lines, every active degree equals r, and there are N points. The r lines through a point partition the other points after that point is removed (`linear_plane`).

Any r-set blocking a plane is a line. At an active point outside the set, the r lines through it each need a different point of the set. All its points are therefore active, and the line joining any two cannot contain an outside point. This proves `Plane.blocker`, giving agreement across indices and recovering all original edges. Overlapping subtuples extend the conclusion to larger m. Conversely the repeated plane has matching weight $1/r$ per line and a cover of the same total cost. Together with attainment this proves Conjecture 3.4. At rank one a repeated singleton gives one, and an opposite singleton covers unless a family is empty.

## Question 3.2

For $m=r+1$, use a fractional matching of mass at least $r$ in each family. Fix an edge $e$ in one family and a different family $H_j$. Every edge of $H_j$ meets $e$, so the matching mass in $H_j$ is at most the sum of the loads on $e$. This sum is at most $r$ because $e$ has $r$ points of capacity one. Equality holds throughout, so each point of $e$ has load one in $H_j$. Here the matching mass is $r$ instead of the earlier $t$. Subtracting the mass from the load sum gives

$$\sum_{g\in H_j}w_j(g)(|e\cap g|-1)=r-r=0.$$

Each summand is nonnegative. Hence every positive-weight edge of $H_j$ meets $e$ in exactly one point. Discard the zero-weight edges. Every active point in one family has load one in every other family and hence, by applying this again, in its own family too. Summing the loads gives $r^2$ points on this common support. At a point choose one incident line from each class. They account for $(r+1)(r-1)$ distinct other points, hence all of them. An additional line of any class through that point must avoid all the other classes' punctured lines, so coincides with the chosen one. These are the parallel classes of an affine plane. Conversely unit line weights on the classes suffice (`question32`).

For $r≥3$ there are at least four classes. Every pair of distinct classes gives coordinates bijectively. Use two classes as rows and columns and two others as symbols. Each symbol array is Latin, and together the symbols are bijective. At six this contradicts the formal Tarry theorem. PaperLib reduces all order-six squares by isotopy to 22 representatives and excludes a partition into six transversals for each. The isotopy transfer and finite checks are proved in Lean.
