# Why an ordered chain attains the maximum

Consider $n\ge1$ congruent regular $k$-gons with disjoint interiors, connected by full shared sides. Let $M_k(n)$ be the largest area of their convex hull divided by the area of one cell. For $k\ge5$, $k\ne6$, we prove existence and compute this number by restricting attention to a finite family of chains. The theorem gives an optimal chain. It leaves open the possibility of other shapes attaining the same area.

The [definitions](PolygonHulls/Statement.lean) use $t=\pi/k$, unit vectors $e(x)=(\cos x,\sin x)$, apothem $1/2$, circumradius $R=1/(2\cos t)$ and cell area $A=k\tan(t)/4$. A common similarity preserves the ratio. For a word $h$ of $n-1$ integers, start at the origin with first vertex angle $t$. At step $i$, starting from zero, displace the center by $e(h_i t)$ and turn the cell by $\pi$. The congruence $h_i\equiv ik\pmod2$ places the displacement along an outward side normal. The two cells then share the endpoints of that side.

An ordered word begins with zero when nonempty, uses only $-1,0,\ldots,k$, and satisfies $h_i\le h_j+1$ for all $i<j$. We retain words with pairwise disjoint cell interiors. The [finiteness proof](PolygonHulls/Bridge.lean) truncates the infinite letter function to the used indices, then extends it by zero. Every center and cell up to the last is unchanged, so the finite set of truncated functions suffices even before filtering. This argument proves `words_finite` for all natural parameters. For $n=1$ the empty word gives area ratio one.

## Even polygons and the count formula

The even argument below adapts the proof guide of [EvenHulls](https://github.com/wispiANt/lean-proofs/blob/623a5ef8adf6da787df4e0ec08dd14bd1ce6c46e/evenhulls/informal-proof.md). Set $k=2m$, $m\ge4$, $s=n-1$, $\alpha=t$, and let $B=R$ for odd $m$ and $B=1/2$ for even $m$. We will prove
$$
 M_{2m}(n)=1+\frac{Bs+\max_c\left(Q(c)+R\sum_{i=0}^{m-1}c_i\sin((2i+1)\alpha)\right)}{A},
 \qquad Q(c)=\frac14\sum_{i,j}c_i c_j|\sin((j-i)\pi/m)|.
$$
The maximum runs over nonnegative integer vectors with sum $s$.
Write $u_i=(\cos(iπ/m),\sin(iπ/m))$ and $[x,y]=x_1y_2-x_2y_1$. Let $Q(c)$ denote the quadratic part of the count score. A pair of distinct step occurrences contributes half the absolute determinant to $Q$. The maximum over counts exists because each coordinate is bounded by $s$ and at least one count vector is available.

### From cells to unit steps

The two diameters through consecutive vertices span the plane. Their convex hull contains an open neighborhood of the center, so the compact cell has finite positive area. Two cells sharing a side have opposite cyclic orders on that side. Indeed, the directed chord determines the outward normal by a fixed quarter-turn and rescaling. Matching both endpoints in the same order would give the same center. Reversing them gives opposite normals and places the centers twice the apothem apart. Since there are an even number of vertices, the two vertex direction sets coincide. Propagate this along edge connections.

After rotation and scaling, the common cell $P$ has center zero, vertex angles $-α+iπ/m$, radius $R$ and apothem $1/2$. The area ratio is invariant because both measures acquire the same positive determinant factor. Triangulation gives area $A$. The hull of the union is $K+P$, where $K$ is the convex hull of the centers. Each graph edge has displacement $±u_i$. The open inscribed disks show that any two distinct centers are at least one apart. In [Disk](EvenHulls/Disk.lean) the disk inclusion follows by maximizing a separating functional at a vertex and comparing with its two neighbors. Nonincident unit edges cannot meet. For a point dividing a unit segment in proportions $x$ and $1-x$, its squared distance to a fixed point is the weighted mean of the endpoint squared distances minus $x(1-x)$. This is at least their minimum minus $1/4$. Apply this twice. A point on one edge has squared distance at least $3/4$ to each endpoint of a nonincident edge and hence at least $1/2$ to every point of that edge.

### Area and widths

Let $e_i$ be the directed edges along the first half of the cell boundary. Up to translation $P$ is the sum of the segments $[0,e_i]$. Indeed the vertices occur as prefix or suffix sums. For every linear functional the projected steps change sign at most once along the half-boundary. Consequently its maximum on the segment sum occurs at one of these sums. Separation gives the reverse inclusion. Central symmetry now gives

$$
b(z)=\max_{p\in P}[z,p]=\tfrac12\sum_{i<m}|[e_i,z]|.
$$

In particular $b(u_i)=B$ by the vertex angles. Adding a vertical segment of length $t$ extends every nonempty vertical slice of a compact convex set by $t$. Integrating the slices gives an area increment of $t$ times horizontal width. In [Extrude](EvenHulls/Extrude.lean), changing coordinates to $([e,x],e\cdot x)$ gives the corresponding increment for the segment from zero to $e$. Its value is the length of the projection $[e,K]$. The zero vector is handled separately. Projection lengths add under Minkowski addition, so

$$
|K+P|=|K|+A+\sum_{i<m}\operatorname{length}\{[e_i,x]:x\in K\}.
$$

This holds also for a segment or a single center.

### Attainment

Choose optimal counts, orient the steps as $u_0,\ldots,u_{m-1}$ and sort them. Consecutive occupied directions differ by at most $π/2$. Otherwise increase every index before such a gap by one. Each cross angle $δ$ satisfies $δ-π/(2m)≥π/2$, so $\sin(δ-π/m)≥\sin δ$. All linear projections in the shifted part improve strictly.

For a nonempty subwalk fix $g=\lfloor m/2\rfloor$. If all its indices are at most $g$, project onto the least occupied direction. If they are all greater than $g$, project onto the greatest occupied direction. In either case one step projects to one and all others project nonnegatively. Otherwise project onto direction $g$. The last step at or below $g$ and its successor bracket $g$ with angular gap at most $\pi/2$, so the cosines of their deviations sum to at least one. Every other projection is nonnegative. These projections separate the cell interiors. Consecutive cells have the required coincident side endpoints.

The ordered path has nonnegative pair determinants. Its fan triangles supply at least $Q(c)$ of center area. Each projected walk changes direction at most once, so its width is at least half its absolute travel plus half its absolute displacement. The resulting width sum is at least $Bs+b(z)$ for endpoint displacement $z$. A single cell vertex gives $b(z)≥R\sum_i c_i\sin((2i+1)α)$. The construction in [CloneLower](EvenHulls/CloneLower.lean) thus reaches at least the stated answer. The upper bound will force equality.

### The boundary of a tree

Choose the extreme centers $x_i$ in positive order, with the first repeated at the end. A generic linear coordinate and increasing slopes from the first point give this order. Triangulate from that point. For one or two extremes the area is zero. Write $d_i=x_{i+1}-x_i$. Shoelace and telescoping give the center area $\tfrac12\sum_{j<i}[d_j,d_i]$. In every projection a closed walk travels at least twice the distance between the extreme values. Thus the excess over $A$ is bounded by

$$
\sum_i b(d_i)+\tfrac12\sum_{j<i}[d_j,d_i].
$$

Build a spanning tree from the first extreme by adding one new vertex at a time. Every edge cuts the tree into two connected parts. The part away from the root has an indicator on the ordered extremes. These indicators are nested or disjoint.

The crucial planar fact is that the two parts cannot alternate around the boundary. Otherwise disjoint embedded paths would join opposite pairs of four extreme points. [Crossing](EvenHulls/Crossing.lean) proves the obstruction by a signed crossing count. Form the rectangular array of differences between vertices on the two paths. Each elementary rectangle lies in the difference of two disjoint segments, a convex set avoiding the origin. The signed angular jumps around such a rectangle sum to zero. To see the triangular version, three vectors turning strictly in the same sense around the origin would give a positive dependence by the determinant identity
$[y,z]x+[z,x]y+[x,y]z=0$.
The proof treats zero signs consistently by putting points of the reference line on its nonpositive side. Interior jumps cancel. On each outside row or column, extremality keeps the convex hull of the differences away from zero, so the jumps telescope to a single jump. Alternating endpoints force a nonzero sum around those four corners.

Thus every nonempty indicator is an interval on the list opened at the root. Taking successive differences gives a step on one gap and its negative on another. Empty intervals contribute nothing. Labels are the unordered pairs of gaps. Labels with four distinct endpoints cannot interlace because their intervals are nested or disjoint.

### Cloning and the two possible supports

Fix at each gap a linear functional attaining $b$ there. Their sum gives a linear lower bound on the support part, exact at the current assignment. The remaining determinant expression is quadratic in the step multiplicities. A type has zero self-interaction. Equal labels give zero interaction, as do disjoint labels by noninterlacing and cancellation. For two types with zero interaction, holding their combined mass fixed makes the resulting objective affine. Move all the mass to the endpoint with the larger marginal value. Restoring $b$ can only increase this bound.

Iterate on the strictly smaller support. The retained multiplicities are integers and their sum is at most $s$. These transfers take place in a relaxed set of gap assignments. Only the original arrangement and the final sorted construction need to be actual packings.

Distinct pairwise intersecting two-element labels form a star or a triangle. For a star, place the common gap last. The determinant term is bounded by the half-sum of absolute pair determinants. The other gaps cost at most $B$ per step. One vertex supporting the last gap controls all remaining projections. Relabel the lines cyclically to use that vertex in the count score. Extra unused steps can be added since the score coefficients are nonnegative.

For a triangle the three increments are $x-y,y-z,z-x$ with $x,y,z$ grid spokes of positive integral lengths. The determinant term is $D=[x-y,y-z]/2$. We must dominate $D+b(x-y)+b(y-z)+b(z-x)$ by $Bs$ plus a count score, now taking $s$ to be the sum of the three lengths.

### Octagons

For each of the three differences choose a vertex attaining its support. A unit grid spoke has just two possible absolute projections against the vertices, $H=1/2$ and $L=R\sin α$. At any spoke the two incident vertices charge at most $H+L$ unless both give $H$.

Modulo opposite vertices, each direction has two adjacent high corners out of four. For each triple of corners, the finite check in [Octagon](EvenHulls/Octagon.lean) finds a corner belonging to every high pair that contains at least two members of the triple, counting multiplicities. For each spoke the incident charges are therefore at most $B$ plus its absolute projection against this one corner, multiplied by its length. Bound the signed determinant sum by the corresponding absolute sum. Relabeling the lines gives the required path score.

### Three spokes for larger polygons

Write $P_0$ for the triangle perimeter and $W$ for the sum of its three squared side lengths. The following estimates apply to the signed area $D$ as well.

$$
4\sqrt3D≤W,\qquad W+4\sqrt3D≤2s^2,\qquad P_0^2≤3W.
$$

The second inequality follows by expanding the squares and using $-u\cdot v+\sqrt3[u,v]≤2|u||v|$ on each cyclic pair. The same estimate on two side vectors gives the first inequality. In particular $D≤\sqrt3 s^2/12$. Expanding $(P_0-\sqrt3s)^2≥0$ gives

$$
s(P_0-\sqrt3s)≤6(\sqrt3 s^2/12-D).
$$

For $s≥4$ one has $6R≤s$. For $s=3$ the three spokes have unit length and $W=9-|x+y+z|^2≤9$. Thus in both cases the triangle contribution is at most
$T=\sqrt3(s^2/12+Rs)$, since $b(d)≤R|d|$.

#### Lower bounds from chords

Rotate the grid by $α$ so that the linear term is a vertical projection. At ideal angles $θ_i=iπ/N$ place integer multiplicities $d_i$ of total mass $s$. Intersect each ray with the chord between the neighboring grid directions. The intersection has radius at least $\cos α$. For $0<C≤\cos α$ this gives a lower bound for the maximum count score of

$$
\frac{C^2}{4}\sum_{i,j}d_i d_j|\sin(θ_j-θ_i)|+\frac12\sum_i d_i\sin θ_i.
$$

Indeed evaluate the absolute determinant and absolute vertical projection terms on these intersections, using $R\cos α=1/2$. The objective is convex in each vector separately since the diagonal term vanishes. Move each vector to the better chord endpoint, then combine counts on coincident unoriented lines. This proves the bound without a probabilistic assumption.

The following are sufficient thresholds for this lower bound plus $Bs$ to reach $T$.

| Spokes' total length | Minimum $m$ | Ideal directions |
| --- | --- | --- |
| 3, 4, 5, 6, 7 | 20, 12, 10, 9, 8 respectively | All nonzero indices with $N=s+1$ |
| 8, 9 | 9 | $N=8$, indices 1 through 7, repeating 4 or both 2 and 6 respectively |
| At least 10 | 8 | Seven-step blocks with residue-specific extra indices |

For the last row, use $N=8$ and write $s=7q+r$. Repeat the indices 1 through 7 each $q$ times. The extra sets in order of residue are empty, {4}, {2,6}, {2,4,7}, {1,3,5,7}, {1,3,4,6,7} and {1,2,3,5,6,7}. The lower margin is quadratic in the shifted block count. [TriangleEight](EvenHulls/TriangleEight.lean) checks its coefficients using rational lower bounds for the sines. For $m=5,6$ with $s≥5$ and $m=7$ with $s≥4$, separate five-step block comparisons use actual grid counts.

#### Finite comparisons

[TriangleMain](EvenHulls/TriangleMain.lean) partitions the integer parameters. The thresholds leave 18 ordinary pairs with $m≥8$. For each one [TriangleCasesA](EvenHulls/TriangleCasesA.lean), [B](EvenHulls/TriangleCasesB.lean) or [C](EvenHulls/TriangleCasesC.lean) gives a list of $s$ actual directions whose score plus $Bs$ reaches the continuous upper bound. A single such witness suffices. For the rational enclosures, start with $x-x^3/6$ with error at most $x^5/100$ on $[0,1]$. Divide the angle by 27 and apply the triple-angle polynomial $3y-4y^3$ three times, checking monotonicity on the input intervals. Comparing the sine at the proposed endpoints divided by six with $1/2$ also certifies $3.1415926≤π≤3.1415927$.

Eight cases use the grid directly. For $s=3$ they have $m=5,6,7,8,10,12$ and for $s=4$ they have $m=5,6$. Split the oriented area and support sum into three cyclic terms of the form
$$
\tfrac12\det(x,y)+\max_{v\in P}\det(x-y,v).
$$
Choose a maximizing vertex for each term. Relative to it each spoke direction is one of $2m$ offsets. Multiplication by $40000\cos α$ expresses the determinant term using two neighboring entries of the table $10000\sin((2i+1)α)$ and the linear term using two individual entries, with the appropriate spoke lengths. [CutsSmallTables](EvenHulls/CutsSmallTables.lean) bounds each entry within two units by symmetry and two angle triplings after division by nine.

[CutsSmallChecks](EvenHulls/CutsSmallChecks.lean) checks every ordered pair of offsets by kernel reduction. For three unit spokes at least one pair has equal parity of direction indices, a property unchanged by using a common reference vertex for that pair. Use the tighter bound once and the unrestricted bound twice. For four steps the lengths are $2,1,1$ up to cyclic permutation, so check both orders involving the doubled spoke. [CutsSmallCases](EvenHulls/CutsSmallCases.lean) compares the resulting upper sums with outward-rounded lower bounds on explicit path scores. [CutsSmallMain](EvenHulls/CutsSmallMain.lean) transfers the certificates back to the three spokes.

### Returning to words

[The combined upper bound](EvenHulls.lean) and sorted construction give equality in the count formula, proving `even_maximum`. We also need a witness in the precise word coordinates. If $f_i$ lists the sorted step indices, rotate the entire construction back through $f_0\pi/m$ and put $h_i=2(f_i-f_0)$. For no steps take rotation zero. The letters are even, nondecreasing and in range. Rotation preserves disjoint interiors, the hull and cell areas, and the vertex sets agree after reindexing. Conversely every retained even word gives a packing by matching consecutive sides. Thus [word_attains and maximum_even](PolygonHulls/Even.lean) give the same greatest element in both sets.

## Odd polygons and the relaxed chain problem

For the rest of the proof $k$ is odd, $m=n-1$, $c=\cos(t/2)$ and $s=\sin(t/2)$. We use **doubled area**, so a cell contributes $2A$. Under the [normalization](OddHulls/A/Normalize.lean) a cell has a type modulo two. Its outward normals have indices of that parity and its vertices have the other parity. Across a shared side the center moves one unit and the type changes. Matching endpoints and propagating along shared edges proves this representation. Consequently the allowed step parities alternate.

Call a packing *one-sided* if its cells can be visited once each by side steps with some counterclockwise hull edge going from the last cell to the first. Extra contacts are allowed. A strict hull corner belongs to just one cell. It must be a vertex of each cell containing it. Comparing the strict supporting direction with the two neighboring vertices puts the radius to that corner within angle $t$ of the supporting direction. Two such radii would give a center distance at most $2R\sin t=\tan t<1$, impossible for distinct cells. For a one-sided packing, open the hull at the specified edge. The intervening corners have nondecreasing cell numbers. Indeed, each cut of the path separates two connected pieces whose corners cannot alternate, and the opening lies across every cut. [Polygon](OddHulls/A/Polygon.lean) implements this ordering. [Small](OddHulls/A/Small.lean) proves one-sidedness for up to three cells.

Temporarily allow overlapping cells. For any parity-compatible word select vertices with nondecreasing cell numbers forming a strictly convex counterclockwise polygon. Its closing edge is the *base*. Write $P$ for the maximum doubled area in this [relaxed class](Chains/Statement.lean). A triangle in one cell supplies an example. Reduction modulo $2k$ leaves finitely many positions, and strict convexity prevents repeated points, so [a maximum exists](Chains/Exists.lean). We will show that $P$ is attained inside a clear ordered chain and that every remaining packing has doubled area at most $P$.

### From a best polygon to a score

Assume $m\ge1$. The [chain lemmas](Chains/Main.lean) show that the first and last selected corners belong to cells 0 and $m$. An edge between distinct cells is called a hop. The following features of the maximizing polygon control its word.

* Changing a single step translates a suffix. For the hop crossing that cut the change of signed area is governed by the scalar product of the displacement change with the quarter-turn of the vector from the base midpoint to the hop midpoint. The [deformation argument](Chains/Deform.lean) accounts for convexity when comparing the alternatives. Thus the step uses a closest allowed direction to this vector. The [lever directions](Chains/Levers.lean) admit increasing lifts, constant across one hop, in a span less than $\pi$. Each lifted letter angle is within $t$ of its lever.
* A vertex protruding past a boundary edge between the corresponding cell indices would permit an improvement by insertion. The same test applies to the end cells at the base. Together with the exchange of letters this restricts each [hop](Chains/Hops.lean) to a single step or a run $(j+1,j)^q$, and proves $h_i\le h_j+1$ for $i<j$.

Lift the first and last vertex directions to integer indices $a,b$ using the base normal. [BestValue](OddHulls/B/BestValue.lean) and [BestSum](OddHulls/B/BestSum.lean) yield the conditions in `Based`. Alongside parity and order we have $a-h_0$ odd, $b-h_{m-1}$ even, $|a-b|\le2$, and $a-k-1\le h_i\le b+1$. There is no disjointness test in this score optimization.

Let $d$ count adjacent descents of one unit. The score $V$ is
$$
 2A+\sum_{i<j}\sin((h_j-h_i)t)+mC+dD
 +R\sum_i\bigl(\sin((a-h_i)t)+\sin((b-h_i)t)\bigr)
 +R^2\left(\sin((a-b)t)-\tfrac{a-b}{2}\sin(2t)\right).
$$
With $\delta=R^2\sin t(1-\cos t)$ the constants are

| $k\bmod4$ | $C$ | $D$ |
|---|---|---|
| 1 | $2Rc+\delta$ | $\sin t-2\delta$ |
| 3 | $2Rc-\delta$ | $\sin t(1-2s/\cos t)+2\delta$ |

To see the bound, expand the shoelace determinant of two vertices as center-center, mixed and radius-radius terms. The center walk gives the pair sum by expanding each prefix. Along a cell side the radius-radius determinant is $R^2\sin(2t)$. Across a single hop and a descending pair the corresponding corrections give $C$ and $2C+D$ in addition to the center terms. [BestSum](OddHulls/B/BestSum.lean) bounds each edge by the difference of prefix contributions with endpoint corrections. The corrections telescope except at the base, producing the last two terms above. This gives $P\le V$ for the lifted maximizer.

Conversely [Path](OddHulls/B/Path.lean) builds an open arc for a based word, working backwards from the end, inserting cell sides between single steps and descending pairs. Their determinant sums give the displayed expression on closing. The [arc lemma](OddHulls/B/Arc.lean) trims the boundary to a strictly convex polygon of at least the signed area, using heights to compare chords and merging equal directions. [PathValue](OddHulls/B/PathValue.lean) also handles the degenerate alternative by a triangle in one cell. Hence every based score is at most $P$. This proves equality of the two maxima without assuming every based word is a packing.

### Removing overlaps

Take the particular maximizing score obtained from the best polygon. The lift also gives width $\max h-\min h\le k+1$ and puts both base indices in each interval $[h_i-1,h_i+k+1]$. At a jump of at least three one may raise the lower letter by two or lower the higher letter by two. Neither [exchange](OddHulls/B/Exchange.lean) can improve the score. Subtract the old value, using $\sin(x+2t)-\sin x=2\sin t\cos(x+t)$ and accounting for the changed descents. The two inequalities [exclude large jumps](OddHulls/B/NoJump.lean) for $k\ge7$. For pentagons they exclude five, and the remaining jump of three requires a [separate check](OddHulls/B/FiveWords.lean) using the multiplicities of letters at each distance from the jump, rational cosine bounds and direct score comparisons for the residual words. In all cases $2(h_{i+1}-h_i)+1\le k$.

Subtracting the first index preserves the score and parities. [Range](OddHulls/B/Range.lean) also uses reversal with reflected indices and a cyclic move of the initial step to handle the upper endpoint $k+1$. This yields a word starting at zero in $[-1,k]$ with the same optimal value. To separate any two nonadjacent cells, take the minimum and maximum letter of the intervening segment and project the center difference on their angular bisector. The projection is the sum of the cosines of the deviations. [Clear](OddHulls/B/Clear.lean) bounds it below by $2R$ for narrow ranges, then for ranges up to $k$ using the steps crossing intermediate directions. At width $k+1$ it treats the two residues of $k$ modulo four separately. In the exceptional configuration with both ends extreme the projection need only reach one, since the bisector and its opposite are side normals. Adjacent cells separate directly along their shared normal.

The polygon supplied by the arc construction lies in the resulting hull. Its doubled area is at least $P$, by the two inequalities above. [Realize](OddHulls/B/Realize.lean) and [Packing](OddHulls/B/Packing.lean) thus furnish a genuine packing and the required lower bound.

## Bounding packings that are not one-sided

### From cuts to weighted vectors

As in the even proof, take a spanning tree. Now label its cuts using the **cell owners of the hull corners**. Connecting corners to their centers lets the same nonalternation argument apply. For each gap $g$ between successive corners, sum the signed tree vectors along the path between their owners. This gives their displacement $d_g$, and the identity holds also when centers are replaced by arbitrary assigned points, called nodes. Each contributing tree edge appears on two gaps with opposite signs. If a gap used every edge its path would visit the entire tree and the packing would be one-sided. If it misses exactly one edge, the omitted edge attaches a leaf to that path. See [Labels](OddHulls/A/Labels.lean).

For a function $N$ that is subadditive and absolutely homogeneous write
$$
 \Phi_N(d)=\sum_g N(d_g)+\sum_{j<i}[d_j,d_i].
$$
The second term is the shoelace sum for the closed walk of nodes. Two bounds control the difference between this walk and the actual corners.

* With centers as nodes, [Contact](OddHulls/A/Contact.lean) gives $2A+\Phi_N(d)$ as an upper bound. The function `contactNorm` in [Interface](OddHulls/Interface.lean) maximizes projections on a half-step grid, with radii $2R$ at odd indices and $2Rc+\delta$ at even indices. Lifting successive corner normals reduces the local estimate to corner index differences of magnitude at most two. Same-type pairs can use just their own corner directions. Opposite types use a separating side.
* Let a node stay at its center or move distance $u$ in a grid direction. Only cells contributing strict corners need this restriction. Summing the support contributions over the turning normal cones and integrating their envelope over one revolution gives the [disc bound](OddHulls/A/Disc.lean)
$$
 2k\sin t(R^2+u^2)+8ksRu+\Phi_N(d),\qquad N(z)=2(R+u)|z|.
$$

For the latter choose $u=s/2$. Split each tree displacement at the shared side midpoint. Charge each half a mass $w$ such that the vector lies in $w$ times the regular $2k$-gon with vertex angles $(j+1/2)t$. For a shift toward direction $b$ and a half edge toward $b+q$, the support inequalities allow $(1-s\cos(qt))/(2c)$. A leaf pays $(1-s)/(2c)$ and a degree-two node can charge $c/2$ per incidence. Summing the [local choices](OddHulls/A/Nodes.lean) with the tree degree identity gives total mass at most $cm-s(1-s)/c$ for $k\ge7$. [NodesFive](OddHulls/A/NodesFive.lean) distinguishes the pentagon junction types.

### Transfer and comparison

Suppose total mass is bounded by $W$ and each gap uses at most $W-h$, $h>0$. For the center bound use unit masses and $h=1$. For moved nodes use the lower bounds on the omitted masses. Pad the total to $W$ with an unlabelled edge of zero displacement carrying the unused mass. It contributes to no gap. Two labels with disjoint endpoints have zero mixed determinant coefficient by noninterlacing. Redistributing their combined mass along fixed rays makes the determinant part affine and the length part convex. An endpoint of the allowed interval therefore does at least as well. [Transfer](OddHulls/C/Transfer.lean) iterates until a gap is tight or all positive-mass edges interact pairwise. If only the unlabelled edge survives, the objective is zero and the star bound holds trivially. If every surviving positive edge meets a common gap, this gap misses zero mass, contradicting $h>0$. Thus when all positive-mass edges interact pairwise, the remaining possibility is a triangle. A two-coloring of gaps with opposite colors on each label rules out triangles, in particular for a path.

At a gap of load $W-h$, called the hub, group the incident mass by line. The remaining mass $h$ contributes at most $\alpha h^2$ internally, where $\alpha=\cot(t/2)/(2k)$, and zero for a single unit. Convexity allows the remaining interaction to be bounded using one off-hub vector. It can interact with at most two groups at the hub, one at each endpoint of its label. [Direct](OddHulls/C/Direct.lean) retains the actual omitted vector when there is just one. The resulting star and triangle expressions are given explicitly in [Interface](OddHulls/Interface.lean).

For line masses $W_i$ the quadratic star term is $W^T K W/2$ with $K_{ij}=|\sin((i-j)t)|$. Each row sums to $\cot(t/2)$. The cyclic second-difference identity
$$
 K_{i+1,j}+K_{i-1,j}-2\cos(t)K_{ij}=2\sin(t)\,\mathbf1_{i=j}
$$
and the difference representation of zero-sum vectors give nonpositivity on that subspace. Splitting off the mean bounds the quadratic term by $\alpha(\sum_i W_i)^2$. [Sine](OddHulls/C/Sine.lean) completes the square in the presence of linear charges as well. [Tents](OddHulls/C/Tents.lean) uses piecewise linear weights on cyclic indices to account for the two marked groups. The comparisons below bound these expressions against values reached by relaxed polygons, which suffice because every such value is at most $P$.

### Odd polygons with at least seven sides

[Final](OddHulls/C/Final.lean) proves strict loss outside the one-sided class in the following ranges.

| Range | Comparison |
|---|---|
| $n=4$ | Separate a path from three leaves at a single cell. Count visits to each leaf. [FourSmall](OddHulls/C/FourSmall.lean) checks odd $7\le k\le37$, and [Four](OddHulls/C/Four.lean) uses the uniform bound for $k\ge39$. |
| $k=7$, $5\le n\le21$ | [DataSeven](OddHulls/C/DataSeven.lean) compares the contact estimates with heptagon words. |
| $k=7$, $n\ge22$ | [Seven](OddHulls/C/Seven.lean) compares moved-node bounds with word polynomials by residue modulo 14. |
| $9\le k\le29$, $5\le n\le39$ | Tables DataA through DataD in [part C](OddHulls/C) certify upper estimates and explicit lower witnesses. |
| $k\ge31$, $5\le n\le19$ | [Thin](OddHulls/C/Thin.lean) scales directions into the polygon for 31 and compares 15 bounds there with a uniform lower estimate. |
| $k\ge31$, $n\ge20$, or $9\le k<n$, $n\ge40$ | [Large](OddHulls/C/Large.lean) bounds the triangle by the moved-star estimate and beats that estimate with the constructions below. |

For $n\le k$ in the large case, round directions spaced by $\pi/n$ to the required alternating grids with one shared phase. Averaging over $2n$ phases interpolates the sine of each difference between consecutive parity-compatible grid points. The [rounded estimate](OddHulls/B/Rounded.lean) is reached or exceeded by some phase. Bounding the interpolant below by $(1-t^2/2)\sin x-0.13t^3$ gives the [uniform estimate](OddHulls/B/Uniform.lean). For $n>k$ write $m=k+f-1+2q$, $f\in\{1,2\}$. Use a staircase with $q$ descending pairs distributed over $k$ directions. [Block](OddHulls/B/Block.lean) averages over $k$ phases and uses a discrete Wirtinger inequality to control rounding in the quadratic term. The result is the explicit `lowerBlock` bound of [Interface](OddHulls/Interface.lean).

### Pentagons

For $4\le n\le14$, [Small](OddHulls/D/Small.lean) bounds **all** packings by the value of an explicit [pentagon word](OddHulls/B/WordsFive.lean). A connected configuration starts, up to symmetry and choice of growth order, with a cell and two neighbors on adjacent or nonadjacent sides. [Visit](OddHulls/D/Visit.lean) proves completeness of the list of possible extensions. Signs are checked in the golden-ratio ring. For pruning, enclose cells in decagons. If $B\subseteq A$ are compact convex sets and $B$ moves by $v$, the [sliding lemma](OddHulls/D/Slide.lean) bounds the area added to $A$ by half the sum of their transverse widths times $|v|$. [Grow](OddHulls/D/Grow.lean) iterates this bound, charging each future direction its initial width and adding absolute determinants for pairs of future steps. A branch ends when the resulting bound covers every completion. The finite checks and their soundness proofs are part of the Lean argument.

For $n\ge15$, [Final](OddHulls/D/Final.lean) splits according to whether each gap misses two or more edges. Otherwise the path plus one leaf description leaves a path or a degree-three junction. [Big](OddHulls/D/Big.lean) separates consecutive incident sides from the other junction shape and treats each possible extra leaf. It uses transfer or the direct bound, with a special node choice at a junction contributing no corner. [Triangle](OddHulls/D/Triangle.lean) handles triangles. For stars, [Star](OddHulls/D/Star.lean) bounds the corrections by chords and [Rows](OddHulls/D/Rows.lean) checks integer inequalities for $15\le n\le24$ and the increment by ten, matching the ten residue classes of the staircase values. This proves the required upper bound without any uniqueness assertion.

## Equality and the odd leading coefficient

Every packing now has doubled area at most $P$, and the clear ordered witness has doubled area at least $P$. [OddFormula](PolygonHulls/OddFormula.lean) divides by $2A$ to give `odd_maximum` for $n\ge2$. The odd word coordinates agree because $ik\equiv i\pmod2$. Including the empty word and combining with the even case proves [maximum](Solution.lean).

Finally all terms of $V$ except the pair sum are $O_k(n)$ by the base and descent bounds. Group consecutive letters in pairs. Opposite parity gives each vector sum length at most $2c$ on a half-index line. Each pair of groups contributes a determinant of their vector sums. Within-group terms and a possible unpaired step cost $O(n)$. The sine inequality for the line counts therefore gives $V\le c^2\alpha n^2+O_k(n)$. Conversely the block estimate above has leading term $4c^2\alpha q^2$ and $2q=n-O_k(1)$. For pentagons the explicit ten residue polynomials give the same coefficient by $c^2\alpha=(3\sin t+4\sin(2t))/20$. Enlarge the linear error for small sizes, including $n=1$. Dividing by $2A$ proves [odd_leading](PolygonHulls/Leading.lean)
$$
 \left|M_k(n)-\frac{\cos^3(t/2)}{k^2\sin(t/2)\tan t}n^2\right|\le B_k n
$$
for some $B_k$ independent of $n$.

The problem and constructions appear in [Sascha Kurz, §§II.9 and II.11, Problem 3](https://arxiv.org/pdf/2612.18485v1). The arguments use ideas from [Pragyaan Gaur, preprints 035, 036, 075 and 076](https://github.com/pragyaangaur/discrete-geometry/tree/feb444a97a2ddd0536090360d755516b466b6631/preprints), including labels, transfers and step projections. [Shishir Pai](https://media.shishirpai.com/math/odd-polygon-hulls/a740afa258278064.pdf) proved the odd leading coefficient and developed the sine-kernel and midpoint ideas. The derivation here obtains that coefficient from the exact maximum. Priority for the full result is unsettled.
