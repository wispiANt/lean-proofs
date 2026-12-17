# From boundary cuts to an optimal polygonal path

Use the notation of the [formula](README.md). Write $u_i=(\cos(iπ/m),\sin(iπ/m))$ and $[x,y]=x_1y_2-x_2y_1$. Let $Q(c)$ denote the quadratic part of the count score. A pair of distinct step occurrences contributes half the absolute determinant to $Q$. The maximum over counts exists because each coordinate is bounded by $s$ and at least one count vector is available.

## From cells to unit steps

The two diameters through consecutive vertices span the plane. Their convex hull contains an open neighborhood of the center, so the compact cell has finite positive area. Two cells sharing a side have opposite cyclic orders on that side. Indeed, the directed chord determines the outward normal by a fixed quarter-turn and rescaling. Matching both endpoints in the same order would give the same center. Reversing them gives opposite normals and places the centers twice the apothem apart. Since there are an even number of vertices, the two vertex direction sets coincide. Propagate this along edge connections.

After rotation and scaling, the common cell $P$ has center zero, vertex angles $-α+iπ/m$, radius $R$ and apothem $1/2$. The area ratio is invariant because both measures acquire the same positive determinant factor. Triangulation gives area $A$. The hull of the union is $K+P$, where $K$ is the convex hull of the centers. Each graph edge has displacement $±u_i$. The open inscribed disks show that any two distinct centers are at least one apart. In [Disk](EvenHulls/Disk.lean) the disk inclusion follows by maximizing a separating functional at a vertex and comparing with its two neighbors. Nonincident unit edges cannot meet. At an intersection the nearer endpoint on each edge is at distance at most half a unit, and equality in the triangle inequality forces collinearity and coincident endpoints.

## Area and widths

Let $e_i$ be the directed edges along the first half of the cell boundary. Up to translation $P$ is the sum of the segments $[0,e_i]$. Indeed the vertices occur as prefix or suffix sums. For every linear functional the projected steps change sign at most once along the half-boundary. Consequently its maximum on the segment sum occurs at one of these sums. Separation gives the reverse inclusion. Central symmetry now gives

$$
b(z)=\max_{p\in P}[z,p]=\tfrac12\sum_{i<m}|[e_i,z]|.
$$

In particular $b(u_i)=B$ by the vertex angles. Adding a vertical segment of length $t$ extends every nonempty vertical slice of a compact convex set by $t$. Integrating the slices gives an area increment of $t$ times horizontal width. In [Extrude](EvenHulls/Extrude.lean), changing coordinates to $([e,x],e\cdot x)$ gives the corresponding increment for the segment from zero to $e$. Its value is the length of the projection $[e,K]$. The zero vector is handled separately. Projection lengths add under Minkowski addition, so

$$
|K+P|=|K|+A+\sum_{i<m}\operatorname{length}\{[e_i,x]:x\in K\}.
$$

This holds also for a segment or a single center.

## Attainment

Choose optimal counts, orient the steps as $u_0,\ldots,u_{m-1}$ and sort them. Consecutive occupied directions differ by at most $π/2$. Otherwise increase every index before such a gap by one. Each cross angle $δ$ satisfies $δ-π/(2m)≥π/2$, so $\sin(δ-π/m)≥\sin δ$. All linear projections in the shifted part improve strictly.

In any nonempty subwalk an occupied direction within $π/2$ of both extremes gives a projection of at least one. If none occurs, choose a grid direction near the midpoint of the extremes inside that interval. Its two bracketing steps have nonnegative angular distances adding to at most $π/2$, so their cosines sum to at least one. Every other projection is nonnegative. These projections separate the cell interiors. Consecutive cells have the required coincident side endpoints.

The ordered path has nonnegative pair determinants. Its fan triangles supply at least $Q(c)$ of center area. Each projected walk changes direction at most once, so its width is at least half its absolute travel plus half its absolute displacement. The resulting width sum is at least $Bs+b(z)$ for endpoint displacement $z$. A single cell vertex gives $b(z)≥R\sum_i c_i\sin((2i+1)α)$. The construction in [CloneLower](EvenHulls/CloneLower.lean) thus reaches at least the stated answer. The upper bound will force equality.

## The boundary of a tree

Choose the extreme centers $x_i$ in positive order, with the first repeated at the end. A generic linear coordinate and increasing slopes from the first point give this order. Triangulate from that point. For one or two extremes the area is zero. Write $d_i=x_{i+1}-x_i$. Shoelace and telescoping give the center area $\tfrac12\sum_{j<i}[d_j,d_i]$. In every projection a closed walk travels at least twice the distance between the extreme values. Thus the excess over $A$ is bounded by

$$
\sum_i b(d_i)+\tfrac12\sum_{j<i}[d_j,d_i].
$$

Build a spanning tree from the first extreme by adding one new vertex at a time. Every edge cuts the tree into two connected parts. The part away from the root has an indicator on the ordered extremes. These indicators are nested or disjoint.

The crucial planar fact is that the two parts cannot alternate around the boundary. Otherwise disjoint embedded paths would join opposite pairs of four extreme points. [Crossing](EvenHulls/Crossing.lean) proves the obstruction by a signed crossing count. Form the rectangular array of differences between vertices on the two paths. Each elementary rectangle lies in the difference of two disjoint segments, a convex set avoiding the origin. The signed angular jumps around such a rectangle sum to zero. To see the triangular version, three vectors turning strictly in the same sense around the origin would give a positive dependence by the determinant identity
$[y,z]x+[z,x]y+[x,y]z=0$.
The proof treats zero signs consistently by putting points of the reference line on its nonpositive side. Interior jumps cancel. On each outside row or column, extremality keeps the convex hull of the differences away from zero, so the jumps telescope to a single jump. Alternating endpoints force a nonzero sum around those four corners.

Thus every nonempty indicator is an interval on the list opened at the root. Taking successive differences gives a step on one gap and its negative on another. Empty intervals contribute nothing. Labels are the unordered pairs of gaps. Labels with four distinct endpoints cannot interlace because their intervals are nested or disjoint.

## Cloning and the two possible supports

Fix at each gap a linear functional attaining $b$ there. Their sum gives a linear lower bound on the support part, exact at the current assignment. The remaining determinant expression is quadratic in the step multiplicities. A type has zero self-interaction. Equal labels give zero interaction, as do disjoint labels by noninterlacing and cancellation. For two types with zero interaction, holding their combined mass fixed makes the resulting objective affine. Move all the mass to the endpoint with the larger marginal value. Restoring $b$ can only increase this bound.

Iterate on the strictly smaller support. The retained multiplicities are integers and their sum is at most $s$. These transfers take place in a relaxed set of gap assignments. Only the original arrangement and the final sorted construction need to be actual packings.

Distinct pairwise intersecting two-element labels form a star or a triangle. For a star, place the common gap last. The determinant term is bounded by the half-sum of absolute pair determinants. The other gaps cost at most $B$ per step. One vertex supporting the last gap controls all remaining projections. Relabel the lines cyclically to use that vertex in the count score. Extra unused steps can be added since the score coefficients are nonnegative.

For a triangle the three increments are $x-y,y-z,z-x$ with $x,y,z$ grid spokes of positive integral lengths. The determinant term is $D=[x-y,y-z]/2$. We must dominate $D+b(x-y)+b(y-z)+b(z-x)$ by $Bs$ plus a count score, now taking $s$ to be the sum of the three lengths.

## Octagons

For each of the three differences choose a vertex attaining its support. A unit grid spoke has just two possible absolute projections against the vertices, $H=1/2$ and $L=R\sin α$. At any spoke the two incident vertices charge at most $H+L$ unless both give $H$.

Modulo opposite vertices, each direction has two adjacent high corners out of four. Choose the majority corner for the three selected vertices. To see why this works, encode the four corners in cyclic order by 00, 01, 11, 10. Each adjacent pair fixes one bit, so coordinatewise majority belongs to every pair containing at least two of the chosen vertices. [Octagon](EvenHulls/Octagon.lean) checks the finite statement directly. For each spoke the incident charges are therefore at most $B$ plus its absolute projection against this one corner, multiplied by its length. Bound the signed determinant sum by the corresponding absolute sum. Relabeling the lines gives the required path score.

## Three spokes for larger polygons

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

### Lower bounds from chords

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

### Finite comparisons

[TriangleMain](EvenHulls/TriangleMain.lean) partitions the integer parameters. The thresholds leave 18 ordinary pairs with $m≥8$. For each one [TriangleCasesA](EvenHulls/TriangleCasesA.lean), [B](EvenHulls/TriangleCasesB.lean) or [C](EvenHulls/TriangleCasesC.lean) gives a list of $s$ actual directions whose score plus $Bs$ reaches the continuous upper bound. A single such witness suffices. For the rational enclosures, start with $x-x^3/6$ with error at most $x^5/100$ on $[0,1]$. Divide the angle by 27 and apply the triple-angle polynomial $3y-4y^3$ three times, checking monotonicity on the input intervals. Comparing the sine at the proposed endpoints divided by six with $1/2$ also certifies $3.1415926≤π≤3.1415927$.

Eight cases use the grid directly. For $s=3$ they have $m=5,6,7,8,10,12$ and for $s=4$ they have $m=5,6$. Split the oriented area and support sum into three cyclic terms of the form
$$
\tfrac12\det(x,y)+\max_{v\in P}\det(x-y,v).
$$
Choose a maximizing vertex for each term. Relative to it each spoke direction is one of $2m$ offsets. Multiplication by $40000\cos α$ expresses the determinant term using two neighboring entries of the table $10000\sin((2i+1)α)$ and the linear term using two individual entries, with the appropriate spoke lengths. [CutsSmallTables](EvenHulls/CutsSmallTables.lean) bounds each entry within two units by symmetry and two angle triplings after division by nine.

[CutsSmallChecks](EvenHulls/CutsSmallChecks.lean) checks every ordered pair of offsets by kernel reduction. For three unit spokes at least one pair has equal parity of direction indices, a property unchanged by using a common reference vertex for that pair. Use the tighter bound once and the unrestricted bound twice. For four steps the lengths are $2,1,1$ up to cyclic permutation, so check both orders involving the doubled spoke. [CutsSmallCases](EvenHulls/CutsSmallCases.lean) compares the resulting upper sums with outward-rounded lower bounds on explicit path scores. [CutsSmallMain](EvenHulls/CutsSmallMain.lean) transfers the certificates back to the three spokes.

## Conclusion

[The combined bound](EvenHulls.lean) covers octagons and both branches for larger polygons. The tree argument therefore bounds every packing by the displayed formula in the [README](README.md). Choose a maximizing count vector in the finite nonempty set of compositions of $n-1$ into $m$ nonnegative parts. The sorted construction attains at least this bound, hence equality. Undoing the common similarity preserves the area ratio. This gives both greatest elements in [the theorem](Solution.lean).
