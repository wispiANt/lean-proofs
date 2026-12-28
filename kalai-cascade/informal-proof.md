# A cascade counterexample from the projective plane of order three

For a finite set $X$ in real $d$-space and an integer $r\ge 1$, a point
belongs to $T_r(X)$ if it lies in **all** the convex hulls of some $r$
pairwise disjoint subsets of $X$. The contribution $c_r$ is zero if
$T_r(X)$ is empty and $1+\dim_H T_r(X)$ otherwise, where $\dim_H$ denotes
Hausdorff dimension.

Kalai’s cascade conjecture asks whether $\sum_{r=1}^{|X|} c_r\ge |X|$
for every such set in every dimension. Its prefix form asks whether,
for every $r\ge 1$, a sum $\sum_{i=1}^r c_i<|X|$ forces $T_{r+1}(X)$
to be nonempty. We refute both forms with 117 points in dimension 13.

## 1. The points

Index both points and lines by the 13 nonzero triples over the field of
three elements whose first nonzero coordinate is 1, in lexicographic order.
A point lies on a line if their dot product is zero in this field. Lean
lists the incident points of each line and checks four facts directly.
Each line has four points, two distinct lines meet exactly once, any
two points lie on a line, and a line separates any ordered pair of distinct
points. Thus three distinct lines cover at least nine points. The first
two cover seven and the third meets their union in at most two.

Use one real coordinate per line. For each line $L$ take the eight points
$j e_L$ for $1\le j\le8$. For each projective point $p$ take $v_p$ with
entry zero on lines through $p$ and $-1$ elsewhere. The positive axes and
heights distinguish all 104 axis points. Each has a positive entry while
the remaining 13 vectors are nonpositive and separated by the lines.
Hence $|X|=117$.

## 2. Coordinate signs

Call the disjoint subsets witnessing membership of $x$ in $T_r(X)$ rows.
Selecting one point per row always gives distinct points. This also proves
for arbitrary finite sets that orders above the cardinality are empty.

If $x_L>0$, every row contains a positive point on axis $L$, since otherwise
its hull lies in the closed half-space with coordinate at most zero. There
are only eight such points. Thus $x\le0$ for $r\ge9$. Similarly, if $x_L<0$,
every row contains some $v_p$ with $p$ off $L$. Only nine such points exist,
so at order ten and above only the origin is possible.

## 3. Order nine

Suppose three coordinates $a,b,c$ are negative. In each row choose a point
$f_i$ off line $a$. If $f_i$ lies on $b$, choose $g_i$ off $b$ in the same
row. Otherwise choose $g_i$ off $c$. All choices refer to the projective
indices of vectors in that row.

Where the choices agree, the point misses all three lines. There are at
most four such rows. Where they disagree, $g_i$ is outside the entire
nine-element image of $f$, since no other row can use it either. These
second choices are distinct, giving at most four more rows. This contradicts
the nine required rows.

Consequently the support has at most two coordinates. Enlarge it to a
pair if necessary. Each pair gives a coordinate plane parametrized by a
linear map from real two-space. This map is Lipschitz, so the dimension
of its range is at most two. The finite union of the ranges has the same
upper bound by countable stability of Hausdorff dimension.

## 4. Cancellation at the origin

In a convex representation of zero in a row, some weighted coordinate
is strictly negative. Otherwise each weighted coordinate is nonnegative
and sums to zero in its column, so they all vanish. At least one weight is
positive and none of the vectors is zero, a contradiction.

Choose a vector giving a negative term. It must be a $v_p$ with positive
weight. At every line missing $p$, the negative contribution needs a
positive term from that axis in the same row.

If there are at least eleven rows, their chosen projective points leave at
most two unchosen. Some line contains those unchosen points, padding to two
if needed. Each of the nine points off this line was chosen in a different
row. Their cancellations need nine distinct positive points on one axis,
where there are only eight. Thus all orders from eleven onward are empty.

## 5. The sum

The ambient dimension bounds the first eight contributions by 14 apiece.
The ninth contributes at most three and the tenth at most one, including
the possibility of empty regions. The sum through ten and the full sum
are therefore at most $8\cdot14+3+1=116<117$. In particular the strict
prefix deficit at ten coexists with an empty eleventh region.
