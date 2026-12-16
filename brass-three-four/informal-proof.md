# A diameter graph that survives deletions

Fix a deletion budget $m\ge 0$. Put $h=m+1$, $n=2h+1$ and $\theta=\pi/n$.
Rows and columns are indexed cyclically modulo $n$. We first specify the
geometry, then show why a small deletion set leaves enough of it intact to
rule out a proper three-colouring.

## Two circles and a stack of grids

In a plane let $u(x)$ be the unit vector at angle $x(\pi-\theta)$.
Increasing $x$ by $n$ adds $2h\pi$. For two distinct indices whose
representatives differ in absolute value by $d$, their dot product is
$(-1)^d\cos(d\theta)$. Since $\theta\le d\theta\le\pi-\theta$, this lies
between $-\cos\theta$ and $\cos\theta<1$. In particular the vectors are
distinct. Cyclic neighbours have dot product $-\cos\theta$, including
the wrap from $n-1$ to zero.

Identify four-space with two orthogonal coordinate planes. For each
$\ell=0,\ldots,h$ let $t_\ell=\theta/4+\ell\theta$. These angles run
from $\theta/4$ to $\pi/2-\theta/4$. Include the points

$$
X_\ell(y,x)=(-1)^\ell(\cos t_\ell\,u(x),\sin t_\ell\,u(y)).
$$

Set $D=\sqrt{2+2\cos\theta}$. Choose $0<r<1$ satisfying

$$
1+r^2+2r\cos(\theta/4)=D^2.
$$

The left side is continuous, starts at $1<D^2$ and at $1$ exceeds
$D^2$ because $\cos(\theta/4)>\cos\theta$. Complete the set with caps

$$
L(x)=(-r u(x),0),\qquad U(y)=(0,(-1)^{h+1}r u(y)).
$$

All labels denote different points. Both block lengths of a grid point
are positive, whereas a cap has one zero block. The first grid block
length strictly decreases with the layer index. Once the layer is known,
the two directions recover the indices. On either cap the nonzero block
alone recovers the index. Thus deleting a point costs one label.

## Which distances matter

Grid points are unit vectors, so their squared distance is $2$
minus twice their dot product. Within one grid the dot product is a
weighted average of the two planar dot products, with weights
$\cos^2 t_\ell,\sin^2 t_\ell$. It is at least $-\cos\theta$, with equality
whenever both indices move to neighbours, in either direction.

Between distinct grids, each signed planar dot product is at least $-1$.
Positivity of the block lengths gives a lower bound

$$
-\cos t_\ell\cos t_k-\sin t_\ell\sin t_k
=-\cos(t_\ell-t_k)\ge -\cos\theta,
$$

since the absolute angle difference is at least $\theta$ and below $\pi/2$.
Matching indices on consecutive grids give equality by the alternating sign.

Either grid block has length at most $\cos(\theta/4)$. Thus the squared
distance to a cap is at most $1+r^2+2r\cos(\theta/4)=D^2$. Equality holds
from $L(x)$ to every $X_0(y,x)$ and from $U(y)$ to every $X_h(y,x)$.
On one cap squared distances are at most $r^2D^2$, and between caps
they equal $2r^2<2<D^2$. This proves the diameter bound and exhibits
all the edges we will use.

## What survives

Delete at most $m$ points. At least one of the $h+1$ grids, say $p$,
survives whole. Mark a row index for each deleted grid point and each
deleted upper cap point, using its $y$ coordinate. Each mark forbids at
most two starts of a consecutive pair. As $2m<n$, there is a pair
$j,j+1$ of rows intact throughout the stack with $U(j)$ present.
Independently, using columns and lower caps, choose intact columns
$i,i+1$ with $L(i)$ present.

## A colour sum on two rows

Suppose every surviving diameter edge has differently coloured endpoints.
Read colours cyclically as $0,1,2$. Write $s(a,b)=1$ for a forward step
and $-1$ for a backward step (zero for equality). Around any properly
coloured four-edge closed walk the sum is divisible by three, even, and
at most four in absolute value. Hence it is zero. In particular two
two-edge paths with common ends have equal sums.

For adjacent intact rows with colour sequences $a,b$ define

$$
W(a,b)=\sum_x [s(a_x,b_{x+1})+s(b_{x+1},a_{x+2})].
$$

Each summand follows two diameter diagonals. Two observations explain
why the caps control this sum.

* Suppose a second pair $c,d$ also has proper diagonals and corresponding
  entries of $a,c$ and of $b,d$ differ. Join corresponding entries.
  Each diagonal and its counterpart form a four-edge walk with the joins.
  Applying the zero-sum rule twice, the first pair's summand minus the
  second's is $s(a_x,c_x)-s(a_{x+2},c_{x+2})$. Summing cyclically gives
  $W(a,b)=W(c,d)$.
* If a colour $v$ is absent from $a$, replace the middle colour of each
  path by $v$ using the two-path rule. The new sum telescopes since its
  summands are $s(a_x,v)-s(a_{x+2},v)$. Thus $W(a,b)=0$.

At the top, row $j$ avoids the colour of $U(j)$. The second observation
gives zero for its pair. The first carries zero through consecutive layers
to $p$ using matching vertical edges. Interchanging rows and columns,
the lower cap $L(i)$ gives zero for the column pair at $p$.

## The contradiction on the intact grid

Write $g(y,x)$ for the colours on grid $p$. Compare rows $y,y+1$ with
rows $y+1,y+2$ shifted one column forward. Corresponding entries now
differ by diagonal edges. The first observation applies, and simultaneous
cyclic shift leaves the sum unchanged. Thus all adjacent row sums agree
and are zero. The same reasoning gives zero for all adjacent column sums.

Define the two oriented diagonal totals

$$
A=\sum_{y,x}s(g(y,x),g(y+1,x+1)),\qquad
B=\sum_{y,x}s(g(y+1,x),g(y,x+1)).
$$

Summing the row sums gives $A+B=0$ after shifting the second term's
index by one. Summing the column sums gives $A-B=0$ because the second
diagonal is traversed backwards. Hence $A=0$. But $A$ comprises $n^2$
terms each equal to $1$ or $-1$, an odd number of odd integers.
This contradiction proves the claim for every $m$.
