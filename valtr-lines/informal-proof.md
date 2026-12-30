# From a slope sweep to separated lines

## 1. Coordinates and strips

Fix $D\ge1$, and put
$$
H=64(2D+2),\qquad \eta=1/(1024H),\qquad A=4H/\eta,\qquad B=H+DA.
$$
Take an integer $N>2+(2H)^2+2A$ and $n\ge N$. Write $t=\sqrt n$. Assume the $n$ points have all distinct-pair distances in $[1,Dt]$. Subtract the minima of the two coordinates, attained possibly at different points, then multiply both coordinates by $t$. Thus $X=t(x-x_0)$ and $Y=t(y-y_0)$ lie in $[0,Dn]$. The same horizontal constraint holds throughout the convex hull by convexity. Distances called $r$ below are in the original units.

For each $j=0,\ldots,n-1$ put $u=j/n$. Assign each point the integer
$$
k=\lfloor (Y-uX)/H\rfloor.
$$
A slot is a pair $(j,k)$. Include all integers from $\lfloor-Dn/H\rfloor$ to $\lfloor Dn/H\rfloor$ at every slope, allowing empty slots. There are at most $n(2Dn/H+2)\le n^2/64$ slots because $n\ge H$. Each point belongs to exactly one slot at each slope. Consequently the loads $m$ sum to $n^2$.

## 2. Multiplicity and packing

For two distinct points in one slot, the floor inequalities give $|\Delta Y-u\Delta X|<H$, including for negative bins. Hence
$$
tr\le |\Delta X|+|\Delta Y|\le 2|\Delta X|+H.
$$
As $t\ge2H$ and $r\ge1$, we have $|\Delta X|\ge tr/4$. Vertical pairs cannot collide. The exact slope $a=\Delta Y/\Delta X$ therefore satisfies $|an-j|\le 4Ht/r$. At most $1+8Ht/r$ integer indices are possible, each giving at most one shared slot.

Around a fixed center, let $k$ other points lie within distance $s\ge1$. The open disks of radius $1/2$ about these points are disjoint even when their boundaries touch. They lie in the disk of radius $s+1/2$, so comparison of areas gives $k\le(2s+1)^2\le9s^2$. For $s<1$ there are no such neighbors.

Remove a farthest point at distance $r$ from a nonempty set of $k$ neighbors. Since $\sqrt{k}\le3r$,
$$
1/r\le3/\sqrt k\le6(\sqrt k-\sqrt{k-1}).
$$
Induction, with arbitrary choices in ties, bounds the reciprocal sum by $6\sqrt k$. For radius $Rt$, $R\ge0$, this gives at most $18Rt$, which we relax to $36Rt$.

## 3. Long witnesses

For any collection of slots where all distinct pairs in a slot are at distance at most $Rt$, count ordered triples consisting of a slot and two points in it. For each first point, the diagonal contributes at most $n$ and the other points contribute at most
$$
9R^2t^2+8Ht\cdot36Rt.
$$
Summing over first points gives $\sum m^2\le C(H,R)n^2$ with $C(H,R)=1+9R^2+288HR$. This counts repetitions over slots.

A good slot has a pair at distance at least $\eta t$, equality included. On the remaining slots $C(H,\eta)<2$ because $H\eta=1/1024$ and $\eta\le1/1024$. By Cauchy–Schwarz their total load squared is at most $(n^2/64)2n^2<n^4/4$. Thus the good slots carry at least $n^2/2$. Applying Cauchy–Schwarz there with $R=D$ shows that their number is at least $n^2/(4C(H,D))$.

## 4. Returning to exact lines

For any long pair in a good slot write its line as $Y=aX+b$. By section 2, $|an-j|\le A$. Since $n\ge2A$, $-1/2\le a\le3/2$. Substituting either endpoint gives $|b-kH|\le H+DA=B$. In original coordinates this is the affine graph with slope $a$ and intercept $y_0-ax_0+b/t$, containing both original points.

Let two such lines have smaller unoriented angle $\theta<1/n$. Their direction vectors $(1,a)$ and $(1,a')$ have lengths at most two. The absolute determinant equals the product of these lengths times $\sin\theta$, independent of orientation. Hence $n|a-a'|\le4$ since $\sin\theta\le\theta$. If a point of the hull is within distance $1/t$ of both lines, each vertical residual in scaled coordinates is at most two. Subtracting the residuals and using $0\le X\le Dn$ gives $|b-b'|\le4+4D$. These slope and intercept bounds also hold for coincident lines.

In either case the corresponding slots satisfy
$$
|j-j'|\le2A+4,\qquad |k-k'|\le(2B+4+4D)/H.
$$
Choose positive integers $J,Q$ strictly exceeding the respective bounds. Some class modulo $(J,Q)$ contains at least a fraction $1/(JQ)$ of the good slots. Choose one long pair per retained slot. A conflict or coincident line would give two differences divisible by their respective moduli and strictly smaller in absolute value. Both differences must vanish, even for negative indices. Distinct retained slots therefore give distinct separated lines.

This proves the long-witness theorem with $c=1/(4C(H,D)JQ)$. Forgetting the length bound proves Valtr’s conjecture. The upper bound is informal. Each of the $n(n-1)/2$ unordered point pairs spans one line, so a larger order of growth is impossible.
