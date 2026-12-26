# Disjoint selections for squares and disks

## A strip proof for arbitrary axis-parallel squares

Write $Q(c,r)=c+[-r,r]^2$, with $r>0$. We prove that some pairwise disjoint subfamily covers at least $100/829$ of the union. Decimals below are exact rationals.

### One step

For the empty family take the empty selection. Otherwise translate and scale a largest square to $Q(0,1)$. All half-sides are now at most one. Let $N$ be the union of squares with $\|c\|_\infty\le 1+r$. These include all squares meeting the largest and are contained in $[-3,3]^2$.

A step selects disjoint squares, then discards all squares meeting any of them. It suffices to find a step where the discarded union has area at most $8.29$ times the selected area. Indeed, selections at later steps are disjoint from earlier ones, and the discarded unions cover the original union. This is the finite induction in [Base](RadoSquare/Base.lean).

Suppose no such step exists. Selecting the largest alone gives $|N|>33.16$. We will find at least $2.8405$ missing area in the box of area 36, a contradiction.

### Measuring outward reach

Fix $0\le t\le1$. In coordinates $(x,y)$, consider squares of $N$ with right edge beyond 2 and top edge beyond $1+t$. Let $a$ be 3 minus the largest such right edge, or 1 if there is no candidate. Then $0\le a\le1$. Throughout $y>1+t$, points of $N$ satisfy $x\le3-a$. Repeat in the three frames $(y,-x),(-x,-y),(-y,x)$ to obtain $b,d,e$.

If $a<1$, a maximizing square has half-side $r\ge1-a/2$ and lies in $x\ge1-a$, $y>t-1$. A following candidate in the next frame lies in $x<1-t$, so these two are disjoint when $a\le t$. Opposite candidates are always disjoint. The strict inequalities exclude shared boundaries. See [Reach](RadoSquare/Reach.lean) and [Batch](RadoSquare/Batch.lean).

Every square meeting a selected square lies in its concentric halo of half-side $2+r$, itself contained in $[-5,5]^2$.

For $n$ disjoint candidates with total deficit $g$, the half-sides sum to at least $n-g/2$. Applying $r^2\ge 2ur-u^2$ to each half-side with $u>0$ gives a lower bound on the allowed cost,
$$8.29\sum 4r^2\ge L_n(u,g)=33.16\bigl(2u(n-g/2)-nu^2\bigr).$$

* **Four candidates.** If every deficit is below $t$ and their sum is at most $1.05$, all four candidates are disjoint. [Batch](RadoSquare/Batch.lean) uses $u=0.869$, giving allowed cost at least $L_4(0.869,1.05)=100.10692296>100$.
* **Three consecutive candidates.** Suppose $g=a+b+d\le\min(t,0.24)$, or $t=1$ and $g\le0.32$. The three are disjoint. The first halo lies above $y=t-3$, the second in $y\ge-1-b$, and the third in $x\le1+d$. Hence they miss the rectangle $(1+g,5)\times(-5,t-3)$ of area $(4-g)(2+t)$. [Triple](RadoSquare/Triple.lean) adds this area to the cost bound.
  In the first case, $(4-g)(t-g)\ge0$ and $g(0.24-g)\ge0$ give $(4-g)(2+t)\ge8+1.76g$. Thus the sum is at least $L_3(0.96,g)+8+1.76g$, a decreasing affine function whose value at $g=0.24$ is $100.103168$.
  In the second case the sum is at least $L_3(0.947,g)+3(4-g)$, decreasing to $100.19175428$ at $g=0.32$. Both bounds exceed $100$.

Both tests would give a valid step, so neither can apply. Thus
$$a+b+d+e\ge w(t)=\min(2t,t+0.24,1.05).$$
Indeed if one deficit is at least $t$, a smaller total would leave three consecutive deficits summing to less than $\min(t,0.24)$. Otherwise use the four-square test.

### Side strips

In a band $1+t<y<1+t+h$, $2<x<3$, a rectangle of width $a$ and height $h$ is missing. Together with its three rotations this gives missing area at least $h\,w(t)$. Use height $0.01$ for $t=0,0.01,\ldots,0.80$, then one band of height $0.19$ from $t=0.81$, where $w(t)=1.05$. The ranges starting at 0, 0.24 and 0.81 contribute $0.0552$, $0.4332$ and $0.1995$, which sum to $0.6879$. Swapping coordinates supplies another disjoint set of strips. [Band](RadoSquare/Band.lean) proves the estimate for one band. [Sum](RadoSquare/Sum.lean) adds the thin strips by induction, then the last band.

### Corners

At $t=1$ the four deficits sum to at least $1.05$ and every three sum to at least $0.32$. Put $f(x)=2x-x^2$. We claim the four $f$ values sum to at least $1.4647$.

If every deficit is at most $0.525$, use $f(x)\ge1.475x$. Otherwise take one value $m\ge0.525$. The other three contribute at least $f(\max(0.32,1.05-m))$. Indeed if nonnegative inputs in $[0,1]$ sum to at least $u\in[0,1]$, either one reaches $u$ or each satisfies $f(x)\ge(2-u)x$. For $m\ge0.73$ use monotonicity. For $0.525\le m\le0.73$, $f(m)+f(1.05-m)$ decreases. In both cases the lower bound is $f(0.73)+f(0.32)=1.4647$. See [Concentration](RadoSquare/Concentration.lean).

Repeat with the initial coordinates swapped. In the same unit corner the two corresponding deficits $a,a'$ give missing strips along perpendicular edges. Their union has area
$$a+a'-aa'=\tfrac12(f(a)+f(a')+(a-a')^2).$$
Adding over the four corners gives at least $1.4647$ without counting overlaps twice. These corners are disjoint from the side strips. Thus the missing area is at least $2(0.6879)+1.4647=2.8405$. [Corner](RadoSquare/Corner.lean) and [Step](RadoSquare/Step.lean) finish the contradiction and induction.

## A three-ray proof of the 5/39 disk bound

For a finite family of closed disks in the Euclidean plane, let $A$ be the area of their union. We prove that some pairwise disjoint subfamily covers area at least $5A/39$. Distinct selected indices must have disjoint disks even on the boundary.

### A selection step

Identify the plane with $\mathbb C$ by an orthonormal basis. This isometry preserves disks and area. Discard zero-radius disks, which together contribute at most finitely many points. For the empty family take the empty selection.

Put $L=39/5$. At each step we select one or three pairwise disjoint disks. Remove every disk meeting a selected one, including the selections themselves. We will prove that the area of the removed union is at most $L$ times the area selected in this step. We follow the strategy of looking for large disjoint neighbors of a largest disk, attributed to Richard Rado in [Dall’Ara and Dumitrescu, survey v3, p. 5](https://arxiv.org/pdf/2604.17509v3#page=5).

Choose any largest remaining disk. Translate its center to the origin and divide all lengths by its positive radius. Areas scale by the same factor, and disjointness is preserved. The chosen reference disk is now the closed unit disk. Let $U$ be the union of all disks meeting it, including itself. A disk in this neighborhood with center $c$ and radius $s$ satisfies $\|c\|\le1+s$. Its points have norm at most $1+2s\le3$.

If $|U|\le L\pi$, select the reference disk. The removed union is exactly $U$, so the desired estimate holds. Suppose from now on that $|U|>L\pi$.

### Three far-apart points

For bounded measurable $S$ define its weighted radial slice by

$$
J(S,t)=\int_0^\infty r\,\mathbf 1_S(re^{it})\,dr.
$$

Polar integration and Fubini give $\int_{-\pi}^{\pi} J(S,t)\,dt=|S|$. The weighted indicator is integrable because the radial coordinate is bounded on its support and the angular interval is bounded. If all positive radii covered along this ray lie in $(l,u]$ with $0\le l\le u$, the slice is at most $(u^2-l^2)/2$. This holds even when coverage has gaps.

Take the three rotations $R_i$ given by multiplication by $1,(-1+i\sqrt3)/2,(-1-i\sqrt3)/2$. Each inverse image $R_i^{-1}U$ has area $|U|$. The sum of its three corresponding slices has average $3|U|/(2\pi)>3L/2$ over the angle. Choose $t$ at which the sum exceeds $3L/2$.

On each of the three rays $R_i(re^{it})$, choose the largest radius $u_i$ covered by $U$. These maxima exist because $U$ is compact, contains zero and lies within radius 3. Only these three maxima are needed. The slice bound and $u_i\le3$ imply

$$
\sum_i u_i^2>3L,\qquad u_i^2>3L-18=27/5.
$$

Two endpoints have squared distance $u_i^2+u_j^2+u_i u_j>81/5>16$ by the $120^\circ$ separation. For each endpoint choose a neighborhood disk containing it. If two chosen disks met, a common point would put their endpoints at distance at most the sum of the diameters, at most 4. Thus the disks are distinct and pairwise disjoint. Their radii $s_i$ satisfy $1+2s_i\ge u_i>\sqrt{27/5}>23/10$, so

$$
13/20<s_i\le1,\qquad \sum_i(1+2s_i)^2>3L.
$$

### A quadratic bound on radial reach

A removed disk meeting the selected disk of center $c_i$ and radius $s_i$ lies in the closed disk $H_i$ of center $c_i$ and radius $2+s_i$. Indeed, the removed disk has diameter at most 2. This covers even the removed disks that did not meet the reference disk.

Let $B$ be the closed disk centered at zero of radius $a=7/2$. For a single enlarged disk $H$ formed as above, write $s$ for its selected radius. We will show

$$
|H\setminus B|\le \pi P(s),\qquad
P(s)=Ls^2-\frac45\big((1+2s)^2-L\big)-\frac{a^2}{3}.
$$

Rotate the center to the nonnegative real axis at distance $d$ from zero. Write $D=1+s$, $m=2D+1$ and $k=20/7$. We have $33/20\le D\le2$, $d\le D$, and $H$ has radius $D+1\le3$. For each point of $H\setminus B$ with polar coordinates $(r,t)$,

$$
a<r\le m\le5,\qquad |t|\le\pi,\qquad r^2+d^2-2dr\cos t\le(D+1)^2.
$$

Such a point requires $d>0$. Put $y=(m-r)/(m-1)$ and $b=D-d$. Then $b\ge0$ and $0\le y\le3/8$, since $8r\ge5m+3$. Substituting $2Dy=m-r$ gives

$$
\begin{aligned}
r^2+d^2-2dr(1-1.3y)-(D+1)^2
 &= b^2+2b(r-D-1.3ry)+2Dy(0.3r-1)\\
 &\ge (b-0.55y)^2+y(0.1D-0.3025y)\ge0.
\end{aligned}
$$

Here $r-D-1.3ry+0.55y=(r-a)(1-1.3y)+(2-D)+(1.5-4y)\ge0$, $0.3r-1\ge0.05$, and $0.1D\ge0.3025y$. Comparing with the cosine inequality above yields $\cos t\ge1-1.3y$.

For $x=\sqrt{ky}$ we have $0\le x<\pi$. The cosine bound gives

$$
\cos x\le1-x^2/2+x^4/24\le1-1.3y
$$

because $k/2-k^2(3/8)/24=255/196>1.3$. Cosine decreases on $[0,\pi]$, so $|t|\le x$. Substituting for $y$ and rearranging, with $h=(m-1)/k$ and $T=\sqrt{(m-a)/h}$, gives

$$
|t|\le T,\qquad a<r\le m-ht^2.
$$

### Integrating the bound

We have $T<\pi$ and $m-ht^2\ge a$ on $[-T,T]$. The slice outside this interval vanishes. Integrating the radial bound, expanding the quartic and using $hT^2=m-a$ gives

$$
|H\setminus B|\le
\int_{-T}^T\frac{(m-ht^2)^2-a^2}{2}\,dt
=\frac4{15}(2m+3a)(m-a)T.
$$

Since $P(s)=23s^2/5-16s/5+407/300$ is positive and increasing for $s\ge13/20$, we may use $\pi>3.14$, square both sides of the desired comparison and multiply by $m-1>0$. It suffices to show

$$
(m-1)(3.14P(s))^2-\left(\frac4{15}\right)^2(2m+3a)^2(m-a)^3 k>0.
$$

For an exact check, set $v=s-13/20$ and $z=s-87/100$. The left side expands to

$$
\begin{aligned}
&\frac{1734003116372059}{2187500000000000}
 +\frac{35752756614143}{39375000000000}v\\
&+z^2\left(\frac{5493588254107}{39375000000}+\frac{850145789489}{656250000}v\right)\\
&+z^4\left(\frac{247579732199}{196875000}+\frac{770277223}{1968750}v\right).
\end{aligned}
$$

This is positive since $v\ge0$. The identity is checked by polynomial normalization in [halo_poly](RadoDisk/Halo.lean). This proves the claimed bound on $|H\setminus B|$.

### Adding the areas

Count the central disk once and bound the remaining portions of the three enlarged disks separately. Their union has area at most

$$
\pi\left(a^2+\sum_i P(s_i)\right)
=\pi\left(L\sum_i s_i^2-\frac45\left(\sum_i(1+2s_i)^2-3L\right)\right)
< L\pi\sum_i s_i^2.
$$

The selected disks are disjoint, so $\pi\sum_i s_i^2$ is exactly their union area. This proves the estimate for the second branch. The initial translation and scaling can now be undone.

In either branch, at least one disk is removed. Let $V$ denote the selected union at this step and $W$ the union of the surviving disks. The original area satisfies $A\le L|V|+|W|$ by subadditivity. By induction on the family size, the survivors admit a disjoint selection of area at least $|W|/L$. Every survivor is disjoint from every disk in $V$, so combining the selections gives area at least $|V|+|W|/L\ge A/L=5A/39$. This completes the proof.
