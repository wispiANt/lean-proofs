# Comparing two caps at a separating plane

For [Bezdek and Lángi’s Conjecture 3](https://arxiv.org/pdf/2407.20169v2#page=21), take integers $3≤d≤41$ and $N>1$. Write $B_j$ for the closed unit ball in dimension $j$, $κ_j$ for its volume, and $m=d-1$. We prove that the volume of the hull of $N$ totally separable unit balls is at least

$$κ_d+2(N-1)κ_m.$$

The [statement](Challenge.lean) compares two hulls. We compute the volume of the collinear one at the end.

## Cutting the family

The hull of the balls is the sum of the center hull and $B_d$. Indeed, a convex combination of ball points splits into a combination of centers and a vector in $B_d$. Conversely add the same ball vector to every center in a combination. Both summands are compact and convex.

Induct on the size of a nonempty subfamily. One ball gives equality. For a larger family choose a pair and orient a separating plane with unit normal $n$ and offset $b$. Testing the two closed balls at points displaced by $n$ and $-n$ puts their center projections at most $b-1$ and at least $b+1$, respectively. Every other center also lies in one of these half-spaces. Otherwise its orthogonal projection onto the plane belongs to its open ball. Both subfamilies inherit all the separating witnesses they need.

Let $P,Q$ be the two center hulls. Linearity preserves the projection gap, hence their distance is at least two. Choose closest points $p,q$ and write $q=p+De$ with $e$ a unit vector. The closest point inequalities give

$$⟨x-p,e⟩≤0\quad(x∈P),\qquad ⟨y-q,e⟩≥0\quad(y∈Q).$$

For instance, moving a small positive fraction of the way from $p$ to $x$ cannot reduce squared distance to $q$. Expanding gives the first inequality, and the second follows with the roles reversed. These supporting planes align the base points even if neither is an original center.

## Gain in the two sections

Measure height from $p$ along $e$. Write $A=P+B_d$, $B=Q+B_d$ and $H$ for the full hull. The first part lies below height 1 and the second above $D-1$, allowing equality. Their intersection therefore has zero volume.

Fix $0<t<1$ and a horizontal unit vector $v$. Put $s=\sqrt{1-t^2}$. Let $a,b$ be the terminal radii in direction $v$ in the sections of $A,B$ at heights $0,D$. Both are at least one. Write $c,d'$ for the corresponding radii in their caps at $t,D-t$, and $g,h$ for those of $H$ at these two heights. All these sections contain the horizontal origin by the balls about $p,q$. Compactness gives the terminal points and convexity fills each radial interval.

If $p+te+cv=x+y$ with $x∈P$ and $‖y‖≤1$, then $⟨y,e⟩≥t$. Consequently $‖y-te‖^2≤1-t^2$. Adding $(1-s)v$ to this shortened vector keeps it in the unit ball. Applying the same reasoning from $q$ along $-e$ gives

$$c≤a-1+s,\qquad d'≤b-1+s.$$

Inclusion gives $g≥c$ and $h≥d'$. Interpolation of the two base endpoints with weights $1-t/D,t/D$ in opposite orders gives $g+h≥a+b$.

Set $X=\max(s,g-a+1)$ and $Y=\max(s,h-b+1)$. Their sum is at least two. We have

$$g^m-c^m ≥ X^m-s^m.$$

If $X=s$, use inclusion. Otherwise translate the interval $[s,X]$ to the right by $a-1$. Its upper endpoint is $g$ and its lower endpoint is at least $c$. For nonnegative arguments the increment of a power over a fixed length increases weakly under such a translation. The proof in [Rays.lean](SeparableBalls/Rays.lean) shows this by induction on the exponent. The analogous bound for $Y$ and convexity at the midpoint now give

$$g^m+h^m-c^m-(d')^m ≥ 2-2s^m.$$

## From rays to volume

[Polar.lean](SeparableBalls/Polar.lean) integrates the indicator of each compact section first along rays. The polar measure of a radial interval ending at $r$ is $r^m/m$ per unit sphere measure, with its endpoint null. This avoids a measurable choice of extremal points. Integrating the last inequality gives a sum of section gains at least twice the difference between volumes of the horizontal balls of radii 1 and $s$.

[Coordinates.lean](SeparableBalls/Coordinates.lean) uses an orthogonal identification of the height and horizontal factors with the ambient space. Integrate the paired bound for $0<t<1$. The two open slabs are disjoint even for $D=2$, and in each the opposite part is absent. Elsewhere the gain is nonnegative almost everywhere. The two radius-$s$ terms integrate to $κ_d$ by slicing the unit ball at heights $t$ and $-t$. Thus

$$V(H) ≥ V(A)+V(B)+2κ_m-κ_d.$$

Adding the induction bounds proves the stated formula.

## Collinear hull

The centers $2iu$ for $0≤i<N$ span the segment from zero to $Ru$ with $R=2(N-1)$. Their hull of balls is this segment plus $B_d$. At height $t$, the nearest segment parameter is 0 for $t≤0$, $t$ for $0≤t≤R$, and $R$ for $t≥R$. The two ends contribute one ball and the middle contributes $Rκ_m$, as proved in [Line.lean](SeparableBalls/Line.lean). Conversely, ordering any $N$ nonoverlapping centers on a segment of length $R$ forces each consecutive gap to be exactly two, since the gaps are at least two and sum to at most $R$. Translation preserves volume, and the theorem allows every unit direction.
