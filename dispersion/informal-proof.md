# Comparing collisions with fresh landings

Fix $M ≤ n$. Place $h$ stationary particles at distinct sites and throw $M-h$ labelled particles uniformly and independently. Write $S_h$ for the number of sites whose final load is one. Permuting the sites preserves the uniform law, so only $h$ matters. We allow $h=M-1$ even though exactly one moving particle cannot occur in the process.

We claim that $E f(S_h) ≤ E f(S_{h+1})$ for every increasing (in the weak sense) rational test $f$ and $h<M$. Expose one throw. A fresh landing gives precisely the experiment on the right. For a collision at an occupied site $x$, compare with a fresh landing at an empty site $y$. Write $N_v$ for the number of the remaining $r=M-h-1$ throws at $v$, and set $X=N_x$, $Y=N_y$. Let $K$ count the final singletons away from $x,y$. The fresh and collision counts are respectively

$$A=K+[X=0]+[Y=0],\qquad B=K+[Y=1].$$

For instance, with four particles, four sites and one stationary particle, one remaining throw at each of $x,y$ gives $A=0,B=1$. We need an average comparison.

Set $d(j)=f(j+1)-f(j)≥0$. Dropping the nonnegative contribution from $[X=0]$ gives

$$f(A)-f(B) ≥ ([Y=0]-[Y=1])d(K).$$

In each row with $Y=1$, move the unique throw at $y$ to $x$ and mark its label. The inverse moves the marked throw back. This preserves $K$, and a row with $Y=0$ has $X$ choices of mark. Both marked families are empty for $r=0$. Thus the expectation of the right side is $E([Y=0](1-X)d(K))$.

Now replace $K$ by $J=K+[X=1]$ since the coefficient vanishes where they differ. Take the pool $P$ of $x$ and all originally empty sites except $y$. Its size is $p=n-h$. The quantity $J$ counts missed stationary sites other than $x$ and sites in $P$ hit exactly once. Swapping $x$ with each site in the pool preserves $[Y=0]d(J)$. The expectation therefore equals

$$\frac1p E\left([Y=0]\left(p-\sum_{v\in P}N_v\right)d(J)\right)≥0,$$

since at most $r<p$ throws land in the pool. This proves the claim after averaging the exposed throw, including $h=0$ when all landings are fresh.

## Returning to labelled particles

Given any configuration with $u$ unhappy particles, the other $M-u$ particles occupy distinct sites. Split a fresh row into draws on stationary and moving labels. The stationary draws integrate out, and a bijection numbering the moving labels gives exactly the uniform row of $u$ throws. Each site with load one accounts for one happy label. Thus the next unhappy count has law $Q(M,u)=M-S_{M-u}$.

Applying the claim to $f(j)=-g(\max(M-j,0))$ shows that $E g(Q(M,u))$ increases in $u$ for increasing $g$. At fixed $u$, adding a stationary particle on a vacant site changes at most one singleton indicator under identical throws. The unhappy count can only increase. Combining the two steps gives the comparison for ordered pairs of parameters within capacity.

Start with $V_0(M,u)=[u>0]$ and set $V_{k+1}(M,u)=E V_k(M,Q(M,u))$. By induction these functions increase jointly in $M,u$. First enlarge $M$ in the test by induction at the same next count, then apply the transition comparison with the increasing test $j↦V_k(M',\min(j,M'))$. Splitting the actual draw table at the first row proves by induction that $V_k$ is the probability of a collision after $k$ rounds from any such configuration.

Initially $u=M$ since $M≥2$. A configuration without collisions is fixed forever, so the positive-time tail is $V_{t-1}(M,M)$. At zero both tails are one. If the larger population exceeds $n$, its tail is one by counting sites. This includes the one-site case.
