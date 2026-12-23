# Why the label game gives the sharp leading factor

Throughout, $k\ge2$. Use the definitions in [Challenge.lean](Challenge.lean). A single directed cycle has many starting points but just one set of arcs. Its distinct tails imply distinct arcs, so summing a fractional cover around the cycle agrees with summing over that set.

## 1. From covers to packings

A minimum cover exists by finiteness, since the full arc set is feasible. For any fractional cover and packing, sum their products over incidences in two orders. The cycle constraints bound the result below by the packing mass, and arc capacities bound it above by the cover cost. The zero packing is feasible and the all-ones fractional cover bounds all packing masses.

Conversely, suppose every fractional cover costs at least $b$. In `strong_duality`, use the arc-by-cycle incidence matrix with an extra row of $-1$ on cycle columns, zero columns for noncycles and an identity block of slacks. A nonnegative solution for right-hand side $(w,-b)$ gives a packing of mass at least $b$ after zeroing noncycles. Farkas reduces feasibility to testing a row vector whose products with the columns are nonnegative. Slacks force its coordinates nonnegative. If the last coordinate vanishes, the test follows from $w\ge0$. Otherwise divide the arc coordinates by that last coordinate to obtain a fractional cover and apply the assumed bound. Taking $b=\nu_k^*$ proves attainment. Taking $b=\tau_k/L$ proves the desired comparison whenever all fractional covers round with positive loss $L$. With no cycles the empty cover and zero packing attain zero.

## 2. Finite approximations to the game

Write $D=Y-X$ for two independent draws conditional on the same random law. Admissibility requires $\Pr(D\le e)\le c(1+e)$ for every $e\ge-1$. In particular $c\ge1/2$ by taking $e=1$. A finite mixture of finite laws is a kernel built out of point masses.

Fix a grid denominator $r\ge1$. For a probability vector $p$ on $0,\ldots,r$, let $U_t(p)$ be the probability that independent indices satisfy $j-i\ge t-r$, for $1\le t\le2r$. The grid problem asks for a mixture whose means of these coordinates are at least $1-ct/r$. Rounding $rX,rY$ down preserves this inequality of indices whenever $D>t/r-1$. Thus the mean vector for a general random law meets the constraints and lies in the closed convex hull of the grid vectors. Approximating it in the ordinary convex hull yields a finite mixture for each slightly larger constant, since $t/r>0$.

Conversely shrink grid point $i/r$ to $(1-\eta)i/r$, with $0<\eta<1$. For $1+e<\eta$ the lower tail is zero. Otherwise take $T=\lfloor r(1+e/(1-\eta))\rfloor$. The lower tail is at most $1-U_{T+1}$ in each component. Averaging gives at most $c(T+1)/r$ when the index is in range, and the same estimate follows from the bound one above the range. The extra grid step costs at most $(1+e)/(r\eta)$. Hence `AdmGrid.admFin` obtains the constant
$$c\left(\frac1{1-\eta}+\frac1{r\eta}\right).$$
Choose $\eta$ small and then $r$ large. Thus every number above $c_*$ works with finite laws, and each number in $[1/2,c_*)$ fails on some grid. Nonemptiness follows from the certificate in §4.

## 3. Rounding on a cycle

Use the rule of [Kalantarzadeh, Klein and Reis, §2](https://arxiv.org/abs/2507.07943v1) with a common random law and independent labels conditional on it. Given a fractional cover $x$, take every nonloop arc $uv$ with
$$\phi(v)-\phi(u)\le k x_{uv}-1.$$
If a cycle survives, summing the strict reverse inequalities gives $0>k\sum x_{uv}-k\ge0$. This cancellation accounts for the change from their path multiplier $k+1$. Loops never participate. On every other arc the two coordinates have the required product law by `marginal`, even when several arcs share endpoints. The expected cost is at most $ck\sum w_a x_a$. Some outcome does at least as well. Compare the minimum cover against these bounds for every $c>c_*$ and let the slack vanish. This works also for zero cost, without requiring an optimal random law. Section 1 now gives the weighted inequality and its simple unit-weight specialization.

## 4. Numerical bounds

The witness in `YS/CertData.lean` lists 18 weights in thousandths. In each law, block $a$ has mass $m_a/1000$ divided evenly among the 16 points $(16a+j)/481$ for $0\le j<16$, with $0\le a<30$. For $n=\lfloor481(1+e)\rfloor$, the event is exactly
$$16b+j'+481\le16a+j+n.$$
Group block pairs by $d=b+29-a$. Their weighted counts are `diffs`. The table `tb(y)` counts $j'+16\le j+y$ and saturates at 256 from $y=31$. Thus `acc diffs (n - 1)` sums the counts with argument $n-1-16d$ truncated at zero, which contributes zero there. The kernel verifies normalization, both tables and
$$481000\,\mathrm{acc}\le545n\,(1000\cdot16000^2)$$
for $0\le n<962$. Division gives the required probability bound including ties. Above this range the bound follows from probability at most one. The multiplier $2-\sqrt2$ follows by $\sqrt2\le1.455$, and $3\cdot0.545=1.635$.

For the other direction adapt [the same paper, §3, Claim 2](https://arxiv.org/abs/2507.07943v1). For each finite law $\mathbb E\cos(TD)$ is a sum of squares of the mean sine and cosine, hence nonnegative after mixing. By symmetry, for $0\le x\le1$ the strict tail $H(x)=\Pr(|D|>x)$ satisfies
$$2(1-c(1+x))\le H(x)\le2c(1-x).$$
Integrating $T\sin(Tx)H(x)$ gives $1-\mathbb E\cos(TD)\le1$. For $\pi\le T\le2\pi$, use the lower estimate up to $\pi/T$ and the upper estimate thereafter because the sign changes. Integration gives $4-6c-(2c/T)\sin T\le1$. At $T=4.49$, bounding cosine below by $1-x^2/2$ at $x=3\pi/2-T$ yields $\sin T\le-0.97526$ and $c\ge0.53901$. Approximation from above gives $c_*>0.539$.

## 5. Turning a failed grid into weights

Fix $c<c_*$ and put $a=\max(c,1/2)$. Pick a grid failing at $(a+c_*)/2$. Its closed convex hull is compact since all coordinates lie in $[0,1]$. It misses the upper orthant based at $(1-at/r)_t$, since intersection would give feasibility at the midpoint by §2. Strict separation gives nonnegative coefficients because that orthant extends upward indefinitely. Scaling and taking ceilings preserves a positive margin $\gamma$ since the total rounding error is bounded independently of scale. Thus there are natural weights $w_t$ such that every grid law satisfies
$$\sum_{t=1}^{2r}w_t U_t(p)\le B-\gamma,\qquad
B=\sum_{t=1}^{2r}w_t(1-at/r).$$

## 6. Potentials on a finite pattern

Write $k=m+1$, $K=r(m+1)$. A pattern has relations $R_t$ labelled $0,\ldots,2r$ on a finite state set, forbidding any walk of length $m$ with label sum at least $K$. Give states a probability vector and let $d_t$ be the probability of $R_t$ on independent states. Suppose first $d_0=1$, so all supported pairs admit label zero.

For $m\ge r(M+1)^2$, any supported walk of length $l\le M$ has excess (sum minus $rl$) at most $r$. Otherwise close it with a zero, repeat $\lfloor m/(l+1)\rfloor$ times and pad with zeros. Each repetition gains at least one above baseline and there are at least $r(M+1)$ repetitions, enough for the remainder and the extra $r$. This contradicts the prohibition.

At step $j$ give each supported state the greatest excess ending there in at most $j$ steps. These integer potentials increase weakly from zero and stay at most $r$ through step $M$. For some $j<M$ the mass changing at the next step is at most $r/M$. Appending a $t$-edge forces a rise of at least $t-r$ unless the destination changes. For the induced grid law, $d_t\le U_t+r/M$. Choose $M$ large enough to spend at most $\gamma/4$ on this error.

For each fixed pattern, the compact set of probability vectors with positive-label score at least $B-\gamma/2$ has $d_0$ uniformly below one if nonempty. The score is bounded, so a large integer filler weight $W>0$ gives
$$W d_0+\sum_{t>0}w_t d_t\le W+B-\gamma/2$$
everywhere. This is `exists_filler`. We will use only the one pattern of §8 for each $m$.

## 7. Finite host and fractional cover

Set $w_0=W$. On an abelian group $X$ use disjoint generator sets of sizes $w_t d$ for a common scale $d$. Equal sums involving at most $L=m(m+1)$ generators in total must have identical type multisets. Each type sends at most $w_t d |P||Q|/|X|+\epsilon |X|d$ arcs from $P$ to $Q$. Each displacement has at most $\epsilon d^{m-1}$ representations by ordered lists of $m$ generators.

Here is why `host_exists` can meet all three conditions for arbitrarily small positive $\epsilon$. Take a large finite field $F$ of characteristic $p>L$, a linear functional $\ell$ to the prime field with $\ell(1)=1$, and $X=F^L$. Assign disjoint nonzero parameter sets of sizes $w_t N$ with $N=\lfloor(|F|-1)/\sum w_t\rfloor$. Use generators $b(z,z^2,\ldots,z^L)$ for those parameters $z$ and $b$ in the fibre $J=\ell^{-1}(1)$, so $d=N|J|$. Vandermonde independence forces coefficient balance for each parameter. Applying $\ell$ and using $p>L$ gives actual multiplicity balance. Thus one representation fixes at most $m$ possible parameters for every representation of the same length and displacement. The bound $(m|J|)^m$ suffices as $|J|=|F|/p$, $N$ grows proportionally to $|F|$ and $m\ge3$. For mixing, expand the cut in additive characters. At nonzero frequency summation over the fibre cancels unless a nonconstant polynomial of degree at most $L$ takes a prime-field value, giving at most $pL$ exceptional parameters. Orthogonality and Cauchy–Schwarz bound the error by $pL|J||X|$, small relative to $|X|d$.

Add a reverse closing arc for each generator path of length $m$ with type sum at least $K$. Equal ordered pairs give just one arc. Short balance rules out loops and opposite pairs. In a $k$-cycle expand each closing arc as the negative sum of its path. The total number of terms is at most $L$, so the forward and expanded multisets of types agree. At least one closing arc is necessary and the forward weight is at least $K$. Assigning type divided by $K$ to generator arcs and zero to closing arcs gives
$$\nu_k^*\le |X|d\sum_t w_t t/K.$$

## 8. Why every cover is expensive

At vertex $v$ record all words of length at most $m$ robustly started outside a cover $U$. Include the empty word. Include $tu$ if at least $\theta=\eta d$ surviving type-$t$ steps reach vertices recording $u$. A state is any such subset containing the empty word. Allow a transition $R_t(S,S')$ if $S$ contains no length-$m$ word of sum at least $K$, and every word in $S'$ of length below $m$ acquires prefix $t$ in $S$. Reading backward proves the required walk prohibition.

A vertex recording a forbidden word starts at least $\theta^m$ paths for it. Short balance makes their vertices distinct along each path, so every reverse closing arc lies in $U$. By multiplicity, the number of these bad vertices is at most $\Omega |U|\epsilon d^{m-1}/\theta^m$, where $\Omega$ counts all candidate words. Discard their outgoing steps. Elsewhere each failed prefix condition loses at most $\theta$ steps per vertex, type and word. Mixing on the remaining state pairs bounds the retained count by the weighted density in §6 times $|X|d$, plus at most $(2r+1)|\mathrm{States}|^2\epsilon |X|d$.

Put $A=a\sum_{t>0} w_t t/r$. The total type weight minus the density bound is $A+\gamma/2$. If $|U|\le A|X|d$, choose $\eta$ small and then $\epsilon$ small so all three errors together are below $(\gamma/2)|X|d$, a contradiction. Thus every cover exceeds $A|X|d\ge ck\nu_k^*$. All choices after fixing $m$ are allowed to depend on it. The initial grid and potential horizon work for every sufficiently large $m$.

Finally for any $c<c_*$ use a strictly intermediate value in the witness construction. Every feasible simple-graph factor then exceeds that intermediate value times $k$, so the infimum divided by $k$ eventually exceeds $c$. Section 3 bounds it above by $c_*$. This proves the limit without requiring equality at a finite length.
