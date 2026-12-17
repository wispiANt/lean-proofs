# Strict peaks for a clique minus one edge

We prove a strengthening of [Conjecture 8 of Balogh, Lidický and Luo](https://arxiv.org/pdf/2605.15021v2#page=4). Write $H$ for $K_t$ minus an edge. Its parts have sizes $2,1,\ldots,1$. We use the upper boundary of the feasible region in the paper, counting unordered vertex subsets.

## Two sampling probabilities

Sample independently from finitely many types with probabilities $w_i$. Let $A$ be a symmetric zero-one matrix with diagonal one. In a host graph it indicates nonadjacency, including equality. Write $X_n$ for the number of related pairs of positions among $n$ draws. Put
$$
B_n=\Pr(X_n=0),\quad S_n=\Pr(X_n=1),\quad
d_i=\sum_j w_j A_{ij},\quad p=E d.
$$
At size $t$ omit subscripts. Define
$$
G_n(p)=\prod_{0\le i<n}(1-ip),\qquad
F_n(p)=\binom n2 p G_{n-1}(p)
$$
with $F_0=0$. For $q$ equiprobable classes and relation “same class”, $p=1/q$, $B_n=G_n(p)$ and $S_n=F_n(p)$. For the last identity choose the sole repeated pair, then require all other positions to occupy fresh classes.

Let $x$ maximize $F_t$ on $[0,1/(t-2)]$, for $t\ge 8$. It is interior. The logarithmic derivative
$$
1/u-\sum_{i=1}^{t-2}i/(1-iu)
$$
is strictly decreasing and vanishes at $x$. With $m=(t-1)(t-2)/2$ its root satisfies $m\le 1/x\le m+t-2$. Thus $t^2 x\to 2$. For $t^2p\to 2$ both products $G_t(p)$ and $G_{t-1}(p)$ tend to $e^{-1}$ by bounding $\log(1-u)$ between $-u/(1-u)$ and $-u$ for small nonnegative $u$. Hence $F_t(p)\to e^{-1}$ too.

For a fixed $K$ consider integers $q$ in $[1/x+1,1/x+K]$. Our main estimate is
$$
 S\le F_t(1/q)-|p-1/q|\qquad(p>0,\ |1/p-q|<1/4). \tag{1}
$$
It holds for all sufficiently large $t$, uniformly in the finite model. On the larger window $|1/p-q|\le1/2$, we have $p\le x$. The mean value estimates in [Scalar.lean](Inducibility/Scalar.lean) give
$$
F_t(p)\le F_t(1/q)+4K|p-1/q|,\qquad
F_t(x)-F_t(1/q)\le 64 K^2/t^4.
$$
If $p<1/q$, monotonicity gives the first inequality directly. On $[1/q,x]$ the logarithmic derivative lies between zero and $2K$ and $F_t\le2$. This proves the first inequality for $p\ge1/q$. For the second use $x-1/q=(q-1/x)x/q$ and $x\le4/t^2$.

## Reducing a violation to small degrees

For $\mu\ge0$ maximize $S+\mu B$ on the simplex, using a maximizer of least support. Along a transfer between two positive masses the second derivative must be negative somewhere, since an endpoint strictly lowers the objective. For related types this derivative is nonnegative. In the two marked positions the mixed assignment requires avoidance of both neighborhoods and no other pair, so its contribution is at most either diagonal assignment. For unrelated types the third derivative vanishes. Among three marked positions only splits of multiplicities 2 and 1 can contribute, with identical avoidance conditions and opposite signs in the third difference. Thus on the independent support each transfer is strictly concave quadratic. Swapping the two masses preserves the value, forcing equality. This finite symmetrization is proved in [Symm.lean](Inducibility/Symm.lean).

Consequently $S\le F_t(x)$, including the zero values for too few classes. For $c=2m/t^2$ and $u=t^2/(2q')$ the tilted value at $q'$ classes is bounded by $(u+\mu)e^{-cu}\le e^{c\mu-1}/c$. If $S\to e^{-1}$, taking $\mu\downarrow0$ after $t\to\infty$ yields $\limsup B\le e^{-1}$.

Suppose (1) fails for arbitrarily large $t$. Choose a sequence of violations with initial weights $w_0$. On the narrow window $|p_0-1/q|\le8/t^4$. The initial loss below $F_t(x)$ is at most $(64K^2+8)/t^4$. Maximize
$$
 S(w)-\sqrt t\,\|w-w_0\|_1 .
$$
The gain in $S$ is at least $\sqrt t$ times this distance, and the change in $p$ is at most twice the distance. Thus the strict violation survives, the reciprocal moves by $o(1)$, and eventually $|1/p-q|\le1/2$. We have $t^2p\to2$ and $S\to e^{-1}$. For every positive mass at $v$, the direction $w-\delta_v$ is feasible for a short time. Differentiating the sampling probability and bounding the change of penalty gives
$$
 t(S-L_v)\le2\sqrt t,\qquad L_v=\Pr(X_t=1\mid \text{first draw}=v).
$$

Here is the degree estimate used with this inequality. Write $J_v=E_i A_{vi}d_i$, $b=d_v$, $r_n=E(1-d)^n-1+np\ge0$. Separating the neighborhood hits of $v$ from the internal pair count gives
$$
 B_{n+1}\ge (1-np+r_n)B_n-n(n-1)p^2,
$$
$$
 L_v\le (1-b)^n S_n+nb(1-b)^{n-1} B_n+
       2n(n-1)(bp+J_v)\quad(n=t-1).
$$
For the separation, replace the hit flags one at a time by independent Bernoulli flags. In a centered term subtract the internal event with that position removed. The difference requires a pair touching that position. Its expectation weighted by the hit flag is at most $(n-1)J_v$, and weighted by its mean at most $(n-1)bp$. For the no-pair lower bound the first contribution has favorable sign. Averaging $b$ gives the stated $p^2$ error. See [Cutoff.lean](Inducibility/Cutoff.lean).

Iteration yields $G_t(p)(1+\sum_{n<t}r_n)\le B+t^3p^2$. Hence $B\to e^{-1}$ and $\sum r_n\to0$. For $t\ge8$, $tp\le1/2$ and $0<\epsilon\le1$, the finite tail bound is
$$
 t^2J_v\le tb\epsilon+
 \frac{256}{\epsilon}\frac{B+t^3p^2-G_t(p)}{G_t(p)}.
$$
It follows by summing the Bernoulli remainder over indices of order $t$, using $1-(1-d)^j\ge jd/(1+jd)$. In particular $t^2J_v=o(1)$ uniformly when $tb$ is bounded. Removing one position costs at most $(t-1)p$ in either probability. If $tb$ stays bounded away from zero, the probability of at most one hit stays below one by a fixed amount. For $tb\ge64$ that probability alone is at most $1/4$. In both regimes the upper bound on $L_v$ contradicts its lower bound for large $t$. Isolate zero-weight types, preserving all sampling probabilities. Now $t\Delta\to0$, with $\Delta=\max_i d_i$.

## Conditional insertion and propagation

Work modulo $z^2$, with norm the sum of absolute coefficients. Put $w=z-1$ in this section, $H_n=B_n+zS_n$, and let $h_n(v)$ fix the first draw to $v$. Write $c_n=\binom n2$, $V=E(d-p)^2$,
$$
D_v=E_{i,j} A_{vi}A_{vj}(1-A_{ij}),\quad D=E_v D_v,\quad R=V+D.
$$
The insertion estimate [proved in Lean](Inducibility/ConditionalInsertion.lean) is
$$
 h_{n+1}(v)=H_n+nw(Ah_n)(v)+
 c_n\{z d_v^2 h_{n-1}(v)+(1-3z)D_v H_{n-2}\}+E_n(v),
 \qquad E_v\|E_n(v)\|\le20n^3\Delta D .
$$
Here $A$ acts with the sampling weights. If there are $a$ old pairs and $b$ hits on $v$, expand $z^{a+b}$ as $z^a(1+bw+\binom b2 w^2)$ plus a remainder. Its norm is at most $16\binom b3$ when $a\le1$ and zero otherwise. Each triple of hits for $a\le1$ contains a nonrelated pair. The integrated cost is at most $48\binom n3\Delta D$.

For two marked hits $i,j$ with $A_{ij}=1$, $w^2z=z$ and only avoidance matters. Replacing their neighborhoods by that of $v$ costs at most $(n-2)(\delta(v,i)+\delta(v,j))$, where $\delta(v,i)=E_j|A_{vj}-A_{ij}|$. Use $E_{v,i}A_{vi}\delta(v,i)=2D$. For a nonrelated marked pair, deleting its interactions with the remaining positions and correcting the subtracted fixed position costs at most $14(n-2)\Delta$ per open wedge. Together the pair error is at most $18(n-2)\Delta D$ per marked pair. This gives the displayed constant.

Centering before averaging preserves the defect. For $g=d-p$, deleting a fixed position costs at most $2(n-1)\Delta$, and coupling fixed positions $v,i$ costs at most $2(n-1)\delta(v,i)$. Thus $E[g^2 h_n]=V H_n+O(n\Delta V)$ and $E[g(Ah_n-dh_n)]=O(n\Delta D)$. Multiplying insertion by $g$ gives a recurrence for $C_n=E[g h_n]$ with feedback coefficients of norms at most $2np,c_np^2$. Under $t\Delta\le1/16$ these sum to less than $1/4$. Induction first gives $C_n=O(nR)$, then $C_n=(n-1)w V H_n+O(n^2\Delta R)$. In the uncentered average use $E Ah_n=E d h_n$ exactly.

With $Q=(2-3z)V+(1-3z)D$, the resulting recurrence has homogeneous part $(1+nwp)H_n+c_nzp^2 H_{n-1}$, forcing $c_n QH_n$ and error at most $326n^3\Delta R$. The homogeneous solution is $G_n+zF_n$. Subtracting $\binom n3 QH_n$ from the difference cancels the leading forcing. The remaining errors propagate with bounded total amplification when $t^2p\le3$. [Regime.lean](Inducibility/Regime.lean) gives
$$
 \|H_t-(G_t+zF_t)-\tbinom t3 QH_t\|\le26480t^4\Delta R.
$$
Since $R\le2\Delta p$, the linear coefficient yields $S\le F_t(p)-t^3R/100$ eventually. Every remainder retains the defect, including at $R=0$.

## Rounding and passage to graphs

Return to weights $w_i$. The symmetric matrix $T_{ij}=\sqrt{w_i}A_{ij}\sqrt{w_j}$ has second and third traces $p$ and $p^2+V-D$. Dropping an edge of a four-cycle bounds the fourth trace by $E A_{ij}d_i d_j\le p^3+(2p+\Delta)V$, by centering both degrees. Thus $\sum_\lambda\lambda^2(\lambda-p)^2\le\Delta V+2pD$. The scalar bound
$$
 |3y^2-2y^3-\mathbf1_{y>1/2}|\le8y^2(1-y)^2
$$
at $y=\lambda/p$ puts $1/p$ within $18\Delta R/p^4$ of an integer. Since $q$ is a nearest integer,
$$
 |p-1/q|\le18\Delta R/(qp^3).
$$
As $q\sim t^2/2$ and $t\Delta\to0$, the last bound times $4K+1$ is at most $t^3R/100$ eventually. Combined with the local product estimate, this contradicts the surviving strict violation. This proves (1).

Fix $t$ now. On a host of order $N$ use uniform weights and the reflexive complement. Every t-subset has $t!$ ordered enumerations. The probability of distinct draws is $N^{\underline t}/N^t\to1$, so $S$ and the unlabelled induced density have identical limits. At size two the same argument gives $p\to1-e$ for edge density tending to $e$. Thus (1) passes to all feasible limits near the center. Equal $q$-partite graphs of orders $qb$ as $b\to\infty$ give equality there. The profile has a strict local peak at $1-1/q$, and the witness with $q-1$ parts gives a larger value by strict increase of $F_t$ up to $x$. Taking $q=\lceil1/x\rceil+j$ for $1\le j\le k$ gives k distinct interior peaks.
