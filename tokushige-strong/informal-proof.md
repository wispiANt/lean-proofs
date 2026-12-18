# From equality to containment

Fix $t\ge4$ and $0<p\le p_0=2/(\sqrt{4t+9}-1)$. Write $q=1-p$,
$u=p^t$ and $\tau=p^{t+3}/4$. We have $p\le1/2$.
For every $n\ge t$ take arbitrary families $F_1,F_2,F_3$ on the same
$n$ points. A transversal chooses one set from each row, with repetition
allowed. Require at least $t$ points in every such intersection.

We prove that for a single $\delta>0$ depending only on $t,p$, product
of Bernoulli masses greater than $u^3-\delta$ forces all rows inside
one model. The models are all supersets of a fixed $t$-set, and, only
when $p=p_0$, all sets missing at most one point of a fixed $(t+3)$-set.

## Equality and the finite base

[Exact](Strong/Exact.lean) specializes the bundled EF.biased_theorem and
EF.optimizers to three rows. In the equality classification the number
of free points maximizes the product score with omission odds $q/p$.
The transition is $t=(1/p)^2+1/p-2$, equivalent here to $p=p_0$.
For $n-t\ge3$ the maximizing free count is $n-t$, with $n-t-3$
also possible at the tie. For $n-t<3$ the only feasible common radius
is zero. The exceptional unbalanced option of EF.Weighted.classify
would require positive score difference at zero, ruled out by diff_zero
and $t\le (1/p)^2+1/p-2$.

Thus the total omission allowance on the common block is zero or three.
Balanced row allowances must all coincide. The star has mass $u$,
and the second model has mass $p^{t+3}+(t+3)p^{t+2}q=u$ at the tie.
Attainment now identifies the maximum product as $u^3$. At equality
all three rows equal a common model.

Put $s=u^3\tau/6$. Choose an integer $N>1/(s^2pq)$. In dimensions
$t$ through $N+t$ take the minimum $d$ of all positive product deficits
and 1. This is positive by finiteness. Set
$\delta=\min(d,u^3/2,u^2\tau)$. The strict lower bound on the
product gives equality in these dimensions. We induct on dimension
above this base. We can first close each row upwards, since enlarging
chosen sets preserves their common points, the masses can only increase,
and containment descends to subfamilies.

## Find and delete a coordinate

For a coordinate $x$ let $L_i,H_i$ be the sections of row $i$ at
absence and presence. Then $L_i\subseteq H_i$. Write
$D_i(x)=\mu_p(H_i)-\mu_p(L_i)$ and $m_i=\mu_p(F_i)$.
Each $m_i$ exceeds $u^3/2$ since the other factors are at most one.

[Moment](Strong/Moment.lean) finds a coordinate with
$D_i(x)\le m_i\tau$ for every row. Indeed, for a random set $X$
let $Z=|X|-np$. Conditioning on each bit gives
$E[Z1_{F_i}]=pq\sum_x D_i(x)$ and $E[Z^2]=npq$.
Expanding $E[(sZ-1_{F_i})^2]\ge0$ gives
$2spq\sum_x D_i(x)\le1+s^2npq$.
Without such a coordinate, at every bit the three differences sum to
more than $u^3\tau/2=3s$. Summing forces $s^2npq\le1$, impossible.

At this coordinate let $a=\min_i D_i(x)/m_i$ and choose a minimizing
row. Keep its lower section and the two other upper sections. The
[reduced rows](Strong/Sections.lean) remain increasing and cross,
since the deleted point cannot belong to all three chosen sets.
Their product increases weakly. Indeed the factor is at least
$(1-pa)(1+qa)^2\ge(1-a/2)(1+a/2)^2\ge1$ for $0\le a\le1$.
By induction these sections lie in a single allowed model.

## Restore all rows

Each selected section has mass at most $u$, so its mass exceeds
$u-\tau$ by the product bound. Passing to the lower section costs
at most $m_i\tau\le\tau$. Every lower section therefore lies in the
model and has missing mass less than $2\tau$ there.

Suppose an original member violates the restored block condition.
Choose two legal block traces whose intersection with that member has
size below $t$. For a star take the full block twice. In the second
model an outsider uses at most $t+1$ block points. If necessary omit
two distinct points it uses, one in each trace.
Each prescribed trace costs at least $p^{t+3}$ in probability because
$q\ge p$. Hence in each of the other two lower sections the conditional
density at its assigned trace exceeds half.

Couple their remaining bits independently across points, using patterns
10, 01 and 00 with probabilities $p,p,1-2p$. Both marginals have bias
$p$, including at $p=1/2$, and the tails are disjoint. With positive
probability both sets are members. Both omit the deleted point, giving
a forbidden transversal. [Cube](Strong/Cube.lean) proves the finite
averaging inequality, [Tails](Strong/Tails.lean) the trace obstruction
and [Pilot](Strong/Pilot.lean) the deletion and restoration steps.

## One family

[Strong](Strong.lean) applies the product result to three copies of an
arbitrary three-wise $t$-intersecting family. Take
$\varepsilon=\min(u,\delta/3)>0$. Mass $m>u-\varepsilon$
gives $m^3>u^3-\delta$ since $u^2+um+m^2\le3$ when $m\le u$.
The resulting containment holds for every $n\ge t$ with this same
gap. For $0<p<p_0$ the second alternative is impossible.
