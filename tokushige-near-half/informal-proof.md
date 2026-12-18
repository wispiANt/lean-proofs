# Deletion, uniform layers and antichains

Use the definitions and statements in [the overview](README.md).
The ground set has $n$ points. The same family can appear in all rows of
a cross-intersection problem, and a member can be selected repeatedly.
Every core below may be any subset of the prescribed size. For a core of
size $h=t+ra$, the size of the model layer is

$$
\sum_{0\le j\le a,\ h-j\le k}\binom hj\binom{n-h}{k-h+j}.
$$

The choices are the missing points and the tail, respectively. This is
a bijection even for empty layers. Equal-size comparable sets coincide,
so the models are also antichains.

## Fair product and a finite gap

Write $V_a$ for the probability of $B_a$ at bias $1/2$. Multiplying the
partial binomial sum by $2^{-a}$ bounds it above by $(1+1/2)^h$.
Thus $V_a\le 2^a(3/4)^h\le (27/32)^a$. Bernoulli's inequality gives
$V_a<V_0$ once $a>27\cdot 2^t$. The global peaks $I$ therefore form
a nonempty finite set. Write $M$ for their common value.

Choose $H$ large enough to contain all maximizing cores and with
$r\mid H-t$. In [Terminal](NearHalf/Terminal.lean) the bundled
EF.biased_theorem and EF.optimizers at the fair bias give the maximum
product of $r$ cross $t$-intersecting rows on $H$ labels. At that bias
the EF single score times $2^{-H}$ equals $V_a$. Divisibility excludes
the incomplete group, so every maximizing product score comes from
$r$ identical single scores. The balanced omission quotas sum to $ra$
and differ by at most one. Hence all equal $a$. The product bound is
$M^r$ and equality means that every row is the same maximizing block.

## A moving bias

Take $9/20\le p\le11/20$, $q=1-p$ and increasing cross families of
product $W\ge P=M^r/2$. Each row has mass at least $P$. At a coordinate
let $s_i,v_i$ be the lower and upper section masses,
$u_i=qs_i+pv_i$ and $d_i=(v_i-s_i)/u_i$.

Above a fixed dimension there is a coordinate with all $d_i\le1/10$.
Indeed, in dimension $m$ let $Z$ be the number of present coordinates
minus $mp$. Its second moment is $mpq$. For a row indicator $f_i$,
conditioning on each bit gives $E[Zf_i]=pq\sum_x(v_i(x)-s_i(x))$.
If every coordinate failed the test, the sum of the section differences
over all rows and coordinates would be at least $mP/10$. For
$s=P/(10r)$ sum $2sE[Zf_i]\le1+s^2mpq$ over the rows. This implies
$s^2mpq\le1$, impossible if $ms^2>5$. Choose $H$ beyond this bound.

At such a coordinate take a lower section in a row minimizing $d_i=d$
and upper sections in the other rows. The coordinate is absent from the
intersection. If $S$ is the sum over the other rows, $S\ge2d$ and
$S\ge\max_i d_i$. The product factor is at least

$$
(1-pd)(1+qS)\ge1+(7/50)\max_i d_i.
$$

Indeed $1-pd\ge189/200$ and $pd\le11S/40$. By nesting, replacing
each row by the corresponding free lift costs at most $v_i-s_i\le d_i$
in symmetric-difference mass. Free lifts preserve this distance.
The triangle inequality and induction in [Deletion](NearHalf/Deletion.lean)
give one embedding shared by all rows, terminal product $W'\ge W$,
and error at most $(W'-W)/((7/50)P)$ per row.

There are finitely many terminal tuples, so a positive gap separates
the nonmaximizers at half. Changing the bias from half changes a terminal
product by at most $r2^HH|p-1/2|$, by telescoping the factors of the
point weights and then the row masses. Thus for any prescribed error,
if $p$ is close enough to half and $W$ sufficiently close to $M^r$ from
below, the terminal tuple maximizes at half and the error is small.
The same holds on the diagonal by the power difference bound. This is
[stability](NearHalf/Stability.lean). No product extremal theorem at
a bias above half enters the argument.

## Uniform transfer

Fix a small $d>0$ and $|k/n-1/2|<d/2$. Every maximum-size admissible family
has at least as many members as each model layer. For an increasing family the level densities
are nondecreasing by averaging over permutations. A Bernoulli mass is
their binomial average. When the mean is at least $dn$ from the cutoff
on the required side, the second moment bounds the error by $1/(d^2n)$.
At $1/2-2d$ this gives a lower bound on a maximizing model's level
density, since its mass changes by at most $h2^h(2d)$. At $p=1/2+2d$
it gives a lower bound on the mass of the upward closure of our family.
This closure preserves intersection. The bounds allow the preceding
stability theorem to be applied to identical copies.

Fix the resulting core of size $h$ and put $N=n-h$. Each exact pattern
has probability at least $(9/20)^h$ under the biased measure. A forbidden
pattern therefore has arbitrarily small conditional closure mass.
The same chain comparison on its tail shows that the corresponding
layer density is small. Every trace on the original layer has relative
weight at least $4^{-h}$ by deleting one prescribed bit at a time and
using the binomial ratio. The choices of $d$ and the dimension threshold
are uniform over the finitely many core sizes.

Suppose an outsider exists. Choose a forbidden trace $J$ with the most
members and let $b>0$ be their tail density. At most $2^h$ traces
contribute outsiders. Each allowed trace is missing at most that total
number of outsiders, since the family is at least as large as the full model layer.
Consequently every allowed deficit is at most $e=8^h b$ in relative
terms. Take $b<1/(2\cdot8^h)^2$.

For any two prescribed allowed patterns let the required tail sizes be
$u,v$. Put $\ell=\max(0,2k-N)$ and $H'=N-(k-|J|)$. For the chosen
window and large $n$, $\ell\le u,v$, $u+v\le N+\ell$, and
$2\ell\le H'$. Use the complements of present forbidden tails,
a family of density $b$ at rank $H'$.

* Draw two independent uniform $\ell$-sets. Extend their union to rank
  $H'$ and apply one uniform random permutation to the entire experiment.
  The extension becomes uniform and the small sets remain independent
  uniform sets. If the extension belongs to the complement family, both
  small sets lie in its lower shadow. The shadow density is at least $\sqrt b$.
* Separately, permute a fixed ordered pair of sizes $u,v$ with intersection
  of size $\ell$. Each set and the intersection have uniform marginals.
  Since $\sqrt b>2e$, there is a pair with both sets present and the
  intersection in the shadow. Some present forbidden tail then avoids
  their intersection.

Thus any two allowed patterns can be realized with a forbidden member
so their three tails have no common point. Additional rows may use
arbitrary representatives of allowed patterns. Each such row can omit
up to $a$ points of the surviving core. More precisely, if intersecting
with every allowed pattern leaves at least $z\ge1$ points, the previous
core intersection had at least $z+a$ points. Apply this successively
to the $r-1$ helper rows, reserving the last two for the second experiment.
Then $|J|\ge t+(r-1)a$, contradicting that $J$ is forbidden.
[Repair](NearHalf/Repair.lean) and [Uniform](NearHalf/Uniform.lean)
conclude that the family equals its model layer. Comparison against
all maximizing types gives the bound, witnesses and both implications
of the equality statement.

## The printed uniform range

The ratio $V_1/V_0=(t+r+1)/2^r$ changes sides at $T=2^r-r-1$.
With $x=t+r$, multiplying $V_2-V_1$ by $2^{t+2r}$ gives
$\binom{x}{2}-xT-\sum_{j=3}^r\binom rj$. The printed upper endpoint
gives $x-1\le2T$ and the last sum is positive. The EF optimizer slopes
on every sufficiently long finite interval now rule out a peak beyond
one. Both printed models are admissible, so even a model losing at half
cannot exceed the proven layer maximum. This proves the exact two-type
statement, including any finite tie.

## Antichains

Let $L_n=\binom n{\lfloor n/2\rfloor}$. A uniformly permuted maximal
chain hits at most one antichain member. Giving a hit at rank $j$ weight
$\binom nj$ makes its expected weight the family size.
Above $\lfloor(1/2+d)n\rfloor$, this weight is at most $\eta L_n$
for large $n$. Indeed choose a fixed $m$ with $1+md\ge1/\eta$.
For the first $m$ downward steps each adjacent binomial ratio is at
least $1+d$ once $dn>2(m+1)$. Earlier hits force the cutoff set into
the upward closure. Compare with a model on the ordinary middle rank
and apply the two bias comparisons as before. [Concentration](NearHalf/Concentration.lean)
therefore gives closeness to a maximizing block.

For $r\ge4$ one outsider would leave at least three helper rows.
Couple three tails independently across coordinates, using each of
011, 101 and 110 with probability $p/2$ and 000 otherwise. Each marginal
is a product measure and the common intersection is empty. Prescribed
allowed patterns have small conditional failure, so all three can be
realized by the union bound. Spending the other omission budgets as
above excludes the outsider. This gives exact containment.

In a star the chain weight is at most $L_{n-t}$. At equality every
chain hits a middle rank. If a lower middle set occurs, each neighboring
lower middle set must also occur, by using a chain through it and the
union of the two neighbors. Exchanges connect that rank. Otherwise all
upper middle sets occur.

For the one-omission model let $x=t+r$, $N=n-x$, $j_0=\lceil N/2\rceil$.
Compare one missing-point trace and the full trace on the same tail
chain, giving the first weight multiplier $x$. A full hit at $i$ must
precede a missing-point hit at $j$. For odd $N$ the ordered middle pair
attains both central weights. For even $N$, a full hit at or above the
middle gives at most $L_N+x\binom N{j_0-1}$, strictly below
$xL_N+\binom N{j_0-1}$. A lower full hit attains the latter bound only
at $i=j_0-1$, $j=j_0$. Missing hits are strictly worse. Apply the bound
to a largest missing-point trace. Equality forces every such trace to
have this size and every chain to attain the same two ranks. This gives
the entire specified layer, adapting the argument in §4.2 of the 2007 paper.

At $t=T$, $x+1=2^r$. Write $D=\binom N{j_0-1}$. For even $N$,
$L_{N+1}=L_N+D$ with $D<L_N$, so $L_{N+r}\le2^{r-1}(L_N+D)<xL_N+D$.
For odd $N$, $D=L_N$ and the next two steps give strictly less than
$4L_N$. Subsequent steps at most double the central coefficient.
Thus the one-omission layer strictly wins. Off the tie the fair maximizing
type is already forced. [Antichain](NearHalf/Antichain.lean) concludes
by maximizing over the finite collection of admissible antichains.
