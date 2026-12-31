# Finite steps in asymmetric covering

## The unconditional lower estimate

Use [Cooper–Ellis–Kahng's directed convention](https://arxiv.org/pdf/math/0309081v1). The full cube is a cover, so the natural infimum is attained. Every cover includes the full set. For a weight cutoff $w$, every word $x$ with $|x|\le w$ is covered by a center of weight at most $w+R$. The removed set $c\setminus x$ identifies $x$ once $c$ is fixed. Taking a union over centers and deletion sizes bounds the count by $D(n,R)\sum_{j\le R}\binom{w+R}{j}$.

Over all subsets $x$ of an $n$-element set the sum of $(2|x|-n)^2$ is $n2^n$. Adjoining a new coordinate replaces each deviation $z$ by $z-1,z+1$, whose squares sum to $2z^2+2$. This proves the identity by induction. If $n+b\le2w$ and $b\ge0$, each omitted word contributes at least $b^2$. Thus
$$2^n b^2\le D(n,R)b^2\sum_{j\le R}\binom{w+R}{j}+n2^n.$$

For $e>0$ set $b=en$, $w=\lceil(1/2+e)n\rceil$, $a=1/2+2e$. Eventually $w+R\le an$. Define $V(a,t)=\sum_{j\le R}a^j t^{R-j}/j!$. The binomial upper bound $N^j/j!$ gives
$$1\le \frac{n^R D(n,R)}{2^n}V(a,1/n)+\frac1{ne^2}.$$
Given $c<2^R R!$, choose $e$ small enough that $ca^R/R!<1$. The right side with $c$ substituted for the normalized size tends to this strictly smaller value. Since $V$ is nonnegative, the normalized size eventually exceeds $c$. This proves the lower estimate even for $R=0$.

## Backward queries and transfer

In [Ye's offer process](https://hexagonmath.org/pdf/2612.03402v2), §4, process a list from the latest offer backwards to identify all inputs needed to determine the accepted edges at a tracked set $S$. An offer disjoint from $S$ can be skipped. Otherwise read its prescribed blocks and track its vertices too. Induction proves simultaneous agreement for any two tables agreeing on those blocks. The recursive evaluation of acceptance itself proceeds in chronological order.

There are $P=Nd$ possible offers, each involving at most $k$ vertices and reading at most $a$ blocks. Suppose at most $d$ offers touch each vertex. At most $d|S|$ offers hit $S$. Summing over lists of length $j$, the total of query count plus $a|S|$ is at most $a|S|(P+(k+1)d)^j$. Indeed each hit grows the tracked set by at most $k$ and costs one extra batch of $a$ reads. Divide by $P^{sN}$ for a singleton and use $1+x\le\exp(x)$ to obtain $a\exp(s(k+1))$. This weaker constant is uniform in the table alphabet.

In §5 a realized outgoing move changes one block. Any discrepancy requires that block to be queried. The image of all frozen labels lies in the union of actual labels and the labels of exceptional actions. Summing exceptions over shifts and changing variables separately by each action's bijection counts each query once per action index within its block. The averaging lemma subtracts that loss from an assumed frozen count and takes a realization at least as good as the mean. The invariant follows by multiplying the alphabet contraction by the nonnegative slack coefficient. These implications do not construct Ye's two matchings.

## Directed lift and repair

Following [Liu, Claim 3.1](https://arxiv.org/pdf/2612.45940v1), index the selected $R$ blocks first. For each attainable label in each selected block, choose a zero bit witnessing it. Insert these bits. Parity toggles at exactly the selected positions, and the total directed distance is $R$. The syndrome is the fixed contribution of untouched blocks plus the new label vector times the Vandermonde matrix. Unit differences make its determinant a unit over any commutative ring. Thus at least the product of the reachable label counts is attained. An empty label set yields the valid lower bound zero.

For fractions $p_i\in[0,1]$, induction bounds $1-\prod_{i\in S}p_i$ by $\sum_{i\in S}(1-p_i)$. Extend the sum to all blocks before summing over prefixes. This allows the selected set to depend on the prefix. For missed prefixes $B$ use an optimal suffix cover, and pair all ordinary prefix centers $C$ with all suffixes. The resulting cover on pairs costs at most $|C|2^k+|B|D(k,R)$.

## Limit from the two estimates

The final lemma assumes upper bounds on normalized outer sizes $b_i\to R!$, upper bounds on uncovered fractions $u_i\to0$, and an eventual upper estimate to within arbitrary positive error of
$$\frac{2^R b_i}{(1-\delta)^R(1-3\eta)^R}
+\frac{C}{\delta^R}\left(u_i+\frac{4m_i\eta}{1+\eta}\right).$$
Given a strict upper target, choose $\delta$ first, then $i$, then $\eta$ for this fixed $m_i$, then take all sufficiently large lengths. The lower estimate supplies the other side. The sections below verify these hypotheses using the outer construction in Liu's Theorem 1.5, the directed labeling construction and their quantitative assembly.

## Uniform matching estimate

For Ye §4.1 the live board has a fixed pool of $NB$ offers, maximum degree $B$, at most $HN$ live vertices, $B\le HN$, and active edge size $k+1$ with $k\ge1$. Distinct active edges have at most one vertex in common. Accept an active offer and remove its vertices and all incident edges. Offers outside the active set have no effect.

Write $d_v$ for active degree and $\Gamma_v$ for the other vertices on active edges through $v$. Their number is $kd_v$. For a survivor, the degree drop is exactly the number $Y_v$ of removed neighbors. Each lost incident edge contributes once by linearity. Even for a vertex that disappears, $Y_v$ has sum $\sum_{w\in\Gamma_v}d_w$ over offers. Track target degree $D$ by subtracting $u=kD^2/(NB)$ per step. Put $x_v=d_v-D$. The sum of $u-Y_v$ over offers is
$$-kDx_v-\sum_{w\in\Gamma_v}x_w.$$
The new energy $Z'=\sum(x_v+u-Y_v)^2$ over survivors is at most the same sum including removed vertices. The diagonal cross term is nonpositive. Bound the others using $-2x_vx_w\le x_v^2+x_w^2$ and symmetry of the neighbor relation. Since $Y_v\le k+1$, its second moment is bounded by $(k+1)$ times its first moment.

In the Lean proof let $K=2(k^2H+(k+1)k)$. The resulting one-step bound for the expected energy is $(1+2k/N)Z+HBK$. Adding $NH BK$ to the energy gives a multiplicative bound $1+(2k+1)/N$, whose product over at most $sN$ steps is at most $\exp((2k+1)s)$.

Write $d_i=D_i/B$, with $d_0=c\in(0,1]$. For $N\ge2k$, the recursion gives $d_i\ge c/(1+2kci/N)$. If $A_j=\sum_{i<j}d_i/N$, induction using $1+x\le\exp x$ gives $\exp(2kA_j)\ge1+2kcj/N$. Choose $s$ so $A_{sN}\ge(2H+1)/\xi$. The inequality $D\le d_v+(s/B)x_v^2+B/s$ controls population decrease. Summing over steps, using monotone expected population and the energy bound, gives
$$A_{sN}\,\mathbb E|V_{sN}|\le 2HN+\frac{s^2\exp((2k+1)s)}{B^2}(\mathbb E Z_0+NHBK).$$
If $\mathbb E Z_0\le CNB$, taking $B\ge s^2\exp((2k+1)s)(C+HK)$ suffices. This works even with dependent initial data. The history proof identifies live vertices with initially live vertices that have no accepted edge. The joint theorem uses the same uniform histories for this estimate and for the backward query bound. We verify the initial energy estimate separately for each concrete hypergraph.

## Overlap, finite fields and recovery

The weighted variance proof expands the centered square as a double sum. Suppose each test reads at most $r$ cells, each used by at most $d$ tests. Each test then overlaps at most $rd$ others, counting itself when appropriate. For pairs outside the exception list the joint moment factors, so their centered terms vanish. Each other pair costs at most one. Adding a bounded discrepancy for discarded tests or a shift of the mean gives twice the sum of the pair bound and the squared discrepancy. The weights may be restricted to the event that a vertex is live. This also handles zero-probability events. A separate bound charges each exceptional vertex at most the squared degree cap.

For the geometry in Ye §5.2, take extension degrees $f\mid i\mid k$ over the two-element field, with $i<k$. The middle field supplies the rows. Its size can be chosen arbitrarily large before the top field size is chosen. Embeddings exist by the divisibility of degrees, and the top field has an element outside the row field. Using it in (5.5) makes the slopes distinct. Moving along a direction keeps the foot of its line fixed. Another direction changes the height by a nonzero multiple of the increment. Two different-row directions and a prescribed pair of row sums determine a unique point in their plane. A third direction cannot lie in that plane, as is seen by inspecting its row.

At a regular point the nonzero entries of a double-center displacement identify both directions up to order. The direction pairing in (5.19) is an involution without fixed points, so exactly two directions test each distinct mark. Different directions test distinct table blocks by height injectivity. These counts hold for arbitrary short alphabets. The characteristic-two square identity also verifies the state increment in (5.27)–(5.29).

For a fixed output in Lemma 11, record the two line winners as functions of their line indices. A first-match record determines the long and short increments and forbids competing marks. A proposal fixes the long increment by the slope difference and the short one by the sum outside its row. For the same direction a reserved record would exclude just that forced action, contradicting permission. Two reserved records for the same direction have equal short vectors and the same winning line, hence are equal. Thus the number of records is at most the maximum of one and the number of marked alternatives. In the regular case, bounding excess by ordered pairs of distinct present marks costs at most $r^2p^2$ in expectation, which suffices for the asymptotic parameter choice. This estimate requires only pairwise joint mark probabilities. The final count sums the losses over all outputs under the joint law.

### The two matching systems

Each offer pairs a point with a target. Its edge contains that point and one line vertex per direction, tagged by the target. Two distinct points on the same line in two distinct directions would violate uniqueness of the intersection. Thus distinct edges meet in at most one vertex. Empty padded slots are ineligible and contribute nothing to degrees. A point degree counts eligible targets, and a line degree counts eligible points on the fiber. The first system takes a row and a long vector. The second includes the entire short vector and uses a shift as part of the target. The size bounds normalize by the corresponding point count, so short-vector multiplicity cancels.

To check the independence calculation, take two copies of a finite array and swap all cells read by the first test between the copies. This involution preserves their joint product weight and leaves the second test untouched if the read sets are disjoint. The same argument works after cellwise restrictions. For zero total weight every summand vanishes. If a test reads at most $r$ cells and a cell occurs in at most $d$ tests, at most $rd$ terms per test remain in the covariance sum.

In the reserved system each cell holds a subset of actions, with arbitrary correlations inside that subset. The sum over arrays factors as a product of sums over cells. On a regular offer the mark tests reduce to $r/2$ distinct cells and the table tests use $r$ distinct cells. The product weight for passing all tests at a reserved point is $p^{r/2}β^r$. A specified line passes with weight $pβ$. Multiplying the all-tests weight by the independent reservation factor $α$ gives the line weight times $αp^{r/2-1}β^{r-1}$. The formal identity uses multiplication throughout and requires no positivity assumption for division. The next estimates control overlaps across offers and the discarded irregular terms.

For the two degree estimates write $M$ for the long field size, $m$ for the number of rows, $T$ for the number of nonzero first-label changes and $r=mT$. There are $b_0=r(r-T)/2$ unordered pairs of directions in different rows. With unreserved probability $ρ=1-α$, choose nested target sets $W_0\subseteq W$ of sizes $\lfloor ρ(1-p)^{T-1}M\rfloor$ and $\lfloor ρM\rfloor$. Both are nonempty for sufficiently large $M$.

In the first system the point estimate uses $|W_0|(1-p)^{b_0}$, within one of the line center $Mρ(1-p)^{b_0+T-1}$. In the reserved system put $v=p^{r/2}β^r$. Each nonzero shift contributes a point estimate centered at $|W|v$, within one of $Mρv$. We choose $α=(m-1)ρpβ$, so the line center satisfies
$$Mαp^{r/2-1}β^{r-1}=(m-1)Mρv.$$
Thus the line center equals the sum over the $m-1$ shifts before rounding. Each system has a common positive degree scale for its point and line estimates.

### Local degree estimates

For Ye's first matching, the absent marks for the point and for a regular target are disjoint. Two different targets use disjoint additional marks by their second sums. Conditioning on the live point therefore leaves zero covariance between them. For a live line, remove all already fixed tests. Along that line each residual mark has a witness among single directions and ordered direction pairs, each varying injectively with the line parameter. The independent reservation test adds at most one overlap per point. The first matching estimates use the live-event weight directly, so conditioning never divides by a probability. Restoring up to $r$ omitted terms and allowing a rounding discrepancy of one costs at most a factor two on the variance plus $2(r+1)^2$.

For the reserved matching, fix the shift. Two different targets have disjoint marks and hence independent indicators whenever their table blocks are disjoint. Each of the $r$ blocks used by a target occurs in at most $r$ tests across targets. Thus the regular variance is at most $r^2$ times the target count. Restore irregular terms as before. Cauchy–Schwarz allows summing over shifts without requiring independence. For a live line, the remaining mark and table indices have bounded multiplicity once the mated directions for the mark and the fixed direction for the table are removed. We use these multiplicities in the conditional line variance, then project the full board to each local probability space as described below.

### Finite outer codes

For Liu's radius-one construction take every element of an elementary abelian binary group as a column, including zero. Every syndrome has an exact one-position representation. For larger radii start with $q+1$ disjoint $R$-sets per label, each summing to that label. Index them by the slopes of a plane over a field of size $q$, including the vertical line. At the selected label the block projection fills one line. At every other label it fills the plane, since being confined to a single line would force the same support and hence the same label. This gives the kernel dimension used by the last linear map.

A singular restriction kills at least $q-1$ nonzero vectors. For a fixed nonzero vector the proportion of maps killing it equals the reciprocal of the target cardinality. Summing and averaging selects one map with at most a $1/(q-1)$ fraction of bad restrictions. Charge the entire corresponding line slice for each failure, allowing overlaps. The resulting missed fraction is at most $(q+1)/(q(q-1))$. For $q≥4$ more than half the syndromes are represented, so every group element is the sum of two represented elements by intersecting a translate with the represented set. Symmetric difference realizes addition of syndromes and translates the kernel bijectively to each fiber. This gives exact code size and the same missed fraction for exact spheres. The support matching estimate below supplies the required disjoint sets and the asymptotic parameter choices.

### Repair at all lengths

For a coarse bound split off a prefix of length $m=⌊n/2⌋$, leaving $k=n-m$. Select each prefix center independently with probability $B/n^R$, where $B=24^R R!2^{R+2}$. A word of weight at most $3m/4$ has at least $\binom{⌈m/4⌉}{R}$ exact upward extensions. For large $n$, the elementary power bound on the probability that all are absent gives at most $2^{-R-2}$. The weight variance bounds the exceptional fraction by $4/m$, eventually at most the same amount. Repair every missed prefix with an optimal suffix code. For $F(n)=n^R D(n,R)/2^n$ averaging gives $F(n)≤B+F(k)/2$, since $n≤2k$. Strong induction and the trivial small-length bound give an explicit uniform constant.

For the sharp bound use a family of prefix codes indexed by the same syndrome for the center and miss counts. Average their total repaired costs. Keep the outer length fixed while rounding the prefix down to a multiple of it and reserving a fixed positive suffix fraction. A modulus in $[L,L+m!]$ congruent to one modulo $m!$ makes all nonzero differences of distinct indices units. The resulting slack converges at fixed outer length. The prefix families below supply the two estimates for this average.

### Completing the outer approximation and prefix estimates

For each tolerance $ε>0$ and $R≥2$, take $R!<a^R<A^R=R!+ε$. Use $t$ a large power of two, $q=t^R$, $h=q^R$ and $M=⌈at^{R+1}+R⌉$. For each target label, count isolated supports by charging each marked support for every intersecting marked support. Two distinct supports of equal size have independent label sums because a fresh coordinate is uniform after fixing the other support. This proves the lower bound
$$\binom MR h^{-1}(1-R\binom{M-1}{R-1}/h)$$
on expected matching size. Changing one label changes the maximum by at most one. Successive coordinate averages and the exponential remainder on the unit interval give a lower-tail bound $\exp(Mu^2-ub)$ for a deficit $b$ and $0<u≤1$. Choose $1+δ<a^R/R!$, $b=δt^R$, $u=d/t$, $2Ad=δ$. Eventually the mean exceeds $q+b$ and the union bound over $h$ labels is below one. Thus the matchings exist simultaneously. This fixed-tolerance construction avoids a logarithm in the choice of $M$.

Take the field of order $2^{iR}$ for $t=2^i$, the label group of dimension $R$, and the final target of dimension $2h(R-1)+1$. The exact normalized size is $M^R/(hq)$ and the missed fraction is at most $4/q$. The code thus has both errors within $ε$ for sufficiently large $i$. The tolerance can tend to zero through $1/(j+1)$. For radius one the two-element group already works.

Pack the blocks by the disjoint union of their positions. Toggling a designated bit transports the two parity classes bijectively. For each covered shape separately, reindex the chosen positions and their complement and use the unit Vandermonde determinant. Count omitted syndromes using the product inequality before summing over all shapes. This yields the common family needed for suffix repair. Theorems outer_approx and target_of_step discharge the previous outer and prefix obligations.

### From directed compression to all lengths

For $2b$ coordinates choose distinct columns in $(\mathbb Z/Q\mathbb Z\setminus\{0\})\times\mathbb Z/b\mathbb Z$. This is possible for $Q≥3$. Sum the columns on the one bits. Raising any zero changes the first label, and the resulting pairs are distinct. Complementation gives exactly $b$ distinct labels on average. This deterministic replacement for the random start works for every multiplicity. The cyclic groups are used to assign labels only. Any bijections to the two recoding alphabets preserve the count.

Fix $0<η<1/4$ and choose $Q=2^f$ with $f\ge2$ and $ηT\ge1$, where $T=Q-1$. The yield of a labeling is the mean number of distinct pairs reached by raising one zero and changing the first label. The compression step supplies positive integers $J,K$ and $α>0$ with $K\le(1-α)J$. For every length $n$, short alphabet size $L\ge1$ and $0<τ\le1-η$, suppose a labeling with $Q$ first and $L$ short labels has yield at least $τTL$. On $J$ copies of the block the step gives a labeling with $Q$ first and $KL$ short labels and yield at least $(τ-ηα/T)JTL$.

Starting at $d=ℓ=1$, maintain yield at least $(1-2η)db+ηℓb$ on $2db$ bits with $ℓb$ short labels. While $d<Tℓ$, take $τ=((1-2η)d+ηℓ)/(Tℓ)\le1-η$. The step loses at most $ηαJℓb$ from $J$ times the previous guarantee. Since $K\le(1-α)J$, this preserves the bound at $(Jd,Kℓ)$. The ratio $Tℓ/d$ contracts by $K/J<1$, so we reach $Tℓ\le d$ independently of $b$.

Take $b=\lfloor t/(2d)\rfloor$ and ignore the remaining positions. Forgetting the first-label restriction can only increase the count. Since $Qℓ\le(1+η)d$ and eventually $2d\le ηt$, we use $L=Qℓb\le(1+η)t/2$ labels and reach at least $(1-3η)t/2$ distinct labels on average.

Now let $m=m_i$ be the fixed outer length. Embedding the labels into the ring of residues modulo $q\in[L,L+m!]$ chosen above preserves this count. Hence $q\ge(1-3η)t/2$, and the mean reachable fraction is at least $(1-3η)/(1+η+2m!/t)$. Averaging over the $q^R$ syndromes divides the outer center fraction, which is at most $b_i/m^R$, by $q^R$, giving a mean prefix center fraction at most $2^R b_i/((mt)^R(1-3η)^R)$. The product deficit bounds the mean missed fraction by
$$u_i+m\left(1-\frac{1-3η}{1+η+2m!/t}\right).$$
This bound tends to $u_i+4mη/(1+η)$, giving the slack used in the limit.

### Joint matching law and directed realization

The reserved line estimate now clips the fixed tests on the live event. Projecting the global product weight to the remaining reservation, mark and block coordinates gives the local variance calculation. The short vector is fixed on a line, so shared reservations across different short vectors do not require an extra union bound. The exceptional sets have size at most a constant times population divided by field size. Both energy estimates are consequently linear in population times field size. The two systems share marks and reservations. Their thresholds are chosen before fixing the short alphabet.

For recoding it suffices to multiply the first label by a nonzero scalar and translate the short label by an independently sampled offset indexed by the original first label. At a fixed source, shifting all offsets except that of the source translates every nonzero move by the same short increment. Together with changing the scalar this permutes the seeds transitively on action labels. Each seed preserves the number of distinct moves, so double counting gives the exact availability marginal. This works even for a one-element short alphabet. Two coins per action thin availability and assign exclusions under the required disjointness constraint.

Each accepted edge writes the same identity to all its vertices. Reading the line vertices recovers the two winning points. For a retained arrival the coloring therefore yields a first-match, proposal or reserved record. Charging their repeated outputs by ordered pairs of marks gives the regular loss bound, with the crude direction count on irregular outputs. Finally each recoded move changes just one block and adds its prescribed state increment. Charge every queried action even if it is absent. Translation by the common shift converts the total charge into the action count per block times the sum of query sizes. This is where the simultaneous query guarantee is used.

### Closing the directed compression estimate

Write $T=Q-1$, $r=mT$, $p=1/(m-1)^2$ and $α=β/(m-1+β)$. For each field tower of the chosen sizes the internal sample consists of the marks, reservations and two offer histories. The external sample supplies permits and exclusions. The law of the exclusions alone suffices for the matching estimates. In particular the two histories can be sampled before seeing any replacement table. For each state, the backward read set for its reserved point determines the color simultaneously for every table agreeing on that set.

Use a fixed element of the nonempty target set $W$ as a fallback for any color outside the palette. Every retained record already has its middle coordinate in $W$, so decoding after encoding fixes all retained records. Translate each source by its action. This permutation charges discarded arrivals to unmatched states in the two systems, proposals in the incoming row, or proposals outside $W$. In units of the number of states times the number of actions this costs at most
$$2ξ+Tp+rp(1-|W|/M).$$
Repeated records cost at most $r^2p^2+r(r+1)/M$. Since $|W|=⌊(1-α)M⌋$, the total loss including the query correction is at most
$$Tp+rpα+r^2p^2+2ξ+r(p+r+1)/M+C/(mM).$$
The permit marginal contributes exactly $τ$ in the same units. Only moves from a zero to a one enter the availability count. There is no additional choice of orientation in this calculation.

For fixed $Q,β$, the first three terms are of order $m^{-2}$ while the contraction is of order $m^{-1}$. Choose the row field first, then the matching tolerance $ξ$, then the offer lengths and query constant $C$, then the long field. These choices work for every positive short alphabet size. With $β=η$, these choices bound the total loss by $ηα/T$. Taking $J=mM$ and $K=m|W|$ gives $K\le(1-α)J$, as required for the iteration. The directed parity lift and suffix repair give the sharp upper estimate, and the weight bound gives the same lower constant.
