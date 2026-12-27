# A partition from one set below the target

## 1. The threshold and the outside tests

Write $d(B)$ for the sum of weights of edges meeting $B$. Throughout the lower-bound argument $k≥1$, each edge has size $h_e≥k$, and the nonnegative weights have positive total. Put
$$C=\sum_e w_e\frac{h_e}{h_e+k-1}.$$
Call a set good if $d(B)≥C$. Goodness is increasing and $C>0$. If we have $k$ disjoint good sets we can give each a separate colour and distribute unused vertices arbitrarily. All colours occur. Suppose no such family exists.

For any increasing test write $b(B)$ for its failure indicator. On a finite set $X$ of $n$ remaining points let $a_X(B)$ be the probability that the test fails on $B$ together with the points before an extra marker in a uniform order. Equivalently, average the number of failing prefixes, including the empty and full ones, and divide by $n+1$. Exposing the first object gives
$$(n+1)a_X(B)=b(B)+\sum_{x∈X}a_{X-x}(B+x).$$
Here $B+x$ inserts a point. The risk is nonnegative and decreases as $B$ grows. A point already in $B$ can be deleted from $X$ without effect. Indeed, isolate its term in the recurrence and delete it inductively from every other term. Exposing the last point gives
$$\sum_{x∈X}a_{X-x}(B)=(n+1)a_X(B)-b(B∪X).$$
For a finite-sum verification, multiply the left side by $n$, expand each risk and interchange the two distinct point choices. Induction on $X-y$ gives $n a_{X-y}(B+y)-b(B∪X)$ for the inner sum. Apply the first recurrence and cancel $n$. For $n=0$ the identity is immediate. These are `exposeFirst`, `risk_forced` and `exposeLast`.

## 2. Disjoint allocation

If the sum of risks for several seeds on a common outside set is below one, each seed can be extended to pass using disjoint outside sets. If all pass already, use empty extensions. Otherwise fix one failing seed. For each possible next point give it to that seed alone and remove it from the available set for everyone. By the first identity for the recipient and the last identity for the others the sum of the new risk totals is at most $(n+1)D-1<n$, where $D$ is the old total. Thus a choice keeps the total below one and we induct. The strict inequality rules out exhaustion with a failing seed. This proves `allocation`.

For an edge $e$ of size $h$, use $X=V∖e$ and put
$$D_e(B)=\sum_{v∈e}a_X(B+v),$$
using the goodness test. Any $k$ singleton seeds in $e$ have total risk at least one, or allocation would give disjoint good sets. Hence $kD_e(∅)≥h$. The averaging in `subset_average` follows by induction from size $k$, summing over all single-point deletions, where every summand survives $h-1$ times.

## 3. One greedy step

Let $D=D_e(B)$, $β=1-1/h$. Assign the edge potential $p_e(B)=1$ if it meets $B$, and $D/(1+βD)$ otherwise. Initially this is at least $h/(h+k-1)$ by the last bound. For each vertex $x$ try adding it to the failing set $B$, keeping $B$ unchanged if the enlarged set is good. We sum gains over all vertices, including those already in $B$.

A met edge stays met. For a missed edge let $s$ be the number of its vertices whose addition would still fail. The inside gains total $s(1-D/h)/(1+βD)$. For $x∈X$ put $D_x=D_e(B+x)≤D$. The first recurrence and forced-point removal yield
$$\sum_{x∈X}(D-D_x)=s-D.$$
A refused point costs nothing. Otherwise the loss is
$$(D-D_x)/((1+βD)(1+βD_x)).$$
Thus the summed gain multiplied by $1+βD$ is at least $D(1-s/h)≥0$. This is `marker_step`.

Weight and sum the potentials. If a proper failing extension exists, one such extension cannot decrease the total, since all other moves have zero gain. Repeat until none exists. For a missed edge all its seeds now pass immediately, so its potential is zero. The final total therefore equals the weight met, yet it is at least $C$. This contradicts failure and proves `weighted_aux`. Unit weights and clearing the positive denominator give `conjecture`, including rank one.

## 4. Sharpness and equality

On $2r-1$ vertices some colour contains at most one point. In the complete example a point meets $\binom{2r-2}{r-1}$ edges, by removing it from each incident edge. Multiplying by $2r-1$ gives $r\binom{2r-1}r$. The preceding existence theorem supplies attainment.

For equality take $k≥2$ and now call a set good if $d(B)>C$. Assume no colouring strictly improves every class. The same argument bounds the total potential of every failing set above by $C$. At the empty set it equals $C$. Every permitted extension preserves this value, since gains sum to a nonnegative number and none can be positive. Every failing set is reachable this way by monotonicity. Thus for each positive edge the initial bound is tight, $D_e(∅)=h/k$, and the summed edge gain is zero at every failing set.

For a missed positive edge with $D>0$, equality forces $s=h$. In particular no active singleton is good, and inactive ones meet zero weight. At the empty set equality in each outside loss bound forces $D_x=0$ or $D_x=D$ since $β>0$. Let $Y$ consist of the former points. The sum identity gives $|Y|=k-1$. Every pair across $e,Y$ is good, since zero risk forces immediate success. No point $x$ outside $e∪Y$ forms a good pair with a point of $e$, by applying $s=h$ at $\{x\}$. Nor can it form one with $y∈Y$. That would refuse $y$ at $\{x\}$ although forcing $y$ would reduce the positive sum to zero, making the loss bound strict.

Consequently $e∪Y$ consists of active vertices and is closed under good pairs. Each positive edge lies entirely inside or entirely outside, since its points have a common good neighbour in its own outside set. An active point outside would give a good pair outside. Together with a good pair inside these would meet disjoint sets of positive edges, impossible since each meets more than $C$ and $2C$ is at least the total weight. Thus $e∪Y$ is exactly the active set.

If $h>k$, choose $x∈e$. A positive edge $e'$ omits $x$, since the singleton meets at most $C$ and $C$ is below the total weight. That edge cannot fit in $Y$, so choose $z∈e∩e'$. The pair $x,z$ is good by the description for $e'$. Pair the $k-1$ points of $Y$ with distinct remaining points of $e$. This gives $k$ disjoint good pairs, a contradiction. Hence $h=k$ and there are $2k-1$ active points. Summing their degrees gives $k$ times the total weight, exactly $(2k-1)C$. Each degree is at most $C$, so all are equal. Conversely under these size and regularity conditions each degree equals $C$ and some class contains at most one active vertex. The lower bound gives equality.

## 5. Four colours on a triple star

With one centre and $N≥2$ leaves take the triples consisting of the centre and a leaf pair. Of the three classes without the centre, one contains $a≤N/3$ leaves. Its missed edges correspond bijectively to the pairs among the other leaves. Thus the missed fraction is
$$\frac{(N-a)(N-a-1)}{N(N-1)}≥\frac49-\frac{2}{9(N-1)}.$$
For $N≥33$ the met fraction is at most $9/16$, below $1-(3/4)^3=37/64$ by $1/64$. For any edge threshold $M$, taking $N=M+33$ gives more than $M$ distinct triples. Applying the proposed guarantee with error $1/128$ contradicts this bound. This proves `starCounterexample` even when colours can be unused.

## 6. Random orders

The seven results above use finite sums and deterministic choices. The following estimates in [RandomOrder.lean](BollobasThomason/RandomOrder.lean) are separate. For a uniformly ordered $n$-point set $X$, count the prefixes that fail when added to $B$, including the empty and full prefixes. Conditioning on the first point gives exactly the recurrence in §1, so the mean count is $(n+1)a_X(B)$ (`prefix_identity`).

Start with finitely many tests and one seed per test. Choose a waiting test by a fixed rule depending only on the nonempty set of currently failing tests. Give it the next point of a uniform order of $X$ and stop when all tests pass or the points run out. Even without monotonicity the probability of ending with a failing test is at most the sum $D$ of the initial risks (`random_allocation`). This is immediate for $D≥1$. Otherwise, when a test is waiting, §2 bounds the average new sum by $((n+1)D-1)/n≤D$. Induction applies to each remaining order.

Now order all vertices uniformly. Let $e$ be a nonempty set of $h$ markers. An increasing test $G$ that fails on every set disjoint from $e$ checks each marker $v$ on $B+v$, where $B$ consists of the outside points preceding it. Discard each passing marker. The probability of passing all markers is at most $1-p_e(∅)$ (`random_markers`). Indeed, after any successful prefix, exposed points have zero gain by monotonicity. The remaining gains therefore sum to a nonnegative number by §3. Average the bound $1-p_e$ after the next step, counting a failed marker as zero success probability since its accepted insertion makes the potential one. At exhaustion every marker has passed, so the potential is zero. This proves the bound by induction.

For separate increasing tests $F_v$ on outside sets, take $G(A)$ to mean that some $v∈A∩e$ satisfies $F_v(A∖e)$. With a single marker present this tests exactly its own condition. If $d$ is the sum of the individual failure risks on $V∖e$ from the empty seed, the probability that all pass is at most $1-d/(1+(1-1/h)d)$ (`marker_families`). The tests use the same order and need no independence assumption.
