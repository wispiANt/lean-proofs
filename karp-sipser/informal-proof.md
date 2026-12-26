# A guide to the Lean proofs

We follow the order of the arguments in the proof library. The questions are those in [Glasgow, Kwan, Sah and Sawhney, arXiv:2303.05435v1, §13.1, p. 42](https://arxiv.org/pdf/2303.05435v1#page=42). They concern matching, edge and cycle coverage, and the parity of a component. None of these arguments requires computing a matrix rank.

## 1. The random graphs and terminal runs

Put $p=c/n$. The bipartite model has $n^2$ possible edges between two copies of the label set. In the ordinary model the possible edges are the $\binom n2$ pairs with increasing endpoints. A graph with $m$ edges in a model with $N$ coordinates has weight $p^m(1-p)^{N-m}$. The proofs work with finite sums of these weights. For the ordinary graph, the auxiliary square array uses the same coordinate for the two orientations of each pair and ignores the diagonal. Summing over unused coordinates recovers the simple graph law (`U.probability_eq`).

A leaf with neighbour $v$ can always be matched to $v$ in some maximum matching. Replace the edge at $v$ if necessary. Conversely, add this leaf edge to a maximum matching of the residual graph. A bipartite peeling step thus reduces the matching number by exactly one. Deletion retains the labels but clears their incident edges. If $k$ steps end with $h_1,h_2$ live labels on the two sides, the remaining isolate counts are $i_j=n-k-h_j$. The room bound in [KSCore.lean](KSCore.lean) justifies the natural-number subtractions. Terminal runs exist and are confluent ([KSTerminal.lean](KSTerminal.lean)). In particular, the upper bound

$$
\nu(G)\le k+\min(h_1,h_2)=n-\max(i_1,i_2)
$$

is attained exactly when the final matching saturates a smaller live side. If $c=0$ all edges are absent with probability one and the two exact bounds follow directly. For $c>0$ all estimates below concern sufficiently large $n$, where $0<p<1$ and the cap on $p$ in the two exact bounds is immaterial.

## 2. Finding a small obstruction in the bipartite graph

Write $D$ for the rows left unmatched by **some** maximum matching. The matching may depend on the row. Matching exchange gives $|D|-|N(D)|=n-\nu(G)$ ([KSDeficit.lean](KSDeficit.lean)). If neither live side is saturated, on each side there is an inclusion-minimal deficient set $S$ among the live exposable vertices. In the terminal graph its neighbours $A$ satisfy $|A|=|S|-1$. Every vertex in $S$ has at least two neighbours there by terminality. Each vertex in $A$ has at least two neighbours in $S$, since otherwise removing its only neighbour from $S$ leaves a smaller deficient set. The members of $S$ remain exposable in the original graph by lifting matchings through the removed pairs.

The following local certificates help bound $|S|$. Initially no row sends a message. At the next round a row sends to a given column if each of its other neighbours has a message from another row at the preceding round. A full sender satisfies the same test without exempting any column. Full senders are exposable and cannot be live in a terminal graph. Each neighbour of a full sender receives at least two messages at the next round. Thus if $F_t$ counts full senders and $J_{t+1}$ counts columns receiving two or more messages,

$$
|S|+F_t\le |D|,\qquad F_t-J_{t+1}\le n-\nu(G).
$$

See [KSWarning.lean](KSWarning.lean), [KSHall.lean](KSHall.lean) and `KS.message_bound`.

Let $g(x)=\exp(-cx)$, $a_0=0$, $a_{t+1}=g(g(a_t))$, $\alpha=\lim a_t$ and $\beta=g(\alpha)$. The finite-depth proportions for the two counts are $a_{t+1}$ and $1-(1+ca_{t+1})g(a_{t+1})$. To obtain these estimates, delete the edges at the tested label, compute the shorter-depth signals, then resample the deleted edges. Zero hits and at least two hits have elementary binomial probabilities. Neighbourhoods with excessive degree or collisions cost an arbitrarily small proportion at fixed depth with a sufficiently large degree cap. A second moment argument turns the local predictions into estimates for the counts ([KSLocalMoment.lean](KSLocalMoment.lean)).

Write $x,y$ for the two exposable fractions. Deleting a column and testing its new incident edges against the exposable rows of the reduced graph determines whether it is exposable upon restoration. Resampling and controlling the change in the counts gives $y\approx g(x)$, $x\approx g(y)$ and $|N(D)|/n\approx 1-(1+cx)g(x)$. Here approximation means the error can be made arbitrarily small with high probability. The last estimate includes a correction for pairs of rows that cannot be exposed together ([KSStarLaw.lean](KSStarLaw.lean), [KSConcentration.lean](KSConcentration.lean)).

The deficit inequality now forces the limiting score $x+y+cxy-1$ to be at least $\alpha+\beta+c\alpha\beta-1$. Among solutions to the two fixed-point equations only $(\alpha,\beta)$ and its reverse can achieve this score. The scalar proof compares the potential $g(g(x))+(1+cx)g(x)-1$ at its fixed points and transfers the strict inequality to approximate equations by compactness. It also proves $c^2\alpha\beta<1$ for $c\ne e$. Hence in one orientation there are at least $(\beta-\delta)n$ exposable columns and $|D|-F_t$ is as small a fraction of $n$ as desired for an appropriate fixed depth. The witness on that side must be small. See [KSScalar.lean](KSScalar.lean) and `KSAssembly.choose_orientation`.

## 3. Ruling out small obstructions

For fixed labels $|S|=k$, $|A|=k-1$, the internal rectangle has at least $2k$ edges. To count its possibilities, label the edges and encode each by its row and column. Both words use every symbol at least twice. Divide by the number of edge labellings and sum over excess edges. For $k$ sufficiently small compared with $n$ this gives the factor

$$
\frac{(2k)!\,k^2 p^{2k}}{2^{2k-1}}
$$

times an exponential slack factor whose rate can be made arbitrarily small ([KSRectMass.lean](KSRectMass.lean)).

The exterior also restricts the candidate. Expose it separately from the attachments. A protected full sender outside the rectangle obstructs attachment to a live column in $A$ unless its certificate is disrupted. The certificate depends on a bounded neighbourhood, so only nearby attachment collisions can disrupt it. After the first exposure, edges from $S$ to exposable columns outside $A$ in the graph with rows $S$ removed are forbidden. [KSBridge.lean](KSBridge.lean) and [KSAttachment.lean](KSAttachment.lean) bound the joint cost. The leading exponential rate per row is $-c(\alpha+\beta)$, with additional slack for the cap, collisions and the size threshold.

Summing over the row and column labels retains a factor $1/n$. For sufficiently small positive slack the resulting bound is at most

$$
\frac{2e^{c\alpha}}{n}\sum_{k\ge 0}k^3\rho^k,
\qquad \rho<1.
$$

Indeed the zero-slack ratio is $c^2 e^{-c(\alpha+\beta)}=c^2\alpha\beta<1$. First choose slack, then the depth and cap for protected senders, then a small rectangle threshold, and finally the depth controlling the deficit gap. This order avoids circular choices. The sum is finite. Taking both orientations proves `KarpSipser.bipartite_matching` by [KSAssembly.lean](KSAssembly.lean).

## 4. From ordinary graphs to a symmetric matching problem

Make a bipartite double cover by putting both orientations of every edge in the array. A packing gives a permutation of its covered vertices. Read the permutation as a matching. Conversely, a matching of the cover gives arcs with at most one predecessor and one successor per label. If an arc $a\to b$ has no predecessor at $a$, retain its edge in both directions and recurse after removing the two labels. This costs at most two arcs and restores two. When every initial vertex has a predecessor, the arcs already give a permutation on the set of initial vertices. The two optimum values therefore coincide (`KSDouble.packingNumber_eq_nu`). Each ordinary leaf step translates to two bipartite steps. This gives the upper bound $n-i$.

An edge and its reverse share a single Bernoulli trial. To treat large Hall witnesses despite that dependence, mask bounded sets of rows and columns. The mask selection averages over three operations, adding a row to the mask, adding a column, or adding both copies of the same label. Summing increments over the first $K$ steps of each walk telescopes to an endpoint difference. This gives small average errors for resampling a label together with all its incident edges ([KSUPins.lean](KSUPins.lean), [KSUModels.lean](KSUModels.lean)).

Here are the quantities that enter the scalar comparison. Let $x,y$ be the masked exposable fractions, $u,d$ the fractions in their union and intersection. Let $w$ be the fraction in the union of the exposable columns with the labels whose row is exposable upon dropping their own column. In the limiting system the count identities and zero-hit estimates give

$$
d+u=x+y,\qquad w+d-z=g(z)\ (z=x,y,u),\qquad d=g(w).
$$

The deficit lower bound survives masking, since deleting edges cannot increase the matching number. The two-hit estimate gives $x+(1+cx)g(x)-1\ge\alpha+\beta+c\alpha\beta-1$. If $u=w$, the two fixed-point equations of Section 2 apply. Otherwise the chord between $u$ and $w$ has slope $-1$ for $g$. A second such chord ending at $u$ is impossible by strict convexity, so $x=y=u$. The fixed-point comparison now applies to $x,w$. In both cases $\min(x,y)\le\alpha$. Compactness gives the approximate version (`Pin.pick`, `Pin.thin_mask`).

Almost all protected full senders survive the bounded mask as exposable labels outside the original live core. Hence the smaller number $b$ of masked exposable labels on the two sides **inside** that core can be made arbitrarily small relative to $n$ in expectation. To remove the mask, let $f$ be the unmasked matching number minus the masked matching number, a bounded nonnegative quantity. Let $L$ denote the live labels of the original core and $q=|D\cap L|$. Matching exchange gives

$$
q^2\le n+4nb+\sum_{i,j\in L}\bigl(f(G+ij)-f(G)\bigr).
$$

Inserting a missing edge within $L$ leaves $L$ unchanged. The switching estimate `Pin.switch` bounds the expectation of the sum from above by $o(n^2)$. It centers the edge indicators against the test that the endpoints are live with their edge erased. In the second moment of this signed count, disjoint pairs give no positive off-diagonal contribution. Incident pairs contribute at most order $n$ altogether for fixed $c$. Applying the estimate to the bounded gap $f$ yields $\mathbb E q^2=o(n^2)$ ([KSUBoost.lean](KSUBoost.lean), [KSULarge.lean](KSULarge.lean)).

A failure gives a witness inside $D\cap L$. In a symmetric relation $D$ is independent, so $S$ and $A$ are disjoint. Small witnesses can therefore be counted with distinct unordered edge coordinates. To supply the exterior estimate uniformly after removing a small set of labels, the proof uses a stable set $T$. Every vertex with a neighbour in $T$ must have a second neighbour there. The required size is at least $(\beta-\delta)n$ for each prescribed tolerance $\delta>0$.

The robustness proof tracks the first rounds in which new warnings arrive after deletion. Failure to find such a stable set forces a collection of late arrivals together with the rows activating them. The collection can be chosen with its size between two positive multiples of $n$, the upper multiple arbitrarily small, and with a lower bound on the sizes of its connected pieces. The counting argument separates dense exceptional attachments from the remaining nearly alternating assignments. It bounds the latter by counting the row and column roles and exposing their attachments in undirected coordinates. The strict scalar inequality $c^2\alpha\beta<1$ leaves room for the errors. See [KSUforce.lean](KSUforce.lean), [KSUrectFinish.lean](KSUrectFinish.lean) and `U.robust_all`. Finally [KSUrect.lean](KSUrect.lean) charges the two sorts of exterior attachments jointly and the rectangle internally, obtaining the convergent bound of Section 3. This eliminates the remaining witnesses and proves `KarpSipser.ordinary_coverage`.

## 5. Locating the giant when $c>e$

Write $h$ for the live core order, $m$ for its maximum component order, and $I$ for the number of isolates **in the original graph**. We need only positive linear lower bounds on $I$ and $h$. The first follows from the depth-one root law with limit $e^{-c}$. For the second, the two scalar branches satisfy $\alpha<\beta$. A mixed local test requires zero hits from one class and at least two from a second class. Its limiting fraction as depth increases is

$$
\beta\bigl[1-(1+c(\beta-\alpha))e^{-c(\beta-\alpha)}\bigr]>0.
$$

Take a stable set of size at least $(\beta-r)n$ from the preceding argument with no labels removed. It lies in the appropriate finite-depth active set. The number of extra labels in that set can be made small. After bounding degrees near the test vertex, trimming these extra labels spoils only a controlled number of tests. The surviving internal edges of the stable set persist in the core. Thus for some $\delta>0$, both $h$ and $I$ exceed or equal $\delta n$ with high probability (`PSize.both`).

If $h-m>εn$, at least $(εn)^2$ ordered pairs of live vertices lie in distinct components. Joining such a pair creates a bridge whose endpoints both have core degree at least three. Resampling its edge gives $p$ times the expected number of ordered pairs as a lower bound on the expected number of oriented bridges of this kind. To bound that number, split recursively along the marked bridges. For an integer cutoff $L>0$, let $Z_L$ count vertices in any set of fewer than $L$ labels carrying at least as many edges as vertices. The splitting argument bounds the oriented count by $6n/L+6Z_L$. For fixed $L$, summing over the bounded sizes and their edge choices gives $\mathbb E Z_L=O_{c,L}(1)$. Choose $L$ large and then $n$ large. This proves $h-m=o(n)$ in probability (`Par.giant`).

Consequently the largest component is unique with high probability and has linear order. The vertices of all other isolated cycle components form a subset of the remaining $h-m$ vertices (`Par.cycle_waste`). Their parity could still matter if one tested $h$. We test $m$ directly.

## 6. A reversible switch for parity

Choose an original isolate $x$ and an unordered pair of distinct live core vertices $y,z$. Add $xy,xz$. The old peeling sequence still works and now the live core gains $x$. If both endpoints lie in a chosen largest component, its order increases by exactly one. The reverse mark is a core vertex of degree two **in the original graph** with both neighbours live and of core degree at least three. Erasing its two edges recovers an original isolate and leaves the other live vertices with minimum core degree at least two. The original-degree condition makes the switches inverse on marked graphs.

Let $R$ count reverse marks, $A=p^2 I\binom h2$ and $B=(1-p)^2R$. Write $G^s$ for the result of a forward choice $s$. The two-edge change of Bernoulli weight gives

$$
\mathbb E[Bf(G)]=\mathbb E\biggl[p^2\sum_s f(G^s)\biggr].
$$

Set $D=B-A$ and use $f=D$. Subtracting the corresponding term with $D(G)$ inside the sum gives $\mathbb E D^2=\mathbb E[p^2\sum_s (D(G^s)-D(G))]$. The switch changes $I,h$ by $-1,+1$, so $|\Delta A|\le2c^2$. It adds at most five reverse marks. Besides the new vertex, only degree changes at the endpoints can qualify new marks, and an endpoint crossing the threshold had two old core neighbours. Since $A\le c^2n$, the mean absolute discrepancy is at most $\sqrt{c^2n(5+2c^2)}$.

For residue $b$ use $u(G)=2\mathbf 1_{m\bmod 2=b}-1$. Normalize the test by taking $f=u/\max(an,A)$, where $a=c^2\delta^3/4>0$. On the event $I,h\ge\delta n$ and for $\delta n\ge2$, the cutoff is inactive. The balance identity then compares twice the average of $u$ to the average of

$$
p^2\sum_s \left(f(G^s)+f(G)\right).
$$

The discrepancy costs at most $\mathbb E|D|/(an)$. For endpoints in the largest component the signs cancel, and the change in denominator costs at most $2c^4/(a^2n)$ after summation. When $h-m\le ηn$, choices outside that component cost at most $2c^2η/a$. The cutoff bounds the contribution on exceptional graphs by a constant times their probability. Taking $η$ arbitrarily small proves that the parity bias tends to zero ([PFlow.lean](PFlow.lean), [PEstimate.lean](PEstimate.lean), [PLimit.lean](PLimit.lean)).

Finally `Par.part_path` identifies the components with live vertices reachable by finite walks in each terminal graph. Requiring the giant event changes the probability by a vanishing amount. In [Solution.lean](Solution.lean) the lower comparison uses tolerance $\min(ε,d/2)$ to ensure strict majority, and the upper comparison uses the unrestricted parity event. Both have limit $1/2$, proving `KarpSipser.giant_order_parity`.

## Positive core density

[CoreOrder.lean](CoreOrder.lean) proves the vertex-count assertion from Lemma 4.3(A). The upper bound uses finite-depth messages at a surviving vertex and two surviving neighbours. The lower bound uses the protected vertices from the core size proof. The two bounds converge to the same positive density $(β-α)(1-cα)$ in the notation of `KSScalar`. The proof first chooses a finite depth for a given tolerance and then lets the graph size tend to infinity. Confluence transfers the bound to every completed run.

## Joint independence

For an induced cycle, record its vertex set and a marked subset. On an isolated odd cycle mark the whole set. On a cycle of length divisible by four, mark one alternating class of degree-two vertices. Both choices qualify on an isolated special cycle. Connectedness and internal degree two specify the induced cycle without choosing an orientation or a starting point. See [MarkedCycles.lean](MarkedCycles.lean).

We need a switch which preserves these records. With high probability there are linearly many live vertices of core degree at least three. To see why, when the core is large and few vertices have high degree, many missing edges can raise a degree-two vertex to degree three. In reverse, the designated endpoint must have degree three. Weighting this comparison by the shortfall below a small linear threshold gives bounded expected shortfall on large cores ([JHigh.lean](JHigh.lean)).

Attach an original isolate to three distinct high vertices in a largest component. Its order increases by one. No marked cycle can use the new vertex, since both it and its neighbours have degree at least three. Old marked classes survive and edges between old vertices are unchanged. This works in the core and in the original graph ([Triple.lean](Triple.lean), [Original.lean](Original.lean), [JBig.lean](JBig.lean)).

The forward weight now uses $p^3$ and the reverse weight uses $(1-p)^3$. Apart from the new centre, a new reverse choice must touch one of the three endpoints crossing from degree three to four. This gives at most ten additional choices in total. [JBalance.lean](JBalance.lean) and [JReverseCount.lean](JReverseCount.lean) supply the balance and increment estimates. Multiply the parity sign by the indicator of any event on the cycle records. The good switches still reverse the sign. The variance bound, cutoff and exceptional probability estimates in [JLimit.lean](JLimit.lean) are uniform in that event.

Split an arbitrary event on parity and counts into its two parity slices. Adding the slice bounds gives convergence in total variation to an independent fair bit paired with the actual counts at size $n$. [Solution.lean](Solution.lean) uses existence and confluence of terminal runs to express this law directly in terms of peeling. The unique giant event has probability tending to one, so imposing it changes the joint probabilities by a vanishing amount.
