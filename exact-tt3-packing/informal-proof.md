# Exact packing for large tournaments

## 1. Count the uncovered arcs

Write $q=\lceil n(n-3)/6\rceil$ and $L_0=\binom n2-3q$. Each transitive triple has an ordering $x\to y\to z$ with $x\to z$. The absence of loops forces three distinct vertices. A pair of vertices supports exactly one arc, so two triples conflict exactly when their intersection has size at least two. Hence a packing of size $b$ leaves $\binom n2-3b$ arcs. Write $u(T)$ for the least possible leave size.

For $n\ge3$, adding five before natural division by six gives $q$. Separating residues modulo three gives $L_0=n$ if $3\mid n$, and $n-1$ otherwise. Thus it suffices to get a leave of at most $L_0$. We also need a tournament forcing at least that many uncovered arcs.

## 2. The sharp example

Use [Yuster's construction, §4, p. 5](https://arxiv.org/pdf/math/0304180v1). Label vertices from zero, put vertex $j$ in class $j\bmod 3$, orient between successive classes cyclically and orient within classes in increasing order. A transversal triple is cyclic. Every packed triple therefore consumes an internal pair $i<j$. Charge it to $(j,\lfloor i/3\rfloor)$. This determines the pair since the residue of $i$ is known, so charges are distinct. There are $\sum_{j<n}\lfloor j/3\rfloor$ slots. This sum and $q$ start at zero for orders zero, one and two, and both increase by $n$ from $n$ to $n+3$. This proves the upper bound for every order.

## 3. Getting fractional weights away from the example

Fix a positive distance parameter $\delta$. Call a tournament far if every balanced partition into three cyclically ordered classes has at least $\delta n^2$ cross arcs pointing backwards. Balanced means that class sizes differ by at most one. We will need this case even after forbidding some pairs already used in previous steps.

On the available pairs, put nonnegative weights on transitive triples. Bound each weight by $3/K$, each pair load by one and the sum of incident load deficits at each vertex by $CK$. The fractional lemma supplies constants that work for every admissible $K$. At a level with $m$ active vertices we choose $K=m^{1/8}$. Its hypotheses control missing pairs at individual vertices and across sufficiently large rectangles.

The linear programming lemma reduces feasibility to an inequality for nonnegative vertex weights $a_v$ and symmetric pair weights $z_{uv}\le a_u+a_v$ on available pairs. With $z(T)$ the sum of the three pair weights, the required inequality is
$$\sum_{uv\text{ available}} z_{uv}\le \frac3K\sum_{T\text{ available transitive}}\max(0,z(T))+CK\sum_v a_v,$$
counting each pair once. A violation forces many pairs with positive weight but limits how often those pairs extend to triples with large positive sum. Common in-neighbours and common out-neighbours both give such extensions. The one-level and two-level estimates select thresholds with small total error. They yield a directed two-edge path with the required neighbourhood estimates. Write the path as $x_1\to x_2\to x_3$ and let $Q$ be the graph of available arcs whose weight exceeds the lower threshold. Among available neighbours of $x$, let $W^+(x)$ consist of those sharing at least a $1-\rho$ fraction of its out-neighbours in $Q$. Define $W^-(x)$ using in-neighbours. Assign class zero to $W^+(x_1)$, class one to the remaining vertices in $W^-(x_2)$ and class two to everyone else. The estimates for these sets and $W^-(x_3)$ control the overlaps and the vertices missed by all three. They give nearly equal class sizes and few backward cross arcs. Moving vertices to balance the classes keeps the error below the distance bound, a contradiction.

## 4. Rounding and recursion in the far case

At a level with $m$ active vertices choose a smaller set $W$ of size between $\rho m/2$ and $2\rho m$, where $\rho=m^{-1/100000}$. Sampling preserves farness with a weaker parameter. The proof estimates counts of short tuples and uses concentration to control neighbourhoods. Reserve pairs for repairs and adjust the fractional weights for the rounding step.

Make pairs the vertices of a hypergraph and transitive triples its three-element edges. A matching now gives an integral packing. The formal version of Ehard, Glock and Joos, [Theorem 1.2](https://arxiv.org/abs/1907.09946v1), applied with uniformity three and parameter $1/2$, controls many weighted counts at once. For each uncovered available arc $v\to v'$ with both ends outside $W$, the repair step uses a third vertex unless the active out-degree of $v$ and the active in-degree of $v'$ are both below $\tau=n^{0.48}$. Charge any arcs left by this exception to the leave.

At each outside centre group the remaining available neighbours in $W$ by direction. If the corresponding neighbourhood in the active set has size below $\tau$, charge that side to the leave and set it aside. Two neighbours on the same side always make a transitive triple with the centre. Adjust parities by dropping individual neighbours and, when both sides are odd, choosing an admissible pair across them. Match within the sides while avoiding previously used pairs. A potential controls the spread of the pairs spent inside $W$, both in specified neighbourhoods and in large rectangles. These bounds allow the fractional argument to run again.

With auxiliary error $e$ the leave charged to a level is at most $m/2+20em+200\tau^2$, where $\tau=n^{0.48}$ uses the original order. A fixed number of shrinkages suffices to leave only $o(n)$ pairs in the last set. The later levels have total order $o(n)$ and $\tau^2=o(n)$. Taking $e$ small gives $u(T)\le (1/2+\varepsilon)n$ for any fixed positive $\varepsilon$ and all sufficiently large orders.

## 5. Preparing a nearly cyclic tournament

Choose $\eta=\min(\varepsilon,10^{-9})$ and use $\delta=\eta^3/2000$. In the close case separate an exceptional set $E$ of size $k$ from a core of size $N=n-k$. The partition lemma gives $k\le\eta^2N/900$, class sizes $a_i$ within $\eta^2N/400$ of $N/3$, and at most $3\eta N$ backward cross arcs per core vertex.

For the remaining core pairs track the excess $X$ of cross pairs over twice the internal pairs. Lean often counts both orders and tracks $2X$. Initially
$$X=N-\tfrac12\sum_{i<j}(a_i-a_j)^2.$$
For each exceptional vertex group core neighbours by class and direction, giving six cells. Match neighbours so that each chosen pair forms a transitive triple with the exceptional vertex. The six-cell bounds spend at least $N/3+100(k+1)$ cross pairs among at most $N/2$ core pairs per vertex. Consequently $X$ falls by at least $300(k+1)$ per vertex. At most $2k$ arcs between the two sets remain. Given a packing inside $E$ with leave $u_0$, budget $U=u_0+2k$ outside the core.

## 6. Completing the core

Set $R_2=\lceil3\max_i a_i/2\rceil+100$ and $R=\max(L_0-U,R_2)$. The excess estimates give $X\le R$. Cover remaining backward arcs with transversal triples using two ordinary cross arcs. Reversing one arc of a cyclic transversal makes it transitive. Each removal lowers $X$ by three. Pack internal transitive triples to raise $X$ by six at a time until its value $L$ lies between $R-5$ and $R$. The greedy choices keep used degrees small.

Choose exactly $L$ cross pairs to leave, with maximum degree four and the parities required to make the residual graph even at every vertex. Switches realize these constraints without reusing pairs. The residual cross count now equals twice the internal count. We need triangles with precisely two class labels. Every such triangle is transitive because the cross arcs are ordinary.

Apply Juan Pablo Traverso Gianini's [Theorem T](https://github.com/jtraverso/nash-williams-triangle-decompositions-release/blob/b92047a1932c21cdbaac11b090b9c858309ec0fb/preprints/PAPER_III/01_manuscript/PAPER_III_preprint_v1.0_en.md), checked in Lean as `TypedTriangle.Vortex.main_theorem_T` at physical-typed-absorption revision `9d36e80d75d81d9eabbfacd370dc4394b54e3d52`. The specialization uses three labels, $\alpha=1/32$, $C=4$ and $h=6$. Even degrees and the pair count give the required integer compatibility. Density supplies the common neighbours and hinges. A bounded right inverse with bound $52000/N$ corrects approximate weights to a diffuse fractional seed at tolerance $10^{-7}$. The resulting decomposition completes the packing. Bounding $U+R_2$ gives
$$u(T)\le\max\{L_0,u(T[E])+(1/2+\varepsilon)n\},\qquad k\le\varepsilon n.$$

## 7. Closing the lower bound

Take $\varepsilon=1/8$. Strong induction gives $u(T)\le n+c$ for a fixed constant covering the small orders. Indeed the recursive alternative costs at most $n/8+c+5n/8$, the other alternative costs at most $n$, and the far bound suffices directly. For large enough $n$, $3n/4+c\le n-1\le L_0$. This proves the desired lower bound. Section 2 supplies the matching witness at the same order, proving the large-order part of Yuster's Conjecture 1.1. The proof gives no explicit threshold.

## 8. Which tournaments attain equality?

This extension strengthens the close case outside balanced cyclic blow-ups. Replace $L_0-U$ by $L_0-3-U$. If $k>0$, the decrease from the exceptional vertices dominates $U+3$ with room to spare since $u_0\le\binom k2$. If $k=0$ and the sizes are unbalanced, the sum of squared differences is at least six. The excess is at most $n-3$, and its congruence to $L_0$ modulo three gives $X\le L_0-3$. With balanced sizes and a backward arc, pack one transversal through that arc before applying the core lemma. The third class has a vertex with both required ordinary arcs by the defect bounds. This lowers the excess by three and costs only two incident pairs per participating vertex. With no backward arc we already have a balanced cyclic blow-up.

For large $n$ the recursive term is at most $n-4$ and the far bound also suffices. Thus outside the claimed family we can pack at least $q+1$ triples. Conversely, in any balanced cyclic blow-up the number $I$ of ordered internal pairs of distinct vertices satisfies
$$3I=n(n-3)+\sum_{i<j}(a_i-a_j)^2\le n(n-3)+3.$$
Each packed triple consumes at least two such ordered pairs, disjoint across triples. Thus $2|P|\le I\le2q+1$, giving $|P|\le q$ regardless of the internal orientations. Section 7 gives attainment for large orders.
