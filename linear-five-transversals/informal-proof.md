# Critical edges and reversible exchanges

## 1. Reduction to critical families

Write $t=τ(H)$, the least number of vertices meeting every edge. The whole vertex set is a transversal, so the minimum exists. We first prove

$$3520t < 580n + 735m\qquad(m≥1).$$

Select a vertex of degree at least four, remove that vertex and all its incident edges, and retain every other vertex. The cost of adding the vertex to a transversal of the remainder is covered by $580+4·735=3520$. Induction gives strictness if edges remain. If all edges disappear, at least four vertices remain from a deleted edge, so the residual budget is strictly positive.

We may therefore assume maximum degree three. The one-edge case has $t=1$ and $n≥5$. Delete redundant edges while the minimum stays the same. Restricting the vertex set to the union of the edges preserves the minimum. If the family splits into two nonempty families on disjoint supports, combine their transversals and add their bounds. Thus a failure would give a connected system without isolates, with $m≥2$, in which deleting any edge lowers the minimum by exactly one. Call such a family critical. The drop is at most one because one vertex of the deleted edge always suffices to repair a cover.

## 2. A matching argument for criticality

We prove the five-uniform instance of [Stehlík's Corollaries 2 and 3](https://doi.org/10.46298/dmtcs.3397). A connected critical family has $2t≤m+1$. In case of equality, deleting any chosen edge leaves a partition into intersecting pairs.

Delete an edge $e$, then prune redundant edges to a critical family $F$ of cost $t-1$. Split $F$ into connected pieces on disjoint supports. Their costs add. Each piece $K$ can cover itself and any one outside neighbor at its own cost. Indeed, delete an edge of $K$ meeting that neighbor, cover the rest of $K$ and insert a common vertex.

Every nonempty collection of pieces has strictly more outside neighbors than pieces. To see this, induct on the collection size. A single piece has a neighbor by connectivity. For a larger collection, dropping a piece and using strictness gives the weak Hall inequality for the whole collection. Proper subcollections already satisfy it, so Hall's theorem matches the pieces to distinct neighbors. If equality held, they could absorb the whole boundary. The rest beyond that boundary has support disjoint from the pieces. Even after one boundary edge is deleted, covering the pieces and this rest costs at least the sum of their separate costs. This sum already covers the original family by absorption, contradicting criticality.

Forbid $e$ as a matching partner. Strict Hall still gives a matching of all pieces to distinct edges outside $F$ in the remaining family. By induction on edge count,

$$2(t-1)=\sum_K 2τ(K)≤\sum_K (|K|+1)≤m-1.$$

Equality makes every piece tight and uses every remaining outside edge. Pair each matched neighbor with a meeting edge of its piece, then apply induction within the piece after removing that meeting edge. The formal proof assigns incident vertices to the edges, with no singleton fibers. Tightness forces every fiber to have size two. This argument also handles an empty remainder.

## 3. The small odd orders

Let $S$ count degree-one vertices. In a putative violation we need

$$42t≤22m+2S.$$

This follows immediately if $2t≤m$, or if $2t=m+1$ and $m≥21$. For tight connected critical families of odd order $3≤m≤19$, prove by induction that

$$6n≥45+9m.$$

Equality at 17 or 19 will force $S≥2$. For 3 and 5, linearity gives $n≥5m-\binom m2$ by adding edges one at a time. From 7 onward, if the maximum degree is at most two, use $2n≥5m$ and integrality.

Otherwise remove all edges through a vertex of degree at least three and prune again to a critical family $F$. Its cost is $t-1$ by the one-vertex extension and criticality. At least three edges and at least one support vertex have disappeared.

Every nonempty subfamily $J$ separated from the rest of $F$ has $2τ(J)>|J|$. Choose a deleted edge meeting $J$ by connectivity and use the pairing from Section 2 after deleting that edge alone. The pair centers give an optimum for $F$, hence an optimum on $J$ after restriction. If $2τ(J)≤|J|$, these centers would use both slots of every corresponding pair inside $J$. By criticality of $J$, replace those centers with an optimum after deleting a meeting edge of $J$, plus the common vertex. This also covers the originally deleted edge at no extra cost, a contradiction.

Thus each connected piece of $F$ is tight. For a family with support size $v$, size $q$ and cost $u$, use the additive quantity $6v+12q-42u$. A single edge contributes zero. A larger connected piece contributes at least 24 by induction. If $u<q$, the total for $F$ is at least 24. Restoring the removed vertex and at least three edges, at cost one, preserves this lower bound. For the original tight family this means $6n≥45+9m$. Equality requires exactly three deleted edges and just one nonsingleton piece. Since $2u-q≥2$ in the remainder, a singleton piece exists as well. Its edge meets the three removed edges in at most three vertices, leaving at least two degree-one vertices.

If $u=q$, all retained edges are disjoint, so $n≥5(t-1)+1$. For $m≥9$ this suffices, strictly for $m≥17$. At $m=7$ the three retained edges occupy 15 vertices. Adding two missing edges contributes at least two and then one new vertex, giving 18.

For $m≤15$ the bound on $6n$ contradicts a violation. At 17 and 19 a strict improvement raises $6n$ by at least six, again enough. Equality gives $m+2S≥21$, as required.

## 4. Reversing one choice

Fix a minimum transversal $T$. An edge has multiplicity $j=|e∩T|$. Every selected vertex has a private edge, meaning one for which it is the only hit. Call it light when it has exactly one, say $A$. It may move to any of the four other vertices of $A$. The resulting set is again minimum, and the arrival is light with private edge $A$. The move reverses.

For each outside vertex $y$, let $h(y)$ count the light owners whose private edge contains it. For an edge $e$ let $r$ count its light vertices, let $l=1$ if $j=r=1$ and zero otherwise, and put

$$a(e)=\sum_{y∈e\setminus T}(h(y)-l).$$

This counts distinct light owners outside $e$ that can move into $e$. Each contributes only once by linearity. If two light owners have private edges meeting at $y$, some edge must have just those two selected vertices, since otherwise $y$ replaces both. This double is unique. Mark such a double. At a light vertex the number of incident marked doubles equals $a$ on its private edge.

After a move $x→y$, another light owner arriving at $y$ could instead move to $x$ in the new system. Its private edge becomes the double it shared with $x$, and its former private edge gains $y$. The reverse inclusion follows by reversing the move. Thus the old $h(y)$ equals the new $h(x)$. The profile at the arrival is obtained from the outside profile by keeping one multiplicity one and increasing all others by one. Indeed, no other edge contains both endpoints.

## 5. Two simultaneous replacements

For a marked double with endpoints $u,v$, write $w$ for the common point of their private edges. If another light owner can move to a point $z$ of this double, it must share a double with $u$ or $v$. Otherwise $w,z$ replace three selected vertices. Distinct such owners require distinct additional doubles. Thus, writing $b_x$ for the number of doubles at $x$,

$$a(e)+2≤b_u+b_v.$$

Now let $w$ own exactly two private edges $A,B$, ordered so $a=a(A)≤b=a(B)$. There is at most one light neighbor sharing a double with $w$. Let $R$ count these neighbors. Remove them from the two sets of owners counted by $a,b$, obtaining $P,Q$, and put $c=|P∩Q|$. Each private edge has four outside vertices and each contributes at most two, so $a,b≤8$.

For distinct $x∈P,y∈Q$, replacing $w,x,y$ by the two points where their private edges meet $A,B$ would save one. This forces either a double on $x,y$ or an edge with selected set exactly $w,x,y$. For fixed $x$, each such $y$ needs a different nonprivate incidence at $x$, so $|Q\setminus\{x\}|≤2$. Hence $c≤\min(3,a)$. If $a>R$ then $b≤3+R$, and equality forces $P⊆Q$, giving $a≤c+R$.

Sum over all minima. Each marked double has three outside choices $x$ on it. Replace its endpoints by $w,x$. The private edges of the endpoints become the two private edges of $w$ and the double becomes the private edge of $x$. Linearity ensures that every other edge through either arrival retains an old hit. In particular $w,x$ share no double. The new $x$ is counted by $c$ at $w$. Conversely its private edge intersects the two private edges of $w$ in distinct points. Reinstalling these points recovers the marked double and the outside choice. The unordered pair is unique in both directions. Thus the sum of $c$ is three times the total number of marked doubles.

## 6. Swaps fixing a vertex

Fix a vertex whose membership in $T$ is unchanged by a swap. At most one incident edge loses a hit and at most one gains a hit. Record their initial multiplicities as $i,k$, using zero for absence. The inverse has downward index $k+1$ and upward index $i-1$ for present changes, with absent changes still absent in the opposite position.

At an incidence of multiplicity $j$, the number $N$ of possible departing owners is $r$ less the distinguished vertex's light indicator for a selected vertex. For an outside vertex it is $r$ if $j>1$ and zero otherwise. Each gives four moves. A private edge keeps its multiplicity when its owner moves. The number of increases is $a$ for a selected vertex and $a+l-h$ for an outside vertex because arrivals at that vertex are forbidden. For a simultaneous decrease here and increase at another specified incidence, each departing owner has at most one possible destination by linearity. Its private edge cannot equal that second edge, since the two incidences would then share both the departing owner and the fixed vertex.

## 7. Integer inequalities and cancellation

The finite part uses the integers in [Prices.lean](HY/Prices.lean) and the expressions in [Local.lean](HY/Local.lean). Here is how to check the calculation and why its domain suffices.

* A profile has one digit per multiplicity $j=1,…,5$, with weight $4^{j-1}$. At most three incident edges contribute, so no digit overflows. Starting at zero, the kernel checks closure under adding one incidence while the degree is below three, and checks the digit and degree changes. Induction in [Profile.lean](HY/Profile.lean) therefore identifies each digit with an actual incidence count.
* A selected profile has a private incidence. An outside profile has no multiplicity five and $h$ cannot exceed its multiplicity-one digit. On an edge, $0≤r≤j$ and $a≤(5-j)(3-l)$. At a specified outside incidence, $h-l≤a≤h-l+(4-j)(3-l)$ by splitting off its contribution. At a light private incidence $a$ is bounded by the double count. Sections 4–6 give the extra restrictions for marked edges, two-private owners and profile changes.
* [Checked.lean](HY/Checked.lean) evaluates seven families of inequalities by kernel reduction. With $L=10^{11}$ and $P=659812916119$, the edge charge plus $22P$ is strictly below $735L$. The selected and outside charges are at least $2940L$ and $-580L$. The incidence charges are nonnegative, including the marked correction when applicable. The two-private expression is nonnegative. For a swap fixing a vertex, the paired-move check gives nonnegative combined charge for the move and its inverse when at least one incident multiplicity changes. Equal nonzero indices require two incidences of that multiplicity. If neither changes, `move_zero` in [StationaryMove.lean](HY/StationaryMove.lean) gives zero charge in both directions. The lemma `rev_nonneg` combines the cases. No correctness assumption about the source of the weights is needed.

Add each vertex charge to its incidence charges. The per-profile terms cancel by digit counts. The remaining terms, as written in [Final.lean](HY/Final.lean), give the following inequality at each vertex. Let $I$ indicate selection, $D$ indicate degree one, and sum over incident edges.

$$L(3520I-580)≤P(42I-2D)+\mathrm{flow}-\mathrm{pairTerm}
 +\sum_e(\mathrm{color}-\mathrm{fee}+\mathrm{exchangeTerm}).$$

Here color distributes the edge charge by outside, selected nonlight and light incidences, with the $h-l$ contributions adding to $a$. Flow is the difference of incoming and outgoing swap weights. It sums to zero by Section 4. The fee counts the changes of Section 6 with their signed single-change weights and nonnegative joint weights. Summing fees dominates the actual move charges by the joint bound. Pairing inverse moves shows that the sum of fees is nonnegative.

For a marked double, the two third-owner terms together are a nonnegative weight times $2a-2(b_u+b_v-2)≤0$. The rest of its exchange term is $-6$ times the exchange weight. At a two-private owner the pair term is at least $-2c$ times that weight. Section 5 therefore makes total exchange at most total pair term.

For each minimum, the critical contribution is at most $22mP$ by Section 3. The edge inequalities cancel this allowance and leave strictly less than $735mL$ because there is an edge. Summing over the nonempty family of minima and using the three cancellations proves $L(3520t-580n)<735mL$. This contradicts the putative violation.

## 8. The conjectured coefficients

At maximum degree four, $5m≤4n$, so $580n+735m≤720n+560m$. Divide the strict inequality by 80. For larger degrees select a vertex of degree at least five and use $9+5·7=44$ as in Section 1. This proves $44t<9n+7m$ whenever an edge exists. For $m=0$ the minimum is zero, giving the weak inequality with equality exactly when $n=0$.
