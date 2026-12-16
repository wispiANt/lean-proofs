# The size threshold for orientations of diameter three

**Setting** [1, p. 1–2]. Graphs are simple. A graph is *bridgeless* if it is connected and has no bridge. An *orientation* gives each edge exactly one direction; its *diameter* is the maximum distance over ordered vertex pairs, following the arcs. For $2\le d\le n-2$, $m(n,d)$ is the minimum $m$ such that every bridgeless graph of order $n$ and size at least $m$ has an orientation of diameter at most $d$.

**Conjecture 4** of S. Boriboon and T. Kittipassorn [1, p. 2]: *For $2\le d\le n-2$, we have $m(n,d)=\binom{n-d}{2}+n+2$.*

**Problem 7** [1, p. 10]: *For $n\ge5$ and $3\le d\le4$, construct a graph of order $n$ and size $\binom{n-d}{2}+n+1$ without an orientation of diameter at most $d$.*

**Problem 8** [1, p. 10]: *For $3\le d\le n-3$, prove that every bridgeless graph of order $n$ and size at least $\binom{n-d}{2}+n+2$ has an orientation of diameter at most $d$.*

**Theorem.**

- **(A) Threshold.** For every $n\ge 10000$, $m(n,3)=\binom{n-2}{2}+4=\binom{n-3}{2}+n+1$.
- **(B) Lower bound.** For every $n\ge5$ there is a bridgeless graph of order $n$ and size $\binom{n-2}{2}+3$ with no orientation of diameter at most three.

The two forms in (A) agree since $\binom{n-2}{2}=\binom{n-3}{2}+n-3$. Section 11 states what (A) and (B) say about Conjecture 4 and Problems 7 and 8.

**Lean.** The statements are `diameter_three` and `sharpness` (`Challenge.lean`, `Solution.lean`), in the namespace `BK`; module names below refer to `BK/`. (A) is `diameter_three` in `BK.lean`, from `threshold_of_range` and `cutoff` (`Cutoff`); its upper half is `sufficient` (`Upper`) and its lower half is `sharpness` (`Lower`), which is (B).

## 1. Encoding and the edge budget (Base)

Vertices are $\mathrm{Fin}\,n$. A graph (`Graph n`) is a symmetric loopless relation; `size G` is half the degree sum. `Sturdy G` says: for every set $P$ with $P\ne\emptyset$ and $P\ne V$, and every ordered pair $(c,d)$, some edge $ij$ with $i\in P$, $j\notin P$ has $(i,j)\ne(c,d)$. Equivalently every nontrivial cut has at least two crossing edges, which for $n\ge2$ is "connected and no bridge". `Orients G D` says that $D$ has exactly one of $ab$, $ba$ for each edge $ab$ and no other arcs. `Three D a b` is a walk of at most three arcs from $a$ to $b$ (length zero if $a=b$; `Two` is length at most two), and `Wins G` says some orientation has `Three` for all ordered pairs. `SizeForces n m` says every sturdy graph of order $n$ and size at least $m$ wins. Since it is monotone in $m$, the least natural number $m$ with `SizeForces n m` is $m(n,3)$; `diameter_three` states that this least element is $\binom{n-2}{2}+4$.

For a vertex set $S$, `miss G S u` is the set of non-neighbours of $u$ in $S\setminus\{u\}$ and `cost G S` is the sum of their sizes, twice the number of missing edges inside $S$.

- `threshold`: for $n\ge3$, $\mathrm{size}\ge\binom{n-2}{2}+4$ if and only if $\mathrm{cost}+14\le4n$, that is, at most $2n-7$ missing edges (`formula`, `total`).
- `minTwo`: a sturdy graph with $n\ge2$ has minimum degree at least two (apply sturdiness to the cut $\{a\}$ twice).
- `del`, `one`, `two`, `loss`: deleting $u\in S$ lowers the cost by $2|\mathrm{miss}(u)|$; hence $2|\mathrm{miss}(u)|\le\mathrm{cost}$ and, for distinct $u,v\in S$, $2(|\mathrm{miss}(u)|+|\mathrm{miss}(v)|)\le\mathrm{cost}+2$.

## 2. The lower bound (Lower)

Let $n\ge5$ and pick distinct vertices $x,y,a,b,z$. The graph `ear x y a b` is the clique on $V\setminus\{x,y\}$ plus the path $a-x-y-b$.

- *Size* (`earSize`): $\binom{n-2}{2}+3$.
- *Bridgeless* (`stubborn`): every edge lies on a cycle (triangles inside the clique, which has at least three vertices, and the cycle $a\,x\,y\,b\,a$), and the graph is connected, so a cut crossed by only one edge is impossible.
- *No orientation of diameter three* (`obstruction`, `forced`). Reversing all arcs preserves diameter (`backwards`), so assume $x\to y$. The only other neighbour of $x$ is $a$ and of $y$ is $b$. To get from $y$ back to $x$, $y$ needs an exit and $x$ an entrance: $y\to b$ and $a\to x$. Then $x\to y$ is the only exit of $x$ and $x\to y$ the only entrance of $y$, so the only walk of length at most three from $y$ to $x$ is $y\to b\to a\to x$, forcing $b\to a$. Now let $a\to u$. If $u\ne x$, then $u$ is a clique vertex distinct from $a$, so a walk of length at most three from $u$ to $y$ must be $u\to a\to x\to y$; this contradicts $a\to u$. Thus $x$ is the only exit of $a$, and from $a$ the walks of length at most three reach only $a,x,y,b$. The clique vertex $z$ is not among them.

`sharpness` instantiates this with the labels $0,\dots,4$. At $n=7$ this graph is a lower-bound witness for $m(7,3)\ge14$; see section 12.

## 3. Orienting free edges by counting (Counting, Paths)

A *coin assignment* $f$ is a Boolean on ordered pairs; only the value at the sorted pair (`key`) matters, and `toss f a b` says the edge $ab$ points from $a$ to $b$ (`flip`: exactly one of the two holds). Throughout, a prescription $R$ is an asymmetric relation on vertex pairs and applies only to existing edges. Thus `orient G R f` keeps the prescribed arcs and orients every other edge by the coin; `oriented` shows it is an orientation.

A *trial* fixes at most three coin values (a path of length at most three). `stepCount`: in any family $A$ of assignments closed under setting the trial's coins, at most $7/8$ of $A$ fails the trial (overwrite the three coins and record their old values: an injection of $A$ into eight copies of the successes). A *supply* (`Supply t a b P`) means: whatever set $S$ of at most $2t-2$ vertices avoiding $a,b$ has been used, there is a trial for $P$ such that each coin touches a vertex of a common set $T$ of at most two vertices outside $S\cup\{a,b\}$ and touches no vertex of $S$, and success implies $P$. `countBad`: choosing $t$ trials greedily, each avoiding the internal vertices of the earlier ones, the assignments failing all of them number at most $(7/8)^t$ of all assignments. `simultaneous`: under `RangeOK n t`, which includes $n^2\cdot7^t<8^t$, if every ordered pair $(a,b)$ either always holds or has a supply, a union bound over the $n^2$ ordered pairs gives one assignment meeting every demand. This is counting of Boolean assignments; no measure theory is used.

`trial3` turns a path $a\to c\to d\to b$ (with $c=d$ allowed, a two-step path) with $c,d$ outside $S$ into a trial. `extend`: if for each demanded pair of distinct vertices $(a,b)$ and each $S$ with $|S|+2\le 2t$ there is a common neighbour $c\notin S$ with neither $c\to a$ nor $b\to c$ prescribed, there is an orientation keeping the prescribed arcs with `Two` for every demanded pair.

The interface `RangeOK n t` asks $n\ge5000$, $64t\le n+63$ and $n^2\cdot7^t<8^t$.

## 4. The dense case (Density, `dense`)

Assume $\mathrm{cost}+14\le4n$ and every degree is at least $n/16$. Fix $a\ne b$ and a used set $S$. Let $A=N(a)\setminus(S\cup\{b\})$ and $B=N(b)\setminus(S\cup\{a\})$; since $|S|\le2t\le n/32+2$, both have at least $n/33$ vertices. If no edge joins $A$ and $B$, every vertex of $A$ misses at least $|B|-1$ vertices, so $\mathrm{cost}\ge|A|(|B|-1)\ge(n/33)\cdot140>4n$ for $n\ge5000$, a contradiction. An edge $cd$ with $c\in A$, $d\in B$ gives the trial $a\to c\to d\to b$. With no prescribed arcs, `simultaneous` gives an orientation with `Three` for every pair.

## 5. Common neighbours (Density)

`comBound`: for $a\ne b$ in $H$, the number of common neighbours in $H$ is at least $|H|-|\mathrm{miss}(a)|-|\mathrm{miss}(b)|-2$, and two more if $ab$ is not an edge. A pair is *good* (`Good G H a b`) if $a=b$ or it has at least $n/16$ common neighbours in $H$. `core`: if the prescribed arcs inside $H$ lie on a set $B$ of at most four vertices, there is an orientation keeping them with `Two` for every good pair in $H$ (by `extend`, choosing the common neighbour outside $S\cup B$).

## 6. The case split (Upper, `sufficient`)

Let $G$ have minimum degree at least two and $\mathrm{cost}+14\le4n$. If all degrees are at least $n/16$, use section 4. Otherwise pick $x$ with $16\deg x<n$ and let $H=V\setminus\{x\}$; then $\mathrm{cost}(H)+10\le2|H|+2\deg x$. If every other vertex has degree at least $n/5$, use section 7. Otherwise pick $y\ne x$ with $5\deg y<n$ and use section 8. No sorting of degrees is needed.

## 7. One low-degree vertex (One, `oneLow`)

Here $16\deg x<n$ and every vertex of $H$ has degree at least $n/5-1$ in $H$.

*At most one bad pair* (`uniqueBad`). Since $8\,\mathrm{cost}(H)\le17n$, if $(a,b)$ is not good then every pair $(u,v)$ in $H$ with $u\notin\{a,b\}$ is good: by `comBound` a bad pair needs many missing edges at its ends, and after paying for them (deleting $a$ and $b$) no third vertex can carry enough missing edges. So the bad pairs are at most $(a,b)$ and $(b,a)$ (the step `classify` inside `oneLow`); if there are none, take any distinct $a,b\in H$.

*Degree two at $x$.* Then $\mathrm{cost}(H)+6\le2|H|$, and `cyclePair` gives: if $ab$ is an edge, a common neighbour $c$ and the cyclic triangle $a\to b\to c\to a$; otherwise two common neighbours $c,d$ (the missing edge $ab$ already uses one unit of the budget) and the cyclic four-cycle $a\to c\to b\to d\to a$. Either way `Two` holds from $a$ to $b$ and back. Let $i,o$ be the neighbours of $x$; `restore` adds $i\to x$ and $x\to o$ to the prescription and applies `core`. Then every pair in $H$ has `Two`, $x$ reaches $H$ via $o$ in at most three steps, and $H$ reaches $x$ via $i$.

*Degree at least three at $x$.* Pick $i\in N(x)\setminus\{a,b\}$ and two further neighbours $o,p$ of $x$; working inside $H$, pick $c\in N(a)\setminus\{a,b\}$ and $d\in N(b)\setminus\{a,b,c\}$ (possible by the degree bound). Prescribe $i\to x$, $x\to u$ for every other neighbour $u$ of $x$, $a\to c$ and $b\to d$, and apply `restore`. Routes: $u\to\dots\to i\to x$, since $(u,i)$ is good ($i\notin\{a,b\}$); $x\to o$ or $x\to p$ and then two steps, since $(o,v)$ and $(p,v)$ cannot both be bad; $a\to c$ then two steps to $b$, and $b\to d$ then two steps to $a$; every other pair is good.

## 8. Two low-degree vertices (Pair, `reducePair`, `pairLow`)

Here $16\deg x<n$ and $5\deg y<n$. Let $H=V\setminus\{x,y\}$, $X=N(x)\cap H$, $Y=N(y)\cap H$, $k=|X|$, $l=|Y|$. Subtracting the missing edges at $x$ and $y$ from the budget gives $\mathrm{cost}(H)+6\le2(k+l)$ if $xy$ is an edge and $\mathrm{cost}(H)+8\le2(k+l)$ otherwise; minimum degree two gives $k,l\ge2$ when $xy$ is not an edge and $k,l\ge1$ when it is. In particular $5\,\mathrm{cost}(H)\le4n$, so by `comBound` and `two` every pair in $H$ is good.

If $xy$ is an edge and either $k=1$ or $l=1$, go to section 9 (with the names of $x,y$ swapped if needed). Otherwise $k,l\ge2$.

*Links* (`link`, `links`). Call $(c,d)$ with $c\in X$, $d\in Y$ a *link* if $c=d$ or $cd$ is an edge. If there is none, $\mathrm{cost}(H)\ge2kl$ (`crossCost`), but $\mathrm{cost}(H)+4\le2(k+l)$ forces $\mathrm{cost}(H)<2kl$ (`productBound`). So there is a link $(c,d)$. If $xy$ is not an edge, delete $c$ from $X$ and $d$ from $Y$: the budget $\mathrm{cost}(H)+8\le2(k+l)$ still gives $\mathrm{cost}(H)<2(k-1)(l-1)$, so a second link $(a,b)$ with $a\ne c$, $b\ne d$ exists. If $xy$ is an edge, take any $a\in X\setminus\{c\}$, $b\in Y\setminus\{d\}$.

Prescribe $x\to a$, $b\to y$, $c\to x$, $y\to d$, $x\to y$ (if an edge), $a\to b$ and $d\to c$ (if distinct), and apply `core` with the prescribed vertices $\{a,b,c,d\}$. Then $x$ reaches $y$ directly or by $x\to a\,(\to b)\to y$; $y$ reaches $x$ by $y\to d\,(\to c)\to x$; $x$ reaches $H$ via $a$, $y$ via $d$, and $H$ reaches $x$ via $c$ and $y$ via $b$, each followed or preceded by two steps inside $H$ (`routed`, `joinPath`).

## 9. The singleton case (Split, Singleton, `singletonLow`)

Now $xy$ is an edge, $y$ has a single neighbour $b$ in $H$, $5k<n$ with $X=N(x)\cap H$, $k=|X|$, and $\mathrm{cost}(H)+4\le2k$: at most $k-2$ missing edges inside $H$.

*Two dominating classes* (`splitExists`, `splitAt`). Call $I\subseteq H$ *dominating* if every vertex of $H$ outside $I$ has a neighbour in $I$. We split $X$ into nonempty dominating classes $I$ and $O$.

1. If some $a\in X$ misses nothing in $H$, take $I=\{a\}$ and $O=X\setminus\{a\}$: every vertex misses at most $k-2<|O|$ vertices.
2. Otherwise every vertex of $X$ misses something, and at least four vertices of $X$ miss exactly one (`leaves`); so $k\ge4$. Take such an $a$ with sole missing partner $p$. Among $X\setminus\{p\}$, more than $|\mathrm{miss}(p)|$ vertices miss exactly one vertex, so one of them, $c$, is adjacent to $p$; $c\ne a$. Set $I=\{a,c\}$ and $O=X\setminus I$. Every vertex outside $I$ other than $p$ sees $a$, and $p$ sees $c$. Each of $a,c$ misses one vertex and $|O|\ge2$; every other vertex misses at most $k-3<|O|$ vertices of $H\setminus\{a\}$, since $a$ already uses one missing edge.

Swap the classes if necessary so that $b\notin I$.

*A universal helper* (`universal`). At most $2k-4$ vertices of $H$ meet a missing edge inside $H$, so for any set $S$ with $3k+|S|<|H|$ there is $w\in H\setminus(X\cup S)$ adjacent to every other vertex of $H$. Take such a $w\ne b$.

*Prescription.* $i\to x$ for $i\in I$; $x\to o$ for $o\in O$; $x\to y\to b$; and inside $H$, for $u\notin I$: $u\to i$ for every $i\in I$; for $u\in O$, $u\to v$ for every $v\notin O$, $v\ne b$, except $u\to w$ only when $u$ is adjacent to $b$; $b\to w$; $b\to o$ for $o\in O$, $o\ne b$; and $w\to o$ for every $o\in O$, $o\ne b$, not adjacent to $b$. This is antisymmetric.

*Fast pairs.* Equal endpoints need zero steps. For distinct $u\in H\setminus I$ and $v\in H\setminus O$, `extend` ensures reachability in at most two steps using trials on paths $u\to c\to v$ through universal vertices $c$ outside $X\cup\{b,w,u,v\}\cup S$; such $c$ exist since $5k<n$ and $|S|+2\le 2t\le(n+63)/32$ give $3k+|S|+4<|H|$, and no prescribed arc at $c$ points the wrong way.

*Routes* (`singleRoutes`). From $x$: to $O$ directly, to $b$ via $y$, to any other $v$ via an $O$-neighbour of $v$ (for $v=w$: via $b$ if $b\in O$, else via an $O$-neighbour of $b$, which points to $w$). From $y$: $y\to b$, then $b$ reaches $x$ via $I$, reaches each other vertex of $O$ directly or via $w$, and reaches the rest by a fast pair. From $I$, go via $x$. From $u\in H\setminus I$: to $x$ via $I$, to $y$ and $O$ via $I$ and $x$, and to $H\setminus O$ by a fast pair. Every ordered pair is joined by a walk of length at most three.

## 10. The cutoff and assembly (Cutoff, BK.lean)

`decay`: $(64t)^2\cdot7^t<8^t$ for $t\ge157$, by a kernel-checked computation at $t=157$ and induction using $7\,(64(t+1))^2\le8\,(64t)^2$. `cutoff`: for $n\ge10000$, $t=\lceil n/64\rceil\ge157$ satisfies `RangeOK n t`. `threshold_of_range` combines `sufficient` (with `minTwo`) for the upper half and `sharpness` for the lower half. The graph estimates use only $n\ge5000$; the cutoff $10000$ comes from the exponential estimate and is sufficient, not optimal.

## 11. What this says about the paper

- **Conjecture 4 fails at $d=3$ for every $n\ge10000$:** $m(n,3)=\binom{n-3}{2}+n+1$, one less than $\binom{n-3}{2}+n+2$.
- **Problem 8 holds at $d=3$ for every $n\ge10000$**, with one edge to spare.
- **Problem 7 at $d=3$:** for $n\ge10000$ there is no *bridgeless* graph of order $n$ and size $\binom{n-3}{2}+n+1$ without an orientation of diameter at most three. Problem 7's wording says "a graph", without "bridgeless"; read literally it is easy (a graph with a vertex of degree one has no orientation of finite diameter, and such graphs of these sizes exist for $n\ge5$), so only the bridgeless reading is claimed.
- **Lower bound for all $n\ge5$:** $m(n,3)\ge\binom{n-2}{2}+4$. This is not the conjectured value; at $n=5$ the paper's Theorems 2 and 3 give $m(5,3)=8>7$, so the formula of (A) does not hold for every $n$.
- Not proved: the exact value for $5\le n<10000$, and anything for $d=4$ or larger $d\le n-3$.

The definitions match the paper's: labelled vertices on $\mathrm{Fin}\,n$ (all notions are invariant under relabelling), `Sturdy` for bridgeless, one direction per edge, diameter of the orientation at most three, and quantification over every size at least $m$. The paper's $m(n,d)$ may be $-\infty$ for $d\ge n-1$; for $d=3\le n-2$ it is a natural number.

## 12. Relation to earlier work

Conjecture 4 was already refuted at $n=7$ by derekblair/math-proofs [5] (PR #58, merged 26 November 2026, repository license Apache-2.0 added 29 November 2026): a computer-assisted Lean proof of $m(7,3)=14$ and $m(7,4)=11$ (predicted $15$ and $12$). Since $14=\binom{5}{2}+4$, it matches the formula in (A) outside its proved range, at $n=7$, and (B) extends the numerical lower bound to every $n\ge5$ with a different witness at $n=7$. Later reports, dated 29 November 2026, also gave a Lean proof of $m(7,3)\le14$, stated $m(7,3)=14$ and reported exhaustive-search values $m(7,4)=11$, $m(8,3)=19$ and $m(8,4)=15$ (the order-eight values are computational reports not checked here; $m(8,3)=19=\binom62+4$ matches the formula in (A)); a review dated 1 December 2026 independently confirmed $m(7,3)=14$ by computer. None of these gives a general family or a result for large $n$. A statement-only formalization of the negated conjecture and both seven-vertex equalities, with links to PR #58, was proposed to google-deepmind/formal-conjectures (PR #8302) and closed unmerged. The general question of $m(n,d)$ is due to Cochran, Czabarka, Dankelmann and Székely [2], who proved for $n\ge5$ that $m(n,2)=\binom n2-n+5$, as conjectured by Koh and Tay [3]; for $n\ge5$ this already gives the weaker bound $m(n,3)\le\binom n2-n+5$. Robbins [4] proved that a connected graph has an orientation of finite diameter exactly when it is bridgeless.

An AI literature and prior-work search (arXiv, Crossref, OpenAlex and OpenCitations citations of [1], Semantic Scholar where reachable, DataCite, zbMATH, MathOverflow, GitHub, formal-conjectures, openai/math and the Palomar registry, December 2026) found no earlier proof of the formula (A) for all large $n$ or of the lower-bound family (B). GitHub search was rate-limited partway, so the search was not exhaustive. This is not a claim of priority. The proof of (A) is original to this package. The cited papers provide background.

## References

1. S. Boriboon and T. Kittipassorn, *A Size Condition for Small Diameter Orientable Graphs*, arXiv:2508.17569v1 (2025), <https://arxiv.org/pdf/2508.17569v1>; definition of $m(n,d)$ and Conjecture 4 on p. 2, Problems 7 and 8 on p. 10.
2. G. Cochran, É. Czabarka, P. Dankelmann and L. Székely, *A Size Condition for Diameter Two Orientable Graphs*, Graphs Combin. 37 (2021) 527–544, doi:10.1007/s00373-020-02261-x.
3. K. M. Koh and E. G. Tay, *Optimal Orientations of Graphs and Digraphs: A Survey*, Graphs Combin. 18 (2002) 745–756, doi:10.1007/s003730200060.
4. H. E. Robbins, *A Theorem on Graphs, with an Application to a Problem of Traffic Control*, Amer. Math. Monthly 46 (1939) 281–283, doi:10.2307/2303897.
5. derekblair/math-proofs, research/graph-conjecture-results-2026-11-25 (Boriboon–Kittipassorn Conjecture 4 bundle), <https://github.com/derekblair/math-proofs/pull/58>.
