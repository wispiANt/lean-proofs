# Rainbow connection number at most 2 above half the order plus a constant

**Setting** [1]. Graphs are finite and simple. An edge-coloured graph is *rainbow connected* if any two vertices are joined by a path using no colour twice, and $\operatorname{rc}(G)$ is the least number of colours making $G$ rainbow connected ($\infty$ for disconnected $G$). For nonempty $G$, by [1, Remark 1.2], $\operatorname{rc}(G)\le2$ if and only if the edges of $G$ have a red/blue colouring in which every pair of nonadjacent vertices is joined by a path of exactly two edges of different colours: an edge is a rainbow path, and a rainbow path in two colours has at most two edges.

**Conjecture 6.1** of J. Barát, S. Boyadzhiyska and A. Freschi [1, p. 11]: *There exists a universal constant $C>0$ such that, if $G$ is a graph with $\delta(G)\ge v(G)/2+C$, then $\operatorname{rc}(G)\le2$.*

**Theorem.** Let $G$ be a graph on $n$ vertices.

- **(A) Ore-type bound.** If $d(x)+d(y)\ge n+1024$ for all distinct nonadjacent $x,y$, then $G$ has a red/blue edge colouring in which every pair of distinct nonadjacent vertices has a common neighbour $w$ with $xw$ and $yw$ of different colours.
- **(B) Minimum degree.** The same holds if $\delta(G)\ge n/2+512$.
- **(C) Conjecture 6.1** holds with $C=512$.

(B) follows from (A), since $\delta(G)\ge n/2+512$ gives every pair degree sum at least $n+1024$ (`of_min_degree`), and (C) is (B) with Remark 1.2. The constant 512 is chosen for convenience; the best constant remains open (Section 8).

**Lean.** The statements are `ore_surplus_1024`, `minimum_degree_surplus_512` and `conjecture_6_1` (`Challenge.lean`, `Solution.lean`); the property of (A) is `TwoRainbow G`. All Lean names below are in the namespace `Rainbow`; module names refer to `Rainbow/`. Pairs of vertices are ordered, so every unordered nonedge is counted twice; all counts below are of ordered pairs.

**Notation.** Write $N(x)$ for the neighbourhood of $x$ and $k(x,y)=|N(x)\cap N(y)|$ for the number of common neighbours, the *witnesses* of $(x,y)$ (`witnesses`); a witness $w$ gives the path $xwy$. A *nonedge* is an ordered pair of distinct nonadjacent vertices (`missing`). Assume (A)'s hypothesis (`Ore G 1024`) and $V\neq\emptyset$ (for empty $V$ there is nothing to prove).

## 1. Codegree and the union bound (Graph, Coins)

**Lemma 1.1** (`codegree`). Every nonedge has $k(x,y)\ge1024$.

*Proof.* $|N(x)\cup N(y)|\le n$, so $k(x,y)=d(x)+d(y)-|N(x)\cup N(y)|\ge1024$. $\square$

Give each unordered pair $e$ a probability $p(e)\in[0,1]$ and colour $e$ independently, with value `true` with probability $p(e)$ (`wt`, `avg`; all weights are rational). For a nonedge $z=(x,y)$ let $\mathrm{fail}(z)$ be the event that $xw$ and $yw$ have the same colour for every witness $w$.

**Lemma 1.2** (`avg_pair`, `avg_pairs`, `pair_loss`). $\Pr[\mathrm{fail}(z)]=\prod_{w}\bigl(p(xw)p(yw)+(1-p(xw))(1-p(yw))\bigr)$, the product over the witnesses of $z$ (`loss`).

*Proof.* The $2k(x,y)$ pairs $xw,yw$ are distinct, since $x\ne y$ and $G$ has no loops, so the colour-collision events are independent. `avg_mul` factors one coordinate at a time. $\square$

**Lemma 1.3** (`by_loss`). If $\sum_z\Pr[\mathrm{fail}(z)]<1$ over all nonedges, then `TwoRainbow G`.

*Proof.* The expected number of failing nonedges is below 1, so some colouring has none. $\square$

## 2. Scales (Scale)

Let $t_i=2^{2^i}$, $K_i=t_i^{10}=2^{m_i}$ with $m_i=10\cdot2^i$, and $\mathrm{rate}_i=t_i^{-3}=K_i^{-3/10}$ (`t`, `K`, `m`, `rate`). So $K_0=1024$, $K_{i+1}=K_i^2$, $K_{i+3}=K_i^8$, $2K_i\le K_{i+1}$ and $i<K_i$ (`K_succ`, `K_three`, `K_grow`, `K_large`); the rates lie in $[0,1/2]$ and decrease (`rate_bounds`, `rate_anti`).

**Lemma 2.1.**
1. (`defect_estimate`) $(1-\mathrm{rate}_i)^{K_i}\le K_i^{-12}$.
2. (`cross_estimate`) $(2\,\mathrm{rate}_i)^{512}\le K_i^{-102}$.
3. (`budget`) $\sum_{i\in S}8/K_i<1/2$ for every finite set $S$ of scales.

*Proof.* (1) With $u=t_i^3$, $(1-1/u)^u\le1/2$ by Bernoulli's inequality (`bern`, `half`), and $K_i=u\cdot t_i^7$ with $t_i^7\ge120\cdot2^i=12m_i$ (`exponent`), so the left side is at most $2^{-12m_i}=K_i^{-12}$. (2) $2\,\mathrm{rate}_i\le t_i^{-2}$ and $t_i^{-1024}\le K_i^{-102}$. (3) $K_{i+1}\ge2K_i$, so the sum telescopes below $16/K_0$. $\square$

## 3. Signed rows (Metric, Packing)

Let $X=V\times\{0,1\}$ (`X V`). The *row* of $u=(x,b)$ is the vector $z\mapsto[xz\in E(G)]\oplus b$ (`row`): $(x,0)$ carries the neighbourhood of $x$ and $(x,1)$ its complement. Let $d(u,v)$ be the Hamming distance of rows (`d`); it is a pseudometric (`d_comm`, `tri`), and the sign change $\bar u$ (`neg`) is an isometry (`d_neg`) with $f(\bar u)$ to be read as the opposite label.

At scale $i$, call $y$ *near* $x$ if $(x,y)$ is a nonedge with $k(x,y)\le K_i^2$ (`near G i x`, symmetric by `near_symm`). These pairs form the graph $F_{K_i}$ of nonedges with few common neighbours.

**Lemma 3.1** (`close`). If $y$ is near $x$ at scale $i$, then $d((x,0),(y,1))\le2K_i^2$.

*Proof.* The two rows differ exactly at vertices adjacent to both $x,y$ or to neither, at most $k+n-|N(x)\cup N(y)|=n-d(x)-d(y)+2k\le2k$ of them. $\square$

**Lemma 3.2** (`pack`, `packed`). For each $D$ there is $C\subseteq V$ with $|C|D\le n$ such that every $x$ with more than $D$ near vertices has some $c\in C$ with $d((x,0),(c,0))\le4K_i^2$.

*Proof.* Take a maximal set $C$ of vertices with more than $D$ near vertices and pairwise disjoint near-sets; disjointness gives $|C|D\le n$. By maximality a near vertex $z$ of $x$ is near some $c\in C$, and Lemma 3.1 twice through $(z,1)$ gives the bound. $\square$

**Lemma 3.3** (`forest`). For a finite set $C$ and a relation $R$ there are at most $|C|$ $R$-related pairs $F$ such that every labelling of $C$ agreeing on the pairs of $F$ agrees on all $R$-related pairs of $C$ (a spanning forest of the $R$-graph).

## 4. Exceptional vertices and centres (Mixed, Centres)

Call $x$ *balanced* at scale $i$ (`Balanced`) if for every $w$, all but at most $K_i^9$ of the near vertices of $w$ lie on one side of $N(x)$:
$$\min\bigl(|\mathrm{near}_i(w)\cap N(x)|,\ |\mathrm{near}_i(w)\setminus N(x)|\bigr)\le K_i^9 .$$

**Lemma 4.1** (`mixed`). There is $B_i\subseteq V$ with $|B_i|K_i^9\le18nK_i^2$ such that every $x\notin B_i$ is balanced at scale $i$.

*Proof.* Let $K=K_i$ and $D=K^9$. Take $C$ by Lemma 3.2 for $D$, and $F$ by Lemma 3.3 for the relation $d((c,1),(c',1))\le12K^2$ on $C$. Let $U$ be the coordinates where the rows of some pair of $F$ differ, so $|U|\le|C|\cdot12K^2$. *Predict* the row of $(z,0)$ by $(c,1)$ for some $c\in C$ with $d((z,0),(c,1))\le6K^2$ if one exists, else by $(z,0)$ itself; let $T$ be the coordinates where more than $D$ predictions are wrong, so $|T|D\le n\cdot6K^2$. Put $B_i=U\cup T$, so $|B_i|D\le12nK^2+6nK^2$.

Let $x\notin B_i$ and let $w$ have more than $D$ near vertices (otherwise $w$ is trivially fine). Lemma 3.2 gives $c\in C$ with $d((w,0),(c,0))\le4K^2$. Each near vertex $z$ of $w$ has $d((z,0),(w,1))\le2K^2$ and so $d((z,0),(c,1))\le6K^2$; its prediction is some $(v,1)$, $v\in C$, with $d((v,1),(c,1))\le12K^2$, and since $x\notin U$ the rows of $(v,1)$ and $(c,1)$ agree at $x$. So every near vertex of $w$ with a correct prediction at $x$ has adjacency to $x$ given by the single bit $\mathrm{row}(c,1)(x)$, and since $x\notin T$ at most $D$ predictions are wrong. $\square$

**Lemma 4.2** (`centres`). There is a set $C_i\subseteq X$ closed under sign change with $|C_i|K_i^6\le3n$ such that: if $y$ is near $x$ and $x$ has more than $K_i^6$ near vertices or is not balanced, some $c\in C_i$ has $d((x,0),c)\le6K_i^2$ and $d((y,1),c)\le6K_i^2$ (`Centres`).

*Proof.* Let $P_i$ come from Lemma 3.2 with $D=K_i^6$ and put $C_i=(B_i\cup P_i)\times\{0,1\}$. Then $2|B_i|K_i^6\le n$ by Lemma 4.1 and $K_i\ge36$, and $2|P_i|K_i^6\le2n$. For the cover, a heavy $x$ is within $4K_i^2$ of some $(c,0)$, $c\in P_i$, and an unbalanced $x$ lies in $B_i$, so $(x,0)$ is itself a centre; and $(y,1)$ is within $2K_i^2$ of $(x,0)$. $\square$

Since $|C_i|K_i^6\le3n$ and $K_i>i$, $C_i=\emptyset$ for $i\ge3n$.

## 5. The protected cut (Centres, Radius, Move, Law, Cut)

A *cut* is $f:X\to\{0,1\}$ with $f(\bar u)=1-f(u)$ (`IsCut`); its two parts on $V$ are given by $f(x,0)$ (`part`). Let $\mathrm{slack}_0=0$ and $\mathrm{slack}_{i+1}=2K_i^5$, so $6K_i^2+\mathrm{slack}_i\le K_i^3$ and $\mathrm{slack}_i+K_i^5\le\mathrm{slack}_{i+1}$ (`slack_small`, `slack_step`). A cut is *protected at level $i$* (`Protected`) if for every $j\ge i$ and $c\in C_j$ it is constant on the ball of radius $6K_j^2+\mathrm{slack}_i$ about $c$.

**Lemma 5.1** (`light`). If $f$ is protected at level 0, $y$ is near $x$ at scale $i$, and $x,y$ are in the same part, then $x$ has at most $K_i^6$ near vertices and is balanced.

*Proof.* Otherwise Lemma 4.2 puts $(x,0)$ and $(y,1)$ in one protected ball, so $f(x,0)=f(y,1)=1-f(y,0)$, and $x,y$ are in different parts. $\square$

A *stage at level $i$* (`Stage`) is a finite family of cuts $f_a$ with weights $w_a\ge0$ such that

1. the total weight is at least $n-60n/K_i$ (`reserve`);
2. every $f_a$ is protected at level $i$;
3. $\sum_a w_a[f_a(u)\ne f_a(v)]\le L_i\,d(u,v)$ for all $u,v\in X$, where $L_i=1+12/m_i\in[1,3]$ (`L`, `L_bounds`).

The weights are not normalised; the total stays close to $n$. After normalising the weights, the probability of separating $u,v$ is at most $L_i d(u,v)/(n-60n/K_i)$.

**Lemma 5.2** (`start`). There is a stage at level $3n$: the $n$ cuts $f_x(u)=\mathrm{row}(u)(x)$ (a random coordinate), each of weight 1.

*Proof.* (1) The total is $n$. (2) Each $f_x$ is a cut since $\mathrm{row}(\bar u)=1-\mathrm{row}(u)$ (`neg_row`), and protection is vacuous as $C_j=\emptyset$ for $j\ge3n$. (3) The separation weight of $u,v$ is exactly $d(u,v)$. $\square$

**Lemma 5.3** (`advance`). A stage at level $i+1$ gives a stage at level $i$.

*Proof.* Write $K=K_i$ and $C=C_i$.

*Alignment* (`Aligned`, `filter_mass`). Call a cut *aligned* if it gives the same label to any two centres of $C$ at distance at most $3K^5$, and discard the cuts that are not. Take $F$ by Lemma 3.3 for this relation; a non-aligned cut separates a pair of $F$, so the discarded weight is at most $|F|\cdot L_{i+1}\cdot3K^5\le|C|\cdot9K^5\le27n/K$. As $60n/K_{i+1}\le30n/K$, the remaining weight is at least $n-60n/K$.

*Random radius* (`radii`, `Z`, `rwgt`, `move`). Draw $r$ from the integers $K^3\le r<K^5$ with probability $1/(rZ)$, where $Z=\sum1/r\ge m_i$ since each of the $2m_i$ dyadic blocks contributes at least $1/2$ (`harmonic`, `Z_ge`). Let $\mathrm{move}_r(u)$ be a centre $c\in C$ with $d(u,c)\le r$ if there is one, else $u$. The new family consists of the cuts $f_a\circ\mathrm{move}_r$ with weights $w_a/(rZ)$; the total weight is unchanged.

*Protection* (`update`). Let $f$ be aligned and protected at level $i+1$. If $d(u,c)\le r$ with $c\in C$, then $\mathrm{move}_r(u)$ is a centre within $2r<3K^5$ of $c$, so $f(\mathrm{move}_r(u))=f(c)$. Since $C$ is closed under sign change this gives the cut property. At level $i$ itself the protected ball has radius $6K^2+\mathrm{slack}_i\le K^3\le r$, so all of it takes the label $f(c)$. For $j>i$ and $c\in C_j$, a point within $6K_j^2+\mathrm{slack}_i$ of $c$ moves by at most $r<K^5$, so lands within $6K_j^2+\mathrm{slack}_{i+1}$ of $c$, where $f$ is constant.

*Lipschitz bound* (`move_cost`, `extra`, `radius_cost`). Fix $u,v$ with $h=d(u,v)$, and let $a$ be the least nonnegative integer $r$ such that $r=K^5$ or some centre is within distance $r$ of $u$ or $v$. For each $r$, either both points move to centres at distance at most $2r+h\le3r<3K^5$ (when $r\ge h$), and an aligned cut does not separate them; or $d(\mathrm{move}_r u,\mathrm{move}_r v)\le h+r\cdot\mathrm{extra}(r)$ with $\mathrm{extra}(r)=2[r<h]+[a\le r<a+h]$. If only one point moves, then $a\le r<a+h$, since otherwise both would be in reach of the same centre. Averaging, $\sum_r\frac{1}{rZ}\,r\,\mathrm{extra}(r)\le3h/Z$, so the new separation weight is at most $L_{i+1}(1+3/Z)h\le L_{i+1}(1+3/m_i)h\le L_ih$ (`L_step`). $\square$

**Lemma 5.4** (`expectation`). For a stage at level 0 and each scale $i$, with $\mathrm{defects}_i(g)$ the nonedges $(x,y)$ with $g(x)=g(y)$ and $k(x,y)\le K_i^2$ (`defects`):
$$\sum_a w_a\,|\mathrm{defects}_i(\mathrm{part}\,f_a)|\le nK_i^6\cdot6K_i^2 .$$

*Proof.* By Lemma 5.1, each defect $(x,y)$ has $x$ with at most $K_i^6$ near vertices, so it is among at most $nK_i^6$ candidate pairs (`candidates`, `cand_size`). A defect means $f_a$ separates $(x,0)$ from $(y,1)$, which has weight at most $L_0\cdot2K_i^2\le6K_i^2$ by Lemma 3.1. $\square$

**Theorem 5.5** (`good_cut`). There is $g:V\to\{0,1\}$ that is *good* (`Good`): at every scale $i$, $|\mathrm{defects}_i(g)|\le K_i^9$, and whenever $y$ is near $x$ at scale $i$ and $g(x)=g(y)$, $x$ has at most $K_i^6$ near vertices and is balanced.

*Proof.* Lemmas 5.2 and 5.3 give a stage at level 0. Suppose every cut $a$ of it has a scale $j(a)$ with more than $K_{j(a)}^9$ defects. By Lemma 5.4 the weight with $j(a)=i$ is at most $6nK_i^8/K_i^9\le8n/K_i$, and summing over $i$ gives less than $n/2$ (Lemma 2.1(3)). But the total weight is at least $n-60n/1024>n/2$. So some $f_a$ satisfies the first property, and Lemma 5.1 gives the second. $\square$

## 6. Safe marks (Safety)

For a scale $i$ and an edge $e$, let $\mathrm{risk}_i(e)$ be the nonedges $(x,y)$ with $k(x,y)\le K_i^{16}$ having a witness $w$ with $e\in\{xw,yw\}$ (`risk`).

**Lemma 6.1** (`risk_bound`). Let $H=K_{i+3}=K_i^8$. If $x$ has at most $H^6$ near vertices at scale $i+3$ and $|\mathrm{near}_{i+3}(w)\cap N(x)|\le3H^9$, then $|\mathrm{risk}_i(xw)|\le8K_i^{72}$.

*Proof.* A pair in $\mathrm{risk}_i(xw)$ has $k\le K_i^{16}=H^2$, so it is near at scale $i+3$. It has endpoint $x$ with the other endpoint near $x$, or endpoint $w$ with the other endpoint near $w$ and adjacent to $x$. Counting both orders gives at most $2H^6+6H^9\le8H^9=8K_i^{72}$. $\square$

**Lemma 6.2** (`safe_choice`). Let $g$ be good, $(x,y)$ a defect at scale $i$ and $w$ a witness. Then $xw$ or $yw$ has risk at most $8K_i^{72}$.

*Proof.* $(x,y)$ is near at scale $i+3$ too, and in one part, so $x$ and $y$ are light and balanced at scale $i+3$. Let $T=\mathrm{near}_{i+3}(w)$ and $D=H^9$. If $|T\cap N(x)|\le D$ or $|T\cap N(y)|\le D$, Lemma 6.1 applies. Otherwise balance gives $|T\setminus N(y)|\le D$, and $T\cap N(x)\subseteq(T\setminus N(y))\cup(N(x)\cap N(y))$ has at most $D+K_i^2\le3D$ elements, so Lemma 6.1 applies to $xw$. $\square$

**Theorem 6.3** (`from_good`). If $g$ is good, `TwoRainbow G`.

*Proof.* Let $M_i$ contain, for each defect $(x,y)$ at scale $i$ and each witness $w$, the edge $xw$ if its risk is at most $8K_i^{72}$ and otherwise $yw$. Then $|M_i|\le K_i^9\cdot K_i^2=K_i^{11}$, every mark has risk at most $8K_i^{72}$ (Lemma 6.2), and every witness path of a defect at scale $i$ has an edge in $M_i$. Theorem 7.3 finishes. $\square$

## 7. Independent repairs (Marks, Repair)

Let the *flip rate* of an edge be $\mathrm{rate}_i$ for the least $i$ with $e\in M_i$, and 0 for unmarked edges (`flipRate`, `marked`, `rate_cases`). Colour each edge $xy$ by $g(x)\oplus g(y)$, flipped independently with its flip rate (`probs`, `bias`). Before flips, a two-edge path is rainbow exactly when its endpoints lie in different parts.

**Lemma 7.1** (same part; `cover_scale`, `same_side`, `truncate`). A nonedge $(x,y)$ with $g(x)=g(y)$ fails with probability at most $K_i^{-12}$, for a scale $i$ at which it is a defect.

*Proof.* By Lemma 1.1 its codegree $k\ge1024$ lies in $[K_i,K_i^2]$ for some $i$, so it is a defect at scale $i$. Each witness path has an edge in $M_i$, whose flip rate is at least $\mathrm{rate}_i$. Its two edges have the same base colour, so the path succeeds exactly when one edge flips, which for rates at most $1/2$ has probability at least the larger rate. The paths are edge-disjoint and there are at least $K_i$ of them, so failure has probability at most $(1-\mathrm{rate}_i)^{K_i}\le K_i^{-12}$. $\square$

**Lemma 7.2** (crossing pairs; `early_bound`, `survivors`, `late`, `opposite`). Let $L_i=\bigcup_{e\in M_i}\mathrm{risk}_i(e)$, so $|L_i|\le8K_i^{83}$. A nonedge $(x,y)$ with $g(x)\ne g(y)$ either never fails, or lies in some $L_i$ and fails with probability at most $K_i^{-102}$.

*Proof.* Let $h=k(x,y)\ge1024$, and call a mark *early* if its scale $j$ has $K_j^{16}<h$. There are at most $2K_j^{11}$ early marks for the largest such $j$, and $2|\mathrm{early}|+512\le h$. Each early edge contains $x$ for at most one witness and $y$ for at most one, so discarding the witnesses whose path has an early edge leaves at least 512 *surviving* paths. If some surviving path has no marked edge, its edges never flip and it stays rainbow. Otherwise let $i$ be the least scale of a mark $e$ on a surviving path. As $e$ is not early, $h\le K_i^{16}$, so $(x,y)\in\mathrm{risk}_i(e)\subseteq L_i$. Every surviving edge has flip rate at most $\mathrm{rate}_i$, so each surviving path loses its rainbow colours with probability at most $2\,\mathrm{rate}_i$, and all 512 do so with probability at most $(2\,\mathrm{rate}_i)^{512}\le K_i^{-102}$. $\square$

**Theorem 7.3** (`repair`, `from_marks`). The expected number of failing nonedges is below 1, so `TwoRainbow G`.

*Proof.* Charge each failing nonedge to its scale (`charge`). Same-part pairs contribute at most $\sum_iK_i^9\cdot K_i^{-12}\le\sum_i8/K_i$ and crossing pairs at most $\sum_i8K_i^{83}\cdot K_i^{-102}\le\sum_i8/K_i$ (`cap_bound`). Each sum is below $1/2$ by Lemma 2.1(3). Lemma 1.3 finishes. $\square$

**Proof of (A)** (`ore_surplus_1024`). Theorem 5.5 gives a good $g$, and Theorem 6.3 gives `TwoRainbow G`. $\square$

## 8. What the theorem says about the conjecture

(A) is an Ore-type statement with surplus 1024; (B) and (C) are its minimum-degree consequences. Nothing here addresses:

- the case $\delta(G)\ge n/2$ ([1, Question 1.1]; the second question of Hahn's Problem 4.1 [3]);
- Question 6.3 of [1], degree sum at least $n$ on nonadjacent pairs, with no surplus;
- the best constant, and the exact threshold asked for by Caro et al. [2, Problem 4.3].

Just below $n/2$ the conclusion can fail: [1] gives, after Remark 1.2, $2k$-regular graphs on $4k+1$ vertices with $\operatorname{rc}\ge3$, so $n/2$ cannot be replaced by $(n-1)/2$, and it notes that the degree sum $n$ in Question 6.3 would be sharp for the same reason.

## 9. Earlier work

- **The question.** Caro, Lev, Roditty, Tuza and Yuster [2] proved that $\delta(G)\ge n/2+\log n$ gives $\operatorname{rc}(G)=2$ for non-complete $G$ (Theorem 1.5). Their proof colours the edges uniformly at random. They asked for the minimum-degree threshold (Problem 4.3). Gimbel (PDF p. 2) credits Xueliang Li with the constant-surplus question in a private communication and cites Chartrand. We interpret the question with two colors, as in Gimbel’s examples and theorem. Gimbel [4] proved the bound $n/2+\log_2n-1$ (as recorded in [3]) and conjectured that a constant surplus suffices. Hahn [3, Problem 4.1] asks whether some constant $c\ge0$ makes $\delta(G)\ge n/2+c$ force $\operatorname{rc}(G)=2$ for non-complete $G$, and in particular whether $c=0$ does. Barát, Boyadzhiyska and Freschi [1] record that it is not known whether any constant works (p. 3) and state Conjecture 6.1. (C) answers the first question of Hahn's problem and Gimbel's conjecture affirmatively; for non-complete $G$, $\operatorname{rc}(G)\le2$ is $\operatorname{rc}(G)=2$.
- **Ore-type results.** [1, Theorem 1.9] proves $\operatorname{rc}(G)\le2$ for large $n$ under the Ore-type condition $d(u)+d(v)\ge n-1+C$ ($C\ge4$) together with a bipartition in which nonadjacent pairs on the same side have many common neighbours. (A) needs no such bipartition, at the cost of surplus 1024.
- **The starting point.** The proof uses the observation behind [1, Lemma 5.4]: two nonadjacent vertices with few common neighbours have nearly complementary neighbourhoods (Lemma 3.1 here). The cut of Section 5 applies it at all scales at once instead of at one threshold.
- **Background.** Chakraborty, Fischer, Matsliah and Yuster [5] showed that deciding $\operatorname{rc}(G)=2$ is NP-complete. The survey of Li, Shi and Sun [6] is among the sources [1] cites for Question 1.1.

Our literature search (arXiv, the authors' listings, Crossref, OpenAlex citations of [1], GitHub, formal-conjectures, openai/math and the Palomar registry, as of December 2026) found no earlier proof, disproof or formalization of Conjecture 6.1 or of any constant surplus. Semantic Scholar was not reachable, so citation coverage is incomplete. This is not a claim of priority.

## 10. Relation to the Lean proof

The Lean proof follows Sections 1–7. `TwoRainbow G` colours unordered pairs (`Sym2 V → Bool`); only edges matter. The package does not define $\operatorname{rc}$: for nonempty $G$, the link to $\operatorname{rc}(G)\le2$ is [1, Remark 1.2]. `conjecture_6_1` takes a natural-number constant before the vertex type and the graph, assumes at least two vertices, and compares $n/2+C$ with the minimum degree in $\mathbb Q$. `minimum_degree_surplus_512` holds for every finite graph.

| Step | Lean |
|---|---|
| Statements | `TwoRainbow`, `ore_surplus_1024`, `minimum_degree_surplus_512`, `conjecture_6_1` (`Challenge.lean`, `Solution.lean`) |
| Section 1 | `missing`, `witnesses`, `Ore`, `of_min_degree`, `codegree`, `loss`, `fail`, `pair_loss`, `by_loss` (`Graph.lean`); `wt`, `avg`, `avg_mul`, `avg_pair`, `avg_pairs` (`Coins.lean`) |
| Section 2 | `t`, `K`, `rate`, `K_succ`, `K_three`, `K_grow`, `K_large`, `rate_bounds`, `rate_anti`, `bern`, `half`, `exponent`, `defect_estimate`, `cross_estimate`, `budget` (`Scale.lean`) |
| Section 3 | `X`, `neg`, `row`, `d`, `tri`, `close`, `packed` (`Metric.lean`); `near`, `near_symm` (`Safety.lean`); `forest`, `pack` (`Packing.lean`) |
| Section 4 | `Balanced`, `mixed` (`Mixed.lean`); `Centres`, `centres` (`Centres.lean`) |
| Section 5 | `slack`, `IsCut`, `Protected` (`Centres.lean`); `m`, `radii`, `Z`, `rwgt`, `harmonic`, `Z_ge`, `extra`, `L`, `L_step`, `radius_cost` (`Radius.lean`); `Aligned`, `move`, `update`, `move_cost` (`Move.lean`); `reserve`, `Stage`, `filter_mass`, `advance` (`Law.lean`); `start`, `part`, `light`, `candidates`, `expectation`, `good_cut` (`Cut.lean`) |
| Section 6 | `Good`, `risk_bound`, `safe_choice`, `from_good` (`Safety.lean`); `risk` (`Marks.lean`) |
| Section 7 | `cover_scale`, `flipRate`, `early`, `early_bound`, `late`, `survivors`, `from_marks` (`Marks.lean`); `charge`, `truncate`, `bias`, `same_side`, `opposite`, `probs`, `defects`, `Repairs`, `cap_bound`, `repair` (`Repair.lean`) |

## References

1. J. Barát, S. Boyadzhiyska, A. Freschi, *Rainbow connecting 2-colorings of super-Dirac graphs*, arXiv:2609.11437v1 (10 Sep 2026). https://arxiv.org/abs/2609.11437
2. Y. Caro, A. Lev, Y. Roditty, Zs. Tuza, R. Yuster, *On rainbow connection*, Electron. J. Combin. 15 (2008), #R57. https://doi.org/10.37236/781
3. J. Barát, S. Cambie, G. Hahn, D. Mattiolo, A. Onderko, I. Schiermeyer, Zs. Tuza, *Open problems of the 32nd Workshop on Cycles and Colourings*, arXiv:2411.10046 (2024), Problem 4.1 (G. Hahn). https://arxiv.org/abs/2411.10046
4. J. Gimbel, *A conjecture on rainbow connectivity*, ITI Series 2024-687, Charles University. https://iti.mff.cuni.cz/series/2024/687.pdf
5. S. Chakraborty, E. Fischer, A. Matsliah, R. Yuster, *Hardness and algorithms for rainbow connection*, J. Comb. Optim. 21 (2011), 330–347. https://doi.org/10.1007/s10878-009-9250-9
6. X. Li, Y. Shi, Y. Sun, *Rainbow connections of graphs: a survey*, Graphs Combin. 29 (2013), 1–38. https://doi.org/10.1007/s00373-012-1243-2
