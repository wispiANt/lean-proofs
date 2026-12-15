# Twin-free graphs have locating-total dominating sets of size at most 2n/3

**Theorem.** Let $G$ be a finite simple graph on $n$ vertices with no isolated vertex, in which no two distinct vertices have the same open neighbourhood and no two distinct vertices have the same closed neighbourhood. Then $G$ has a locating-total dominating set $D$ with $3|D|\le 2n$.

This is Conjecture 1 of F. Foucaud and M. A. Henning, [*Locating-total dominating sets in twin-free graphs: a conjecture*](https://doi.org/10.37236/5147), Electron. J. Combin. 23(3) (2016), #P3.9 (arXiv:1503.02950), restated as Conjecture 1 by D. Chakraborty, F. Foucaud, A. Hakanen, M. A. Henning and A. K. Wagler, [*Progress towards the two-thirds conjecture on locating-total dominating sets*](https://doi.org/10.1016/j.disc.2024.114176), Discrete Math. 347 (2024), 114176 (arXiv:2211.14178). The graph need not be connected, and the empty graph is included (take $D=\emptyset$). Since $|D|$ is an integer, $3|D|\le 2n$ is the bound $|D|\le\lfloor 2n/3\rfloor$. Section 8 relates the theorem to earlier work; theorem numbers of [1] refer to arXiv:1503.02950v2.

**Lean.** The statement is `FoucaudHenning.conjecture_1` (`Challenge.lean`, `Solution.lean`), proved by `FoucaudHenning.two_thirds` in `FoucaudHenning.lean`. All Lean names below are in the namespace `FoucaudHenning`. Module names refer to `FoucaudHenning/`.

**Notation.** $N(v)$ is the open neighbourhood of $v$. For a set $D$ of vertices and a vertex $x$, the *trace* of $x$ on $D$ is $\operatorname{tr}_D(x)=N(x)\cap D$ (`tr`). $D$ is *totally dominating* if every vertex, including each member of $D$, has a neighbour in $D$ (`TD`). $D$ is *locating* if distinct vertices outside $D$ have distinct traces on $D$; a set with both properties is an *LTD-set* (`LTD`), and $\gamma_t^L(G)$ is the least size of an LTD-set. The *patterns* of $D$ are the traces on $D$ of the vertices outside $D$ (`patterns`), and $k(D)$ is their number (`k`). A pattern is *repeated* if at least two outside vertices have it (`reps`); $X(D)$ is the set of outside vertices whose pattern is not repeated (`X`). For a set $S$, $P(S)$ is the set of $b\in S$ such that $\{b\}$ is a pattern of $S$ (`P`), and $Q(S)=S\setminus P(S)$.

Basic facts used throughout (Basic): if $D\subseteq E$ then $\operatorname{tr}_E(x)\cap D=\operatorname{tr}_D(x)$ (`restrict_tr`), so equal traces on $E$ give equal traces on $D$ (`shrink`), and a superset of a totally dominating set is totally dominating (`td_mono`).

**Lemma 0** (`growth`). Let $f$ be a map, $t$ a finite set and $s\subseteq f(t)$. If two distinct elements of $t$ have the same image, then $|s|<|t|$. *Proof.* $|s|\le|f(t)|<|t|$, since $f$ is not injective on $t$. $\square$

## 1. A separating third vertex (Refine)

**Lemma 1** (`sep_of_twin_free`, `Sep`). For distinct vertices $x,y$ there is a vertex $z\notin\{x,y\}$ adjacent to exactly one of $x,y$.

*Proof.* If no such $z$ exists, then $x$ and $y$ have the same neighbours outside $\{x,y\}$. If $x\sim y$, their closed neighbourhoods are equal; otherwise their open neighbourhoods are equal. Either contradicts twin-freeness. $\square$

## 2. The starting set and its private markers (Markers)

Since $G$ has no isolated vertex, $V$ is totally dominating. Let $S$ be a totally dominating set of minimum size. Call $v\in S$ *heavy* if it has two distinct neighbours in $S$ (`heavy`). Among the totally dominating sets of minimum size choose $S$ with the largest number of heavy vertices (`marked_start`). Write $P=P(S)$ and $Q=S\setminus P$.

**Lemma 2** (`witness`). For every $a\in Q$ there is $b\in S$ with $\operatorname{tr}_S(b)=\{a\}$.

*Proof.* By minimality $S\setminus\{a\}$ is not totally dominating, so some $b$ has no neighbour in $S\setminus\{a\}$. Since $b$ has a neighbour in $S$, $\operatorname{tr}_S(b)=\{a\}$. If $b\notin S$, then $\{a\}$ is a pattern of $S$ and $a\in P$, which is false. $\square$

**Lemma 3** (`improve`). There are no $a,b\in Q$ with $\operatorname{tr}_S(a)=\{b\}$ and $\operatorname{tr}_S(b)=\{a\}$.

*Proof.* Suppose there are. By Lemma 1 some $x\notin\{a,b\}$ is adjacent to exactly one of $a,b$; by symmetry $x\sim b$ and $x\not\sim a$. Then $x\notin S$, as $a$ is the only neighbour of $b$ in $S$. Let $T=(S\setminus\{a\})\cup\{x\}$, so $|T|=|S|$.

*$T$ is totally dominating.* Let $v$ be a vertex. If $v$ has a neighbour in $S$ other than $a$, that neighbour is in $T$. Otherwise $\operatorname{tr}_S(v)=\{a\}$. If $v\in S$, then $v=b$, since $b$ is the only neighbour of $a$ in $S$, and $b\sim x\in T$. If $v\notin S$, then $\{a\}$ is a pattern of $S$ and $a\in P$, which is false.

*$T$ has more heavy vertices.* Every heavy vertex $v$ of $S$ differs from $a$ and $b$, which have only one neighbour in $S$. Its two neighbours in $S$ differ from $a$, since the only neighbour of $a$ in $S$ is $b\ne v$. So $v$ is heavy in $T$. The new vertex $x$ is heavy in $T$: it sees $b\in T$, and if $b$ were its only neighbour in $S\setminus\{a\}$, then, as $x\not\sim a$, $\operatorname{tr}_S(x)=\{b\}$ and $b\in P$, which is false. As $x\notin S$, $T$ has strictly more heavy vertices than $S$, contradicting the choice of $S$. $\square$

**Lemma 4** (`marked_start`, `Marked`). Every $a\in Q$ has a *marker* $b\in P$ with $\operatorname{tr}_S(b)=\{a\}$.

*Proof.* Lemma 2 gives $b\in S$ with $\operatorname{tr}_S(b)=\{a\}$. If $b\in Q$, Lemma 2 for $b$ gives $v\in S$ with $\operatorname{tr}_S(v)=\{b\}$. Then $v\sim b$ and $v\in S$, so $v=a$, and $a,b$ contradict Lemma 3. Hence $b\in P$. $\square$

**Lemma 5** (`owner_unique`). If $a\in Q$, $c\in S$ and $\operatorname{tr}_P(a)=\operatorname{tr}_P(c)$, then $a=c$.

*Proof.* The marker $b$ of $a$ lies in $P$ and is adjacent to $a$, so it is adjacent to $c$. Since $c\in S$ and $a$ is the only neighbour of $b$ in $S$, $c=a$. $\square$

So the full trace on $P$ identifies each vertex of $Q$ among the members of $S$. No system of distinct markers has to be chosen.

## 3. Refining the outside classes (Refine)

**Lemma 6** (`split_growth`). Let $x\ne y$ lie outside $D$ with $\operatorname{tr}_D(x)=\operatorname{tr}_D(y)$, and let $z\notin\{x,y\}$ be adjacent to exactly one of them, with $z\notin X(D)$. Then $k(D\cup\{z\})>k(D)$.

*Proof.* Let $E=D\cup\{z\}$ (here $z\notin D$, since $x,y$ have the same trace on $D$). Every pattern of $D$ is the restriction to $D$ of a pattern of $E$: a pattern $\operatorname{tr}_D(w)$ with $w\ne z$ comes from $w$ itself, and if $w=z$, then $z\notin X(D)$ gives another outside vertex with the same pattern, which lies outside $E$. The vertices $x,y$ lie outside $E$, have different traces on $E$, and have the same restriction to $D$. Lemma 0 with $f$ the restriction to $D$ gives the claim. $\square$

**Lemma 7** (`refine_classes`). There is $D\supseteq S$ with $k(S)+|D\setminus S|\le k(D)$ such that any two vertices outside $D$ with the same trace on $D$ and the same trace on $X(D)$ are equal.

*Proof.* Among the sets $D\supseteq S$ with $k(S)+|D\setminus S|\le k(D)$, which include $S$, take one of maximum size. Suppose $x\ne y$ lie outside $D$ with equal traces on $D$ and on $X(D)$. Lemma 1 gives $z$; then $z\notin D$ and $z\notin X(D)$, since $z$ distinguishes $x$ and $y$. By Lemma 6, $D\cup\{z\}$ also satisfies the inequality and is larger, a contradiction. $\square$

Fix this $D$, and put $H=D\setminus S$ and $k=k(D)$. The patterns of $D$ split into repeated ones and those of the vertices of $X(D)$, which are pairwise distinct, so $|\operatorname{reps}(D)|+|X(D)|=k$ (`reps_card`). A vertex outside $D$ and outside $X(D)$ has a repeated pattern (`repeated`).

## 4. The first set (Refine)

**Lemma 8** (`first_set`). There is an LTD-set $A$ with $|A|+k=n$.

*Proof.* Choose one outside vertex for each pattern of $D$ and let $A$ be the complement of these $k$ vertices. Then $D\subseteq A$, so $A$ is totally dominating. Two omitted vertices with the same trace on $A$ have the same trace on $D$, so they were chosen for the same pattern and are equal. $\square$

## 5. Projecting the coordinates of $S$ (Projection)

**Lemma 9** (`project_family`). Let $P_0\subseteq S$ and let $F$ be a family of subsets of $S$ containing $\emptyset$ and $\{b\}$ for every $b\in P_0$. There is $L$ with $P_0\subseteq L\subseteq S$ and $|L|+1\le|F|$ such that $T\mapsto T\cap L$ is injective on $F$.

*Proof.* Call $L$ admissible if $P_0\subseteq L\subseteq S$ and the family $\{T\cap L: T\in F\}$ has at least $|L|+1$ members. $P_0$ is admissible, since $\emptyset$ and the singletons $\{b\}$, $b\in P_0$, are distinct members of that family. Take an admissible $L$ of maximum size; then $|L|+1\le|F|$. If $T\ne T'$ in $F$ have $T\cap L=T'\cap L$, pick $z\in S$ in exactly one of them; then $z\notin L$. Let $U=L\cup\{z\}$. Each set $T\cap L$ is the restriction of $T\cap U$ to $L$, and $T\cap U\ne T'\cap U$ have the same restriction. Lemma 0 shows that $F$ has at least $|U|+1$ restrictions to $U$, so $U$ is admissible and larger, a contradiction. $\square$

**Lemma 10** (`project`). There is $L$ with $P\subseteq L\subseteq S$ and $|L|\le k(S)$ such that every vertex outside $S$ has a neighbour in $L$, and two vertices outside $S$ with the same trace on $L$ have the same trace on $S$.

*Proof.* Apply Lemma 9 with $P_0=P$ and $F$ the patterns of $S$ together with $\emptyset$; $\{b\}\in F$ for $b\in P$ by definition of $P$. Then $|L|+1\le|F|\le k(S)+1$. Injectivity on $F$ gives the second property. A vertex outside $S$ with no neighbour in $L$ has trace $\emptyset$ on $L$, which is also the restriction of $\emptyset$; so its trace on $S$ is empty, contradicting total domination by $S$. $\square$

## 6. Reservations, the second set and the count (Reserve, Exchange)

A repeated pattern $T$ of $D$ creates two obligations, depending only on $U=T\cap P$. For a set $K$, say that $K$ *meets the duties of* $U$ (`Duties`) if

1. every $a\in Q$ with $\operatorname{tr}_P(a)=U$ lies in $K$, and
2. if $U=\{b\}$, then some neighbour of $b$ lies in $K$.

**Lemma 11** (`one_reservation`, `duties_mono`). For every $U$ some $K$ with $|K|\le1$ meets the duties of $U$, and a superset of a set meeting them also meets them.

*Proof.* If some $a\in Q$ has $\operatorname{tr}_P(a)=U$, take $K=\{a\}$. By Lemma 5, $a$ is the only such vertex. If $U=\{b\}$, then $b\in\operatorname{tr}_P(a)$, so $a$ is a neighbour of $b$. Otherwise, if $U=\{b\}$, take $K=\{c\}$ for any neighbour $c$ of $b$ in $S$. Otherwise take $K=\emptyset$. Monotonicity is immediate. $\square$

**Lemma 12** (`reserve`). There is $K$ with $|K|\le|\operatorname{reps}(D)|$ meeting the duties of $T\cap P$ for every repeated pattern $T$ of $D$.

*Proof.* Take the union of the sets of Lemma 11 over the repeated patterns (induction on the family of patterns). $\square$

Now let $L$ be as in Lemma 10, $K$ as in Lemma 12, and

$$B=L\cup H\cup K\cup X(D).$$

Let $x\notin S$ and $x\notin B$. Then $x\notin D$, since $x\notin H$, and $x\notin X(D)$, so $\operatorname{tr}_D(x)$ is repeated. As $P\subseteq D$, $\operatorname{tr}_D(x)\cap P=\operatorname{tr}_P(x)$. So $B\supseteq K$ meets the duties of $\operatorname{tr}_P(x)$. $(\ast)$

**Lemma 13** (`exchange_td`). $B$ is totally dominating.

*Proof.* Let $v$ be a vertex. If $v\notin S$, it has a neighbour in $L\subseteq B$ (Lemma 10). If $v\in Q$, its marker lies in $P\subseteq L\subseteq B$ (Lemma 4). Let $v=b\in P$. Some $z\notin S$ has $\operatorname{tr}_S(z)=\{b\}$. If $z\in B$, it is a neighbour of $b$ in $B$. Otherwise $\operatorname{tr}_P(z)=\{b\}$, and duty 2 of $(\ast)$ gives a neighbour of $b$ in $B$. $\square$

**Lemma 14** (`exchange_locate`, `second_set`). $B$ is locating.

*Proof.* Let $x,y\notin B$ have the same trace on $B$. As $P\subseteq B$, they have the same trace on $P$. Vertices of $S$ outside $B$ lie in $Q$, since $P\subseteq B$.

- If $x,y\in S$, then $x=y$ by Lemma 5.
- If $x\in S$ and $y\notin S$, duty 1 of $(\ast)$ for $y$ puts $x$ in $B$, which is false. The case $y\in S$, $x\notin S$ is symmetric.
- If $x,y\notin S$, then $x,y\notin D$. Equal traces on $L$ give equal traces on $S$ (Lemma 10). With equal traces on $H\subseteq B$ this gives equal traces on $D=S\cup H$. Their traces on $X(D)\subseteq B$ are equal too, so $x=y$ by Lemma 7. $\square$

**Count.** $|B|\le|L|+|H|+|K|+|X(D)|\le k(S)+|D\setminus S|+|\operatorname{reps}(D)|+|X(D)|\le k+k=2k$, by Lemma 10, Lemma 12, Lemma 7 and `reps_card` (`second_set`).

## 7. Proof of the theorem (`two_thirds`)

By Sections 4 and 6 there are LTD-sets $A$ and $B$ with $|A|=n-k$ and $|B|\le2k$. If $3|A|\le2n$, take $A$. Otherwise $3(n-k)>2n$, that is $n>3k$, and then $3|B|\le6k<2n$, so take $B$. Finally, equality of traces $\operatorname{tr}_D(x)=\operatorname{tr}_D(y)$ is the same as $N(x)\cap D=N(y)\cap D$, the form used in the statement. $\square$

No step assumes that $G$ is connected or nonempty, that the sets $A$ and $B$ are distinct, or that either contains the other.

## 8. Relation to earlier work

- **The source paper.** Foucaud and Henning [1] pose the conjecture and prove it for twin-free graphs without isolated vertices or 4-cycles, characterising equality for connected graphs (Theorem 8 in arXiv:1503.02950v2). They prove the general bound $\gamma_t^L(G)\le 3n/4$ (Theorem 7). Corollary 11 gives an asymptotic bound for large minimum degree; with it they obtain the conjecture for twin-free bipartite, cobipartite and split graphs of minimum degree at least 26, and more generally for twin-free graphs of minimum degree at least 26 whose location-domination number is at most $n/2$. The argument above adapts their proof of Theorem 7, which compares two locating-total dominating sets. Their proof starts from a minimum total dominating set with the marker property of their Theorem 5, credited there to M. A. Henning, [*Graphs with large total domination number*](https://doi.org/10.1002/1097-0118%28200009%2935%3A1%3C21%3A%3Aaid-jgt3%3E3.0.co%3B2-f), J. Graph Theory 35 (2000), 21–45, for connected noncomplete graphs of order at least three; Lemma 4 proves this property directly under our hypotheses. Their two-set comparison has a precursor for ordinary locating-domination in Foucaud, Henning, Löwenstein and Sasse [6, Theorem 4]. We replace the condition $2k(D)\ge|D|$ used in [1] to choose $D$ by $k(D)\ge k(S)+|D\setminus S|$, which is stronger because $|S|\le 2k(S)$: distinct vertices of $Q$ have distinct markers in $P$ (Lemma 4), and each $\{b\}$ with $b\in P$ is a pattern of $S$. It yields the singleton separation of their Claim 7.A (Lemma 7) and pays for the vertices of $D\setminus S$ in the count. The first set (Lemma 8) is the set of their Claim 7.B. In place of $D\cup X(D)$ from Claim 7.A, Section 6 keeps $D\setminus S$ and $X(D)$, projects $S$ to a set $L$ (which contains $P$ and may contain vertices of $Q$), and adds at most one reserved vertex per repeated class; the markers let one reservation meet both duties. For the coordinate selection in Lemma 9, compare Bousquet, Chuet, Falgas-Ravry, Jacques and Morelle [7, Claim 2.4] for ordinary locating-domination; here the empty pattern and the singleton patterns force the retention of $P$. This brings the bound from $3n/4$ to $2n/3$.
- **Special classes.** Chakraborty, Foucaud, Hakanen, Henning and Wagler [2] prove the conjecture for cobipartite, split, block and subcubic graphs. Foucaud and Henning [3] prove it for line graphs. For connected twin-free claw-free cubic graphs, Henning and Löwenstein [4] give the stronger bound $\gamma_t^L(G)\le n/2$.
- **Total domination.** Every connected graph of order $n\ge3$ has a total dominating set of size at most $2n/3$ (Cockayne, Dawes and Hedetniemi [5]). For twin-free graphs the conjecture asks for the same bound with location added. The 6-cycle and the 2-coronas of graphs without isolated vertices are twin-free and attain the bound [1, 2], so it cannot be lowered.
- **What this package adds.** A proof of the conjecture for all twin-free graphs without isolated vertices, and a complete Lean 4 proof of it.

Our literature search (arXiv, Semantic Scholar and OpenAlex citations of [1] and [2], the authors' publication and talk pages, MathOverflow, GitHub code search, formal-conjectures and the Palomar registry, as of 2026-12-14) found no earlier proof, disproof or formalization of the full conjecture. Google Scholar was not reachable, so citation coverage is incomplete. This is not a claim of priority. A Lean development for ordinary locating-domination in twin-free graphs (the bound $3n/5$, [github.com/ZhaoYiwei2005/twin-free-location-domination-lean](https://github.com/ZhaoYiwei2005/twin-free-location-domination-lean)) concerns a different parameter and was not used.

## 9. Relation to the Lean proof

The Lean proof follows Sections 1–7 step by step. Vertex sets are `Finset V` for a finite vertex type `V`, and the graph is a Mathlib `SimpleGraph V`. Twin-freeness is the injectivity of `G.neighborSet` and of `x ↦ insert x (G.neighborSet x)`.

| Step | Lean |
|---|---|
| Statement | `FoucaudHenning.conjecture_1` (`Challenge.lean`, `Solution.lean`) |
| Notation, Lemma 0 | `tr`, `TD`, `LTD`, `outside`, `patterns`, `k`, `P`, `restrict_tr`, `shrink`, `td_mono`, `growth` (`Basic.lean`) |
| Lemma 1 | `Sep`, `sep_of_twin_free` (`Refine.lean`) |
| Lemmas 2–5 | `heavy`, `Marked`, `only_neighbor`, `sees`, `witness`, `improve`, `marked_start`, `owner_unique` (`Markers.lean`) |
| Lemmas 6–7, class count | `X`, `reps`, `unique_mem`, `repeated`, `reps_card`, `adj_eq`, `split_growth`, `refine_classes` (`Refine.lean`) |
| Lemma 8 | `first_set` (`Refine.lean`) |
| Lemmas 9–10 | `project_family`, `project` (`Projection.lean`) |
| Lemmas 11–12 | `Duties`, `duties_mono`, `one_reservation`, `reserve` (`Reserve.lean`) |
| $(\ast)$, Lemmas 13–14, count | `exchange_td`, `exchange_locate`, `second_set` (`Exchange.lean`) |
| Section 7 | `two_thirds` (`FoucaudHenning.lean`) |

An earlier version of this argument differed in three choices, and the Lean proof and this text follow the version above. It broke ties among minimum total dominating sets by the number of edges induced by $S$, where Lemma 3 uses the number of heavy vertices. It fixed one marker $m(a)$ for each $a\in Q$ and compared traces on the set of chosen markers, where Lemma 5 uses full traces on $P$. It chose the retained coordinates of $Q$ one at a time and reserved a vertex per repeated class by three rules, where Lemmas 9–12 use a maximal admissible coordinate set and duties attached to the trace on $P$. The two-set structure and the count of Section 6 are unchanged.

## References

1. F. Foucaud, M. A. Henning, *Locating-total dominating sets in twin-free graphs: a conjecture*, Electron. J. Combin. 23(3) (2016), #P3.9. https://doi.org/10.37236/5147 (arXiv:1503.02950v2)
2. D. Chakraborty, F. Foucaud, A. Hakanen, M. A. Henning, A. K. Wagler, *Progress towards the two-thirds conjecture on locating-total dominating sets*, Discrete Math. 347(12) (2024), 114176. https://doi.org/10.1016/j.disc.2024.114176 (arXiv:2211.14178)
3. F. Foucaud, M. A. Henning, *Location-domination in line graphs*, Discrete Math. 340(1) (2017), 3140–3153. https://doi.org/10.1016/j.disc.2016.05.020
4. M. A. Henning, C. Löwenstein, *Locating-total domination in claw-free cubic graphs*, Discrete Math. 312(21) (2012), 3107–3116. https://doi.org/10.1016/j.disc.2012.06.024
5. E. J. Cockayne, R. M. Dawes, S. T. Hedetniemi, *Total domination in graphs*, Networks 10(3) (1980), 211–219. https://doi.org/10.1002/net.3230100304
6. F. Foucaud, M. A. Henning, C. Löwenstein, T. Sasse, *Locating-dominating sets in twin-free graphs*, Discrete Appl. Math. 200 (2016), 52–58. https://arxiv.org/abs/1412.2376
7. N. Bousquet, Q. Chuet, V. Falgas-Ravry, A. Jacques, L. Morelle, *A note on locating-dominating sets in twin-free graphs*. https://arxiv.org/abs/2405.18162
