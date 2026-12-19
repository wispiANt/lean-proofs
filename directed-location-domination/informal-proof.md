# Twin-free digraphs have locating-dominating sets of size at most (2n + σ)/3

**Theorem.** Let $G$ be a finite loopless digraph on a vertex set $V$ with $n=|V|$; opposite arcs are allowed. Write $L(v)$ for the open in-neighbourhood of $v$, the set of vertices with an arc to $v$. Assume that the open in-neighbourhoods $L(v)$ are pairwise distinct and that the closed in-neighbourhoods $L(v)\cup\{v\}$ are pairwise distinct ($G$ is twin-free). Let $S$ be the set of sources, the vertices $v$ with $L(v)=\emptyset$, and $\sigma=|S|$. Then $G$ has a locating-dominating set $T$ with
$$3|T|\le 2n+\sigma.$$
Here $T$ is *dominating* if every vertex outside $T$ has an in-neighbour in $T$, and *locating* if distinct vertices $v,w$ outside $T$ have $L(v)\cap T\ne L(w)\cap T$.

These are the definitions of F. Foucaud, S. Heydarshahi and A. Parreau [1, Section 1]. Section 8 below states what the theorem says about their question [1, Section 8]. Theorem and corollary numbers of [1] refer to arXiv:1910.05311v2, and those of [2] to arXiv:2109.03102v1.

**Lean.** The statements are `two_thirds`, `two_thirds_source_free`, `isolated_hyp` and `source_obstruction` (`Challenge.lean`, `Solution.lean`). The library proves them as `bound`, `bound_source_free`, `isolated_props` and `isolated_lower`. All Lean names below are in the namespace `DirectedLD`; module names refer to `DirectedLD/`. The digraph is a map `L : V → Set V` on a finite type, with `u ∈ L v` meaning an arc from $u$ to $v$.

**Notation** (Basic). For a set $D$ and a vertex $x$, the *trace* of $x$ on $D$ is $\operatorname{tr}_D(x)=L(x)\cap D$ (`tr`). The *patterns* of $D$ are the traces of the vertices outside $D$ (`outside`). $P(D)$ is the set of patterns together with $\emptyset$ (`P`), and $Q(D)\subseteq P(D)$ is the set of patterns attained by two distinct outside vertices, together with $\emptyset$ (`Q`). Write $k(D)=|P(D)|-1$, the number of nonempty patterns, and $j(D)=|Q(D)|-1$, the number of nonempty patterns attained at least twice. $X(D)$ is the set of outside vertices whose trace is not in $Q(D)$, that is, nonempty and attained once (`X`), and $R(D)$ is the set of the other outside vertices (`R`). The sources form `sources`.

Basic facts (Basic). Two distinct vertices of $X(D)$, or a vertex of $X(D)$ and another outside vertex, have different traces (`uniq`); hence $|X(D)|+|Q(D)|=|P(D)|$ (`X_card`). If $D\subseteq E$ then $\operatorname{tr}_E(x)\cap D=\operatorname{tr}_D(x)$ (`restrict_tr`), so equal traces on $E$ give equal traces on $D$ (`shrink`).

**Lemma 0** (`growth`). Let $f$ be a map, $t$ a finite set and $s\subseteq f(t)$. If two distinct elements of $t$ have the same image, then $|s|<|t|$. *Proof.* $|s|\le|f(t)|<|t|$. $\square$

## 1. The optimal set (Optimal)

Among the sets $D\supseteq S$, choose $D$ that maximizes $|P(D)|$, then, among those, maximizes $|Q(D)|$, then, among those, minimizes $|D\setminus S|$ (`Optimal`, `optimal_exists`). Fix this $D$ and write $P=P(D)$, $Q=Q(D)$, $X=X(D)$, $R=R(D)$, $k=|P|-1$ and $j=|Q|-1$. By `X_card`, $|X|+j=k$.

## 2. At most $k$ non-sources in $D$ (Projection)

**Lemma 1** (`project_family`). Let $P_0\subseteq D$ and let $F$ be a family of subsets of $D$ containing $\emptyset$ and $\{b\}$ for every $b\in P_0$. There is $C$ with $P_0\subseteq C\subseteq D$ and $|C|+1\le|F|$ such that $T\mapsto T\cap C$ is injective on $F$.

*Proof.* Call $C$ admissible if $P_0\subseteq C\subseteq D$ and $\{T\cap C:T\in F\}$ has at least $|C|+1$ members. $P_0$ is admissible. Take an admissible $C$ of maximum size; then $|C|+1\le|F|$. If $T\ne T'$ in $F$ have $T\cap C=T'\cap C$, pick $z\in D$ in exactly one of them; then $z\notin C$. With $U=C\cup\{z\}$, every $T\cap C$ is the restriction of $T\cap U$, and $T\cap U\ne T'\cap U$ have the same restriction, so Lemma 0 gives at least $|U|+1$ restrictions to $U$. Then $U$ is admissible and larger, a contradiction. $\square$

**Lemma 2** (`columns`). $|D\setminus S|\le k$.

*Proof.* Lemma 1 with $P_0=\emptyset$ and $F=P$ (every pattern lies in $D$) gives $C\subseteq D$ with $|C|\le k$ on which restriction is injective on $P$. Let $B=C\cup S\subseteq D$; restriction to $B$ is still injective on $P$. A pattern $\operatorname{tr}_D(x)$ restricts to $\operatorname{tr}_B(x)$, and $x$ lies outside $B$; so restriction maps $P$ into $P(B)$ and $Q$ into $Q(B)$, both injectively. Hence $|P(B)|\ge|P|$ and $|Q(B)|\ge|Q|$, and as $B\supseteq S$ the third criterion gives $|D\setminus S|\le|B\setminus S|\le|C|\le k$. $\square$

## 3. Adding one vertex (Exchange)

Let $z\notin D$ and $D^+=D\cup\{z\}$; note $D^+\supseteq S$, so the choice of $D$ gives $|P(D^+)|\le|P|$ (`Optimal.first`).

**Lemma 3** (`cover`). $P\subseteq\{\operatorname{tr}_D(z)\}\cup\{p\cap D:p\in P(D^+)\}$.

*Proof.* $\emptyset=\emptyset\cap D$. A pattern $\operatorname{tr}_D(x)$ with $x\ne z$ is the restriction of $\operatorname{tr}_{D^+}(x)$, and $x\notin D^+$. $\square$

**Lemma 4** (`full_cover`, `no_split`). If $z\in R$, then $P\subseteq\{p\cap D:p\in P(D^+)\}$, and restriction to $D$ is injective on $P(D^+)$.

*Proof.* $\operatorname{tr}_D(z)\in Q$ is either $\emptyset$ or the trace of two distinct outside vertices, one of them different from $z$; so Lemma 3 gives the first claim. If two members of $P(D^+)$ had the same restriction, Lemma 0 would give $|P|<|P(D^+)|$, contradicting the choice of $D$. $\square$

**Lemma 5** (`collision`). If $a\ne b$ in $P(D^+)$ have $a\cap D=b\cap D$, then $|P|\le|P(D^+)|$, and restriction to $D$ is injective on $P(D^+)\setminus\{a\}$.

*Proof.* The restrictions of $P(D^+)$ and of $P(D^+)\setminus\{a\}$ are the same family $I$. Lemma 3 gives $|P|\le|I|+1$, and $|I|\le|P(D^+)|-1\le|P|-1$. So all are equalities, and $P(D^+)\setminus\{a\}$ has $|I|$ members with $|I|$ distinct restrictions. $\square$

**Lemma 6** (`repeated_inj`). If $z\in X$, restriction to $D$ is injective on $Q(D^+)$.

*Proof.* Suppose $a\ne b$ in $Q(D^+)$ have $a\cap D=b\cap D$. Lemma 5 gives $|P|\le|P(D^+)|$ (so $|P(D^+)|=|P|$) and injectivity on $P(D^+)\setminus\{a\}$. We show $Q\subseteq\{q\cap D:q\in Q(D^+)\}$. The pattern $a\cap D$ and $\emptyset$ are covered. Let $p\ne a\cap D$ be the trace of distinct outside vertices $x,y$. Neither is $z$, since $\operatorname{tr}_D(z)\notin Q$. So $x,y\notin D^+$, their traces on $D^+$ restrict to $p$, differ from $a$, and by injectivity are equal: that common trace is in $Q(D^+)$ and restricts to $p$. Lemma 0 now gives $|Q|<|Q(D^+)|$ while $|P(D^+)|=|P|$, contradicting the choice of $D$. $\square$

**Lemma 7** (`drop_one`). If $z\in X$, either restriction to $D$ is injective on $P(D^+)$, or there is $a\in P(D^+)\setminus Q(D^+)$ such that it is injective on $P(D^+)\setminus\{a\}$.

*Proof.* Take colliding $a\ne b$. By Lemma 6 they are not both in $Q(D^+)$; drop one that is not, using Lemma 5. $\square$

## 4. Marks (Markers)

**Lemma 8** (`retain`). If $z\in X$, there is a family $U$ with $\emptyset\in U$, restriction to $D$ injective on $U$, and at most one vertex $x\in R$ with $\operatorname{tr}_{D\cup\{z\}}(x)\notin U$.

*Proof.* Vertices of $R$ lie outside $D\cup\{z\}$, so their traces on it are in $P(D\cup\{z\})$. In the first case of Lemma 7 take $U=P(D\cup\{z\})$. In the second take $U=P(D\cup\{z\})\setminus\{a\}$; then $\emptyset\in U$ because $\emptyset\in Q(D\cup\{z\})$, and the excepted vertices have trace $a$; two of them would put $a$ in $Q(D\cup\{z\})$. $\square$

**Lemma 9** (`markers`, `union_bound`). There is $M\subseteq R$ with $|M|\le|X|$ such that for every $z\notin D$ there is a family $U_z\ni\emptyset$, with restriction to $D$ injective on $U_z$, containing $\operatorname{tr}_{D\cup\{z\}}(x)$ for every $x\in R\setminus M$ with $x\ne z$.

*Proof.* For $z\in X$ take $U_z$ from Lemma 8 and put its exceptional vertex, if any, in $M$; so $|M|\le|X|$. For $z\in R$ take $U_z=P(D\cup\{z\})$, injective by Lemma 4. $\square$

**Lemma 10** (`unmarked`). Let $W=R\setminus M$, so $|R|\le|W|+|X|$. Every $x\in W$ has $\operatorname{tr}_D(x)\in Q\setminus\{\emptyset\}$. If $x,y\in W$ have equal traces on $D$, then every vertex $v\notin\{x,y\}$ is an in-neighbour of both or of neither.

*Proof.* Let $x\in W$. As $x\notin D\supseteq S$, $x$ is not a source; let $v\in L(x)$, so $v\ne x$ by looplessness. If $\operatorname{tr}_D(x)=\emptyset$, then $v\notin D$, and $\operatorname{tr}_{D\cup\{v\}}(x)\in U_v$ restricts to $\emptyset$ on $D$, as does $\emptyset\in U_v$; by injectivity $\operatorname{tr}_{D\cup\{v\}}(x)=\emptyset$, but it contains $v$. So the trace is nonempty, and it is in $Q$ since $x\in R$. For the second claim, if $v\in D$ use the equal traces. If $v\notin D$, the traces of $x$ and $y$ on $D\cup\{v\}$ are in $U_v$ and have the same restriction to $D$, so they are equal, and $v$ is in both or in neither. $\square$

## 5. At most two per class (Twins)

**Lemma 11** (`asymmetric`). If $x\ne y$ and every vertex $v\notin\{x,y\}$ is an in-neighbour of both or of neither, then exactly one of the arcs $x\to y$, $y\to x$ is present.

*Proof.* If both are present, $L(x)\cup\{x\}=L(y)\cup\{y\}$. If neither is, then, as $G$ is loopless, $L(x)=L(y)$. Both contradict twin-freeness. $\square$

**Lemma 12** (`no_triple`). A set $A$ of vertices in which any two members $x,y$ satisfy the hypothesis of Lemma 11 has at most two members.

*Proof.* Let $a,b,c\in A$ be distinct and let $\alpha$ be the statement $a\to b$. By Lemma 11 for $\{a,b\}$, $b\to a$ is $\neg\alpha$. Since $a$ sends an arc to both of $b,c$ or to neither, $a\to c$ is $\alpha$; since $b$ does the same for $a,c$, $b\to c$ is $\neg\alpha$. By Lemma 11 for $\{a,c\}$ and $\{b,c\}$, $c\to a$ is $\neg\alpha$ and $c\to b$ is $\alpha$. But $c$ sends an arc to both of $a,b$ or to neither, a contradiction. $\square$

**Lemma 13** (`remainder`). $|R|\le|X|+2j$.

*Proof.* By Lemma 10, $W$ is covered by the $j$ classes of vertices of $W$ with a given trace in $Q\setminus\{\emptyset\}$, and by Lemmas 10 and 12 each class has at most two members (`union_bound`). So $|W|\le 2j$ and $|R|\le|X|+2j$. $\square$

## 6. The locating-dominating set (Main)

**Lemma 14** (`representatives`). For any set $D$ there is a locating-dominating set $T$ with $|T|+|P(D)\setminus\{\emptyset\}|=n$.

*Proof.* For each nonempty pattern $p$ of $D$ choose an outside vertex $f(p)$ with trace $p$, and let $T$ be the complement of these vertices; $f$ is injective and $D\subseteq T$. A vertex $f(p)$ outside $T$ has an in-neighbour in $p\subseteq D\subseteq T$. If $f(p),f(q)$ have the same in-neighbours in $T$, they have the same trace on $D$, so $p=q$. $\square$

**Lemma 15** (`sources_card_le_one`). $\sigma\le1$: two sources would have the same open in-neighbourhood $\emptyset$. $\square$

**Proof of the theorem** (`bound`). With $D$ from Section 1, $n=|D|+|X|+|R|$ and $|D|=|D\setminus S|+\sigma\le k+\sigma$ (Lemma 2). By Lemma 13 and $|X|+j=k$,
$$n\le k+\sigma+|X|+|X|+2j=3k+\sigma.$$
Lemma 14 with $|P\setminus\{\emptyset\}|=k$ gives $T$ with $|T|=n-k$, so $3|T|=3n-3k\le 3n-(n-\sigma)=2n+\sigma$. $\square$

**Corollary** (`bound_source_free`). If every vertex has an in-neighbour, then $\sigma=0$ and $3|T|\le2n$. $\square$

No step assumes that $G$ is connected or nonempty, or that it has no quasi-twins.

## 7. The four-vertex example (Examples)

Let $G_4$ have vertices $0,1,2,3$ and arcs $0\to1\to2\to0$; vertex $3$ is isolated (`isolated`, built from `cycleRows`). It is loopless and twin-free, and $3$ is a source (`isolated_props`, checked by `decide`). Every dominating set contains the source $3$ and at least two vertices of the triangle, so has at least $3>2n/3=8/3$ vertices (`isolated_lower`, checked by `decide` over all subsets). The theorem gives $3|T|\le 9$, so here it is exact. The library also proves that the directed triangle alone is twin-free and source-free and needs two vertices (`triangle_hyp`, `triangle_lower`); these are not Comparator targets.

Not formalized: for $m$ disjoint directed triangles plus one isolated vertex ($n=3m+1$), every dominating set has at least $2m+1>2n/3$ vertices, because in-neighbours lie in the same component. For $m$ disjoint directed triangles ($n=3m$), the domination number is $2m=2n/3$ [1, Section 1], so the source-free bound is attained whenever $3\mid n$.

## 8. What this says about the question of [1]

Foucaud, Heydarshahi and Parreau ask whether every twin-free digraph of order $n$ admits a locating-dominating set of size $2n/3$ [1, Section 8, second paragraph, beginning “The main question”].

- **Source-free twin-free digraphs:** yes, $|T|\le 2n/3$ (`two_thirds_source_free`).
- **Twin-free digraphs with a source** ($\sigma=1$): $|T|\le\lfloor(2n+1)/3\rfloor\le\lceil 2n/3\rceil$ (`two_thirds`), so the answer is yes if $2n/3$ is read as $\lceil 2n/3\rceil$. The bound $2n/3$ without rounding up fails: for $G_4$ (`isolated_hyp`, `source_obstruction`), and trivially for the one-vertex digraph, whose only vertex is a source.

[1] observes that every source lies in every dominating set and that a twin-free digraph has at most one source ([1, Section 1] and the remark before Corollary 11); it does not discuss the source case of the question.

## 9. Relation to earlier work

- **The source paper.** Foucaud, Heydarshahi and Parreau [1] prove $\gamma^{LD}(G)\le 4n/5$ for source-free twin-free digraphs and $3n/4$ if moreover quasi-twin-free (Corollary 10), and $4n/5+1$, resp. $3n/4+1$, for twin-free digraphs of order $n\ge3$ (Corollary 11). Both follow from their Theorem 8 and Proposition 9, with a reduction for the source case. Theorem 8 partitions the vertices outside a dominating set $S$ by their in-neighbours in $S$ (the $S$-partition). Its first candidate $D_1$ consists of $S$ and the singleton parts; when quasi-twins are present, the authors add one vertex from each pair of quasi-twins outside $D_1$ to obtain a locating-dominating set $D'_1$. They compare $D_1$ (or $D'_1$) with $D_2$, the complement of one vertex per part. The argument above uses the same partition (the trace classes of Section 1), and Lemma 14 extends the construction of $D_2$ to a possibly non-dominating $D$ by omitting one vertex per nonempty trace and keeping every vertex with empty trace. It differs in how $D$ is chosen and bounded: $D$ need not be dominating (outside vertices may have empty trace), it is chosen by the three criteria of Section 1, and instead of a comparison of two sets it bounds $n\le3k+\sigma$ directly (Sections 2–5). Their method refines that of Foucaud, Henning, Löwenstein and Sasse [4] for undirected graphs (see also Garijo, González and Márquez [5]). The projection of Lemma 2 is also an instance of Bondy's induced-subsets theorem in the form of [1, Theorem 15]: take a disjoint copy of $P$ as the set $B$, with in-neighbourhoods in $A=D$ given by the corresponding patterns. Lemma 1 proves this directly and also allows prescribed coordinates.
- **Later work.** Bellitto, Brosse, Lévêque and Parreau [2] state that the question is still open (abstract). For $n\ge2$, their Theorem 18 gives $\gamma^{LD}(G)\le 3n/4$ for twin-free digraphs with a supervising vertex (one from which every vertex is reachable), and $2n/3$ if moreover quasi-twin-free; the one-vertex digraph, which supervises itself, has location-domination number 1, so the printed bounds need $n\ge2$. For tournaments and for twin-free acyclic digraphs, [1, Theorems 13 and 16] give $\lceil n/2\rceil$, as does [2, Theorem 1] for connected local tournaments; for $n\ge2$ this implies the exact two-thirds bound.
- **Domination.** For minimum indegree $d\ge1$, Changwoo Lee [3, Theorem 6, p. 848] proves $\gamma(G)\le n(d+1)/(2d+1)\le 2n/3$, so every source-free digraph has domination number at most $\lfloor 2n/3\rfloor$. [1, Section 1] quotes the weaker ceiling bound $\lceil 2n/3\rceil$ and notes its tightness on disjoint directed triangles. For twin-free source-free digraphs the theorem here achieves the floor bound with location as well.
- **Lean.** The finite-set lemmas `restrict_tr`, `shrink`, `growth` and `project_family` are adapted from the Lean proof of the Foucaud–Henning locating-total domination conjecture, published as [`locating-total-domination`](https://github.com/wispiANt/lean-proofs/tree/main/locating-total-domination) in the same proofs repository. This package does not import it.
- **What this package adds.** The bound $3|T|\le 2n+\sigma$ for all twin-free digraphs, the exact bound $2n/3$ for source-free ones, a twin-free example on which the exact bound fails, and a complete Lean 4 proof of these.

Our literature search (arXiv, Semantic Scholar and OpenAlex citations of [1], HAL, MathOverflow, GitHub code search, formal-conjectures and the Palomar registry, as of December 2026) found no earlier proof, disproof or formalization of the question. Google Scholar was not reachable, so citation coverage is incomplete. This is not a claim of priority.

## 10. Relation to the Lean proof

The Lean proof follows Sections 1–7 step by step. Vertex sets are `Finset V` for a finite type `V`; the digraph is `L : V → Set V`; twin-freeness is the injectivity of `L` and of `v ↦ insert v (L v)`; looplessness is `∀ v, v ∉ L v`; $\sigma$ is `({v | L v = ∅} : Set V).ncard`; the bound is `3 * T.card ≤ 2 * Fintype.card V + σ` in natural numbers. Domination and location are required only for vertices outside `T`; location is stated as: equal traces `L v ∩ T = L w ∩ T` force `v = w`.

| Step | Lean |
|---|---|
| Statements | `two_thirds`, `two_thirds_source_free`, `isolated_hyp`, `source_obstruction` (`Challenge.lean`, `Solution.lean`) |
| Notation, basic facts, Lemma 0 | `tr`, `sources`, `outside`, `P`, `Q`, `X`, `R`, `uniq`, `X_card`, `restrict_tr`, `shrink`, `growth` (`Basic.lean`) |
| Section 1 | `Optimal`, `optimal_exists` (`Optimal.lean`) |
| Lemmas 1–2 | `project_family`, `columns` (`Projection.lean`) |
| Lemmas 3–7 | `cover`, `full_cover`, `no_split`, `collision`, `repeated_inj`, `drop_one` (`Exchange.lean`) |
| Lemmas 8–10 | `union_bound`, `retain`, `markers`, `unmarked` (`Markers.lean`) |
| Lemmas 11–13 | `asymmetric`, `no_triple`, `remainder` (`Twins.lean`) |
| Lemmas 14–15, theorem, corollary | `representatives`, `sources_card_le_one`, `bound`, `bound_source_free` (`Main.lean`) |
| Section 7 | `cycleRows`, `isolated`, `isolated_props`, `isolated_lower`, `triangle`, `triangle_hyp`, `triangle_lower` (`Examples.lean`) |

## References

1. F. Foucaud, S. Heydarshahi, A. Parreau, *Domination and location in twin-free digraphs*, Discrete Appl. Math. 284 (2020), 42–52. https://doi.org/10.1016/j.dam.2020.03.025 (arXiv:1910.05311v2)
2. T. Bellitto, C. Brosse, B. Lévêque, A. Parreau, *Locating-dominating sets in local tournaments*, Discrete Appl. Math. 337 (2023), 14–24. https://doi.org/10.1016/j.dam.2023.04.010 (arXiv:2109.03102)
3. Changwoo Lee, *Domination in digraphs*, J. Korean Math. Soc. 35(4) (1998), 843–853.
4. F. Foucaud, M. A. Henning, C. Löwenstein, T. Sasse, *Locating-dominating sets in twin-free graphs*, Discrete Appl. Math. 200 (2016), 52–58. https://doi.org/10.1016/j.dam.2015.06.038
5. D. Garijo, A. González, A. Márquez, *The difference between the metric dimension and the determining number of a graph*, Appl. Math. Comput. 249 (2014), 487–501. https://doi.org/10.1016/j.amc.2014.10.034
