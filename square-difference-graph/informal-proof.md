# Induced subgraphs of the square-difference graph with large girth and chromatic number

**Theorem.** Let $\Gamma$ be the graph on $\mathbb Z$ in which $x$ and $y$ are adjacent when $|x-y|=d^2$ for some integer $d\ne0$. For all natural numbers $k$ and $g$ there is a finite set $X\subset\mathbb Z$ such that the induced subgraph $\Gamma[X]$ has chromatic number greater than $k$ and girth greater than $g$.

This is Conjecture 6.4 of R. Alweiss, [*Monochromatic Sums and Products over $\mathbb Q$*](https://arxiv.org/abs/2307.08901v6), arXiv:2307.08901v6, p. 14: the square-difference graph, in which $x$ and $x+d^2$ are adjacent for all $x,d\in\mathbb Z$ with $d\ne0$, has induced subgraphs of arbitrarily large girth and arbitrarily large chromatic number. The adjacency above is that relation in both orientations (`Alweiss.squareGraph_step_iff`). One finite induced subgraph carries both bounds. An acyclic graph has infinite girth. Our literature search found no earlier proof; this is not a claim of priority.

The proof runs Erdős's sampling-and-deletion argument inside $\Gamma$. A random sample of the right size from an interval is, with probability above one half, *dense*: each large subset contains an edge. The same sample contains few short cycles on average. A dense sample with few short cycles exists, and deleting one vertex from each short cycle finishes. The density step adapts Nguyen's argument for random sets and gives an explicit finite failure bound (Section 9).

**Lean.** The statement is `Alweiss.conjecture_6_4` (`Challenge.lean`, `Solution.lean`), proved by `Alweiss.exists_induced_large_chromatic_girth` in `SquareDifference/Main.lean`. All Lean names below are in the namespace `Alweiss` unless shown in full. Module names refer to `SquareDifference/`.

**Notation.** $[N]=\{0,1,\dots,N-1\}$. A *square pair* in a set $A\subseteq\mathbb N$ is a pair $(a,b)$ of elements of $A$ with $b=a+d^2$ for some $d\ge1$ (`squarePairs`). A set with no square pair is *square-difference free* (`SqDiffFree`). The *support* of a cycle is its vertex set. $\binom{n}{j}$ is a binomial coefficient and $(n)_j$ a falling factorial.

## 0. Reduction and plan

It suffices to treat $k,g\ge3$: a set that works for $\max(3,k)$ and $\max(3,g)$ also works for $k$ and $g$. For $k,g\ge3$ we find a finite $X$ such that $\Gamma[X]$ is not $k$-colourable and every cycle of $\Gamma[X]$ has length greater than $g$ (`conjecture_6_4_witness`, Main). `witness_bounds` (Bounds) turns these two facts into $k<\chi(\Gamma[X])$ and $g<\operatorname{girth}(\Gamma[X])$ for the same $X$. It uses Mathlib's `chromaticNumber_le_iff_colorable` and the extended girth `egirth`, which is $\top$ for an acyclic graph.

Fix $k,g\ge3$. Take a sufficiently large even integer $t$ and put

$$B=t^{2g},\qquad N=B^2,\qquad s=Bt=2h,\qquad r=2ks=4kh .$$

Call an $r$-subset $A$ of $[N]$ *good* if every subset of $A$ with at least $s$ elements contains a square pair. Sections 1–4 show that more than half of all $r$-subsets are good. Sections 5–6 show that the average number of supports of cycles of length at most $g$ lying inside an $r$-subset is at most $ks/2$. Section 7 picks a good sample with at most $ks$ such supports and deletes one vertex from each. Section 8 fixes the parameters.

## 1. A finite form of Sárközy's theorem (FiniteSarkozy)

**Theorem (Sárközy 1978; Furstenberg 1977).** A set of natural numbers with positive upper density contains a square pair.

The Lean proof takes this from `MathlibExt.Combinatorics.Additive.SarkozyWanted.furstenberg_sarkozy`, a Lean proof in the atlas-lean library, vendored unchanged as `SquareDifference/Vendor/Sarkozy.lean`. Its hypothesis is that some $\delta>0$ has $\delta N\le|A\cap[N]|$ for arbitrarily large $N$.

**Lemma 1** (`finite_sarkozy`). For every $\delta>0$ there is $M$ such that, for every $N\ge M$, every $A\subseteq[N]$ with $|A|\ge\delta N$ contains a square pair.

*Proof.* Suppose the lemma fails for some $\delta$. Then for every $M$ there are $N\ge M$ and a square-difference-free set $A\subseteq[N]$ with $|A|\ge\delta N$. We build square-difference-free finite sets $\emptyset=S_0\subseteq S_1\subseteq\cdots$ and lengths $N_1<N_2<\cdots$, with $|S_i\cap[N_i]|\ge(\delta/2)N_i$ (`extend`, `iter`). Given $S=S_i$, let $b$ exceed every element of $S$ and take such a counterexample $A\subseteq[N]$, with $N$ large. Remove from $A$ every element below $b$ and every number $x+j^2$ with $x\in S$ and $0\le j\le\sqrt N$. This removes at most $b+|S|(\sqrt N+1)\le\delta N/2$ elements once $N$ is large. Add the rest to $S$. A new element $y$ and an old element $x$ cannot form a square pair: $y\ge b>x$ excludes $x=y+d^2$, and $y=x+d^2$ was removed because $d\le\sqrt N$. The union of all $S_i$ is square-difference free and has upper density at least $\delta/2$, contradicting the theorem. $\square$

## 2. Many square pairs in dense sets (PairCount)

**Lemma 2** (`square_pair_count`). For each integer $D\ge1$ there is $m\ge2$ with the following property. If $4DmQ^2\le N$, $A\subseteq[N]$ and $N\le D|A|$, then $A$ has at least $NQ/(4Dm^2)$ square pairs.

*Proof.* Lemma 1 with $\delta=1/(2D)$ gives $m\ge2$ such that every $T\subseteq[m]$ with $m\le 2D|T|$ contains $i<j$ with $j-i$ a positive square (`trace_witness`). For $1\le q\le Q$ and $x<N$ let the *trace* be $T_{q,x}=\{i<m: x+iq^2\in A\}$, and call $(q,x)$ good if $m\le 2D|T_{q,x}|$.

Fix $q$. For each $i<m$, shifting by $iq^2$ loses at most $iq^2\le N/(4D)$ elements of $A$ (`card_le_shift`), so at least $|A|-N/(4D)\ge 3N/(4D)$ starts $x<N$ have $x+iq^2\in A$. Summing over $i$, the total trace size $I$ satisfies $3Nm\le4DI$. A bad start has trace below $m/(2D)$ and a good one at most $m$, so $2DI\le Nm+2DmG$, where $G$ counts good starts. Hence $N\le4DG$ (`fixed_q`).

A good $(q,x)$ has $i<j$ in its trace with $j-i=d^2$, so $(x+iq^2,\,x+jq^2)$ is a square pair with difference $(dq)^2$. The pair together with $(i,j)$ determines $q$, since $(j-i)q^2$ is the difference, and then $x$. So the number of good $(q,x)$ is at most $m^2$ times the number of square pairs. Summing $N\le 4DG$ over $q\le Q$ gives the claim. Everything happens inside $[N]$; nothing wraps around. $\square$

## 3. Few square-difference-free sets (FreeSetCount)

**Lemma 3** (`independent_count`). Let $D\ge1$ and let $m$ be as in Lemma 2. If $4DmQ^2\le N$, $4Dm^2L<Q$, $L\ge1$ and $N\le Lh$, then $[N]$ has at most $\binom{N}{h}\binom{\lfloor N/D\rfloor}{h}$ square-difference-free subsets of size $2h$.

*Proof.* For $x\in[N]$ let $O(x)=\{y\in[N]: y=x+d^2,\ d\ge1\}$ (`outN`), and for $T\subseteq[N]$ let $U(T)=\bigcup_{x\in T}O(x)$ (`covU`). Define the *pool*

$$P(T)=\{x\in[N]:\ x\notin U(T),\ |O(x)\setminus U(T)|\le L\}\qquad(\texttt{pool}).$$

*Each free set splits through a pool* (`exists_pad`). Let $S$ be square-difference free with $|S|=2h$. Choose $T_0\subseteq S$ maximising $|U(T)|+L|S\setminus T|$. Comparing with $T=\emptyset$ gives $L|T_0|\le|U(T_0)|\le N\le Lh$, so $|T_0|\le h$. For $x\in S\setminus T_0$, comparing with $T_0\cup\{x\}$ gives $|O(x)\setminus U(T_0)|\le L$. Enlarge $T_0$ inside $S$ to a set $T$ of size $h$; this only enlarges $U(T)$, so the bound persists. No point of $S$ lies in $U(T)$, as $S$ is free. Hence $S\setminus T\subseteq P(T)$.

*Pools are small* (`pool_card_le`). Every square pair $(a,b)$ inside $P(T)$ has $b\in O(a)\setminus U(T)$, so there are at most $L|P(T)|\le LN$ of them (`squarePairs_pool_le`). If $N<D|P(T)|$, then $N>0$ and Lemma 2 applied to $P(T)$ gives $NQ\le4Dm^2\cdot LN<NQ$, which is impossible. So $|P(T)|\le\lfloor N/D\rfloor$.

Encoding $S$ by the pair ($T$, $S\setminus T$) gives at most $\binom{N}{h}\binom{\lfloor N/D\rfloor}{h}$ sets. Pools of different $T$ may overlap; only an upper bound is needed. $\square$

## 4. Most samples are good (DenseMajority)

**Lemma 4** (`density_majority`). Let $k\ge3$, $D=2^{4k+5}$ and $m$ as in Lemma 2 for this $D$. If $h\ge1$, $r=4kh\le N$, $4DmQ^2\le N$, $4Dm^2L<Q$, $L\ge1$ and $N\le Lh$, then more than half of the $r$-subsets of $[N]$ have no square-difference-free subset of size at least $2h$.

*Proof.* A bad sample contains a square-difference-free set of size $2h$, because subsets of free sets are free. Each $2h$-set lies in exactly $\binom{N-2h}{r-2h}$ samples (`card_filter_superset_nat`). By the union bound and Lemma 3 (`bad_card_le`), the number of bad samples is at most $\binom{N}{h}\binom{\lfloor N/D\rfloor}{h}\binom{N-2h}{r-2h}$. We show (`choose_ratio`):

$$4^h\binom{N}{h}\binom{\lfloor N/D\rfloor}{h}\binom{N-2h}{r-2h}\le\binom{N}{r}.$$

Termwise $D(\lfloor N/D\rfloor-i)\le2(N-h-i)$ for $i<h$, so $D^h\binom{\lfloor N/D\rfloor}{h}\le2^h\binom{N-h}{h}$. Next, $\binom Nh\binom{N-h}h=\binom N{2h}\binom{2h}h$, $\binom{2h}h\le4^h$, $\binom N{2h}\binom{N-2h}{r-2h}=\binom Nr\binom r{2h}$ and $\binom r{2h}\le2^r$. Since $D^h=4^h\cdot2^h\cdot2^r\cdot4^h$, the factors cancel. So at most a quarter of the samples are bad, since $4^h\ge4$. $\square$

## 5. Counting short cycles (SquareFibres, SupportCount, CycleCoverage)

**Lemma 5** (`square_fibre_bound`, `rootPairs_card_le_divisors`, `divisors_card_le`). Let $D\ne0$ and $|D|\le T^4$. For every $B$, at most $2^{32}T$ pairs $(a,b)\in[1,B]^2$ have $a^2-b^2=D$ (`rootPairs B D`).

*Proof.* Such a pair has $a\ne b$, and $|a-b|$ divides $|D|$. The sign of $a-b$ equals the sign of $D$ because $a+b>0$. So $|a-b|$ determines $a-b$, then $a+b=D/(a-b)$, then $(a,b)$. The number of pairs is therefore at most $\tau(|D|)$, the number of divisors. For a prime power, $(e+1)^4\le16^e\le p^e$ when $p\ge16$, and $(e+1)^4\le256\cdot2^e\le256\,p^e$ otherwise. Multiplying over the prime factors, with a factor 256 for each prime below 16, gives $\tau(n)^4\le256^{16}n$ (`divisors_card_pow_four_le`). So $\tau(|D|)\le2^{32}T$. $D=0$ must be excluded: the diagonal $a=b$ has $B$ solutions. $\square$

Now let $U\subseteq\mathbb Z$ be a finite set with $|x-y|\le B^2$ for all $x,y\in U$. Then every edge of $\Gamma$ inside $U$ joins two numbers differing by $j^2$ with $1\le j\le B$.

**Lemma 6** (`cycle_coverage`, `encode_at_max`). Every cycle of $\Gamma$ of length $\ell\le g$ with all its vertices in $U$ has support of size $\ell$ of the following form. There are a vertex $m\in U$, a list of $\ell-2$ steps $\pm j^2$ with $1\le j\le B$ whose sum $\Sigma$ satisfies $0<|\Sigma|\le B^2$, and a pair $(a,b)\in$ `rootPairs B` $\Sigma$, such that the support is $m$ together with the partial sums of the steps started at $m-a^2$ (`Encoded`, `supportFamily`).

*Proof.* Rotate the cycle to start at its largest vertex $m$ (`rotate_transport`). Its two neighbours on the cycle are $m-a^2$ and $m-b^2$ with $1\le a,b\le B$ (`root_below`). The rest of the cycle is a path between them; record its $\ell-2$ steps (`walk_steps`). Their sum is $a^2-b^2$, at most $B^2$ in absolute value. It is nonzero because the two neighbours are distinct vertices of a cycle of length at least $3$. Chords and the direction of traversal play no role: only the support is recorded. $\square$

**Lemma 7** (`support_count`). If $B=T^2$, $|U|=B^2$ and $3\le\ell\le g$, then at most $2^{32}\,2^g\,T\,B^\ell$ sets of size $\ell$ have the form in Lemma 6.

*Proof.* There are at most $|U|=B^2$ choices of $m$, at most $(2B)^{\ell-2}$ step lists, and at most $2^{32}T$ root pairs for each list by Lemma 5, as $|\Sigma|\le B^2=T^4$. The product is $2^{\ell-2}\,2^{32}\,T\,B^\ell$. We count all records, so collisions and invalid records only overcount. $\square$

## 6. Few cycle supports in an average sample (Selection, CycleBudget)

Let $U$ be as above with $|U|=N=B^2$, $B=t^{2g}$, and let $F$ consist of the sets $S\subseteq U$ of size $3\le\ell\le g$ admitting a record as in Lemma 6. We take $\binom{N-\ell}{r-\ell}=0$ when $\ell>r$. A set $S\subseteq U$ of size $\ell\le r$ lies in exactly $\binom{N-\ell}{r-\ell}$ of the $r$-subsets of $U$ (`ways`, `card_filter_superset`). Summing over samples (`sum_supports_eq_ways`), the total number of pairs ($S\in F$, sample $A\supseteq S$) is $\sum_{S\in F}\binom{N-|S|}{r-|S|}$.

**Lemma 8** (`weighted_budget`). With $C=2^{32}2^g$, $s=Bt$, $r=2ks\le N$ and $2(g+1)C(2k)^g\le kt$,

$$2\sum_{S\in F}\binom{N-|S|}{r-|S|}\le ks\binom{N}{r}.$$

*Proof.* $N^\ell\binom{N-\ell}{r-\ell}\le r^\ell\binom Nr$ (`pow_mul_choose_le`, via falling factorials). By Lemma 7 with $T=t^g$, the sets of size $\ell$ contribute at most $C\,t^gB^\ell(r/N)^\ell\binom Nr$. Since $r/N=2kt/B$, this is $C\,t^g(2kt)^\ell\binom Nr\le C(2k)^g\,t^{2g}\binom Nr=C(2k)^gB\binom Nr$ (`layer_le`, `layer_const_le`). Summing over at most $g+1$ sizes and using the threshold gives at most $\tfrac12 kBt\binom Nr=\tfrac12 ks\binom Nr$. $\square$

## 7. Choosing a sample and deleting (Selection, Deletion, InducedSubgraph)

**Lemma 9** (`exists_good_sparse`). If more than half of the $r$-subsets of $U$ are good and $2\sum_A|F_A|\le ks\binom Nr$, where $F_A$ is the set of members of $F$ inside $A$, then some good $A$ has $|F_A|\le ks$.

*Proof.* Otherwise the sum over the good samples alone would exceed $ks$ times their number, which is more than $\tfrac12 ks\binom Nr$. $\square$

**Lemma 10** (`delete_short`, `select_delete`). Let $A$ be a good sample with $|A|=2ks$ and $|F_A|\le ks$. Choose one vertex from each member of $F_A$ (`hitting`) and let $X$ be $A$ minus the chosen vertices. Then $|X|\ge ks$, $\Gamma[X]$ is not $k$-colourable, and every cycle of $\Gamma[X]$ has length greater than $g$.

*Proof.* At most $ks$ vertices are removed. A cycle of $\Gamma[X]$ of length at most $g$ is a cycle of $\Gamma$ inside $U$ (`induced_cycle_long`). By Lemma 6 its support lies in $F$ and inside $A$, so it lies in $F_A$ and lost a vertex, which is impossible. In a $k$-colouring of $\Gamma[X]$ some colour class has at least $|X|/k\ge s$ vertices (`not_colorable`). Since $A$ is good, that class contains a square pair, which is an edge of $\Gamma[X]$. $\square$

*Transport to $\mathbb Z$* (`induced_of_majority`, `induced_of_int_good`). Lemma 4 is proved for subsets of $[N]\subset\mathbb N$. Take $U$ to be the image of $[N]$ in $\mathbb Z$. It has $N=B^2$ elements and diameter below $B^2$ (`range_diameter`). The image map on samples is injective, so the majority is preserved (`cast_majority`). A subset of an image sample pulls back to a subset of the same size (`pullback_image`). A square pair $b=a+d^2$, $d\ge1$, is an edge of $\Gamma$ (`cast_edge`, `edge_of_dense`). Lemma 4 is applied with $2h=s$, so "good" there is "good" here.

## 8. Parameters and assembly (Parameters, Main)

Let $D=2^{4k+5}$, $m$ as in Lemma 2 for this $D$, and $H=2(g+1)\,2^{32}2^g(2k)^g$. Put (`parameters`, `parameters_core`)

$$A_0=4Dm(16Dm^2)^2,\quad u=1+H+A_0+2k,\quad t=2u,\quad R=t^{2g-1},\quad B=t^{2g}=Rt,$$
$$N=B^2,\quad h=Bu,\quad s=Bt=2h,\quad r=4kh,\quad L=2R,\quad Q=8Dm^2L.$$

Then all hypotheses hold:
- $Lh=2R\cdot Bu=B\cdot Rt=N$;
- $4Dm^2L<Q$;
- $4DmQ^2=A_0R^2\le t^2R^2=N$, because $A_0\le u\le t$;
- $H\le u\le kt$, which is the threshold of Lemma 8;
- $r=2kBt\le B^2$, because $B=Rt\ge t^2\ge2kt$.

Lemma 4 gives the good majority (`density_majority`). Sections 5–7 give $X$ (`of_density_majority`, `conjecture_6_4_witness`), and Section 0 finishes (`exists_induced_large_chromatic_girth`). The sample and interval sizes are explicit in $k$, $g$ and the unspecified witness $m$ from Lemma 2. We give no numerical bound for $m$. The proof does not aim at good bounds.

## 9. Relation to other work

**Erdős.** Erdős proved by a probabilistic argument that graphs of large girth and large chromatic number exist (P. Erdős, *Graph theory and probability*, Canad. J. Math. 11 (1959), 34–38, doi:10.4153/CJM-1959-003-9). Erdős removes all edges on short cycles (p. 36). Sections 6–7 use a vertex version inside $\Gamma$, deleting one vertex per short-cycle support so that the remaining graph is induced. The random object is a vertex sample, and the bound on independent sets is replaced by the density statement of Lemma 4. Short cycles are counted through Lemmas 5–7: a cycle is encoded from its largest vertex, and the closing displacement is a difference of two squares.

**Nguyen.** Lemma 4 gives a finite estimate in the square case of H. H. Nguyen, *On two-point configurations in a random set*, Integers 9 (2009), #A03, 41–45 (doi:10.1515/integ.2009.004), Theorem 7. We use the numbering and pagination of arXiv:0811.1312v2 below. Its Theorem 1.7, Lemma 2.1, Claim 2.2 and Theorem 3.1 correspond to Theorem 7, Lemma 8, Claim 9 and Theorem 10 in the journal. Theorem 1.7 (exponent 2) says almost every $r$-subset $R$ of $[n]$ with $r\gg_\delta n^{1/2}$ has a square pair in every subset of at least $\delta|R|$ elements. Here $\delta=1/(2k)$, $r=2kt\sqrt N$, and the failure probability is at most $4^{-h}$. Nguyen derives his theorem from a combinatorial lemma (his Lemma 2.1), which counts square-difference-free sets through an ordered choice of their elements, and from the quantitative Sárközy–Furstenberg theorem (his Theorem 3.1). Our proof takes the same route with two changes. Lemma 3 counts free sets by one fixed-size subset $T$ and its pool, in place of the ordered process. Lemma 2 derives the supersaturation count it needs from the qualitative theorem by averaging along progressions $x+iq^2$, so it does not depend on the quantitative form of the theorem that Nguyen cites.

The following points clarify and repair the printed proof of Lemma 2.1 (arXiv pp. 3–4, journal pp. 43–44). None affects the theorem, and the Lean proof uses neither this lemma nor its ordered count.

1. *Normalisation.* The printed definition $\bar d(G)=e(X,Y)/(|X||Y|)$ is the edge density, asymptotic to $\tfrac23n^{-1/2}$ for the square graph. With that reading the lemma's hypothesis $s\ge C(\alpha)n/\bar d(G)$ requires $s$ of order $n^{3/2}>n$, so the lemma would say nothing. Section 3 uses $\bar d(G)\approx Cn^{1/k}$, the order of magnitude of the mean degree. For these balanced graphs let $\bar d(G)=e([n],[n])/n$, the mean degree on either side. The following argument uses this mean degree throughout.
2. *Eligible vertices in Claim 2.2.* Nguyen's "possible choices" may already incorporate the preceding exclusion of $N_k$. If it means all unchosen vertices passing the increment test, disjointness from $N_k$ does not follow. For precision put $N_0=\emptyset$ and, for $0\le k<s$, let $B=B_{k+1}$ consist of the unchosen vertices outside $N_k$ adding at most $c(\varepsilon)\varepsilon\bar d$ new neighbours. This includes the first choice. Suppose $|B|>\varepsilon n$ (the printed $\ge$ allows equality, where the strict inequality below need not hold). Then $e(B,B)\le\sum_{u\in B}|N(u)\setminus N_k|\le c(\varepsilon)\varepsilon\bar d|B|<c(\varepsilon)|B|^2\bar d/n$, a contradiction. Hence $|B|\le\varepsilon n$.
3. *The final count.* The displayed bound $\sum_{s'\le s/2}\binom{s}{s'}n^{s'}(\varepsilon n)^{s-s'}\le(6\varepsilon)^{s/2}(n)_s$ can fail. At even $s=n$ the central summand alone divided by $(6\varepsilon)^{n/2}n!$ is $\binom n{n/2}n^n/(6^{n/2}n!)$, which grows like $(2e/\sqrt6)^n$ up to polynomial factors by Stirling's formula. The estimate $(n)_s\ge(n-s)^s$ suffices for the printed bound when $s\le(1-\sqrt{2/3})\,n$; this condition is sufficient, not necessary. A count covering the whole range: for $0<\alpha\le1$ take $\varepsilon=\alpha^2/16$. At most $s/2$ choices fall outside their eligible sets by the neighbourhood growth estimate, so at most $2^s\varepsilon^{s/2}n^s$ ordered samples are free. For $s\le n/2$, dividing by $(n)_s\ge(n/2)^s$ gives at most $\alpha^s$. For $s>n/2$ and sufficiently large $n$, the lemma's edge hypothesis with $\varepsilon=1/2$ gives $e(S,S)>0$ whenever $\bar d(G)>0$, so the probability of an empty induced bipartite graph is zero. For $\alpha>1$ the conclusion is immediate.

**Sárközy and Furstenberg.** The density theorem in Section 1 is due independently to A. Sárközy, *On difference sets of sequences of integers. I*, Acta Math. Acad. Sci. Hungar. 31 (1978), 125–149 (doi:10.1007/BF01896079), and H. Furstenberg, *Ergodic behavior of diagonal measures and a theorem of Szemerédi on arithmetic progressions*, J. Analyse Math. 31 (1977), 204–256 (doi:10.1007/BF02813304). Its Lean proof is from the atlas-lean library (github.com/facebookresearch/atlas-lean, commit 5d2bbea27beea4c52237341f01ad734ae807f723, file `MathlibExt/Combinatorics/Additive/Sarkozy.lean`; copyright Meta Platforms, Inc. and affiliates; Apache License 2.0). It is included unchanged with its license and notice.
