# Bollobás–Scott mixed hypergraph bipartitions: a counterexample at rank six and a proof at rank four

This document explains the ten results of the package and ties each step to its Lean declaration. Names are relative to `BollobasScott` unless otherwise indicated. In §5 the unqualified helper names in the proof of Theorem 5.3 are in `Companion`, and in §7 `decompose` is private to `Hub`. Module names refer to `BollobasScott/`. `Challenge.lean` states the ten results and `Solution.lean` proves them. Every hypergraph here is **simple**: a finite set of nonempty vertex sets (`Hypergraph V = Finset (Finset V)`), so no edge is repeated.

**Notation.** $H$ has $m$ edges, $m_j$ of size $j$. For a vertex set $A$, $\operatorname{meet}(A)$ counts the edges meeting $A$ (`meeting`) and $\operatorname{int}(A)$ the edges contained in $A$ (`internal`). For $k$ colours the *benchmark* of one colour class is $\beta_k(H)=\sum_{e\in H}k^{-|e|}$ (`target k H`), the expected number of edges inside one class of a uniformly random $k$-colouring.

## 1. The results

**Unconditional.**

1. `not_bollobas_scott`: display (19) of Bollobás and Scott (2002), stated as Conjecture 1.4 by Lin and Zeng, is false. It fails at rank 6.
2. `arbitrarily_large_counterexamples`: for every $M$ there is a simple hypergraph with $m\ge M$ edges, all of size 3 or 6, both sizes present, in which every bipartition has a class meeting fewer than $\tfrac78m_3+\tfrac{63}{64}m_6-\tfrac m{10000}$ edges.
3. `negative`: for every $k\ge2$ and $1\le s\le r$ with $r\ge2\max(s,3)$, `Good k s r` fails.
4. `positive`: for every $k\ge2$ and $1\le s\le r\le3$, `Good k s r` holds.
5. `positive_four`: `Good 2 1 4`. For every $\varepsilon>0$ and all simple hypergraphs with sufficiently many edges of sizes 1 to 4, some bipartition has at most $\beta_2(H)+\varepsilon m$ edges inside **each** class.
6. `published_four`: `AsymptoticBound 4`, display (19) at rank 4 in its meeting form, with one signed $o(m)$ error.

Here `Good k s r` says: for every $\varepsilon>0$ there is $M$ such that every simple hypergraph with $m\ge M$ edges, all of size in $[s,r]$, has a colouring $V\to\mathrm{Fin}\,k$ with every class containing at most $\beta_k(H)+\varepsilon m$ edges (`Feasible k H (ε*m)`). Classes may be empty.

**Under a restriction.** In items 7–9, for every $\varepsilon>0$ there are $\delta>0$ and $M$, and the restriction is stated with $\delta m$. Item 10 is a finite estimate.

7. `Companion.sharp_threshold`: for $k\ge2$ and $3\le s\le r$, under pair codegrees at most $\delta m$ (`Companion.Good`), the guarantee holds iff $r<2s$.
8. `core_threshold`: for $k\ge2$, $h\ge2$, $1\le s\le h+1$ and $s\le r$, if every nonempty vertex set $T$ lies in at most $\delta m$ edges $e\supseteq T$ with $|e\setminus T|<h$ (`CoreGood`), the guarantee holds iff $r<2(h+1)$.
9. `dense_threshold`: for $k\ge2$, $a\ge1$ and $1\le s\le a+2$, $s\le r$, if $(n+1)^a\le\delta m$ for $n$ vertices (`DenseGood`), the guarantee holds iff $r<2(a+2)$.
10. `Hub.one_heavy_four`: for two colours and edges of sizes 1 to 4, if every vertex other than one vertex $v$ has degree at most $D$, and $D,E\ge0$ with $16m(D+1)\le E^2$, then some bipartition has every class within $\beta_2(H)+E+1$ internal edges. No cutoff on $m$ is needed.

**Two colours: internal and meeting forms.** An edge misses $A$ exactly when it lies in $A^c$, so $\operatorname{meet}(A)+\operatorname{int}(A^c)=m$ (`meeting_add_internal`). With $\beta_2(H)=\sum_j2^{-j}m_j$ and $m=\sum_jm_j$ (`sum_edgeCount`), "each class contains at most $\beta_2+x$ edges" is the same as "each class meets at least $\sum_j(1-2^{-j})m_j-x$ edges" (`feasible_two_iff`). `bollobas_scott_rank` turns the $\varepsilon$–$M$ form into one signed $o(m)$ error: `AsymptoticBound r ↔ Good 2 1 r`. So `positive_four` and `published_four` are two forms of one result. The meeting form of the failure of `Good 2 1 6` is `not_asymptotic_six`; specializing `Conjecture` to rank six then gives `not_bollobas_scott`.

## 2. Binomial Jensen bounds (Counting)

**Lemma 2.1** (`Companion.support`). For all $d,t,n$: $\binom n{d+1}\ge\binom t{d+1}+(n-t)\binom td$ (in Lean without subtraction).

*Proof.* Pascal's rule $\binom{n+1}{d+1}=\binom n{d+1}+\binom nd$ and monotonicity of $\binom nd$ in $n$: induct upward from $t$ when $n\ge t$, downward when $n<t$. $\square$

**Lemma 2.2** (`Companion.choose_sum_bound`). If $x_1,\dots,x_B\in\mathbb N$ and $\sum_ix_i\ge Bt$, then $\sum_i\binom{x_i}{d+1}\ge B\binom t{d+1}$. *Proof.* Sum Lemma 2.1 over $i$. $\square$

## 3. The hub-and-blocks obstruction (Counterexample)

Fix $b\ge1$, $r>b+1$ and positive integers $B,L$. The vertex type `Vertex B L` is a hub $\ast$ (`none`) and $B$ disjoint blocks of $L$ ordinary vertices. `Companion.Obstruction.family B L b r` has the *star*, every $(b+1)$-set containing $\ast$, and the *local edges*, every $r$-subset of one block. Here `Obstruction` abbreviates `Companion.Obstruction`. Counting (`Obstruction.total`, `Obstruction.benchmark`):
$$m=\binom{BL}{b}+B\binom Lr,\qquad \beta_k=\binom{BL}bk^{-(b+1)}+B\binom Lrk^{-r}.$$
For a class with $a_j$ ordinary vertices in block $j$, $\operatorname{int}=[\ast\in A]\binom{\sum_ja_j}{b}+\sum_j\binom{a_j}r$ (`Obstruction.internal_count`). Every pair codegree is at most $rm/(BL)$ (`Obstruction.pair_degree`).

**Proposition 3.1** (`Companion.split_loads`, `Companion.force_cost`, `Obstruction.class_bound`, `Companion.obstruction_graph`). If $t+(k-1)u\le L$, every $k$-colouring has a class $A_i$ with
$$\operatorname{int}(A_i)\ \ge\ \min\Bigl(B\tbinom tr+\tbinom{Bt}{b},\ B\tbinom ur\Bigr).$$
*Proof.* The hub's colour holds at least $Bt$ ordinary vertices, or another colour holds at least $Bu$ (otherwise the total is below $BL$). Apply Lemma 2.2 blockwise; in the first case the hub's colour also contains at least $\binom{Bt}{b}$ star edges. $\square$

## 4. The rank-six counterexample (Counterexample)

Take $b=2$, $r=6$, $k=2$. For $h\ge1$ let $L=10^6h$ and $B=2\cdot10^{20}h^4=L^4/5000$ (`L`, `B`, `blocks_eq`), $N=BL$, and split at $t=460200h$, $u=539800h$, so $t+u=L$. Then $m_3=\binom N2$, $m_6=B\binom L6$.

**Lemma 4.1** (`numerical_gap`). With $T=5004\binom N2+629B\binom L6$:
$$T<40000\Bigl(\tbinom{Bt}2+B\tbinom t6\Bigr),\qquad T<40000\,B\tbinom u6 .$$
*Proof.* Compare everything with the scale $Bh^6$ using $\max(0,n+1-k)^k\le k!\binom nk\le n^k$. The two claims reduce to the integer inequalities $720\cdot5004\cdot10^{32}+629\cdot10^{36}<40000(720\cdot10^{20}\cdot460199^2+460195^6)$ and $<40000\cdot539795^6$, with relative margins about $5.9\cdot10^{-4}$ and $2.5\cdot10^{-4}$, checked by `norm_num` and `omega`. $\square$

The constants come from the target: $\tfrac18+\tfrac1{10000}=\tfrac{5004}{40000}$ and $\tfrac1{64}+\tfrac1{10000}=\tfrac{629}{40000}$.

**Theorem 4.2** (`family_gap`, `explicit_gap`; this is `arbitrarily_large_counterexamples`). For $h=M+1$ the family has $m\ge B\ge h>M$ edges (`blocks_ge`), both layers nonempty, and every cut $A$ has $\min(\operatorname{meet}(A),\operatorname{meet}(A^c))<\tfrac78m_3+\tfrac{63}{64}m_6-\tfrac m{10000}$.

*Proof.* Otherwise, by `feasible_two_iff` and `benchmark_six` (the rank-6 benchmark of this family is $\tfrac78m_3+\tfrac{63}{64}m_6$), both classes would contain at most $\beta_2+m/10000=(5004m_3+629m_6)/40000$ edges. Proposition 3.1 gives a class with more, by Lemma 4.1. $\square$

In words: if the hub's class holds at least $46.02\%$ of the ordinary vertices, its triples (at least $\binom{Bt}2\approx0.212m_3$, far above $m_3/8$) outweigh its shortfall of six-sets; otherwise the other class holds more than $53.98\%$, and by convexity of $\binom{\cdot}6$ its six-sets alone (at least $B\binom u6\approx0.0247m_6$) exceed $m_3/8+m_6/64\approx0.0246m_6$. The choice $B=L^4/5000$ keeps $m_6\approx13.9m_3$.

**Theorem 4.3** (`no_fixed_allowance`, `not_asymptotic_six`, `not_bollobas_scott`). No error $e(m)=o(m)$ and cutoff make the rank-6 bound hold: eventually $|e(m)|\le m/10000$, and Theorem 4.2 beyond both cutoffs is a counterexample. `Conjecture` asserts the bound for every $r\ge2$, in particular $r=6$. $\square$

*Remark (not formalized).* The examples have no edge above size 6, so the bound fails at every fixed $r\ge6$. Their pair codegrees are $O(\sqrt m)$, so the counterexample does not need dense pairs.

## 5. The obstruction for every number of colours (Counterexample)

**Lemma 5.1** (`Companion.cutoff_sign`). Let $k\ge2$, $r\ge2(b+1)$ and $0<z\le Z$ with $Z=\frac{A-b}{2A(rk+2b)}$, $A=\frac{r-1}2$. Put $x=1-(k-1)z(1-bz)$, $y=1+z(1-bz)$. Then $x,y>0$, $x+(k-1)y=k$, and $1+rz<x^r+krz\,x^b$, $1+rz<y^r$.

*Proof.* A second-order Bernoulli bound $(1+w)^r\ge1+rw+\binom r2(1-rv)w^2$ for $w\ge-v$, $0\le v\le1$, with $w=cz(1-bz)$ for $c=1$ and $c=1-k$. The coefficient of $c^2z^2$ is at least $r\bigl(\tfrac{r-1}2(1-rkz)(1-bz)^2-b\bigr)>0$ because $\tfrac{r-1}2>b$, that is $r\ge2b+2$. $\square$

*Why $2(b+1)$.* To second order $y^r=1+rz+r(\frac{r-1}2-b)z^2+\cdots$ and $x^r+krz\,x^b=1+rz+(k-1)^2r(\frac{r-1}2-b)z^2+\cdots$. The star rewards moving ordinary vertices out of the hub's colour; the local edges punish any imbalance. When $r-1>2b$ both moves lose to second order.

**Lemma 5.2** (`Companion.obstruction_parameters`, `Companion.slack`). For $k\ge2$, $b\ge2$, $r\ge2(b+1)$ there are $a,p,q>0$ with $p+(k-1)q=1$, $k^{-r}+ak^{-(b+1)}<p^r+ap^b$ and $k^{-r}+ak^{-(b+1)}<q^r$, arbitrarily large integers $B,L$ with $(BL)^b/b!=a\,BL^r/r!$, and a margin $d>0$ that survives replacing $p,q$ by $p-d,q-d$ and adding $d(1+a)$ on the left. *Proof.* Choose a positive integer $n$ large enough that $a=r!/(b!\,n^{r-b})$ gives $z=ak^{r-b-1}/r\le Z$. Apply Lemma 5.1, divide by $k^r$ and put $p=x/k$, $q=y/k$. Taking $B=M^{r-b}$ and $L=nM^{b-1}$ gives the scale identity. Continuity at zero gives the margin for some $0<d<\min(p,q)$. $\square$

**Theorem 5.3** (`Companion.bad_family`, `Companion.negative_succ`). For $k\ge2$, $b\ge2$, $r\ge2(b+1)$ there is $d>0$ such that for every $\delta>0$ and $M$ some family of Section 3 has $m\ge M$, edge sizes $b+1$ and $r$, pair codegrees at most $\delta m$, $(n+1)^{b-1}\le\delta m$, and no $k$-colouring with every class within $\beta_k+dm$.

*Proof.* Choose the scales large enough that $dL\ge r$. With $t=\lfloor pL\rfloor$, $u=\lfloor qL\rfloor$ (`loads_floor`) and $U=BL^r/r!$: $\beta_k+dm\le(k^{-r}+ak^{-(b+1)}+d(1+a))U$ (`upper_choose`), while $B\binom tr+\binom{Bt}b\ge((p-d)^r+a(p-d)^b)U$ and $B\binom ur\ge(q-d)^rU$ (`lower_choose`, `lower_bulk`, `lower_star`). Proposition 3.1 gives a class above $\beta_k+dm$. Pair codegrees are at most $rm/(BL)$ and the vertex count is small against $m$ for large $B,L$. $\square$

**`negative`** (`interval_failure`). If `Good k s r` held with $r\ge2\max(s,3)$, restricting edge sizes to $[\max(s,3),r]$ (`Good.restrict`) and adding the codegree hypothesis (`Good.sparse`) would contradict Theorem 5.3 with $b=\max(s,3)-1\ge2$ (`Companion.negative`). $\square$

## 6. Rounding through high-degree vertices (Thresholds)

The positive directions of items 4, 7, 8, 9 share one argument, adapting the rounding of Lin and Zeng (arXiv:2610.19800v1, §4, the proof of Theorem 1.5).

**Lemma 6.1** (`Companion.root_jensen`). Let $a_e,b_e\ge0$, integers $1\le d_e\le2h+1$ with $d_e\ge h$ whenever $b_e\ne0$, and $f_\theta(x)=x+\sum_e(a_e+\theta b_e)x^{d_e}$. If $f_p(t)=f_0(x)=f_1(y)=K$ with $0\le p\le1$ and $t,x,y>0$, then $t\le(1-p)x+py$.

*Proof.* For $1\le d\le2h+1$ use two geometric-sum bounds. For $z\ge1$ set aside the constant and pair exponents $j,d-j$ for $1\le j<d$; for $0<z\le1$ pair $j,d-1-j$ for $0\le j<d$. These give $z^d-1\le(z-1)(d+h(z^d-1))$ for $z\ge1$, and $(1-z)z^hd\le1-z^d$ for $0<z\le1$ (AM–GM). With $W=t+\sum_ed_e(a_e+pb_e)t^{d_e}$ and $\beta=\sum_eb_et^{d_e}$ they give $tp\beta\le(x-t)W$ and $(t-y)W\le t(1-p)\beta$; combine with weights $1-p$ and $p$. $\square$ This replaces Lin and Zeng's convexity of the root (their Lemma 4.1, degrees at most 3).

**Proposition 6.2** (`Companion.round_heavy`). Let $k\ge2$, $h\ge1$, and let $D$ be a vertex set such that every edge $e$ has $|e\setminus D|\le2h+1$, and either $|e\setminus D|\ge h$ or $e\cap D=\emptyset$. Then there are a colouring $c$ of $D$ and a positive probability vector $q$ with, for every colour $i$,
$$\sum_{e:\ c(e\cap D)\subseteq\{i\}}q_i^{|e\setminus D|}\le\beta_k+1 .$$
*Proof.* Start with weight $1/k$ on every vertex of $D$ in every colour; each colour's root of $x+\sum_e(\prod_{w\in e\cap D}u(w))x^{|e\setminus D|}=K$ is $1/k$, so the roots sum to 1. Colour $D$ one vertex at a time; Lemma 6.1 and averaging over the $k$ choices keep the sum of roots at least 1. Normalize the final roots. $\square$

**Proposition 6.3** (`Companion.light_round`). If $d,E\ge0$, every vertex outside $D$ has degree at most $d$, all edges have size at most $r$, and $kr\,m\,d\le E^2$, then $c$ extends to all vertices with every class at most the sum above plus $E$. *Proof.* Colour outside $D$ independently with law $q$; the covariance of two edge indicators vanishes unless they share a vertex outside $D$, so $\sum_i\operatorname{Var}X_i\le krmd\le E^2$ and some outcome has every $X_i\le\mathbb EX_i+E$. $\square$

**Assembly** (`Companion.heavy`, `Companion.after_deletion`, `core_of_means`). Given $\varepsilon$, let $D$ be the vertices of degree above $\gamma m$, $\gamma=(\varepsilon/3)^2/(kr)$; then $|D|\le r/\gamma$. Delete the edges that fail the hypothesis of Proposition 6.2; restore them at the end at cost one each. Take $m$ large enough that $1\le\varepsilon m/3$. The unit error in Proposition 6.2, the rounding error in Proposition 6.3 and the cost of restoring deleted edges then each fit within $\varepsilon m/3$, provided at most $\varepsilon m/3$ edges were deleted.

**`core_positive`.** To prove `CoreGood k s r h` for $k\ge2$, $1\le s\le r$, $h\ge1$ and $r\le2h+1$, assume the short-extension bound on $H$. A deleted edge contains a nonempty $T=e\cap D$ with $|e\setminus T|<h$. There are fewer than $2^{|D|}$ such $T$, each with at most $\delta m$ such edges, which is at most $\varepsilon m/3$ for small $\delta$. $\square$

- **`positive`** (`positive_three`, `positive_interval`). For $h=1$ the core hypothesis is automatic in a simple hypergraph: the only extension of $T$ by no vertex is $T$ itself (`core_one_iff`). With $r\le3=2h+1$ this gives `Good k 1 3`, and `Good.restrict` gives every $[s,r]\subseteq[1,3]$. This is the equal-probability, sublinear-error case of Lin and Zeng's Theorem 1.5 (and, for $k=2$, the asymptotic content of their Corollary 1.6). They prove more: positive class weights summing to one and error $O_k(m^{6/7})$.
- **`Companion.sharp_threshold`** (`Companion.pair_boundary`). Small pair codegrees bound every short extension when $s\ge h+1$; with $h=s-1$, `core_positive` gives $r<2s$ good (`Companion.positive`), and Theorem 5.3 with $b=s-1$ gives $r\ge2s$ not good.
- **`core_threshold`** (`core_boundary`). $r\le2h+1$: `core_positive`. $r\ge2(h+1)$: the codegree-restricted guarantee for sizes from $h+1$ (`CoreGood.to_sparse`) contradicts Theorem 5.3 with $b=h$.
- **`dense_threshold`** (`density_boundary`). A core has at most $(n+1)^a$ extensions by at most $a$ vertices (`extensions_bound`), so the density inequality implies the short-extension bound with $h=a+1$; hence `CoreGood k s r (a+1)` implies `DenseGood k s r a`, and `core_positive` covers $r\le2a+3$. When $r\le a$ the density premise cannot hold for $\delta<1$, since a simple hypergraph has fewer than $(n+1)^a$ edges of size at most $a$, so that part of the range is vacuous. For $r\ge2(a+2)$, Theorem 5.3 with $b=a+1$ supplies families with $(n+1)^a\le\delta m$.

## 7. One exceptional vertex at rank four (RankFour)

**`Hub.one_heavy_four`** (`Hub.one_exception`). Split the edges around $v$ (`decompose`): edges avoiding $v$, pairs $\{v,u\}$, traces $e\setminus v$ of larger edges through $v$, and possibly the singleton $\{v\}$, which costs the extra unit. Fix the colour of $v$. Greedily choose disjoint pairs of ordinary vertices inside distinct edges (`Hub.packing`) and build a negatively correlated random colouring of the other vertices from independent blocks of at most two vertices, splitting each chosen pair with a tuned probability. Its expected internal counts meet the budget in both colours (`Hub.budget_mixed_four`). Negative correlation and the degree bound $D$ bound the variance (`Hub.variance_bound`), so some outcome is within $E$ of the expectation in both colours at once (`Hub.star_mixed_four`). `Hub.one_heavy_four_epsilon` is the asymptotic form when all other degrees are $o(m)$.

## 8. The rank-four theorem (RankFourFull)

This section proves `positive_four` and `published_four` (`RankFour.rank_four`, `RankFour.rank_four_published` in `RankFourFull/Complete.lean`). It is an outline of the Lean proof; the Lean files carry every estimate. In §8.1, `incidence_bound`, `energy_bound` and `simultaneous_blocks` are in `Reserve`, and `published_of_finite`, `rank_four_uniform` and `rank_four_interval` are in `RankFour`. From §8.2 on, `Full` and `FiniteSchedule` are relative to `BollobasScott.RankFour`, and unqualified names are in `Full` unless indicated otherwise.

### 8.1 Reduction to a finite expectation problem (Transfer)

**Finite problem** (`RankFour.FiniteProblem`). For every finite simple hypergraph with edges of sizes 1 to 4 and every vertex set $D$ ("hubs") such that no edge lies inside $D$: there are a colouring $b$ and a list of independent random blocks, each of at most two vertices outside $D$, such that the expected number of edges inside each colour is at most $\beta_2(H)$ (`RankFour.PairLaw`).

**Lemma 8.1** (`RankFour.good_of_finite`). `FiniteProblem` implies `Good 2 1 4`.

*Proof.* Given $\varepsilon$, let $\delta=(\varepsilon/2)^2/16$ and $D$ the vertices of degree above $\delta m$; then $|D|\le4/\delta$ (`incidence_bound`). Since $H$ is simple, at most $2^{|D|}\le2^{\lceil4/\delta\rceil}$ edges lie inside $D$, at most $\varepsilon m/2$ once $m$ is large. Apply the finite problem to the other edges. Every block avoids $D$, so its vertices have degree at most $\delta m$, and the block energy is at most $8\delta m^2$ (`energy_bound`), so twice the energy, one term per colour, is at most $16\delta m^2$; a second-moment argument over the independent blocks gives a colouring with both internal counts within $\varepsilon m/2$ of their expectations (`RankFour.round`, `simultaneous_blocks` in `Supplement/Prices.lean`). Restore the deleted edges (`RankFour.restore`). $\square$

Simplicity is used here: with repeated edges, the edges inside $D$ need not be few. `published_of_finite` then gives `AsymptoticBound 4` by `bollobas_scott_rank`. The library also proves the uniform case `Good 2 4 4` and every interval `Good 2 s r` with $1\le s\le r\le4$ (`rank_four_uniform`, `rank_four_interval`).

### 8.2 A failure produces a crossing (Packing, Construction, Crossing)

Suppose the finite problem fails for $(H,D)$; let $A$ be the ordinary (non-hub) vertices. `Full.block_packing` greedily picks disjoint pairs of ordinary vertices, each inside its own *witness* edge (the set $M$). The pair endpoints are *slow*; the other ordinary vertices $U$ are *fast*, and every non-witness edge has at most one fast vertex.

For hub signs $s\in\{\pm1\}^V$ and a shift $t\in[-1,1]$, colour each hub by its sign, each slow vertex red with probability $(1-\mathrm{slow}(t))/2$, each fast vertex with $(1-\mathrm{fast}(t))/2$, and each witness pair jointly, so that it is never entirely of one colour, which colour depending on the sign of $t$ (`BlockPacking`). The shifts are explicit (`Full.tilt`, `Full.slow`, `Full.fast` in `Pricing.lean`):
$$\mathrm{tilt}(x)=\tfrac{53}{125}x+\tfrac{x^3}{20},\quad\mathrm{slow}(x)=x-\mathrm{tilt}(x)(1-x^2),\quad \mathrm{fast}(x)=\max\Bigl(x-(0.23+0.98x)x^3(1-x),\ 1-\tfrac{1-\mathrm{slow}(x)}{1+\mathrm{tilt}(x)}\Bigr)$$
for $x\ge0$, extended oddly. The function `Full.red` (`GraphCost.lean`) bounds the expected number of red internal edges by a sum over edges of $2^{-|e|}$ times hub factors $\prod(1+s_i)$ and an ordinary factor. For $j$ ordinary vertices of which $f$ are fast, this factor is $(1-\mathrm{slow}(t))^{j-f}(1-\mathrm{fast}(t))^f$ on unmarked edges and $4\max(-\mathrm{slow}(t),0)(1-\mathrm{fast}(t))^{j-2}$ on witness edges (`ordinaryCost`, `markedCost`); the blue bound is the red bound at the reversed state $(-s,-t)$. If both are at most $\beta_2$ for some $(s,t)$, the blocks realize a `PairLaw` (`BlockPacking.realize`). So failure means: for every $s$ and $t$, red or blue exceeds $\beta_2$.

**Lemma 8.2** (`Full.failed_crossing`, `Full.failure_of_no_law`). There is a shift $x(s)\in(-1,1)$ for each $s$ at which red and blue are equal and both strictly above $\beta_2$. It is odd under reversal and nondecreasing in each hub sign, and the feedback $u(s)=\mathrm{tilt}(x(s))$ is not identically zero.

*Proof.* The red-minus-blue difference is continuous (`red_ct`), negative at $t=1$ (`red_endpoint`) and monotone in the signs (`red_inc`); `select_crossing` picks a monotone, odd crossing. At identically zero feedback, fair independent hub signs at $t=0$ would meet the budget (`red_fair`, `fair_state`). $\square$

### 8.3 A self-consistent stationary law (Law, Schedule, Chain, ChainFamily, BoxMap)

Consider the spin chain on $\{\pm1\}^V$ that flips coordinate $i$ at rate $l_i(1+B_is_iu(s))/2$ (`Full.jump`, `Full.gen`). The rate $l_i$ and bias $B_i\in[1,2]$ are continuous functions of a score $d_i$ (`FiniteSchedule.rate`, `FiniteSchedule.bias`). Since $|u|\le0.474$ (`tilt_bound`), all flip rates are positive.

- For every score vector the chain has a unique stationary law, positive, reversal-symmetric and continuous in the scores (`Chain.exists_balanced`, `Chain.stationary_unique`, `Chain.family_continuous`, `Chain.family`).
- Self-consistency asks for scores $d_i=\mathbb E[s_iu]/\mathbb E[u^2]$ under the law they determine. The scores lie in a box of radius $1/\min\{|u|:u\neq0\}$ (`score_bound`); the map from proposed to computed scores is continuous, and a fixed point exists by the cubical fixed point theorem (`closed_box`, from harfe's cubical Sperner lemma in `RankFourFull/Box`). This gives $\mu$ with `Fixed u μ` (`fixed_of_family`, `Full.self_consistent`), and $v=\mathbb E_\mu u^2\le0.225$ (`Fixed.cap`).

From stationarity, with these rates, `Fixed.moments`, `Fixed.floor`, `Fixed.double` and `Fixed.cubic` (`Law.lean`, `Covariance.lean`) bound the pair moments $\mathbb E s_is_j$, the covariances $c_i=\mathbb E s_iu\ge-v$, and the triple terms in units of $v$; `FiniteSchedule.PairEq.pay` and `FiniteSchedule.triple` give the per-core estimates. A monotone resolvent (`Solves.increasing` in `Comparison.lean`) is the tool for the covariance bounds. The mixed moment lemma (`Mix.mixed` in `MixedNorm.lean`) bounds $\mathbb E[u\,F]$, for $F$ a nonnegative combination $\sum_ew_e\prod_{i\in A_e}s_i$ of distinct one-hub and three-hub spin products of the admitted types, by $\sqrt v\,\|w\|_2$ plus $\tfrac85v$ times a mass term, independently of the number of hubs.

### 8.4 Pricing every edge (Assembly, Partition and the payment modules)

Price each state by $\mathrm{price}(x)=(1+\mathrm{tilt}\,x)/(1-\mathrm{slow}\,x)$ at its crossing (`Full.price`). Strict failure at every state gives
$$\mathbb E_\mu[\mathrm{price}\cdot\mathrm{red}]>\mathbb E_\mu[\mathrm{price}]\,\beta_2 .$$
`bill_id` writes the difference as a sum over edges of `edgeBill`, so it suffices to bound the total bill, grouping slow leaves with witnesses, to prove $\sum_e\mathrm{edgeBill}(e)\le0$ (`Failure.payment`). `Failure.contradiction` then contradicts strict failure, which proves `FiniteProblem` (`finite_of_checks`, `finite_of_scalar`, `RankFour.rank_four_finite`).

The edges are paid by type (`Partition.lean`).

- **Slow leaves and witnesses** (`Failure.leaf_payment`, `Fixed.pay_leaves_and_witnesses`). An edge with one ordinary vertex, slow, costs a correlation of its hub core with $u$. Each witness supplies at most two slow vertices, so in a simple hypergraph the leaves on any one-hub core weigh at most $8H$ and those on any three-hub core at most $2H$, where $H$ is the total witness weight (`column_caps`). The mixed moment lemma bounds the total correlation (`Fixed.mixedBound`, `Fixed.pay_leaves`), and the witness savings pay for it (`witness_budget`, `Fixed.witness_credit`).
- **Fast single leaves** (`Fixed.pay_fast`): $\mathrm{price}\cdot(1-\mathrm{fast})\le1$, and the bare hub factor has mean at most $1+3v$ (`Fixed.bare`).
- **Non-witness edges with two or more ordinary vertices** (`Fixed.pay_multi`, `Fixed.offset_nonpos`). The exceptional type with two hubs, two ordinary vertices and one fast vertex uses a two-spin energy inequality from stationarity (`Fixed.exceptional`, `Stationary.energy`).

### 8.5 Scalar certificates (ScalarRows, Polynomial, CertEval, RealWitness)

All remaining inputs are one-variable inequalities in the shift $x\in[0,1)$, collected in `ScalarChecks` (`ScalarRows.lean`): the premium bound $\tfrac{16}5\mathrm{tilt}(x)^2\le\mathrm{premium}(x)$, the fast-leaf bound, and finitely many rows for multi-vertex edges and witnesses indexed by the hub count, ordinary count and hub spin sum. `Cert.verified` (`RealWitness.lean`) proves them with exact integer polynomial certificates. On an interval $a\le128x<b$ put $z=(128x-a)/(b-128x)\ge0$, so $x=(a+bz)/(128(1+z))$; clear the positive denominators and check that all coefficients are nonnegative (`Cert.sound`). The premium bound is checked on $0\le128x<128$. The fast shift is the larger of a polynomial and a ratio: the polynomial branch is checked on $0\le128x<64$ and the ratio branch on $63\le128x<128$, split at 32 and 95 when needed (`Cert.pass`). Sign checks select the polynomial below 63 and the ratio from 64 on; in the overlap both are certified and the larger is used (`Cert.branch`). Every row is checked on both branches (`Cert.rows_checked`). The check is a kernel computation on integers; no floating-point computation or external solver enters the proof.

## 9. How the Lean statements read the sources

- **Hypergraphs.** `Hypergraph V` is `Finset (Finset V)` on a finite type in `Type`: simple, with edges of size at least 1 by the size hypotheses. Display (19), Conjecture 1.4 and display (14) do not specify whether edges may repeat. Lin and Zeng use simplicity in the proof of Theorem 1.5 (p. 10). For the disproof this is a strengthening: the simple examples also refute a version allowing repeated edges. **The positive results (items 4–10) are proved for simple hypergraphs only.** The rank-four reduction uses simplicity (Section 8.1).
- **Cuts and colourings.** A bipartition is any $A$ and its complement; a colouring is any map $V\to\mathrm{Fin}\,k$. Empty classes are allowed. Failure with empty classes allowed implies failure when both must be nonempty; for the upper bounds, empty classes are harmless.
- **The conjecture** (`Guarantee`, `AsymptoticBound`, `Conjecture`). For every $r\ge2$ there are a signed error $e(m)=o(m)$ and a cutoff $M$, both depending on $r$, such that every simple hypergraph with $m\ge M$ edges of sizes $1,\dots,r$ has a bipartition with both classes meeting at least $\sum_{j\le r}(1-2^{-j})m_j+e(m)$ edges. Lean writes $r$ for the maximum edge size ($k$ in (19), $r$ in Conjecture 1.4). The cutoff does not change the assertion, since $e(m)=-m$ below $M$ makes the bound trivial there. Rank 1 alone holds by splitting the singletons evenly, so requiring $r\ge2$ loses nothing.
- **`Good k s r`** fixes $k,s,r$, then $\varepsilon$, then one cutoff $M$ for all hypergraphs. The restricted predicates (`Companion.Good`, `CoreGood`, `DenseGood`) choose $\delta>0$ after $\varepsilon$ and before $M$ and $H$. The meaning of "codegrees $o(m)$ give error $o(m)$" is this uniform order.
- **The $k$-colour results** (items 3, 4, 7–9) concern the natural $k$-class internal-edge form $\beta_k+o(m)$ of the mixed question. The general interval predicate `Good k s r` and the three restricted predicates are this package's formulations. The mixed $k$-class internal-edge bound itself is older: for sizes 1 and 2, Bollobás and Scott (2002, p. 17) ask for $m_1/k+m_2/k^2+O(\sqrt m)$, and Ma, Yen and Yu prove the sublinear version with error $O(m_2^{4/5})$ ([Theorem 4.4](https://people.math.gatech.edu/~yu/Papers/mixedpartition.pdf#page=20)). [Hou and Zeng](https://doi.org/10.1017/S0963548316000274) obtain the requested $O_k(\sqrt m)$ error; for sizes up to 3 it is Lin and Zeng's Theorem 1.5 with $p_i=1/k$.

## 10. Related work

- **Origin.** B. Bollobás and A. D. Scott, [*Judicious partitions of hypergraphs*](https://doi.org/10.1006/jcta.1996.2744), J. Combin. Theory Ser. A 78 (1997), 15–31, prove the case $r=3$ (Theorem 1, Corollary 2) and propose the generalization as Conjecture 8. The [author's copy](https://people.maths.ox.ac.uk/scott/Papers/hyperjud.pdf) (p. 19) prints "3-uniform" there despite the variable $r$ and the denominator $k^r$; we follow the explicit $r$-uniform restatement in display (14) of the 2002 paper: for fixed $k$ and $r$, at most $m/k^r+o(m)$ edges in each of $k$ classes. Their Conjecture 9 asks for $m/2^r$ with no error term; we address the asymptotic bound only. Their survey [*Problems and results on judicious partitions*](https://doi.org/10.1002/rsa.10062), Random Structures Algorithms 21 (2002), 414–430, restates the conjecture as display (14) (p. 11 of the [author's version](https://people.maths.ox.ac.uk/scott/Papers/judprob.pdf)), adding that "for $r\ge4$ virtually nothing is known", and asks on p. 16 whether a mixed bound can be improved to (19). S. Lin and Q. Zeng, [*On several judicious partitioning problems of graphs and hypergraphs*](https://arxiv.org/abs/2610.19800v1), arXiv:2610.19800v1 (2026), state (19) as Conjecture 1.4.
- **The uniform conjecture at $r=4$.** Restricted to 4-uniform hypergraphs, `positive_four` is display (14) for $k=2$, $r=4$, for simple hypergraphs (`rank_four_uniform`). J. Hou, S. Wu, Q. Zeng and W. Zhu, [*The Bollobás–Scott conjecture for 4-uniform hypergraphs*](https://doi.org/10.1137/17M1128484), SIAM J. Discrete Math. 32 (2018), 505–521, claimed (14) for $r=4$ and all $k$. Their [2020 erratum](https://doi.org/10.1137/20M1360505), SIAM J. Discrete Math. 34 (2020), 2583–2584, reports that the key Lemma 4 is false "even in the case $k=2$" and that the conjecture "remains open for $r\ge4$ and seems difficult"; the gap was found by H. Spink and M. Tiba, [*Judiciously 3-partitioning 3-uniform hypergraphs*](https://doi.org/10.1002/rsa.20908), Random Structures Algorithms 56 (2020), 1205–1221. Lin and Zeng, [*Judicious $r$-partitions of $r$-uniform hypergraphs*](https://arxiv.org/abs/2611.13660), arXiv:2611.13660v1 (10 Nov 2026), say of the bipartition form $m/2^r+o(m)$: "This conjecture remains open in general."
- **A different 4-uniform question.** Lin and Zeng (arXiv:2610.19800v1, Theorem 1.10 and Corollary 1.11) partition every simple 4-uniform hypergraph with $m\ge1$ edges into **four** classes each **meeting** at least $37m/64-O(m^{8/9})$ edges (Theorem 1.10); for sufficiently large $m$, Corollary 1.11 gives $4m/7$, the Bollobás–Thomason bound for $r=4$. Display (14) at $k=2$ instead bounds the number of edges **contained** in each of two classes.
- **Rank 2.** J. Ma, P.-L. Yen and X. Yu, [*On several partitioning problems of Bollobás and Scott*](https://doi.org/10.1016/j.jctb.2010.06.002), J. Combin. Theory Ser. B 100 (2010), 631–649, proved the rank-two case; J. Hou and Q. Zeng, [*Judicious partitioning of hypergraphs with edges of size at most 2*](https://doi.org/10.1017/S0963548316000274), Combin. Probab. Comput. 26 (2017), 267–284, gave the error term. Immediately after (19) Bollobás and Scott also ask about $(m_1-1)/2+2m_2/3$, proved by J. Haslegrave, [arXiv:0911.0563](https://arxiv.org/abs/0911.0563), Theorem 5.
- **Rank 3.** Y. Zhang, Y. C. Tang and G. Y. Yan, [*On judicious partitions of hypergraphs with edges of size at most 3*](https://doi.org/10.1016/j.ejc.2015.03.015), European J. Combin. 49 (2015), 232–239, proved a weaker version; Lin and Zeng (arXiv:2610.19800v1, Theorem 1.5, Corollary 1.6) proved it with error $O(m^{6/7})$ and positive class weights summing to one. `positive` is a weaker consequence of their theorem; its proof adapts their §4 (Section 6).
- **Codegree and uniform-layer results.** Lin and Zeng, [arXiv:2610.09864](https://arxiv.org/abs/2610.09864), improve the 3-uniform error to $O_k(m^{2/3})$, treating small and large codegree separately, and their Theorem 1.4 bounds the triples inside each class of a bipartition. J. Hou, S. Wu and G. Yan, [*On judicious partitions of uniform hypergraphs*](https://doi.org/10.1016/j.jcta.2016.02.004), J. Combin. Theory Ser. A 141 (2016), 16–32, prove a weaker bound for uniform hypergraphs. J. Jin and B. Xu, [*Bounds for $l$-tuples in judicious partition of hypergraphs and graphs*](https://doi.org/10.1360/SCM-2017-0605), Sci. Sin. Math. 49 (2019), 1063–1074, obtain the uniform meeting bound when $\Delta=o(m)$. When the maximum degree is $o(m)$, the bound $\beta_k+o(m)$ follows for every size range from a random colouring and a second-moment bound (Section 6 with no heavy vertices).
- **Read only in part, or not read.**
  - Y. C. Tang, X. Xu and G. H. Wang, [*Judicious bisection of hypergraphs*](https://doi.org/10.1007/s10114-016-4736-8), Acta Math. Sin. (Engl. Ser.) 32 (2016), 579–584. Only the abstract could be read: a hypergraph with $m_i$ edges of size $i\le k$ has a *bisection* in which each class spans at most $\sum_im_i/2^i+o(m)$ edges, when it is "dense enough" or when $\Delta=o(n)$ and there are no isolated vertices. The abstract gives no numerical density condition, so it may overlap the positive direction of `dense_threshold` for $k=2$; we make no novelty claim for that direction. (Our rank-six example has a hub of degree $\Theta(m)$.)
  - S. Wu and J. Hou, [*Partitioning dense uniform hypergraphs*](https://doi.org/10.1007/s10878-017-0153-x), J. Comb. Optim. 35 (2018), 48–63. According to the publisher's abstract, Wu and Hou prove the uniform bound $m/k^r+o(m)$ in every class for fixed $r\ge3$, $k\ge2$ and $m=\Omega(n^{r-3+\epsilon})$ for any fixed $\epsilon>0$. In particular this covers 4-uniform hypergraphs with $m=\Omega(n^{1+\epsilon})$, which overlaps the uniform part of the positive density result and of `positive_four`. At $r=4$, $m/n\to\infty$ alone need not give that polynomial margin, and the abstract gives neither the unrestricted case nor a mixed threshold. Only the abstract was available; we make no novelty claim for those directions.
  - Q. Hu and B. Xu, [*A note on judicious partition of hypergraphs*](https://doi.org/10.1016/j.disc.2026.115349), Discrete Math. 350 (2027), 115349. The full paper was not available (publisher page refused access; no arXiv or author version found). The [zbMATH summary](https://zbmath.org/08274563) reports a special case of a 2002 Bollobás–Scott question on mixed hypergraphs, without saying which. It may overlap `positive`, `dense_threshold`, `positive_four` or `published_four`; we make no novelty claim for those results.
  - The survey S. Wu and J. Hou, [*Graph partitioning: an updated survey*](https://doi.org/10.1080/09728600.2022.2148589), AKCE Int. J. Graphs Comb. 20 (2023; online 2022), 9–19, could not be read.
- **Prior-work search.** An AI literature and prior-work search (OpenAlex and Semantic Scholar citation lists of each source paper, arXiv full text, the authors' pages, MathOverflow, GitHub code search, formal-conjectures and the Palomar registry, as of 2026-12-15) found no earlier counterexample or disproof of (19) at any rank, no earlier proof of (14) for all simple 4-uniform hypergraphs at $k=2$ (the unrestricted 2018 claim was withdrawn, as above), and no formalization of either; formal-conjectures states (14) with an open placeholder. This is not a claim of priority, and the three works above were not fully read.
