# Odd regular graphs decompose into at most n − 1 two-regular subgraphs and edges

**Theorem.** Let $G$ be a finite simple graph on $n\ge 1$ vertices that is $(2k+1)$-regular for some $k\ge 0$. Then the edge set of $G$ can be partitioned into at most $n-1$ nonempty parts, each of which is a single edge or a 2-regular subgraph. That is, $f_{re}(G)\le n-1$.

This is Conjecture 6.4 of S. Akbari, J. Aloni, A. Beikmohammadi and A. Clow, [*Tight bounds for cycle-edge decompositions and covers*](https://arxiv.org/abs/2509.01901v2), arXiv:2509.01901v2 (2025). We use their definitions from §1. A decomposition is a partition $E_1,\dots,E_m$ of $E(G)$ such that each graph $(V(E_i),E_i)$ is in the allowed family, where $V(E_i)$ is the set of vertices incident to $E_i$. A 2-regular part may be disconnected, so it is a vertex-disjoint union of cycles, and it need not span $G$. Positive order is needed only because $n-1$ would be negative for the empty graph. Section 6 says how this relates to earlier work.

**Notation.** For an edge set $J$ and a vertex $x$, write $d_J(x)$ for the number of edges of $J$ containing $x$, and $\partial J$ for the set of vertices with $d_J(x)$ odd. An edge set $J$ is **all-odd** if $\partial J=V$. An edge set $P$ is 2-regular exactly when $d_P(x)\in\{0,2\}$ for every $x$. Throughout, $E=E(G)$ and $d=2k+1$.

## 1. Reduction to a parity budget

**Lemma 1 (assembly).** Let $k\ge 1$. If $G$ has an all-odd edge set $J$ with $|J|+k+1\le n$, then $f_{re}(G)\le n-1$.

*Proof.* Every vertex has $d_J(x)$ odd, so $d_J(x)\ge 1$. In $H=E\setminus J$ every vertex has degree $2k+1-d_J(x)$, which is even and at most $2k$. Lemma 2 below splits $H$ into $k$ pairwise disjoint edge sets $P_1,\dots,P_k$ covering $H$, each 2-regular. Discard the empty ones and add each edge of $J$ as a part of its own. The result is a partition of $E$ into nonempty parts, each a single edge or 2-regular, with at most $|J|+k\le n-1$ parts. $\square$

So the conjecture for $k\ge1$ reduces to a bound on the smallest all-odd edge set: it suffices that some all-odd $J$ has $|J|\le n-k-1$. Section 3 proves this bound.

## 2. Splitting an even edge set

**Lemma 2 (even splitting).** Let $H$ be a set of edges of a simple graph in which every vertex has even degree at most $2k$. Then $H$ is the disjoint union of $k$ edge sets $P_1,\dots,P_k$, some possibly empty, with $d_{P_i}(x)\in\{0,2\}$ for all $i$ and $x$.

This is the splitting step of Theorem 1.5 of Akbari et al., a generalisation of Petersen's 2-factor theorem: pad a bipartite double cover of an orientation of $H$ to a $k$-regular bipartite multigraph, split it into perfect matchings, and read each matching back as a 2-regular part. We follow that plan in three steps. We obtain the balanced orientation from Hall's theorem rather than from Eulerian circuits, so no connectivity is needed. The printed proof takes one Eulerian circuit of the whole graph and pads each vertex with $\Delta/2-\deg v$ copies. A disconnected even graph needs one circuit per component, and the padding count should be $(\Delta-\deg v)/2$. Neither point affects the theorem, and neither arises below.

**Step 2a (balanced orientation).** Give each vertex $x$ exactly $d_H(x)/2$ *slots*. For any set $B\subseteq H$ of edges, the slots at the endpoints of $B$ number

$$\sum_{x\in V(B)} \tfrac12 d_H(x)\ \ge\ \sum_{x}\tfrac12 d_B(x)\ =\ |B|.$$

By Hall's theorem each edge can be matched to its own slot at one of its endpoints. There are $\sum_x d_H(x)/2=|H|$ slots in all, so every slot is used. Orient each edge away from the endpoint whose slot it received, its *tail*. Then every vertex has out-degree $d_H(x)/2$ and in-degree $d_H(x)-d_H(x)/2=d_H(x)/2$.

**Step 2b (splitting a regular table).** Let $A$ be a $V\times V$ matrix of natural numbers whose rows and columns all sum to $k$. Then $A$ is a sum of $k$ permutation matrices. For $k=0$, every entry is zero, so the empty sum suffices. For $k>0$, a set $X$ of rows carries mass $k|X|$. All of it lies in the columns $N(X)$ where those rows have positive entries, and each column carries mass $k$, so $|N(X)|\ge|X|$. Hall's theorem gives a permutation $p$ with $A_{x,p(x)}>0$ for all $x$. Subtracting its permutation matrix leaves row and column sums $k-1$. Induct on $k$.

**Step 2c (projection).** Put $A_{xy}=1$ if $xy\in H$ is oriented from $x$ to $y$, and $A_{xy}=0$ otherwise, for $x\ne y$. Put $A_{xx}=k-h(x)$, where $h(x)=d_H(x)/2\le k$ is the out-degree and the in-degree. All row and column sums are $k$. Step 2b writes $A=\sum_{i=1}^k Q_{p_i}$ for permutations $p_1,\dots,p_k$. Let $P_i$ be the set of edges $\{x,p_i(x)\}$ over the vertices $x$ that $p_i$ moves.

- A permutation $p_i$ has no 2-cycle: $p_i(x)=y$ and $p_i(y)=x$ with $x\ne y$ would need $A_{xy}\ge1$ and $A_{yx}\ge1$, but each edge is oriented only one way.
- So a moved vertex $x$ lies on exactly two edges of $P_i$, namely $\{x,p_i(x)\}$ and $\{p_i^{-1}(x),x\}$, and these are distinct. A fixed vertex lies on none. Hence $d_{P_i}(x)\in\{0,2\}$.
- For $x\ne y$ the number of $i$ with $p_i(x)=y$ is $A_{xy}$. So every edge of $H$ lies in exactly one $P_i$, in the direction of its orientation, and the $P_i$ contain no other edges.

This proves Lemma 2. $\square$

## 3. The singleton budget

**Proposition 3 (connected budget).** Let $k\ge 1$ and let $G$ be a connected $(2k+1)$-regular graph on $m$ vertices. Then $G$ has an all-odd edge set $J$ with $|J|+k+1\le m$.

The proof starts from a long cycle and grows outwards, keeping a supply of edges from which every even parity demand can be met.

**Flexible edge sets.** For a vertex set $U$, an edge set $F$ of $G$ with both ends of every edge in $U$ is *flexible on $U$* if every $T\subseteq U$ of even size equals $\partial D$ for some $D\subseteq F$.

**Lemma 4 (extension).** If $F$ is flexible on $U$, $u\in U$, $z\notin U$ and $uz\in E$, then $uz\notin F$ and $F\cup\{uz\}$ is flexible on $U\cup\{z\}$.

*Proof.* The edge $uz$ is new because $z\notin U$. Let $T'\subseteq U\cup\{z\}$ have even size. If $z\notin T'$, solve $T'$ inside $F$. If $z\in T'$, put $T=T'\triangle\{u,z\}$. This is a subset of $U$ of even size. Solve $T=\partial D$ with $D\subseteq F$. Adding $uz$ flips the parity at $u$ and at $z$ only, so $\partial(D\cup\{uz\})=T'$. $\square$

**Lemma 5 (a cycle is a seed).** Let $v_0,\dots,v_j$ be distinct vertices with $v_iv_{i+1}\in E$ for $i<j$, let $j\ge2$ and let $v_jv_0\in E$. Let $S=\{v_0,\dots,v_j\}$ and let $C$ be the $j+1$ edges of the closed cycle. Then $|C|=|S|=j+1$, $d_C(x)=2$ on $S$ and $0$ off $S$, and $C$ is flexible on $S$.

*Proof.* The empty set is flexible on $\{v_0\}$. Lemma 4 adds $v_1,\dots,v_j$ one at a time along the path, so the path edges are flexible on $S$. The closing edge $v_jv_0$ is not a path edge because the vertices are distinct and $j\ge2$. Adding an edge to a flexible set keeps it flexible. The incidence counts follow. $\square$

A cycle together with Lemma 5's data is called a *seed* $(S,C)$.

**Lemma 6 (long seed).** If $V\neq\emptyset$ and every vertex has degree at least $\delta\ge2$, there is a seed $(S,C)$ with $|C|\ge \delta+1$.

*Proof.* Take a path $v_0,\dots,v_p$ with the most vertices. Every neighbour of $v_0$ lies on it, or the path could be extended at $v_0$. So $v_0$ has at least $\delta$ neighbours among $v_1,\dots,v_p$. Let $v_j$ be the one with the largest index. Then $j\ge\delta\ge 2$, and $v_0,\dots,v_j$ closes to a cycle with $j+1\ge\delta+1$ edges. Lemma 5 makes it a seed. $\square$

No connectivity or regularity is used here.

**Lemma 7 (growth).** If $G$ is connected and $(S,C)$ is a seed, there is an edge set $F\supseteq C$ that is flexible on all of $V$ and has $|F|=|V|$.

*Proof.* Start with $U=S$ and $F=C$, so $|F|=|U|$. While $U\ne V$, connectivity gives an edge $uz$ with $u\in U$ and $z\notin U$: take the first edge leaving $U$ on a walk from $U$ to an outside vertex. Lemma 4 adds $z$ to $U$ and $uz$ to $F$, which keeps $|F|=|U|$ and keeps $F$ flexible. $\square$

**Lemma 8 (pricing).** In the situation of Lemma 7, every $T\subseteq V$ of even size equals $\partial J$ for some $J\subseteq F$ with $2|J|+|C|\le 2|V|$.

*Proof.* Choose $D\subseteq F$ with $\partial D=T$. Let $D'=D\triangle C=(C\setminus D)\cup(D\setminus C)$. Since every vertex has even degree in $C$, $\partial D'=\partial D=T$. Now

$$|D|+|D'|=\big(|D\cap C|+|D\setminus C|\big)+\big(|C\setminus D|+|D\setminus C|\big)=|C|+2|D\setminus C|,$$

and $|D\setminus C|+|C|\le |F|=|V|$ because $D\setminus C$ and $C$ are disjoint subsets of $F$. So $|D|+|D'|\le 2|V|-|C|$. The smaller of $D$ and $D'$ satisfies the bound. $\square$

*Proof of Proposition 3.* Every vertex has degree $2k+1\ge 3$, so Lemma 6 gives a seed with $|C|\ge 2k+2$. Lemma 7 extends it to $F$. By handshaking, $(2k+1)m=2|E|$, so $m$ is even. Lemma 8 with $T=V$ gives an all-odd $J$ with $2|J|\le 2m-|C|\le 2m-2k-2$, that is, $|J|+k+1\le m$. $\square$

**Corollary 9 (global budget).** Let $k\ge1$ and let $G$ be a $(2k+1)$-regular graph on $n\ge1$ vertices with $c\ge1$ components. Then $G$ has an all-odd edge set $J$ with $|J|+k+1\le n$.

*Proof.* Each component is a connected $(2k+1)$-regular graph on $m_i$ vertices. Proposition 3 gives an all-odd $J_i$ inside it with $|J_i|\le m_i-k-1$. Edges of different components share no vertex, so $J=\bigcup_i J_i$ is all-odd. Its size is at most $\sum_i (m_i-k-1)=n-c(k+1)\le n-k-1$. $\square$

## 4. Proof of the theorem

If $k\ge1$, Corollary 9 supplies the budget of Lemma 1, so $f_{re}(G)\le n-1$.

If $k=0$, $G$ is a perfect matching. Each edge as its own part gives a decomposition with $|E|=n/2$ parts by handshaking. Since $n\ge1$ and $n=2|E|$, $n\ge2$, so $n/2\le n-1$.

In both cases there is a decomposition with at most $n-1$ parts, so the least number of parts, $f_{re}(G)$, is at most $n-1$. $\square$

## 5. Remarks (not formalized)

- **An exact formula.** Let $\tau(G)$ be the least size of an all-odd edge set. For $k\ge0$ and $n\ge1$, $f_{re}(G)=\tau(G)+k$. For $k=0$, every part is a singleton and $E(G)$ is the only all-odd edge set, so both quantities equal $n/2$ by Section 4. For $k\ge1$, the construction in the proof of Lemma 1 applied to a smallest all-odd set gives $f_{re}(G)\le\tau(G)+k$. Conversely, in any decomposition the singleton parts form an all-odd set, so there are at least $\tau(G)$ of them. If there are at least $k$ two-regular parts in addition, the total is at least $\tau(G)+k$. With fewer than $k$ two-regular parts, each vertex would meet at least three singleton edges, giving at least $3n/2>n-1$ parts; by Section 4 such a decomposition cannot be optimal. Thus $f_{re}(G)=\tau(G)+k$, and the theorem is equivalent to $\tau(G)\le n-k-1$, which is Corollary 9 for $k\ge1$ and Section 4 for $k=0$.
- **Sharpness.** In $K_{2k+2}$ an all-odd edge set has at least $n/2=k+1$ edges, since every vertex meets one, and a perfect matching attains this. So $\tau(K_{2k+2})=k+1$, and the formula above gives $f_{re}(K_{2k+2})=2k+1=n-1$.
- An exhaustive computation of $f_{re}$ over all cubic and quintic graphs of even order at most 10 (94 graphs, connected or not) agreed with $\tau+k$ in every case, with equality to $n-1$ only for $K_4$ and $K_6$. This was a check during the research, not part of the proof.

## 6. Relation to earlier work

The parts of this argument that others had are credited here. This package makes no priority claim for them.

- **The source paper.** In §6, Akbari et al. note the perfect-matching case: the matching gives $n/2$ singleton edges and Theorem 1.5 splits the remaining $2k$-regular graph into $k$ parts. Simplicity gives $n\ge2k+2$, hence $n/2+k\le n-1$. Their Theorem 1.3 already covers cubic graphs, including $K_4$, with the stronger cycle-and-edge bound (single cycles instead of arbitrary 2-regular parts). Theorems 3.1 and 1.5 imply the quintic case. Theorem 3.1 says that a connected graph of order $m$ with a cycle is an even subgraph plus at most $m-3$ edges, unless it is $K_4$ with trees attached. A connected 5-regular component of order $m$ contains a cycle, and the exception is impossible: a nontrivial attached tree gives a leaf, and bare $K_4$ is cubic. So removing at most $m-3$ singleton edges leaves an even subgraph whose degrees are even and at most four, and Theorem 1.5 splits it into at most two 2-regular parts, giving at most $m-1$ parts. Summing the component bounds gives at most $n-1$ parts. This quintic consequence is a deduction implicit in the paper, not a separate statement of it. Lemma 2 adapts their Theorem 1.5.
- **Cubic graphs.** I. Choi, R. Kim, A. V. Kostochka, B. Park and D. B. West, [*Largest 2-regular subgraphs in 3-regular graphs*](https://doi.org/10.1007/s00373-019-02021-6), Graphs and Combinatorics 35 (2019) 805–813 (arXiv:1903.08795), determine how large a 2-regular subgraph every cubic graph has. By their Corollary 1.2, a simple cubic component of order $m\ge4$ has a 2-regular subgraph on at least $\min\{m,\lceil5(m+2)/6\rceil\}\ge m/2+2$ vertices, and it has as many edges. Using it as one part leaves at most $3m/2-(m/2+2)=m-2$ singleton edges. Sum over components.
- **The parity reduction.** A public report dated September 2026 in the GitHub repository [xiaoyuyu6420/erdos184-ai-campaign](https://github.com/xiaoyuyu6420/erdos184-ai-campaign/blob/d44657b9d78786cb00ea5e66f347327d38ea1cc3/front_tre/attack_tre.md) (file `front_tre/attack_tre.md`, commit `d44657b9`) addresses Conjecture 6.4 directly. It proves the reduction $f_{re}\le p+k$, where $p$ is the least size of an all-odd spanning edge set, which is the intermediate bound in the proof of our Lemma 1. It gives the exact formula $f_{re}(G)=\min_H(|E(G)\setminus E(H)|+\Delta(H)/2)$ over even subgraphs $H$, and obtains $f_{re}(G)=p(G)+1$ in the cubic case. It states the target $p(G)\le n-k-1$, proves it for cubic graphs using Theorem 1.3 of Choi et al., and tests higher-degree examples without proving the bound for all $k\ge2$. We found this report after our proof was complete and did not use it.
- **What this package adds.** A uniform proof of the singleton budget $\tau(G)\le n-k-1$ for every odd degree, by a long cycle and parity growth for $k\ge1$ (Section 3) and the whole matching for $k=0$ (Section 4), hence Conjecture 6.4 for all $k$, and a complete Lean 4 proof of it.
- **Related results.** Conjecture 6.3 of the same paper asks for $f_{re}(G)=O(n)$ for every graph. Linear bounds for decompositions into cycles and edges, which imply it, were given by J. Kim, [*A proof of the Erdős–Gallai cycle decomposition conjecture*](https://arxiv.org/abs/2610.07840), arXiv:2610.07840 (2026), and by OpenAI, [*A linear cycle-and-edge decomposition of every graph*](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/A-linear-cycle-and-edge-decomposition-of-every-graph-September-24-2026/build/main.tex) [6] (manuscript dated September 24, 2026, released October 6, 2026). J. Shi's Lean development [shijc25/cycle-edge-decomposition](https://github.com/shijc25/cycle-edge-decomposition) (version 1.0.0, November 2026) proves that every finite simple graph decomposes into at most $12(n-c)$ cycles and edges, where $c$ counts connected components, including isolated vertices. None of these gives the sharp bound $n-1$ for odd regular graphs.

Our literature search (arXiv, Semantic Scholar and OpenAlex citations of the source, MathOverflow, GitHub code search and the Palomar registry, as of 2026-12-14) found no earlier proof of the full conjecture. Google Scholar was not reachable, so citation coverage is incomplete.

## 7. Relation to the Lean proof

The Lean proof follows the argument above step by step. Edge sets are `Finset (Sym2 V)`, $d_J(x)$ is `OddReg.inc J x`, and $\partial J$ is `OddReg.boundary J`.

| Step | Lean |
|---|---|
| Statement, definitions of §1 of the paper | `CycleEdge.IsTwoRegular`, `CycleEdge.IsCycleEdgeDecomposition`, `CycleEdge.fre`, `CycleEdge.conjecture_6_4` (`Challenge.lean`, `OddReg/Defs.lean`) |
| Step 2b, regular table splitting | `OddReg.exists_perm_pos`, `OddReg.splitRegular` (`OddReg/Split.lean`) |
| Step 2c, padding and projection | `OddReg.pad`, `OddReg.proj`, `OddReg.proj_inc`, `OddReg.parts_of_arcs` (`OddReg/Projection.lean`) |
| Step 2a and Lemma 2 | `OddReg.hall_slots`, `OddReg.exists_tail`, `OddReg.parts_of_even` (`OddReg/Orientation.lean`) |
| Flexible sets, Lemma 4 | `OddReg.Flex`, `OddReg.flex_insert`, `OddReg.good_insert` (`OddReg/Growth.lean`) |
| Lemmas 5 and 6 | `OddReg.Seed` (`OddReg/Growth.lean`), `OddReg.path_data`, `OddReg.seed_of_cycle`, `OddReg.long_seed` (`OddReg/Seed.lean`) |
| Lemmas 7 and 8 | `OddReg.grow`, `OddReg.good_univ_of_seed`, `OddReg.price`, `OddReg.cheap_of_seed` (`OddReg/Growth.lean`) |
| Proposition 3, Corollary 9 | `OddReg.even_card_of_odd_regular`, `OddReg.connected_budget`, `OddReg.component_witness`, `OddReg.global_budget` (`OddReg/Budget.lean`) |
| Lemma 1 | `OddReg.compl_split`, `OddReg.assemble`, `OddReg.partition_of_budget` (`OddReg/Partition.lean`) |
| Theorem, $k\ge1$ | `OddReg.conjecture_6_4` (`OddReg/Final.lean`) |
| Theorem, $k=0$, and the bound on `fre` | `OddReg.Main.decomposition_one_regular`, `OddReg.Main.conjecture_6_4` (`OddReg/Main.lean`) |

Proposition 3 is applied to each connected component as a graph on its own vertex subtype, and the selected edges are lifted back to $G$ (`OddReg.compG`, `OddReg.lift`). Section 5 is not formalized.

## References

1. S. Akbari, J. Aloni, A. Beikmohammadi, A. Clow, *Tight bounds for cycle-edge decompositions and covers*, arXiv:2509.01901v2 (2025). https://arxiv.org/abs/2509.01901v2
2. I. Choi, R. Kim, A. V. Kostochka, B. Park, D. B. West, *Largest 2-regular subgraphs in 3-regular graphs*, Graphs and Combinatorics 35 (2019) 805–813. https://doi.org/10.1007/s00373-019-02021-6 (arXiv:1903.08795)
3. xiaoyuyu6420, *erdos184-ai-campaign*, `front_tre/attack_tre.md`, commit d44657b9d78786cb00ea5e66f347327d38ea1cc3 (2026-09-16). https://github.com/xiaoyuyu6420/erdos184-ai-campaign/blob/d44657b9d78786cb00ea5e66f347327d38ea1cc3/front_tre/attack_tre.md
4. J. Kim, *A proof of the Erdős–Gallai cycle decomposition conjecture*, arXiv:2610.07840 (2026). https://arxiv.org/abs/2610.07840
5. J. Shi, *cycle-edge-decomposition*, version 1.0.0, commit 69dcd8ae56da3d5f853d70c41a0e6d1cabdaa6b4 (2026-11-06). https://github.com/shijc25/cycle-edge-decomposition
6. OpenAI, *A linear cycle-and-edge decomposition of every graph*, September 24, 2026. https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/A-linear-cycle-and-edge-decomposition-of-every-graph-September-24-2026/build/main.tex
