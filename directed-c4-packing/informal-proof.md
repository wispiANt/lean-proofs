# Packing directed 4-cycles in bipartite Eulerian tournaments and regular tournaments

## 1. Introduction

All digraphs are finite, with no loops, parallel arcs or anti-parallel arcs. $C_4$ is the directed cycle on four vertices. For a digraph $G$, $\nu_4(G)$ is the maximum number of arc-disjoint copies of $C_4$ in $G$. A *fractional $C_4$-packing* assigns a weight $w(C)\in[0,1]$ to each copy $C$ of $C_4$ in $G$ so that $\sum_{C\ni e} w(C)\le 1$ for every arc $e$; $\nu_4^*(G)$ is the maximum total weight. Clearly $\nu_4\le\nu_4^*\le |A(G)|/4$.

**Brualdi–Shen.** Brualdi and Shen [BS] conjectured that every Eulerian orientation of $K_{r,c}$ (each vertex with equal in- and out-degree; $r,c$ even) decomposes into directed 4-cycles, i.e. has $rc/4$ arc-disjoint $C_4$'s. Yuster [Y05, §1] writes: "This conjecture is still far from being solved, and, in fact, there is no evidence that it should be true. Even an asymptotic version of this conjecture is not known." He proves [Y05, Thm 1.1] that every Eulerian orientation of $K_{m,n}$ contains $\frac{1}{4+\sqrt8}mn(1-o(1))$ arc-disjoint $C_4$'s, the $o(1)$ tending to $0$ as $\min\{m,n\}\to\infty$; this packs about 58.6% of the arcs.

**Regular tournaments.** A regular tournament on $n$ vertices ($n$ odd) has every out-degree $(n-1)/2$. Yuster [Y05, Thm 1.3] proves that it contains $\frac{1}{8+\sqrt{32}}n^2(1-o(1))$ arc-disjoint $C_4$'s, and notes the trivial upper bound $n^2/8$. On his research page, under "Packing regular tournaments with small cycles", he asks the following question (the wording is present in the Internet Archive snapshot of 2013-10-19 [YQ]):

> "Is it true that any regular tournament with n vertices has (1-o(1))n^2/8 arc-disjoint cycles of length 4?"

On the research page it is posed as a question; the abstract of Yuster's 2014 seminar talk "On some packing problems in tournaments" states it as a conjecture ("asymptotically 100% coverage is always possible").

**Results.** We prove the asymptotic version of the Brualdi–Shen conjecture, uniformly in the aspect ratio, with the exact fractional value (Theorem 1), and we answer Yuster's question affirmatively (Theorem 2). Both rest on one idea: pair directed 2-paths with reversed endpoints, and round the resulting fractional packing. The exact (integral) Brualdi–Shen conjecture remains open, including the square case (Section 5).

## 2. Theorem 1: Eulerian orientations of $K_{r,c}$

Let $D$ be an Eulerian orientation of $K_{r,c}$ with sides $R$ ("rows", $|R|=r$) and $C$ ("columns", $|C|=c$). Let $A$ be the $r\times c$ 0/1 matrix with $A_{ux}=1$ iff $u\to x$. Eulerian means every row sum is $c/2$ and every column sum is $r/2$; so $r,c$ are even. For a column $x$ let $P_x=\{u: u\to x\}$ and $N_x=\{v: x\to v\}$; $|P_x|=|N_x|=r/2$.

**Theorem 1.**
(a) For all even $r,c\ge 2$ and every Eulerian orientation $D$ of $K_{r,c}$: $\nu_4^*(D)=rc/4$.
(b) If $r\le c$, then $\nu_4(D)\ge \frac{rc}{4}\bigl(1-\sqrt{2r/c}\bigr)$.
(c) $\nu_4(D)\ge(1-o(1))\,rc/4$, where $o(1)\to0$ as $\min(r,c)\to\infty$, uniformly in the ratio $c/r$.

**Lemma 1 (balance; Yuster [Y05, proof of Lemma 2.1]).** For distinct rows $u,v$, the number of columns $x$ with $u\to x\to v$ equals the number of columns $y$ with $v\to y\to u$.

*Proof.* $u\to x\to v$ iff $A_{ux}=1$ and $A_{vx}=0$. So the first number is $\sum_x A_{ux}(1-A_{vx})=c/2-\langle A_u,A_v\rangle$, which is symmetric in $u,v$. $\square$

**Lemma 2.** If $u\to x\to v$ and $v\to y\to u$ with $u\neq v$ rows, then $u\to x\to v\to y\to u$ is a copy of $C_4$.

*Proof.* $x\ne y$, since $A_{ux}=1$ and $A_{uy}=0$. Rows and columns are disjoint, so the four vertices are distinct. $\square$

*Proof of (a).* Upper bound: $D$ has $rc$ arcs, so $\nu_4^*\le rc/4$.
Lower bound: call $u\to x\to v$ ($u,v\in R$) a *row 2-path*. For each unordered pair $\{u,v\}$ of rows, fix a bijection between the row 2-paths from $u$ to $v$ and those from $v$ to $u$ (Lemma 1). Each matched pair gives a $C_4$ (Lemma 2). Every row 2-path lies in exactly one such cycle, and a cycle with rows $u,v$ arises only from the pair $\{u,v\}$ and only once, so the cycles are distinct. Give each weight $2/r\le1$.
Arc $u\to x$ lies in exactly $|N_x|=r/2$ row 2-paths, and arc $x\to v$ in exactly $|P_x|=r/2$. Each cycle through an arc contains it in exactly one of its two row 2-paths. So every arc has load $(r/2)(2/r)=1$. There are $c(r/2)^2$ row 2-paths, hence $c r^2/8$ cycles, of total weight $rc/4$. $\square$

*Proof of (b).* Independently for each column $x$, choose a uniformly random bijection $\sigma_x:P_x\to N_x$. The chosen paths $u\to x\to\sigma_x(u)$ use every arc exactly once. For ordered distinct rows $(u,v)$ let $N_{uv}$ be the number of chosen paths from $u$ to $v$. For each unordered pair $\{u,v\}$, match $\min(N_{uv},N_{vu})$ chosen paths from $u$ to $v$ with as many from $v$ to $u$. By Lemma 2 each match is a $C_4$; distinct matches use disjoint paths, hence disjoint arcs. The unmatched paths carry $2\sum_{\{u,v\}}|N_{uv}-N_{vu}|$ arcs, so
$$\nu_4(D)\ \ge\ \frac14\Bigl(rc-2\sum_{\{u,v\}}|D_{uv}|\Bigr),\qquad D_{uv}=N_{uv}-N_{vu}.$$
Fix $\{u,v\}$. For each column $x$, let $I_x$ and $J_x$ indicate that the chosen paths through $x$ include $u\to x\to v$ and $v\to x\to u$, respectively. Then $D_{uv}=\sum_x(I_x-J_x)$. If $u\to x\to v$ exists, $\Pr[I_x=1]=2/r$ and $J_x=0$; symmetrically for $v\to x\to u$; otherwise both are $0$. By Lemma 1, $\mathbb E D_{uv}=0$. The summands are independent and $(I_x-J_x)^2=I_x+J_x$, so
$$\operatorname{Var}D_{uv}\le\sum_x\Pr[I_x+J_x=1]\le \frac{2c}{r},\qquad \mathbb E|D_{uv}|\le\sqrt{\operatorname{Var}D_{uv}}\le\sqrt{2c/r}.$$
Hence the expected number of unmatched arcs is at most $2\binom r2\sqrt{2c/r}\le r^2\sqrt{2c/r}=rc\sqrt{2r/c}$. Some choice of the $\sigma_x$ does at least as well as the expectation. $\square$

**Transfer theorem** (Nutov and Yuster [NY, Theorem 1.2], restated as [Y13, Theorem 2.1]): *"For any given family $\mathcal S$ of digraphs, if $G$ is an $n$-vertex digraph then $\nu^*_{\mathcal S}(G)-\nu_{\mathcal S}(G)=o(n^2)$."* Here $\nu_{\mathcal S}$ and $\nu^*_{\mathcal S}$ are the integral and fractional packing numbers by copies of members of $\mathcal S$ (with the fractional packing defined as above), and digraphs have no anti-parallel arcs, the convention of [Y13]. Our digraphs are oriented graphs, and we use $\mathcal S=\{C_4\}$. The $o(n^2)$ is a function $g(n)$ of $n$ alone (for fixed $\mathcal S$), uniform over all $n$-vertex digraphs.

*Proof of (c).* By symmetry of the two sides, assume $r\le c$. Suppose (c) fails. Then there are $\varepsilon>0$ and Eulerian orientations $D_k$ of $K_{r_k,c_k}$ with $r_k\le c_k$, $r_k\to\infty$ and $\nu_4(D_k)<(1-\varepsilon)r_kc_k/4$. Pass to a subsequence along which either $c_k/r_k\le K$ for a constant $K$, or $c_k/r_k\to\infty$.
- *Bounded ratio.* $D_k$ has $N_k=r_k+c_k\le(1+K)r_k$ vertices, so $N_k^2\le(1+K)^2r_kc_k$. By (a) and the transfer theorem, $\nu_4(D_k)\ge r_kc_k/4-g(N_k)$, and $g(N_k)\le (g(N_k)/N_k^2)(1+K)^2 r_kc_k=o(r_kc_k)$ since $N_k\to\infty$.
- *Ratio to infinity.* By (b), $\nu_4(D_k)\ge\frac{r_kc_k}4(1-\sqrt{2r_k/c_k})$, and $\sqrt{2r_k/c_k}\to0$.

Either way $\nu_4(D_k)\ge(1-\varepsilon)r_kc_k/4$ for large $k$, a contradiction. $\square$

**Corollary (antipodal interchange distance).** Let $A,B$ be $r\times c$ 0/1 matrices with $A+B=J$ (all ones) and the same margins (so row sums $c/2$, column sums $r/2$). Then $i(A,B)=(1+o(1))\,rc/4$ as $\min(r,c)\to\infty$, where $i$ is the interchange distance.

*Proof.* Walkup's formula [W], in the form of [Y05, eq. (1)]: $i(A,B)=d(A,B)/2-q(A,B)$, where $d(A,B)$ is the number of nonzero entries of $A-B$ and $q(A,B)$ is the maximum number of cycles in a decomposition of the bipartite Eulerian digraph of $A-B$ into arc-disjoint directed cycles. Here $d=rc$ and that digraph is an Eulerian orientation of $K_{r,c}$. A directed cycle in a bipartite digraph has length at least 4, so $q\le rc/4$ and $i\ge rc/4$ (as noted in [Y05]). Conversely, remove a maximum $C_4$-packing: each removed cycle lowers the in- and out-degree of each of its vertices by one, so the remainder is Eulerian and decomposes into directed cycles. Hence $q\ge\nu_4\ge(1-o(1))rc/4$ by Theorem 1(c), and $i\le(1+o(1))rc/4$. $\square$

This improves the upper bound $0.354\,rc(1+o(1))$ of [Y05, Cor. 1.2] to the sharp constant. It concerns antipodal pairs only. It is **not** Brualdi's conjecture that the diameter of the interchange graph is at most $rc/4$, which bounds $i(A,B)$ for all pairs with given margins.

## 3. Theorem 2: regular tournaments

**Theorem 2.** Let $T$ be a regular tournament on $n\ge3$ vertices. Then
(a) $\nu_4^*(T)\ge n(n-3)/8$;
(b) $\nu_4(T)\ge(1-o(1))\,n^2/8$ as $n\to\infty$. Since $\nu_4(T)\le n(n-1)/8$, this answers Yuster's question: **yes**.

Bound (a) is a lower bound, not an exact value. For the Paley tournament on $\mathbb Z_7$ (arcs $x\to x+s$, $s\in\{1,2,4\}$) the maps $x\mapsto ax+b$, $a\in\{1,2,4\}$, act transitively on arcs. Averaging the 4-cycle $0\to1\to2\to3\to0$ over this group and scaling gives every arc load 1, so $\nu_4^*=21/4>7\cdot4/8$.

Write $d=(n-1)/2$, so every in- and out-degree is $d$.

**Lemma 3 (surplus).** If $u\to v$, then $\#\{y: v\to y\to u\}=\#\{x:u\to x\to v\}+1$.

*Proof.* Let $c_0=|N^+(u)\cap N^+(v)|$. The set $N^+(u)\setminus\{v\}$ has $d-1$ elements, each in $N^+(v)$ or $N^-(v)$; so $\#\{x:u\to x\to v\}=d-1-c_0$. The set $N^+(v)$ has $d$ elements, none equal to $u$; each is in $N^+(u)$ or $N^-(u)$, so $\#\{y:v\to y\to u\}=d-c_0$. $\square$

*Proof of (a).* A *2-path* is $a\to b\to c$; then $a\ne c$ automatically. There are $nd^2$ of them ($d$ in- and $d$ out-neighbours of each middle vertex). For each of the $\binom n2=nd$ unordered pairs $\{u,v\}$, with $u\to v$ say, discard one 2-path from $v$ to $u$ and fix a bijection between the remaining 2-paths from $v$ to $u$ and the 2-paths from $u$ to $v$ (Lemma 3). A matched pair $u\to x\to v$, $v\to y\to u$ has $x\ne y$ (as $u\to x$ but $y\to u$), so it forms a $C_4$. Give each matched pair weight $1/(2d)$; a cycle that arises from both of its diagonals gets the sum, at most $1/d\le1$.
The load of an arc $e$ is (number of kept 2-paths containing $e$)$/(2d)$, because each matched pair containing $e$ contains it in exactly one of its two paths. Arc $a\to b$ lies in exactly $2d$ 2-paths: $d$ of the form $a\to b\to c$ and $d$ of the form $z\to a\to b$. So every load is at most 1. The number of matched pairs is $(nd^2-nd)/2$, so the total weight is
$$\frac{nd^2-nd}{2}\cdot\frac1{2d}=\frac{n(d-1)}4=\frac{n(n-3)}8.\qquad\square$$

*Proof of (b).* $T$ is an oriented graph on $n$ vertices. By (a) and the transfer theorem (Section 2) with $\mathcal S=\{C_4\}$, $\nu_4(T)\ge n(n-3)/8-o(n^2)=(1-o(1))n^2/8$. The upper bound is the arc count $n(n-1)/2$ divided by 4. $\square$

## 4. The transfer theorem

The transfer theorem is due to Nutov and Yuster [NY]. We cite [NY, Theorem 1.2] in the form restated, with attribution to [NY], as Theorem 2.1 of [Y13], quoted in Section 2. Its hypotheses are only that $G$ is a finite digraph without anti-parallel arcs and $\mathcal S$ is a fixed family; both Eulerian orientations of $K_{r,c}$ and tournaments are such digraphs, and we take $\mathcal S=\{C_4\}$. The error term depends only on the number of vertices. That is why Theorem 1(c) needs Theorem 1(b) for unbalanced sides: there $o((r+c)^2)$ need not be $o(rc)$.

## 5. Remark: the square case and Del Valle Vega (2015)

Del Valle Vega [DVV] claims an exact $C_4$-decomposition of every Eulerian orientation of $K_{2n,2n}$. The proof of his Theorem 5.1 (p. 195) builds, from the matrix $M$ and a column split $X\cup Z$ chosen by his Lemma 2.1, a tripartite oriented graph $F$ with arcs $X\to Y$ (the 0s in $X$-columns), $Y\to Z$ (the 1s in $Z$-columns) and all arcs $Z\to X$; $Y$ is the set of rows. It then states:

> "Observe that the graph F is eulerian and moreover by the conclusion of Lemma 2.1, we have at least one oriented 2-path from any vertex in X into any vertex in Z, i.e., every edge belongs to at least one triangle. This implies that we can decompose the edge set E1 into triangles and call this decomposition D_XZ."

This inference fails. Take $n=3$, $X$ = columns 1–3, $Z$ = columns 4–6, and ($1$ = arc row$\to$column)
$$M=\begin{pmatrix}0&1&1&1&0&0\\0&1&1&1&0&0\\0&1&0&0&1&1\\1&0&1&0&0&1\\1&0&0&1&1&0\\1&0&0&0&1&1\end{pmatrix}.$$
Every line sum is 3. The columns are distinct, so the maximum column multiplicity is $k=1$ and any two columns are at Hamming distance $\ge 2=2k$, which is the conclusion of Lemma 2.1. $F$ is Eulerian, and every arc of $F$ lies in a triangle $x\to u\to z\to x$. But rows 1 and 2 each have their only $X$-zero in column 1 and their only $Z$-one in column 4. So the only triangle through the arc col 1 $\to$ row 1 is $\{\text{col }1,\text{row }1,\text{col }4\}$, and likewise for row 2; both need the single arc col 4 $\to$ col 1. Hence $F$ has no triangle decomposition.

The conclusion of Lemma 2.1 does not suffice for this step: it permits the split above, where the required triangle decomposition does not exist. For a fixed split, decomposing both $F$ and the mirror graph into triangles is equivalent to a lateral edge colouring: a triangle colours its 1-entry by the column of its 0-entry, and conversely the colour of each 1-entry recovers the triangle. Del Valle Vega's argument therefore does not establish the square case of the Brualdi–Shen conjecture, which we regard as **unproved**. We do not claim it is false. Bagga and Beineke [BB, Theorem 20] state the square case as established, citing Del Valle Vega. The example above shows that the cited proof does not establish it. We found no independent proof of the square case in the sources checked; this is not a counterexample to the square-case statement. For this $M$ another split works, and $M$ itself decomposes into nine $C_4$'s. In our computations, some split gave the required colouring in every case tested: all matrices for $n\le3$ up to row, column and transpose symmetry, and random samples at $n=4$ (300 matrices) and $n=5$ (20 matrices).

If the square theorem were established, it would give Theorem 1(a): clone each row $c$ times and each column $r$ times, decompose the resulting square orientation, and project each cycle with weight $1/(rc)$, adding weights when projections coincide. This projection yields a fractional packing, not an arc-disjoint packing of the original orientation, so it would not give Theorem 1(b) or (c).

## 6. Open question

Does every Eulerian orientation of $K_{r,c}$ decompose into directed 4-cycles, i.e. is $\nu_4(D)=rc/4$ exactly? This is the Brualdi–Shen conjecture, open in our view even for $r=c$. Theorem 1 gives it up to a $(1-o(1))$ factor and fractionally. In our computations the exact integral optimum was $rc/4$ for four random orientations of each of $K_{2,2},K_{2,4},K_{4,4},K_{4,6},K_{6,6},K_{4,8},K_{6,8}$. A related question is the exact value of $\min_T\nu_4^*(T)$ over regular tournaments $T$ on $n$ vertices.

## 7. References

- [BB] J. Bagga, L. W. Beineke, A survey of bipartite tournaments, *Commun. Comb. Optim.* (published online 2025). doi:10.22049/cco.2025.30326.2415
- [BS] R. A. Brualdi, J. Shen, Disjoint cycles in Eulerian digraphs and the diameter of interchange graphs, *J. Combin. Theory Ser. B* 85 (2002) 189–196. doi:10.1006/jctb.2001.2094
- [DVV] R. Del Valle Vega, On the balanced case of the Brualdi–Shen conjecture on 4-cycle decompositions of Eulerian bipartite tournaments, *Electron. J. Graph Theory Appl.* 3(2) (2015) 191–196. doi:10.5614/ejgta.2015.3.2.7
- [NY] Z. Nutov, R. Yuster, Packing directed cycles efficiently, *Discrete Appl. Math.* 155 (2007) 82–91. doi:10.1016/j.dam.2006.04.033
- [W] D. W. Walkup, Minimal interchanges of (0,1)-matrices and disjoint circuits in a graph, *Canad. J. Math.* 17 (1965) 831–838. doi:10.4153/CJM-1965-081-0
- [Y05] R. Yuster, Packing 4-cycles in Eulerian and bipartite Eulerian tournaments with an application to distances in interchange graphs, *Ann. Comb.* 9 (2005) 117–124. doi:10.1007/s00026-005-0244-0; arXiv:math/0310411
- [Y13] R. Yuster, Packing triangles in regular tournaments, *J. Graph Theory* 74(1) (2013) 58–66 (first published online 2012). doi:10.1002/jgt.21691
- [YQ] R. Yuster, research page, "Packing regular tournaments with small cycles", https://math.haifa.ac.il/raphy/research.html; archived 2013-10-19 at https://web.archive.org/web/20131019181700/http://research.haifa.ac.il/~raphy/research.html
