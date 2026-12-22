# The maximum size of bipartite graphs with a unique minimum dominating set (Koch–Narayan Conjecture 1)

**Setting.** Graphs are finite and simple. A set $D$ *dominates* $G$ if every vertex is in $D$ or adjacent to a member of $D$; the domination number $\gamma$ is the least size of a dominating set. We consider bipartite graphs $G$ on $n$ vertices without isolated vertices whose minimum dominating set $D$ is unique, with $\gamma=|D|\ge2$. Members of $D$ are *centres*; the other vertices are *outside* vertices. $G$ is *perfectly dominated* if $D$ is independent and every outside vertex has exactly one centre neighbour (the equivalent form of [1, Definition 6]).

**Conjecture 1** of G. Koch and D. Narayan [1, p. 2]: "Let G be a bipartite graph without isolated vertices with order n and dominating number γ. Let G have a unique minimum dominating set. If γ ≥ 2 and n ≥ 3γ, then the size of G, s(G), is bounded above by
$$m(n,\gamma)=2\gamma+2\lceil\tfrac\gamma2\rceil\lfloor\tfrac\gamma2\rfloor+\min\{n-3\gamma,\,2\lceil\tfrac\gamma2\rceil-\lfloor\tfrac\gamma2\rfloor+1\}(2\lceil\tfrac\gamma2\rceil+1)+\sum_{i=1}^{\Phi}\Bigl((2\lceil\tfrac\gamma2\rceil+1)+\lceil\tfrac i2\rceil\Bigr)$$
where $\Phi(n,\gamma)=\max(0,\,n-3\gamma-2\lceil\frac\gamma2\rceil-\lfloor\frac\gamma2\rfloor+1)$." The construction of [1, Theorem 4] needs $\Phi=\max(0,\,n-3\gamma-2\lceil\frac\gamma2\rceil+\lfloor\frac\gamma2\rfloor-1)$ (section 9); we call $m$ with this $\Phi$ the *intended* bound and with the printed one the *printed* bound.

**Theorem.** Let $\gamma\ge2$ and $n\ge3\gamma$; put $t=n-3\gamma$, $x_+=\max(x,0)$, and
$$M(n,\gamma)=(n-\gamma)+2(\gamma-1)(t+1)+\Bigl\lfloor\frac{(2\gamma-4-t)_+^2}{8}\Bigr\rfloor+\Bigl\lfloor\frac{(t-2\gamma+3)_+^2}{4}\Bigr\rfloor,$$
$$M_{\rm perf}(n,\gamma)=(n-\gamma)+2(\gamma-1)(t+1)+\Bigl\lfloor\frac{(\gamma-2-t)_+^2}{2}\Bigr\rfloor+\Bigl\lfloor\frac{(t-2\gamma+3)_+^2}{4}\Bigr\rfloor.$$

- **(A)** Every graph as above has $n\ge3\gamma$ and at most $M(n,\gamma)$ edges; some connected one has exactly $M(n,\gamma)$.
- **(B)** A perfectly dominated one has at most $M_{\rm perf}(n,\gamma)$ edges; some connected perfectly dominated one has exactly $M_{\rm perf}(n,\gamma)$.
- **(C)** Some perfectly dominated graph has $M(n,\gamma)$ edges iff $t=0$ or $t\ge2\gamma-6$. $M(4\gamma-2,\gamma)-M_{\rm perf}(4\gamma-2,\gamma)=\lfloor(\gamma-2)^2/8\rfloor$.
- **(D)** For $n>3\gamma$, the graphs with $M(n,\gamma)$ edges are exactly those of section 10.
- **(E)** Sharp bounds for perfectly dominated graphs with prescribed pool sizes or a prescribed split (section 11).
- **(F)** $M=m$ for $\gamma=2$, $\gamma=3$ and $n=3\gamma$ (printed and intended alike); $M>m\ge m_{\rm printed}$ for $\gamma\ge4$, $n>3\gamma$ (section 9).

**Lean.** (A) combines `KN.Net.feasible` with `KN.sharp_maximum`, (B) `KN.perfect_sharp_maximum`, (C) `KN.perfect_attains_iff` and `KN.sharing_gain_at`, (D) `KN.Net.extremal_classification`, (E) the `Perfect.Stars` targets; (F) is not stated in Lean (the formula $m$ is not defined there), although the `case3_*` targets prove that the Case 3 construction count is exceeded on the family of section 9. Library modules are named without the `KochNarayan/` prefix; Lean names in sections 1–10 are in `KN` or `KN.Net` unless stated. Section 13 maps every target to its library proof.

## 1. The graph model (Exchange, Count)

A graph is `Net V`: a finite vertex type `V`, a symmetric relation `G`, a colouring `col : V → Bool` with adjacent vertices of different colours (so $G$ is bipartite and loopless; the colouring is a chosen bipartition and every statement holds for each choice), `live` (no isolated vertex), a set `D` that dominates (`Perfect.Dom`, closed neighbourhoods) and `uniq`: every dominating set of at most $|D|$ vertices equals $D$. Thus $D$ is the unique minimum dominating set and $\gamma=|D|$; conversely every graph of Conjecture 1 with a bipartition is a `Net`. `edges` counts the pairs $(x,y)$ with `col x = false`, `col y = true` and $xy\in E$, each edge once (`Net.edges_card`). `isPerfect` is perfect domination.

Fix a colour $c$. $A$ = `A c`, $B$ = `A (!c)` are the centres of the two colours, $a=|A|$, $b=|B|$. For an outside vertex $x$, $I_x$ = `I x` is its set of centre neighbours (nonempty, `existsI`); $I_x$ lies in the centres of the other colour (`inside`). The *pool* of a centre $i$ (`pool i`) is the set of outside $x$ with $I_x=\{i\}$; $P_i$, $Q_j$ denote the pools of $i\in A$, $j\in B$. The shared outside vertices $X$ = `X c` (neighbours of $A$) and $Y$ = `X (!c)` are those with $|I_x|\ge2$. With $p_i=|P_i|=2+\alpha_i$, $q_j=2+\beta_j$ (section 2 gives $\ge2$), put $\alpha=\sum\alpha_i$ (`alpha`), $r=\alpha+|X|$, $s=\beta+|Y|$ (`r`). Counting outside vertices gives $r+s=t$ (`params`).

## 2. Exchanges (Exchange)

**Lemma 2.1** (`exchange`). Let $\emptyset\ne R\subseteq D$ and $T\subseteq V\setminus D$ with $|T|\le|R|$. If every member of $R$ is covered by $T$ or adjacent to a member of $D\setminus R$, some outside vertex $z$ has $I_z\subseteq R$ and is uncovered by $T$. (Otherwise $(D\setminus R)\cup T$ would dominate, differ from $D$ and have size at most $|D|$, against `uniq`.)

**Lemma 2.2.** (`single`, `two`) Every centre has at least two vertices in its pool. Hence $n\ge3\gamma$ (`feasible`).

*Proof.* (The observation credited by Fraboni and Shank [3, p. 92] to Gunther, Hartnell, Markus and Rall [9], and stated as [1, Theorem 2] with credit to [2].) Choose a neighbour $x$ of $i$. If $x$ is a centre, use Lemma 2.1 with $R=\{i\}$ and $T$ empty. Otherwise take $R=\{i\}$ and $T=\{x\}$ (`single`). Either way the uncovered outside vertex belongs to the pool of $i$. Taking $T$ to consist of that pool vertex gives a second one (`two`). The pools are disjoint, so $n\ge3\gamma$. $\square$

**Lemma 2.3** (`edgeMiss`). If $ij$ is an edge between centres, every outside vertex $x$ misses (is non-adjacent to) some member of $P_i$: otherwise $x$ replaces $i$, since $i$ is covered by $j$.

**Lemma 2.4** (`pair`, `opposite`). Let $i\in A$, $j\in B$. There are no outside $x,y$ with $x\sim i$, $y\sim j$, $y$ adjacent to every vertex of $P_i$ other than $x$, and $x$ adjacent to every vertex of $Q_j$ other than $y$. In particular (i) the missing-edge graph between $P_i$ and $Q_j$ has no component that is a single edge, and (ii) no $x$ adjacent to $i$ and full to $Q_j$ coexists with $y$ adjacent to $j$ and full to $P_i$.

*Proof.* Otherwise $\{x,y\}$ replaces $\{i,j\}$: they cover both pools and both centres, and every shared vertex keeps a centre neighbour, since at most one centre of each colour was removed and shared vertices have two. $\square$

**Lemma 2.5** (`same`). If $x\in X$, $i\ne h\in I_x$, and an outside $v$ is full to $P_i$ and $P_h$, then some $w\in X$, $w\ne x$, with $I_w=\{i,h\}$ misses $v$. (Otherwise $x,v$ replace $i,h$; only shared vertices with $I_w=\{i,h\}$ are at risk, and $x$ is selected.) Applied twice, there are two distinct such witnesses when $x$ itself is allowed.

## 3. The edge ledger (Count)

For opposite sets $U,W$ write $m(U,W)$ for the number of missing edges between them. Let $f_{ij}=1$ if $ij$ is an edge, else 0, and define the *block loss* $L_{ij}=m(P_i,Q_j)-2-f_{ij}$ (`loss`, `block`), $L=\sum_{i\in A,j\in B}L_{ij}$ (`L`). Decompose the edges into centre–centre, centre–outside on each side and outside–outside (`decomp`), and count the outside–outside edges as all pairs minus missing ones (`allHoles`, `holes_decomp`).

**Charges.** Charge to $x\in X$ all its misses into $Q_*=\bigcup Q_j$ (`z`), and the miss $xy$ for $y\in Y$ when $x$ is full to $Q_j$ for some $j\in J_y$ (`hits`, `charge`); charge $y\in Y$ symmetrically. By Lemma 2.4(ii) (`exclusive`) no miss is charged to both ends. Write $c_x$ for the charge (`cost`), $d_x=|I_x|$ (`d`), $k_x=d_x-c_x$ (`k`). The ledger (`ledger`, `accounting`) is
$$e(G)\le (n-\gamma)+H(a,b,r,s)-L+\sum_{x\in X}(k_x-1)+\sum_{y\in Y}(k_y-1),\qquad H=2ab+2br+2as+rs. \tag{2}$$

## 4. Block and charge bounds (Charges)

**Lemma 4.1** (`block_bound`, `L_min`). $L_{ij}\ge\min(\alpha_i,\beta_j)$, hence $L\ge\min(\alpha,\beta)$.

*Proof.* Without a centre edge, Lemma 2.4(ii) forces at least $\min(p_i,q_j)$ misses in the block. With one, Lemma 2.3 gives at least $\max(p_i,q_j)$; if $p_i=q_j$ and equality held, the misses would form a perfect matching, against Lemma 2.4(i). Summing uses $\min(u,v)+\min(u,w)\ge\min(u,v+w)$ (`minSum`). $\square$

**Lemma 4.2** (`cost_bound`, `k_pair`). For $x\in X$, $y\in Y$: $k_x+k_y\le1$.

*Proof.* If $y$ is full to exactly $h$ of the pools indexed by $I_x$, it misses at least $d_x-h$ private edges and, by Lemma 2.5 applied to pairs of full pools (pairing each with a fixed reference pool), receives at least $h-1$ further charges; so $c_y\ge d_x-1$, and symmetrically $c_x\ge d_y-1$. Since $y$ full to such a pool excludes $x$ full to any pool indexed by $J_y$ (Lemma 2.4(ii)), one of the two bounds improves by one. $\square$

## 5. The column estimate (Columns, Deficit)

Suppose some $k_x\ge1$; orient so that $x\in X$ maximizes $k=k_x$ over $X$, and put $d=d_x$, $I=I_x$, $z_j=m(x,Q_j)$, $z=\sum_jz_j\le d-k$. Let
$$R=L+\sum_{w\in X}(k-k_w)\quad(\texttt{slack}).$$
**Lemma 5.1** (`deficit`). $k\beta\le R+C$ where $C=0$ if $s=0$, $C=1$ if $a=2$, and $C=2$ otherwise (`cap`). (4)

The proof works column by column with doubled counts (`rescue`, `pot`). Within $\sum_w(k-k_w)$ we may spend half of the misses into $Q_*$ of every $w\in X$ with $d_w=2$ and $m(w,Q_*)\ge2$, since then $k-k_w\ge m(w,Q_*)-1$ (`fee`, `fee_bound`). Let $R_j$ be $\sum_{i\in I}L_{ij}$ plus half the eligible misses into $Q_j$.

- If $z_j=0$, $x$ is full to $Q_j$; then there is no centre edge at $j$ and every $v\in Q_j$ misses a member of every $P_i$, $i\in I$, so $R_j\ge d\beta_j$ (`zeroMiss`).
- If $z_j\ge1$ (`column`): $R_j\ge(d-1)\beta_j-3+\mathbf 1_{z_j=1}$. (5)
  1. At each $v\in Q_j$ count one private miss per non-full pool indexed by $I$, and for each pair of full pools (paired with a reference) half of each of two missing witness edges from Lemma 2.5; these witnesses are eligible, since a witness missing only $v$ in $Q_j$ would let it and $v$ replace $i,j$ (`eligible`, `loosePot`). This counts at least $(d-1)q_j$, plus one when $z_j=1$ (the single missed $v$ is then full to no pool of $I$).
  2. Let $f=\sum_{i\in I}f_{ij}$. For a centre edge $ij$ every $v\in Q_j$ has a miss in $P_i$ (Lemma 2.3). If the block has more than $q_j$ misses, take one extra miss (`residual`); otherwise (`dense`) the unique missed vertex defines a surjection $\pi_i:Q_j\to P_i$ (`mapMiss`). Two such surjections differ simultaneously on some pair $v,v'$ (`simultaneous`); then $\{v,v'\}$ covers $P_i\cup P_h$ and $j$ covers $i,h$, so a shared vertex with $I_w=\{i,h\}$ misses both (`denseWitness`), giving one more unit (`densePot`). If $h$ of the $f$ blocks are dense, the other blocks contribute $f-h$ extra misses and pairing the dense blocks with a reference contributes at least $\max(0,h-1)$ more units. Together these add at least $f-1$.
  Subtracting $2d+f$ gives (5). In step 2 both centres of each witness are adjacent to $j$ (`wired`). In step 1 fullness to the reference pool precludes that centre edge by Lemma 2.3. Thus the two witness counts are disjoint.
- When $a=2$ the only case with $z>0$ has $d=2$, $k=1$, $z=1$, and (5) improves by one (`twoColumn`).

Only columns with $z_j,\beta_j\ge1$ have a positive deficit $k\beta_j-R_j\le 3-\mathbf 1_{z_j=1}-(d-1-k)\beta_j\le4-z-\mathbf 1_{z_j=1}$. Summing: for $z=1$ at most 2, for $z=2$ at most 2, for $z=3$ at most 1, for $z\ge4$ none. This is (4). $\square$

## 6. The upper bound (Upper, Opt)

Let $F(a,b,r,s)=H(a,b,r,s)+(a-1)(r-s)-s=2ab+(2b+a-1)r+as+rs$ (`F`).

**Lemma 6.1** (`shift`). $F(a-1,b+1,r+1,s-1)=F(a,b,r,s)+2(a-1)$.

**Lemma 6.2** (`F_le`, `attain`, `gain_le`, `tail_le`). Over integers $a,b\ge1$, $a+b=\gamma$, $r,s\ge0$, $r+s=t$,
$$\max F=\texttt{best}(\gamma,t)=2(\gamma-1)(t+1)+\Bigl\lfloor\frac{(2\gamma-4-t)_+^2}{8}\Bigr\rfloor+\Bigl\lfloor\frac{(t-2\gamma+3)_+^2}{4}\Bigr\rfloor,$$
attained with $s=0$ or $a=1$.

*Proof.* By Lemma 6.1 a maximum has $s=0$ or $a=1$. With $s=0$, $x=a-1$: $F=2(\gamma-1)(t+1)+x(2\gamma-4-t-2x)$, and $\max_{x\ge0}x(c-2x)=\lfloor c_+^2/8\rfloor$ (`gain_le`, `gain_eq`: $8x(c-2x)=c^2-(c-4x)^2$, round $c/4$). With $a=1$: $F=2(\gamma-1)(t+1)+s(t-2\gamma+3-s)$, maximum $\lfloor (t-2\gamma+3)_+^2/4\rfloor$ (`tail_le`, `tail_eq`). The two corrections are never both positive. $\square$

**Theorem 6.3** (`upper`, via `analysis`). $e(G)\le(n-\gamma)+\texttt{best}(\gamma,t)$.

*Proof.* If one colour has no centre, every edge joins a centre to an outside vertex. At least $2\gamma$ outside vertices are private and have degree one. The remaining at most $t$ vertices have degree at most $\gamma$. Hence $e(G)\le(n-\gamma)+(\gamma-1)t<(n-\gamma)+2(\gamma-1)(t+1)$ since $\gamma\ge2$ (`noCenters`). Otherwise $a,b\ge1$.

*All $k\le0$* (`cold_bound`). Orient so $r\ge s$. (2) and Lemma 4.1 give $e(G)\le(n-\gamma)+H-\min(\alpha,\beta)-|X|-|Y|\le(n-\gamma)+H-s\le(n-\gamma)+F(a,b,r,s)$.

*Some $k_x\ge1$* (`hot_bound`). By Lemma 4.2, $k_y\le1-k$ for $y\in Y$, and (2), (4) give
$$e(G)-(n-\gamma)\le H+(k-1)(r-s)-s-(k-1)\alpha+C.\tag{6}$$
If $r\ge s$, $k\le a$ (`da`, `kd`) bounds this by $F(a,b,r,s)+C$; $C=0$ if $s=0$, and otherwise $a\ge2$ and Lemma 6.1 gains $2(a-1)\ge C$ more than enough. If $r<s$, the reversed $F(b,a,s,r)$ exceeds the main part of (6) by $(b+k-1)(s-r)$, and a shift leaves more than $C\le\min(2,a-1)$ to spare (`reverse_gap`): for $b\ge2$, Lemma 6.1 on $(b,a,s,r)$ gains $2b-2$ and $(b+k-1)(s-r)\ge2$; for $b=1$, $F(1,a,s+1,r-1)=F(1,a,s,r)+2a-2-(s-r)$ and $k(s-r)\ge s-r$ leave at least $2a-2>C$. In all cases $e(G)\le (n-\gamma)+\max F$. $\square$

`Net.total n γ` is $(n-\gamma)+\texttt{best}(\gamma,n-3\gamma)$, and `all_eq` identifies it with `allFormula n γ` $=M(n,\gamma)$.

## 7. Constructions and the exact maximum (Construction, Maximum)

**Construction** (`KN.Build.net` in `Construction`; the section 7 lemmas `dominates`, `unique`, `count`, `connected`, `perfect`, `token` are in `KN.Build`). Given $a,b\ge1$, $r,s\ge0$: on one side, centres $A$ ($|A|=a$) and $2b+s$ outside *leaves*, each assigned to a centre of $B$, at least two per centre (`p`, `many`); on the other side, centres $B$, a *pendant* and a *free* vertex for each $i\in A$, and $r$ *extra* vertices. Edges: $i\in A$ to its pendant and free vertex; leaves to their centre; extras to every centre of $A$ (if `share`) or only to one fixed $u_0\in A$ (if not); every leaf to every free and extra vertex; no other edges (`adj`).

**Lemma 7.1** (`dominates`, `unique`, `count`, `connected`, `perfect`). $D=A\cup B$ is the unique minimum dominating set; the graph is connected; it has $(n-\gamma)+F(a,b,r,s)$ edges with sharing and $(n-\gamma)+H(a,b,r,s)-as$ without; without sharing it is perfectly dominated.

*Proof of uniqueness.* To dominate the pendant of $i\in A$ one must choose $i$ or the pendant; to dominate $j\in B$, $j$ or one of its leaves. These $\gamma$ requirements are disjoint (`token`), so a dominating set of size $\le\gamma$ meets each exactly once. If some $j$ were represented by a leaf, another leaf of $j$ would be undominated (pendants miss leaves, and the other centres are not adjacent to it). So all of $B$ is chosen; then if some $i$ were represented by its pendant, its free vertex would be undominated. $\square$

**Theorem 7.2** (`construct`, `unrestricted`, `parameter_maximum`, `KN.maximum`). For $\gamma\ge2$, $n\ge3\gamma$, every graph has at most $M(n,\gamma)$ edges and a connected graph has exactly $M(n,\gamma)$. This is (A): take the optimal parameters of Lemma 6.2 in the construction.

## 8. Perfect domination (Maximum)

In a perfectly dominated graph there are no shared vertices (`noShared`), so $\alpha=r$, $\beta=s$, all $k$-terms vanish, and (2) with Lemma 4.1 gives $e(G)\le(n-\gamma)+H(a,b,r,s)-s$ for $r\ge s$ (with no centre on one side, $H=0$). Shifting as in Lemma 6.1 raises $H-s$ by $r-s+2$, so only $a=1$ or $s=0$ matter; the $s=0$ gain is $x(2\gamma-4-2t-2x)$, maximum $\lfloor(\gamma-2-t)_+^2/2\rfloor$, and the $a=1$ optimum is again the tail term (`perfect_le`, `perfectUpper`). The construction without sharing attains it (`perfAttain`, `perfectMaximum`). This is (B) (`KN.perfect_maximum`, `perfect_eq`).

**Threshold** (`threshold`, `perfectThreshold`, `KN.perfect_iff`). $\texttt{best}(\gamma,t)=\texttt{perf}(\gamma,t)$ iff $t=0$ or $t\ge2\gamma-6$: for $t>0$, if the unrestricted $s=0$ gain $x(2\gamma-4-t-2x)$ is positive for some $x>0$, every $x>0$ loses $xt$ in the perfect comparison, and $x=0$ gains nothing. `perfect_iff` allows disconnected witnesses. At $n=4\gamma-2$ the difference is $\lfloor(\gamma-2)^2/8\rfloor$ (`sharing_gain`); at $\gamma=4$, $n=13$ the values are 22 and 21 (`thirteen_four`). This is (C).

## 9. Comparison with $m(n,\gamma)$

This section proves (F) for all $\gamma\ge2$, $n\ge3\gamma$ from (A). It is not formalized; `compare_m.py` rechecks it numerically for $\gamma\le39$, $t\le300$.

Write $c=\lceil\gamma/2\rceil$, $f=\lfloor\gamma/2\rfloor$ (so $c+f=\gamma$, $2cf=\lfloor\gamma^2/2\rfloor$), $t=n-3\gamma$, $T_0=2c-f+1$, $N=n-\gamma=2\gamma+t$.

**The intended $\Phi$.** Case 3 of [1, Theorem 4] applies when $n>3\gamma+T_0$ and adds $n-3\gamma-T_0$ vertices to the Case 2 graph, one summand of $m$ each; so the construction realizes $m$ with $\Phi=(t-T_0)_+=\max(0,n-3\gamma-2c+f-1)$. The printed $\Phi=(t-2c-f+1)_+$ is strictly smaller exactly when $f\ge2$ and $t>T_0$, and equal otherwise; since the summands are positive, $m_{\rm printed}\le m$, with equality for $\gamma\le3$. (Google DeepMind's formal-papers-2025 folder for this paper [6] documents the same discrepancy.)

**Closed form.** Since $\min(t,T_0)+\Phi=t$ and $\sum_{i=1}^{k}\lceil i/2\rceil=\lfloor (k+1)^2/4\rfloor$,
$$m-N=2cf+2ct+\Bigl\lfloor\frac{(u_+)^2}{4}\Bigr\rfloor,\qquad u=t-T_0+1=t-2c+f.$$
**Two inequalities.** For integers $x\ge0$ and $y$: $x(y-2x)\le\lfloor y_+^2/8\rfloor$ and $x(y-x)\le\lfloor y_+^2/4\rfloor$ (from $8x(y-2x)=y^2-(y-4x)^2$, $4x(y-x)=y^2-(y-2x)^2$, integrality, and $x(y-\cdot)\le0$ when $y<0$).

Write $M-N=2(\gamma-1)(t+1)+G_1+G_2$ with $G_1=\lfloor(2\gamma-4-t)_+^2/8\rfloor$, $G_2=\lfloor(t-2\gamma+3)_+^2/4\rfloor$.

- **$\gamma=2,3$** ($f=1$, $c=\gamma-1$). Then $2cf+2ct=2(\gamma-1)(t+1)$ and $u=t-2\gamma+3$, so $\lfloor u_+^2/4\rfloor=G_2$; and $G_1=0$ ($2\gamma-4-t\le2$). So $M=m$.
- **$t=0$.** $u=f-2c\le0$, so $m-N=\lfloor\gamma^2/2\rfloor$; and $M-N=2\gamma-2+\lfloor(\gamma-2)^2/2\rfloor+0=\lfloor\gamma^2/2\rfloor$. So $M=m$.
- **$\gamma\ge4$ ($f\ge2$), $1\le t\le T_0$.** Then $u\le1$ and $m-N=2cf+2ct$. The first inequality with $x=f-1$ gives $M-N\ge2(\gamma-1)(t+1)+(f-1)(2c-2-t)=2cf+(2\gamma-f-1)t$. Hence $M-m\ge(f-1)t\ge1$.
- **$\gamma\ge4$, $t>T_0$.** Then $u\ge2$; put $w=\lfloor u/2\rfloor$, so $w(u-w)=\lfloor u^2/4\rfloor$. As $t-2\gamma+3=u-3f+3$, the second inequality with $x=w$ gives $G_2\ge\lfloor u^2/4\rfloor-(3f-3)w$, and $G_1\ge0$. So
  $$M-m\ge 2(\gamma-1)(t+1)-2cf-2ct-(3f-3)w=(2f-2)t+2\gamma-2-2cf-(3f-3)w.$$
  With $w\le u/2$ this is at least $\frac{f-1}2(t+6c-3f)+2\gamma-2-2cf$, increasing in $t$; at $t=T_0+1=2c-f+2$ it equals $3f-3$ if $c=f$ and $5f-5$ if $c=f+1$, both $\ge3$. So $M>m$.

So Conjecture 1 holds, and is sharp, exactly for $\gamma\in\{2,3\}$ and for $n=3\gamma$, under either reading of $\Phi$; for every $\gamma\ge4$ and $n>3\gamma$ it fails by $M-m>0$.

**The Case 3 targets.** For $a\ge2$, $t\ge1$ and $\gamma=2a$, $n=7a+1+2t$: $c=f=a$, $T_0=a+1$, $\Phi=2t$, and $m=4a+2a^2+(a+1)(2a+1)+2t(2a+1)+t(t+1)$, which is `Perfect.Stars.kochNarayan a t`. `case3_exceeded` and `case3_family` give a connected perfectly dominated graph with these parameters, the same part sizes $3a+t$, $4a+1+t$ and the same centre split $(a,a)$ as the Case 3 construction, and $m+(a-1)t$ edges (section 11). Lean proves strict excess over this specialized count; the displayed substitution identifies it with the intended $m$, so $M>m$ on this family without the rest of this section. Theorem 4 asserts existence, which this excess does not contradict.

## 10. Extremal graphs for $n>3\gamma$ (Rigidity, Classification, Two)

Equality in Theorem 6.3 with $t>0$ forces one of two situations (`analysis`): *hot* ($s=0$, $\alpha=0$, $L=0$, $a\ge2$, $k_x=a$ for all $x\in X$; `Hot`) or *cold* ($a=1$, $r\ge s$, $L=\beta$, $k_y=0$ on $Y$; `Cold`), for one orientation.

**Hot** (`hotStandard`). Every $x\in X$ sees all of $A$ and all of $Q_*$; there are no centre edges; all pools have size two; each block $P_i,Q_j$ misses exactly two edges, at the same vertex of $P_i$ (Lemma 2.4(i)); and that vertex does not depend on $j$, or a vertex of $Q_j$, one of $Q_h$ and any $x\in X$ would replace $i,j,h$ (`synchronize`, `commonMark`, `uniform`). This is the construction with $s=0$.

**Cold, $b\ge2$** (`coldStandard`). Here $X=\emptyset$ (`emptyX`) and $P_i$ has size $p=r+2$; every block misses exactly $q_j+f_{ij}$ edges (`coldBlock`) and the parameters are optimal (`coldOpt`), so $r-s\ge2b-2$ when $s>0$. A centre-edge block with $q_j+1$ misses forces $p=q_j\le3$ (`equalEdge`), which these sizes exclude, so there are no centre edges. As $p>q_j$, each $v\in Q_j$ misses exactly one member of $P_i$ (`moreFull`), and each missed member is missed at least twice (`rowsTwo`, `noIsolated`). For $j\ne h$ at least $p-(q_j+q_h)/2>|Y|$ members of $P_i$ are full to both $Q_j$ and $Q_h$ (`commonCount`). If some $y\in Y$ saw both $j,h$, two applications of Lemma 2.5 would force each common full row to miss two distinct witnesses $w\in Y$ with $I_w=\{j,h\}$. Each has $k_w=0$ and $d_w=2$, hence misses at most two private edges. Double counting gives at most $|Y|$ common full rows (`noSharedOpp`), a contradiction. Thus $Y=\emptyset$. Finally all misses hit one marked vertex of $P_i$, or a vertex of $Q_j$, one of $Q_h$ and a member of $P_i$ full to both would replace $i,j,h$ (`synchronize`, `commonMark`). This is the construction with $a=1$.

The intrinsic description is `standard c`: no shared vertices on the other side; $a=1$ or ($\alpha=0$ and $s=0$); every shared vertex sees all of $A$ and is full to every pool of $B$; no centre edges; and in each pool of $A$ a designated vertex $z$ with every vertex of the $B$-pools adjacent exactly to the other members (`uniform`). `standardCount` shows such a graph has $(n-\gamma)+F$ edges.

**Two centres** ($\gamma=2$, `twoNec`). With $p=r+2\ge q=s+2$: either no centre edge and the missing edges form a map $Q\to P$ with no singleton fibre (`mapped`, possibly after exchanging sides when $p=q$), or a centre edge, $p=q=3$, and the missing graph is two disjoint two-edge stars with centres on opposite sides (`doubleStar`; `hub`, `hubs`, `stars`). Both have the right count (`exceptionCount`); `Two.mapEdges` and `Two.starEdges` check sufficiency independently.

**Theorem 10.1** (`classification`). For $\gamma\ge2$ and $n>3\gamma$, $e(G)=M(n,\gamma)$ iff for some orientation both sides have centres, $F(a,b,r,s)=\texttt{best}$, and $G$ is `standard` or `exceptional` (the latter needs $a=b=1$, i.e. $\gamma=2$). This is (D). For $n=3\gamma$ the extremal graphs are not classified here.

## 11. Perfectly dominated graphs with prescribed degrees (Perfect.lean)

Names in this section are in `Perfect.Stars`. A perfectly dominated graph is encoded by centres indexed by `Fin a ⊕ Fin b` (`root`) and an owner map sending every other vertex to its unique centre neighbour (`Stars`, `PerfectGraph`); `of_perfect` builds the encoding from any bipartite graph with an independent indexed centre set and exactly one centre neighbour per other vertex, and `orientation` shows the edge list counts each edge once. `UniqueMin` is uniqueness of the centre set as a minimum dominating set.

**Prescribed pool sizes** (`upper`, `attain`). With pool sizes $p_i$, $q_j$ and totals $P,Q$, at most $P+Q+PQ-\sum_{i,j}\min(p_i,q_j)$ edges. *Upper bound* (`missing_lower`): if a block $P_i\times Q_j$ missed fewer than $\min(p_i,q_j)$ edges, there would be a full row and a full column, whose vertices replace $i,j$. *Construction* (`Marks`, `unique`, `sharp`): order the centres by pool size, mark one vertex per pool, and join opposite pools completely except the marked vertex of the later pool. A dominating set of size $\le a+b$ picks one vertex per closed star (`transversal`); the latest star represented by an unmarked leaf leaves its marked leaf undominated, and then the earliest replaced centre leaves an unmarked leaf undominated (`witness`). Connected when $a,b\ge1$.

**Prescribed split** (`fixed_upper`, `fixed_attain`). For $a,b\ge1$, $P\ge2a$, $Q\ge2b$: at most $P+Q+PQ-2ab-\min(P-2a,Q-2b)$, using $\sum\min(x_i,y_j)\ge\min(\sum x_i,\sum y_j)$ after subtracting two from every pool (`loss_shift`, `loss_min`, `pool_lower`); attained by concentrating each side's excess in one pool (`pile`).

**Case 3** (`kochNarayan`, `gain`, `counterexample`, `family`, `quadratic`). For $a\ge2$, $t\ge1$ and $\gamma=2a$, $n=7a+1+2t$, the Case 3 construction has $a$ centres per side and pool totals $P=3a+1+t$, $Q=2a+t$. The split bound at these values is `kochNarayan a t` $+(a-1)t$ (`gain`), attained by a connected graph; along $t=a$ the excess $(a-1)a$ is at least $n^2/200$; at $a=2$, $t=1$: 44 against 43 edges on 17 vertices.

## 12. Relation to earlier work

- Koch and Narayan [1] pose Conjecture 1, prove it for $\gamma=2$ (Theorem 11) and $n=3\gamma$ (Theorem 12; the statement omits "no isolated vertices", which its proof uses), and construct in Theorem 4 a graph attaining the intended $m$ (section 9). Our proof does not follow theirs. We give an independent exchange-and-charging argument and marked construction. Lemma 2.2 reproves the private-neighbour observation stated in [1, Theorem 2].
- Fraboni and Shank [3, p. 92] credit Gunther, Hartnell, Markus and Rall [9] with the two-private-neighbour observation, which gives $n\ge3\gamma$ without isolated vertices. According to [3, pp. 91–92], Fischermann, Rautenbach and Volkmann [2] conjectured the maximum size of graphs (not necessarily bipartite) with a unique minimum dominating set and proved the case $n=3\gamma$; Fraboni and Shank [3] proved $\gamma=2$. The 2 December 2026 FlareZ123/sniper README [10] and Ximing Wang's 3 December 2026 abstract [11] report the general-graph formula $\binom{n-\gamma}{2}-\gamma(\gamma-2)$ for all $\gamma\ge2$ and $n\ge3\gamma$; Wang also reports a Lean formalization. These results concern general graphs.
- Conjecture 1 was refuted before this package: the Demonstrandum artifacts repository [4, RESULTS.md section 11] (June 2026; $n=13$, $\gamma=4$, 22 > 21, with Python certificates for $\gamma=4,5,6$ up to $n=20$, both readings of $\Phi$; it also reports 26 verified violations from an unbalanced-split family, a single-program exhaustive sweep finding the 13-vertex example smallest and unique up to isomorphism, and the $\gamma=3$ strip clean through $n=15$); the-omega-institute/trureturing [5] (`KochNarayanRefutation`, October 2026, Lean; 14 vertices, 28 > 26; the intended bound is also 26 there, so both readings are refuted); kyleglsn22-spec/open-problems-lab [7] (`Lab/KochNarayan`, November 2026, Lean; the 13-vertex graph); google-deepmind/formal-papers-2025 [6] (`arxiv/2511.01719`, December 2026, Lean; the paper's proved results, the $\Phi$ discrepancy, and a counterexample $(16,4)$, 37 > 31, to the printed statement, while encoding the repaired conjecture as a proposition); and the Lean4Human publication L4H-20261210-041721-8226 [8] (December 2026), which registers the printed statement and on 10 December 2026 merged a Lean disproof invoking the trureturing result. SulkBash and AmitPinchasi also gave Lean proofs in November 2026 using the same 13-vertex edge list as each other. Their printed-bound disproof works numerically for both indices. PaperLib formalizes the private-neighbour and order bounds. The proofs here were developed independently. The related formalizations and their declarations are identified in formalization.yaml.
- On 2 December 2026, FlareZ123/sniper [10] reported a family beating both bounds for every $\gamma\ge4$ and $n>3\gamma$, the exact $\gamma=3$ maximum for all $n\ge9$, an equivalent formula for the unrestricted bipartite maximum for all parameters, and extremal classifications including $n=3\gamma$. It also reported an isomorphism count conditional on the classification. Its README describes the general maximum and classification as candidates pending review. We compared statements only: its formula $2\gamma+\gamma t+\lfloor(2\gamma+t)^2/8\rfloor$ for $t\le2\gamma-2$ and $4\gamma-2+(2\gamma-1)t+\lfloor(t-2\gamma+3)^2/4\rfloor$ for $t\ge2\gamma-2$ equals $M(n,\gamma)$. This package gives independent Lean proofs of the maximum and the classification for $n>3\gamma$. Priority for the separate perfectly dominated maximum, attainment threshold and prescribed pool-size bound is unknown.

## 13. Relation to the Lean proof

| Challenge target | Library proof | Sections |
|---|---|---|
| `KN.sharp_maximum` | `KN.maximum` (`KochNarayan.lean`), from `unrestricted` (`Maximum`) | 1–7 |
| `KN.perfect_sharp_maximum` | `KN.perfect_maximum`, from `perfectMaximum` | 8 |
| `KN.perfect_attains_iff` | `KN.perfect_iff`, from `threshold`, `perfectUpper`, `perfAttain` | 8 |
| `KN.Net.extremal_classification` | `KN.Net.classification` (`Classification`) | 10 |
| `KN.sharing_gain_at` | `KN.sharing_gain` | 8 |
| `KN.thirteen_four` | `decide` | 8 |
| `Perfect.Stars.encoding`, `edge_list` | `of_perfect`, `orientation` | 11 |
| `Perfect.Stars.prescribed_upper`, `prescribed_attain` | `upper`, `attain` | 11 |
| `Perfect.Stars.split_upper`, `split_attain` | `fixed_upper`, `fixed_attain` | 11 |
| `Perfect.Stars.case3_exceeded`, `case3_family`, `case3_quadratic`, `case3_seventeen` | `counterexample`, `family`, `quadratic`, `counterexample 2 1` | 9, 11 |

The Lean counts are integers (`ℤ`) in `KN` and naturals in `Perfect`; the column estimate (5) is doubled to avoid halves. `Perfect.Stars.maximum_upper` and `maximum_attain` also give the perfectly dominated maximum at fixed $n,\gamma$ as a finite optimization over splits; they are not targets.

## References

1. G. Koch and D. Narayan, *Maximal bipartite graphs with a unique minimum dominating set*, arXiv:2511.01719v1 (2025). Conjecture 1 p. 2, Theorem 4 pp. 3–7, Definition 6 and Corollary 7 p. 7, the remark on perfectly dominated extremal graphs p. 8, Theorem 11 p. 11, Theorem 12 p. 15.
2. M. Fischermann, D. Rautenbach and L. Volkmann, *Maximum graphs with a unique minimum dominating set*, Discrete Math. 260 (2003) 197–203, doi:10.1016/S0012-365X(02)00670-2.
3. M. Fraboni and N. Shank, *Maximum graphs with unique minimum dominating set of size two*, Australas. J. Combin. 46 (2010) 91–99.
4. Demonstrandum artifacts, https://github.com/demonstrandum-research/artifacts, RESULTS.md section 11 (2026).
5. the-omega-institute/trureturing, https://github.com/the-omega-institute/trureturing, `KochNarayanRefutation` (2026).
6. google-deepmind/formal-papers-2025, https://github.com/google-deepmind/formal-papers-2025, folder `arxiv/2511.01719` (2026).
7. kyleglsn22-spec/open-problems-lab, https://github.com/kyleglsn22-spec/open-problems-lab, `Lab/KochNarayan` (2026).
8. Lean4Human, https://github.com/lean4human/L4H-20261210-041721-8226-Koch-Narayan-Bipartite-Edge-Bound (2026).
9. G. Gunther, B. Hartnell, L. R. Markus and D. Rall, *Graphs with unique minimum dominating sets*, Congr. Numer. 101 (1994) 55–63.
10. FlareZ123/sniper, README of `problems/unique-min-domination-edge-extremum`, https://github.com/FlareZ123/sniper/blob/dd63cd9684b74a8d59e083f255b5afd09813edf4/problems/unique-min-domination-edge-extremum/README.md (2 December 2026).
11. X. Wang, *Resolution of the Fischermann–Rautenbach–Volkmann Conjecture on Maximum Graphs with a Unique Minimum Dominating Set*, Zenodo v1.0.0 (3 December 2026), doi:10.5281/zenodo.24793808.
