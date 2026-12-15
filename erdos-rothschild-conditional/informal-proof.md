# Conjecture 1.14 of Pikhurko and Staden from their Theorems 5.2 and 2.12

**This is a conditional result.** It does not prove Conjecture 1.14 outright. It shows that the conjecture follows from two theorems of the same paper, which are assumed here and are not formalized:

- Theorem 5.2, and
- the "furthermore" part of Theorem 2.12, at $\boldsymbol k=(k+1,k)$.

The second assumption also uses Lemma 1.8 of an earlier paper by the same authors [2], which identifies the unique optimal solution for two colours. Everything else is proved here, and Lean checks it. The numerical half needs neither assumption: the uniqueness of $\ell^*$ in the conjecture, the comparison of all candidate part sizes for every $k\ge3$, and the lower bound $F(n;k+1,k)\ge(1-o(1))f(k,j,\ell^*)2^{t_{k-1}(n)}$ (Sections 3 and 4).

**Source.** O. Pikhurko and K. Staden, *Exact solutions to the Erdős–Rothschild problem*, Forum of Mathematics, Sigma 12 (2024) e8, [doi:10.1017/fms.2023.117](https://doi.org/10.1017/fms.2023.117), arXiv:2108.12789 [1]. Section and equation numbers below are those of the published version.

## 0. Notation

Fix $k\ge3$ and write $r=k-1\ge2$. For a graph $G$, a *valid colouring* colours each edge red or blue with no red $K_{k+1}$ and no blue $K_k$. (Red is the paper's colour 1 and Lean's colour `0`.) $F(G)$ is the number of valid colourings, $F(n)=\max_{|G|=n}F(G)$, and $G$ is *extremal* if $F(G)=F(n)$. $t_r(n)$ is the number of edges of the balanced complete $r$-partite graph on $n$ vertices. Logarithms are base 2. $C(x)=x(x-1)/2$ for every integer $x$. $Q=(r-1)/r$.

For $L\ge0$ and $m=(m_1,\dots,m_r)$, the *host* $K(L;m)$ is the complete $(r+1)$-partite graph with a *small part* of size $L$ and *large parts* of sizes $m_1,\dots,m_r$. Put $M=\sum_i m_i$, $E(m)=\sum_{i<t}m_im_t$, $S(m)=\sum_i2^{-m_i}$, $P(m)=\sum_{i<t}2^{-m_i-m_t}$ and, as in Proposition 5.3 of [1],

$$h(m;L)=2^{E(m)+LM}S(m)^L,\qquad h^*(m;L)=2^{E(m)+LM}\big(S(m)-P(m)\big)^L.$$

## 1. The statement

**Conjecture 1.14** [1, p. 8]. For all $k\ge3$ and $0\le j\le k-1$, let

$$f(k,j,\ell)=\begin{cases}2^{-C(\ell)}\big(k-1-\tfrac{j-\ell}2\big)^{\ell} & 0\le\ell\le j,\\ 2^{\,j-C(\ell+1)}(k-1+\ell-j)^{\ell} & j<\ell\le k-1,\end{cases}$$

and let $\ell^*$ maximise $f(k,j,\cdot)$ on $\{0,\dots,k-1\}$. Then $\ell^*$ is unique; for $n\equiv j\pmod{k-1}$, $F(n;k+1,k)=(1+o(1))f(k,j,\ell^*)2^{t_{k-1}(n)}$; and for large $n$ the unique extremal graph is complete $k$-partite with one part of size $\ell^*$ and the other parts as equal as possible.

The Lean statement `ErdosRothschild.Conj114` says, for every $r\ge2$ and $0\le j\le r$, that there is $\ell^*$ with:

- **Peak:** $2\le\ell^*\le r$ and $f(k,j,\ell)<f(k,j,\ell^*)$ for every other $\ell\le r$;
- **GoalExt:** for all large $n\equiv j\pmod r$, a graph on $n$ vertices is extremal exactly when it is isomorphic to $K(\ell^*;m)$ with $|m_i-m_t|\le1$;
- **GoalLim:** $F(rd+j)/2^{t_r(rd+j)}\to f(k,j,\ell^*)$ as $d\to\infty$.

The condition $2\le\ell^*$ is proved (Lemma 3.5), not assumed. Since $f>0$, GoalLim is the paper's $(1+o(1))$ form. The shape in GoalExt is unique up to isomorphism, so the "iff" says that this graph is the unique extremal graph.

**Theorem.** If Theorem 5.2 and the "furthermore" part of Theorem 2.12 hold for $\boldsymbol k=(k+1,k)$ at every $k\ge3$, in the form of Assumptions A and B below, then Conjecture 1.14 holds.

In Lean: `ErdosRothschild.conjecture_1_14_conditional (H : ∀ r : ℕ, 2 ≤ r → Hyp52 r ∧ Hyp212 r) : Conj114`.

## 2. The two assumptions

Each assumption is a consequence of the published theorem, so it is no stronger than what the paper proves. They are assumed only for $r\ge2$. At $r=1$ the Lean form of Assumption A is false (the empty graph is $(3,2)$-extremal), so assuming it for every $r$ would make the theorem vacuous.

**Assumption A (`Hyp52 r`).**

> *Paper, Theorem 5.2.* For all integers $k\ge3$, there exists $n_0>0$ such that for all $n>n_0$, every $n$-vertex $(k+1,k)$-extremal graph is in $\mathcal J_{2(k-1)}(n)$. Moreover, $F(n;k+1,k)=O_k(1)\cdot2^{t_{k-1}(n)}$, where the factor $O_k(1)$ is at least 2.
>
> *Definition 5.1.* $\mathcal J_q(n)$ is the family of complete $k$-partite graphs with parts of size $m_1\ge\dots\ge m_{k-1}\ge\ell$ where $m_1-m_{k-1}\le q$, $2\le\ell\le q$ and $m_1+\dots+m_{k-1}+\ell=n$.

```lean
def InJ (r q : ℕ) {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ L : ℕ, ∃ m : Fin r → ℕ, 2 ≤ L ∧ L ≤ q ∧ (∀ i, L ≤ m i) ∧ (∀ i h, m i ≤ m h + q) ∧
    Nonempty (G ≃g host L m)

def Hyp52 (r : ℕ) : Prop :=
  ∃ n0 : ℕ, ∃ C : ℝ, ∀ n : ℕ, n0 < n →
    (∀ G : SimpleGraph (Fin n), F (r + 1) G = Fmax (r + 1) n → InJ r (2 * r) G) ∧
    (Fmax (r + 1) n : ℝ) ≤ C * 2 ^ turanNumber n r
```

`InJ` is Definition 5.1 with the large parts unsorted. The order of the large parts is immaterial up to isomorphism, so `InJ` describes the same family. `Hyp52` keeps $2\le L\le2r$, the structural conclusion and the upper bound on $F(n)/2^{t_r(n)}$, and omits the lower bound of 2 on this ratio. Dropping that bound weakens the assumption.

**Assumption B (`Hyp212 r`).**

> *Paper, Theorem 2.12.* Let $s\in\mathbb N$ and suppose that $\boldsymbol k\in\mathbb N^s$ with $k_1\ge\dots\ge k_s$ has the extension property. Then for all $\delta>0$, there exist $n_0\in\mathbb N$ and $\varepsilon\in\mathbb R$ with $0<\varepsilon<\delta$ such that the following holds. Let $m\in\mathbb N$ and $G=K(X_1,\dots,X_m)$ be a complete $m$-partite graph on $n\ge n_0$ vertices such that $\log F(G;\boldsymbol k)/\binom n2\ge Q(\boldsymbol k)-\varepsilon$. […] Furthermore, if we have
> $$\log F(G;\boldsymbol k)-\log F(G-x;\boldsymbol k)\ge(Q(\boldsymbol k)-2\varepsilon)n\quad\forall x\in V(G),$$
> $$\log F(G;\boldsymbol k)-\log F(G-y-z;\boldsymbol k)\ge(Q(\boldsymbol k)-2\varepsilon)(n+n-1)\quad\forall\text{ distinct }y,z\in V(G),\qquad(2.1)$$
> then there are at least $(1-2^{-\varepsilon n})\cdot F(G;\boldsymbol k)$ $s$-edge-colourings $\chi$ of $G$ for which there are $(r^*,\phi^*,\boldsymbol\alpha^*)\in\mathrm{opt}^*(\boldsymbol k)$ and $Z_0,\dots,Z_{r^*}$ as above such that $\chi$ is $(0,\delta)$-perfect with respect to $(\phi^*;Z_1,\dots,Z_{r^*})$.
>
> "As above" refers to part (i): $Z_0,\dots,Z_{r^*}$ is a coarsening of $X_1,\dots,X_m$ with $\sum_{i\in[r^*]}\big||Z_i|-\alpha^*_in\big|<\delta n$. *Definition 2.10* (the last clause of perfect): for all $x\in V(G)$ there exists $i\in[r]$ such that for all $j\in[r]$ and $y\in N_G(x,Y_j)$, $\chi(xy)=1$ if $j=i$, and $\chi(xy)\in\phi(ij)$ otherwise.
>
> *[2, Lemma 1.8], as quoted in [1, §5].* For $\boldsymbol k=(k+1,k)$, $Q=(k-2)/(k-1)$, the unique element of $\mathrm{opt}^*$ is $(k-1,\phi,\boldsymbol u)$ with $\boldsymbol u$ uniform and $\phi(ij)=[2]$ for all $ij$, and $\boldsymbol k$ has the extension property.

```lean
def PerfectRed {V : Type*} [Fintype V] (r : ℕ) (δ : ℝ) (G : SimpleGraph V)
    (χ : G.EdgeLabeling (Fin 2)) : Prop :=
  ∃ Z : V → Fin (r + 1), (∀ x y, ¬ G.Adj x y → Z x = Z y) ∧
    (∑ i : Fin r, |(Nat.card {x // Z x = i.succ} : ℝ) - (Fintype.card V : ℝ) / r|) <
      δ * Fintype.card V ∧
    ∀ x, ∃ i : Fin r, ∀ y (h : G.Adj x y), Z y = i.succ → χ ⟨s(x, y), h⟩ = 0

def Hyp212 (r : ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ n0 : ℕ, ∃ ε : ℝ, 0 < ε ∧ ε < δ ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      (∃ p : V → V, G = (⊤ : SimpleGraph V).comap p) → n0 ≤ Fintype.card V →
      (((r : ℝ) - 1) / r - ε) * ((Fintype.card V).choose 2 : ℝ) ≤ Real.logb 2 (F (r + 1) G) →
      (∀ x : V, (((r : ℝ) - 1) / r - 2 * ε) * Fintype.card V ≤
          Real.logb 2 (F (r + 1) G) - Real.logb 2 (F (r + 1) (G.induce ({x}ᶜ : Set V)))) →
      (∀ y z : V, y ≠ z → (((r : ℝ) - 1) / r - 2 * ε) * (2 * Fintype.card V - 1) ≤
          Real.logb 2 (F (r + 1) G) - Real.logb 2 (F (r + 1) (G.induce ({y, z}ᶜ : Set V)))) →
      (1 - (2 : ℝ) ^ (-(ε * Fintype.card V))) * F (r + 1) G ≤
        Nat.card {χ : G.EdgeLabeling (Fin 2) // Valid (r + 1) χ ∧ PerfectRed r δ G χ}
```

Here the complete multipartite graphs on $V$ are the graphs $\top.\mathrm{comap}\,p$ (two vertices are adjacent when $p$ separates them). $G-x$ and $G-y-z$ are induced subgraphs. By Lemma 1.8 of [2], $r^*=r$, $\alpha^*_i=1/r$ and $\phi^*\equiv[2]$, so the clause "$\chi(xy)\in\phi(ij)$" is empty. `PerfectRed` keeps three things: the coarsening (with `Z = 0` playing $Z_0$), the size condition of part (i), and the red block of every vertex. It drops the $\delta$-good and locally good clauses, which weakens the conclusion. Its premises are the paper's: the density bound multiplied out, and both inequalities of (2.1).

## 3. The optimisation (no assumptions)

For $b\in\mathbb Z^r$ and $L\ge0$ let

$$H(L;b)=2^{-C(L)-\sum_iC(b_i)}\Big(\sum_i2^{-b_i}\Big)^{L}.$$

For $0\le j<r$ the **box** $\mathcal B_j$ is the set of pairs $(L,b)$ with $2\le L\le2r$, $\sum_ib_i+L=j$ and $b_i-b_t\le2r$ for all $i,t$. It is finite, since every coordinate lies in $[-2r-2,2r+1]$.

**Lemma 3.1 (normalisation).** If $j<r$ and $M+L=rd+j$, then $h(m;L)/2^{t_r(rd+j)}=H(L;m-d)$.

*Proof.* Put $b_i=m_i-d$, so $\sum_ib_i=j-L$, and let $e(b)=\sum_{i<t}b_ib_t$. Then $E(m)=C(r)d^2+(r-1)d\sum_ib_i+e(b)$, $LM=Lrd+L\sum_ib_i$ and $S(m)^L=2^{-dL}S(b)^L$. Using $\sum_ib_i=j-L$, the terms in $d$ add up to $C(r)d^2+(r-1)dj$, so $h(m;L)=2^{C(r)d^2+(r-1)dj}\,2^{e(b)+L\sum_ib_i}S(b)^L$. Also $t_r(rd+j)=C(r)d^2+(r-1)dj+C(j)$. Finally $C(j)=C(L+\sum_ib_i)=C(L)+\sum_iC(b_i)+e(b)+L\sum_ib_i$, from $C(x+y)=C(x)+C(y)+xy$. $\square$

**Lemma 3.2 (two unit moves).** Let $(L;b)$ have a minimum coordinate $b_m$, and put $p=2^{-b_m}/\sum_i2^{-b_i}$. Then $1/r\le p<1$ (since $r\ge2$).

(a) *Length move.* For $L\ge1$, replacing $L$ by $L-1$ and $b_m$ by $b_m+1$ multiplies $H$ by $p(2-p)^{L-1}$. If $(L-1)p\ge1$, this factor exceeds 1.

(b) *Smoothing.* If $b_M=b_m+D$ with $D\ge2$, replacing $b_M$ by $b_M-1$ and $b_m$ by $b_m+1$ multiplies $H$ by $2^{D-1}\big(1-(\tfrac12-2^{-D})p\big)^{L}$. If $L\ge2$ and $(L-1)p<1$, this factor exceeds 1.

*Proof.* The factors follow from $C(x+1)=C(x)+x$ and the change of $\sum_i2^{-b_i}$.
(a) $(L-1)p\ge1>p$ forces $L\ge3$. By Bernoulli, strictly since $L-1\ge2$, $p(2-p)^{L-1}>p(1+(L-1)(1-p))=1+(1-p)((L-1)p-1)\ge1$.
(b) Here $Lp<L/(L-1)$. If $D=2$, the factor is $2(1-p/4)^L\ge2(1-Lp/4)>1$ since $Lp<2$. If $D\ge3$, the bracket is at least $1-p/2>1/2$. For $L\ge3$ we have $Lp<3/2$, so the factor is at least $4(1-Lp/2)>1$. For $L=2$ it is at least $4(1-p/2)^2>1$. $\square$

**Lemma 3.3 (shape of a maximiser).** If $(L;b)$ maximises $H$ on $\mathcal B_j$, then $L\le r$ and $b_i-b_t\le1$ for all $i,t$.

*Proof.* If $(L-1)p\ge1$, the length move stays in $\mathcal B_j$: $L-1\ge2$, the sum is kept, and the spread stays at most $\max(D,1)\le2r$, where $D$ is the old spread. It increases $H$, a contradiction. So $(L-1)p<1$, and $p\ge1/r$ gives $L\le r$. If the spread $D$ were at least 2, smoothing would stay in $\mathcal B_j$ and increase $H$. $\square$

**Lemma 3.4 (balanced values).** For $L\le r$ let $\mathrm{bal}(L)$ have $j-L$ entries $1$ if $L\le j$, or $L-j$ entries $-1$ if $L>j$, and zeros elsewhere. Then $H(L;\mathrm{bal}(L))=f(k,j,L)$. A tuple with spread at most 1 and sum $j-L$ is a permutation of $\mathrm{bal}(L)$, and $H$ is invariant under permuting $b$. This is Proposition 5.3(ii) of [1] in this notation.

**Lemma 3.5 (unique peak).** For $r\ge2$ and $0\le j\le r$, $f(k,j,\cdot)$ has a unique strict maximum on $\{0,\dots,r\}$, attained at some $\ell^*$ with $2\le\ell^*\le r$.

*Proof.* For $j=r$, $f(k,r,\ell)=f(k,0,\ell)$ for every $\ell\le r$, so take $j<r$. For $0\le L<r$, put $x_L=2r-j+L$ if $L<j$ and $x_L=r-j+L$ otherwise, so $x_L\ge2$. Then

$$R_L=\frac{f(k,j,L+1)}{f(k,j,L)}=T_L(x_L),\qquad T_L(x)=\frac{(x+1)^{L+1}}{2^{L+1}x^{L}}.$$

$R_0>1$, and $R_1>1$ because $(x+1)^2-4x=(x-1)^2>0$. For $L\ge1$, $R_L\ne1$, since $x_L$ would have to divide $(x_L+1)^{L+1}$, which is coprime to it. Within a branch,

$$\frac{T_{L+1}(x+1)}{T_L(x)}=\frac12\Big(1+\frac1{x+1}\Big)^2\Big(1-\frac1{(x+1)^2}\Big)^{L}\le\frac89<1\quad(x\ge2).$$

At the switch $L+1=j$, we have $x_L=2r-1$ and $x_j=r$, so $R_j=T_j(r)\le T_j(2r)<T_{j-1}(2r-1)=R_{j-1}$. Hence, once a ratio is below 1, every later ratio is below 1. The first $L$ with $R_L<1$ (or $r$, if there is none) is the unique strict maximum, and it is at least 2. $\square$

**Theorem 3.6 (box theorem).** Let $r\ge2$, $0\le j<r$ and let $\ell^*$ be as in Lemma 3.5. Then $(\ell^*;\mathrm{bal}(\ell^*))\in\mathcal B_j$, and $H\le f(k,j,\ell^*)$ on $\mathcal B_j$. Equality holds exactly when $L=\ell^*$ and $b$ is a permutation of $\mathrm{bal}(\ell^*)$. There is $\gamma\in(0,1)$ with $H\le(1-\gamma)f(k,j,\ell^*)$ at every other point of $\mathcal B_j$.

*Proof.* $\mathcal B_j$ is finite and nonempty, so $H$ has a maximiser. By Lemmas 3.3 and 3.4 it is a permutation of $\mathrm{bal}(L)$ with $L\le r$, and its value is $f(k,j,L)$. Since $(\ell^*;\mathrm{bal}(\ell^*))\in\mathcal B_j$, maximality and Lemma 3.5 force $L=\ell^*$. Any point with value $f(k,j,\ell^*)$ is a maximiser, so it lies on this orbit. Outside the orbit, $H$ takes finitely many values, all below $f(k,j,\ell^*)$, and this gives $\gamma$. $\square$

By Lemma 3.1 the same holds for $h(m;L)/2^{t_r(n)}$ over actual part sizes with $M+L=n=rd+j$, $2\le L\le2r$ and spread at most $2r$. Equality holds exactly when $L=\ell^*$ and the $m_i$ are $d+\mathrm{bal}(\ell^*)$ up to order, that is, as equal as possible.

For $3\le k\le10$, Theorem 3.6 recovers Proposition 5.3(iii) of [1], which was checked there by computer. Here it holds for every $k\ge3$.

## 4. Counting colourings of a host (no assumptions)

Call a labelling of the edges of $K(L;m)$ **good** if every small vertex has a large part to which all its edges are red. Let $N(L;m)$ be the number of good labellings, with no validity required.

**Lemma 4.1.** $N(L;m)=2^{E(m)}A(m)^L$, where $A(m)=2^M-\prod_i(2^{m_i}-1)$ counts the labellings of one small vertex's $M$ edges that are all red on some large part.

*Proof.* The small part is independent. A labelling is a free choice on the $E(m)$ edges between large parts, together with one star of $M$ edges at each small vertex, and goodness is a condition on each star separately. $\square$

**Lemma 4.2.** $2^M(S-P)\le A(m)\le2^MS$. Hence $N\le h(m;L)$, and $h^*(m;L)\le N$ when $S\ge P$.

*Proof.* The union bound over the $r$ parts gives the upper bound. The Bonferroni inequality $\prod_i(1-a_i)\le1-\sum_ia_i+\sum_{i<t}a_ia_t$ with $a_i=2^{-m_i}$ gives the lower bound. $\square$

**Lemma 4.3.** Every good labelling is valid, so $N(L;m)\le F(K(L;m))$.

*Proof.* $K(L;m)$ is $(r+1)$-partite, so it has no $K_{k+1}=K_{r+2}$ in any colour. A blue $K_k=K_{r+1}$ would use one vertex of every part. In particular it would use a small vertex $x$ and a vertex $y$ of the part to which $x$ is all red, but the edge $xy$ is red. $\square$

**Lemma 4.4.** Along the balanced sizes $m(d)=d+\mathrm{bal}(L)$ with $L\le r$, $h(m(d);L)/2^{t_r(rd+j)}=f(k,j,L)$ for every $d\ge1$, and $h^*(m(d);L)/2^{t_r(rd+j)}\to f(k,j,L)$.

*Proof.* The first claim is Lemmas 3.1 and 3.4. For the second, $h^*/h=(1-P/S)^L$, and $P/S=O(2^{-d})$. $\square$

With Lemmas 4.2 and 4.3 this gives, for $\ell^*$ and all large $d$, $h^*(m(d);\ell^*)\le N\le F(K(\ell^*;m(d)))\le F(rd+j)$. Hence $F(rd+j)\ge(1-o(1))f(k,j,\ell^*)2^{t_r(rd+j)}$ without either assumption.

## 5. Using the two assumptions

**Lemma 5.1 (Turán lower bound).** $F(n)\ge2^{t_r(n)}$, since the Turán graph $T_r(n)$ has no $K_k$ and every labelling of it is valid. Also $Qn^2/2-r/2\le t_r(n)\le Qn^2/2$.

**Lemma 5.2 (premises of Theorem 2.12, from A).** Let $n_0,C$ be as in Assumption A and let $\varepsilon>0$. Then every extremal graph $G$ on $n\ge n_0+2r+3+\lceil(r+\log\max(C,1))/(2\varepsilon)\rceil$ vertices satisfies the three premises of Assumption B.

*Proof.* $\log F(G)\ge t_r(n)\ge(Q-\varepsilon)\binom n2$ by Lemma 5.1. Deleting a set $U$ of $s\in\{1,2\}$ vertices gives $F(G-U)\le F(n-s)\le C\,2^{t_r(n-s)}$ by Assumption A. By Lemma 5.1, $t_r(n)-t_r(n-1)\ge Qn-r$ and $t_r(n)-t_r(n-2)\ge Q(2n-1)-r$. The slack $2\varepsilon n\ge r+\log\max(C,1)$ absorbs both constants. $\square$

**Proposition 5.3 (stability on extremal hosts).** Assume A and B, and let $\delta>0$. There are $N$ and $\varepsilon>0$ such that every extremal host $K(L;m)$ on $n\ge N$ vertices with $2\le L\le m_i$ has at least $(1-2^{-\varepsilon n})F(n)$ valid colourings satisfying `PerfectRed` with parameter $\delta$.

*Proof.* $K(L;m)=\top.\mathrm{comap}\,p$, where $p$ sends each vertex to a fixed vertex of its part. Apply Assumption B with $\delta$. Its premises hold by Lemma 5.2 at its $\varepsilon$. $\square$

**Lemma 5.4 (red stars).** Let $\delta=1/(2r)$, $L\le2r$ and $n=L+M\ge4r^2+1$. In every labelling of $K(L;m)$ satisfying `PerfectRed` with parameter $\delta$, every small vertex is all red to some whole large part. So the labelling is good.

*Proof.* Let $x$ be a small vertex and $Z_i$ its red block. Then $|Z_i|>n/r-\delta n=n/(2r)>2r\ge L$, so $Z_i$ contains a vertex $v$ of some large part $X$. The vertices of $X$ are pairwise nonadjacent, so all of $X$ lies in $Z_i$. The vertex $x$ is adjacent to all of $X$, so every edge from $x$ to $X$ is red. $\square$

**Proposition 5.5 (upper estimate).** Assume A and B. There are $N$ and $\varepsilon>0$ such that every extremal host $K(L;m)$ on $n\ge N$ vertices with $2\le L\le2r$ and $L\le m_i$ satisfies
$$(1-2^{-\varepsilon n})F(n)\le h(m;L).$$

*Proof.* Take $\delta=1/(2r)$ and $N\ge4r^2+1$. By Proposition 5.3, Lemma 5.4 and the upper bound of Lemma 4.2, $(1-2^{-\varepsilon n})F(n)\le\#\{\text{valid, PerfectRed}\}\le N(L;m)\le h(m;L)$. $\square$

Lemma 4.3 ("good implies valid") is used only for the lower bound. The converse is false: the triangle $K(1;(1,1))$ at $k=3$ has $N=6$ but $F=7$.

## 6. Proof of the theorem

The first assertion of the conjecture is Lemma 3.5. Fix $r\ge2$ and $0\le j<r$; the case $j=r$ is the case $j=0$, since both describe $n\equiv0\pmod r$ and $f(k,r,\cdot)=f(k,0,\cdot)$. Let $\ell^*$ and $\gamma$ be as in Theorem 3.6, and let $\varepsilon$ be as in Proposition 5.5. Write $n=rd+j$ and

$$X(d)=\frac{F(n)}{2^{t_r(n)}},\qquad a(d)=1-2^{-\varepsilon n},\qquad B(d)=\frac{h^*(m(d);\ell^*)}{2^{t_r(n)}}.$$

Then $a\to1$, $B\to f(k,j,\ell^*)=:f^*$ (Lemma 4.4), and $B\le X$ for large $d$ (end of Section 4).

Let $d$ be large and $G$ an extremal graph on $n$ vertices. By Assumption A, $G\cong K(L;m)$ with $2\le L\le2r$, $L\le m_i$ and spread at most $2r$, so $K(L;m)$ is extremal too. By Proposition 5.5 and Theorem 3.6 (through Lemma 3.1),

$$a\,X\le h(m;L)/2^{t_r(n)}\le f^*,\quad\text{and}\quad a\,X\le(1-\gamma)f^*\ \text{unless}\ L=\ell^*\text{ and the }m_i\text{ are as equal as possible}.$$

Since $aB\to f^*>(1-\gamma)f^*$ and $B\le X$, the second alternative fails for large $d$. So every large extremal graph has the shape of GoalExt. Conversely, a graph of that shape is isomorphic to an extremal one, because the shape is unique up to isomorphism and an extremal graph exists. So it is extremal. Finally $B\le X\le f^*/a$ gives $X\to f^*$, which is GoalLim. $\square$

## 7. Relation to the paper and earlier work

- **The route is the paper's.** Section 5 of [1] proves Theorem 1.15 (the conjecture for $3\le k\le10$) from Theorem 5.2, Theorem 2.12 and Proposition 5.3. Proposition 5.3(iii), the comparison of all candidate part sizes, was checked there by computer for $3\le k\le10$. Proposition 5.5 combines the stability fraction with the one-small-part upper bound corresponding to the right side of (5.6). The lower construction comes from Proposition 5.3(i). Lemma 4.2 requires $S\ge P$ before raising the Bonferroni lower bound to the power $L$, since an inequality whose lower side is negative can fail after raising to an even power. This condition holds eventually for the balanced hosts of Lemma 4.4.
- **What this package adds.** A proof of the comparison for every $k\ge3$ without computation (Lemmas 3.2–3.5 and Theorem 3.6), and a Lean proof of the whole implication from Theorems 5.2 and 2.12 to Conjecture 1.14. The unit moves of Lemma 3.2 are close to the paper's Claims 5.4.3–5.4.5. For example, Claim 5.4.5 treats a spread of at least $\ell+2$.
- **What is assumed.** Theorem 5.2 and the "furthermore" part of Theorem 2.12 of [1], and through Assumption B, Lemma 1.8 of [2]. For $3\le k\le7$, the published proof of Theorem 5.2 ends its Lemma 5.4 by "the same program as in the proof of Proposition 5.3(iii) with tweaked parameters", a computer check. This package takes Theorem 5.2 as published and does not repeat that check. For $k\le10$ the conjecture is already Theorem 1.15 of [1].
- **Related work.** The paper is the third in a series with [2] and Pikhurko–Staden–Yilma [3], which shows that some extremal graph is complete multipartite and determines $\log F(n;\boldsymbol k)$ to leading order. Our literature search (as of 2026-12-14) found no proof, disproof or formalization of Conjecture 1.14 for all $k$ beyond Theorem 1.15. It covered the citations of [1] in OpenAlex and Semantic Scholar, arXiv full text, the authors' pages, seminar listings, MathOverflow, GitHub code search, the openai/math corpus, the formal-conjectures repository and the Palomar registry. Google Scholar was not queried directly.

## 8. Relation to the Lean proof

The Lean proof follows Sections 3–6. Colour `0` is red, `F k G` counts valid labellings of the edges of `G`, `Fmax k n` maximises over graphs on `Fin n`, and `host L m` is $K(L;m)$ on the vertex type `Σ o : Option (Fin r), Fin (sz L m o)` (`none` is the small part).

| Step | Lean |
|---|---|
| Statement, $f$, $F$, assumptions | `ErdosRothschild.Optimisation.f`, `ErdosRothschild.Valid`, `ErdosRothschild.F`, `ErdosRothschild.Fmax`, `ErdosRothschild.host`, `ErdosRothschild.WinShape`, `ErdosRothschild.Peak`, `ErdosRothschild.GoalExt`, `ErdosRothschild.GoalLim`, `ErdosRothschild.Conj114`, `ErdosRothschild.InJ`, `ErdosRothschild.Hyp52`, `ErdosRothschild.PerfectRed`, `ErdosRothschild.Hyp212`, `ErdosRothschild.conjecture_1_14_conditional` (`Challenge.lean`; `ErdosRothschild/Defs.lean`) |
| Lemma 3.1 | `Normalisation.turan_rd`, `Normalisation.bridge` (`ErdosRothschild/Normalisation.lean`); `Optimisation.H_eq_52` (`Agreement.lean`) |
| Lemma 3.2 | `Optimisation.H_length_move`, `Optimisation.H_smooth_move` (`LengthMove.lean`); `Optimisation.gain_length`, `Optimisation.gain_smooth` (`UnitGain.lean`); `Optimisation.H_length_gain`, `Optimisation.H_smooth_gain` (`StrictMove.lean`) |
| Lemmas 3.3, 3.4 | `BoxDominance.Box`, `BoxDominance.share_lt_one`, `BoxDominance.share_ge`, `BoxDominance.maximiser_shape`, `BoxDominance.perm_of_spread_one`, `BoxDominance.H_perm` (`BoxDominance.lean`); `Optimisation.bal`, `Optimisation.H_bal` (`Optimisation.lean`) |
| Lemma 3.5 | `Optimisation.f_step`, `Optimisation.T_dec`, `Optimisation.T_switch`, `Optimisation.T_ne_one`, `Optimisation.f_peak`, `Optimisation.f_r_eq_f_zero` (`Optimisation.lean`); `peak_exists`, `peak_unique` (`Statement.lean`) |
| Theorem 3.6, actual sizes | `BoxDominance.box_main` (`BoxDominance.lean`); `Normalisation.norm_main` (`Normalisation.lean`) |
| Lemmas 4.1–4.3 | `HostCount.Good`, `HostCount.N`, `HostCount.N_eq` (`HostCount.lean`); `HostCount.A_add_prod`, `HostCount.N_le_h`, `HostCount.hStar_le_N`, `HostCount.good_valid`, `HostCount.N_le_F` (`HostBounds.lean`) |
| Lemma 4.4, lower bound | `Normalisation.h_bal_exact`, `Normalisation.hStar_limit` (`Normalisation.lean`); `HostCount.hStar_le_N_mbal` (`HostBounds.lean`); `Assembly.lower_le` (`Assembly.lean`) |
| Lemmas 5.1, 5.2, Proposition 5.3 | `Stability.pow_turan_le_Fmax`, `Stability.turan_Q`, `Stability.premises`, `Stability.host_eq_comap`, `Stability.stability` (`Stability.lean`) |
| Lemma 5.4 | `RedBlock.RedStars`, `RedBlock.redStars_of_perfectRed`, `RedBlock.card_target` (`RedBlock.lean`); `Main.good_of_redStars` (`Main.lean`) |
| Proposition 5.5 | `Assembly.Upper` (`UpperEstimate.lean`); `Main.upper` (`Main.lean`) |
| Section 6 | `Assembly.goals_lt`, `Assembly.conj114_of_upper` (`Assembly.lean`); `peak_r_iff`, `goalExt_r_iff`, `goalLim_r_iff`, `winShape_unique`, `Fmax_attained`, `F_iso` (`Statement.lean`, `Colourings.lean`); `Main.conj114_conditional` (`Main.lean`) |

Names outside the first row are relative to the namespace `ErdosRothschild`. Theorems 5.2 and 2.12 of [1] and Lemma 1.8 of [2] are not formalized: they enter only as the hypothesis of `conjecture_1_14_conditional`.

## References

1. O. Pikhurko and K. Staden, *Exact solutions to the Erdős–Rothschild problem*, Forum of Mathematics, Sigma 12 (2024) e8. https://doi.org/10.1017/fms.2023.117 (arXiv:2108.12789)
2. O. Pikhurko and K. Staden, *Stability for the Erdős–Rothschild problem*, Forum of Mathematics, Sigma 11 (2023) e23. https://doi.org/10.1017/fms.2023.12 (arXiv:2105.09991)
3. O. Pikhurko, K. Staden and Z. B. Yilma, *The Erdős–Rothschild problem on edge-colourings with forbidden monochromatic cliques*, Mathematical Proceedings of the Cambridge Philosophical Society 163 (2017) 341–356. https://doi.org/10.1017/S0305004116001031 (arXiv:1605.05074)
