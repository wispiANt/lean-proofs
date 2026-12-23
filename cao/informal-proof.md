# Sharp constant 2 in Bourin's monotone-pair inequality for normal matrices (Cao's Question 6.4)

**Setting.** $M_n$ is the space of complex $n\times n$ matrices and $M_n^+$ its positive semidefinite cone. Bourin [1, printed p. 13]: "A pair $(A, B)$ in $M_n^+$ is called a monotone pair if $A = f(C)$ and $B = g(C)$ for two non-decreasing functions $f(t)$, $g(t)$ and some $C \in M_n^+$." Equivalently, there are a unitary $Q$ and nonnegative nondecreasing lists $a,b$ with $A=Q\operatorname{diag}(a)Q^*$ and $B=Q\operatorname{diag}(b)Q^*$ (diagonalize $C$ with nondecreasing eigenvalues; conversely take $C=Q\operatorname{diag}(0,1,\dots,n-1)Q^*$). The singular values of $X$ are $s_1(X)\ge\dots\ge s_n(X)$, and $\|X\|_{(k)}=\sum_{j\le k}s_j(X)$ is the Ky Fan $k$-norm ($\|X\|_{(k)}=\|X\|_1$, the trace norm, for $k\ge n$).

**Conjecture A** [1, printed p. 14]: "Let $Z \in M_n$ be a normal matrix. If $(A, B)$ is a monotone pair in $M_n^+$, then, for all symmetric norms, $\|AZB\| \le \sqrt2\,\|ZAB\|$." Bourin records that E. Ricard proved it with the constant $8$. The question goes back to Bourin's 1999 paper [2] and is recalled in [3, Remark 3.17]. Cao [4] disproved the constant $\sqrt2$, proved that every universal constant is at least $2$, and asked:

**Question 6.4** [4]: "Let $C_{\rm sym}$ be the smallest universal constant such that $\|AZB\| \le C_{\rm sym}\|ZAB\|$ holds for all $n \ge 1$, all (possibly non-Hermitian) normal $Z \in M_n$, all monotone pairs $(A,B) \in M_n^+$, and all symmetric norms $\|\cdot\|$. By Theorem 6.1, $C_{\rm sym} \in [2, 2\sqrt2]$. Does $C_{\rm sym} = 2$ hold for all normal $Z$?"

**Theorem.** Let $(A,B)$ be a monotone pair in $M_n^+$ and $Z\in M_n$ normal.

- **(A) Ky Fan norms.** $\|AZB\|_{(k)}\le 2\,\|ZAB\|_{(k)}$ for every $k\ge0$, and $\|AZB\|_1\le\sqrt3\,\|ZAB\|_1$.
- **(B) Symmetric gauges.** $N(s(AZB))\le 2\,N(s(ZAB))$ for every symmetric gauge $N$ on $\mathbb R^n$: nonnegative, positively homogeneous, subadditive, and invariant under permutations and sign changes of the coordinates (seminorms allowed).
- **(C) Sharpness.** For each $k\ge1$, if $\|AZB\|_{(k)}\le C\,\|ZAB\|_{(k)}$ for all $n$, all monotone pairs and all Hermitian $Z$, then $C\ge2$. Hence $2$ is the least universal constant for each Ky Fan $k$-norm.

**Corollary (answer to Question 6.4).** $C_{\rm sym}=2$. For a unitarily invariant norm $\|\cdot\|$ on $M_n$, $N(x)=\|\operatorname{diag}(x)\|$ is a symmetric gauge (permutation and diagonal sign matrices are unitary), and $\|X\|=N(s(X))$ by the singular value decomposition; this is the elementary direction of von Neumann's theorem. So (B) gives $\|AZB\|\le2\|ZAB\|$, and (C) at $k=1$ (the operator norm) shows that no smaller constant works.

**Lean.** The [earlier formalization](https://github.com/wispiANt/lean-proofs/tree/2cce1fa4abad69b4cf955fde1b9b732e72d99967/bourin-monotone-pair) supplies (A)–(C) and the Ky Fan identifications. This extension formalizes the matrix norm upper bound in the corollary. The statements are `cao` (the matrix norm bound), `ky_formula`, `ky_trace`, `bourin` ((A)), `symmetric` ((B)), `sharp_hermitian` ((C)) and `optimal` ((A) and (C) together, for normal $Z$), in `Challenge.lean` and `Solution.lean`. All Lean names below are in the namespace `Bourin`, except the Section 8 helpers from `shift` to `lower`, which are in `Bourin.Stair`; module names refer to `Bourin/`. The Lean product is `Z*(A*B)`, that is $ZAB$.

## 1. Ky Fan norms by frames (Frames, KyFan)

For $M\in M_n$ let $\operatorname{mass}(M)_j=\sum_i|M_{ij}|^2$ be the squared length of column $j$ and $\operatorname{total}(M)=\sum_j\operatorname{mass}(M)_j=\|M\|_F^2$. A *frame* is a matrix $U$ with $\operatorname{mass}(U^*M)_j\le\operatorname{mass}(M)_j$ for all $M,j$, that is a contraction (`Frame`); every column of a frame has mass at most $1$ (`Frame.col`), and a matrix with $U^*U$ diagonal with entries at most $1$ is a frame (`frame_of_gram`). Put
$$\operatorname{ky}_k(X)=\sup\{\operatorname{Re}\operatorname{tr}(R^*XS):\ R,S\text{ frames},\ \|R\|_F^2\le k,\ \|S\|_F^2\le k\}$$
(`test`, `scores`, `ky`).

An *expansion* of $X$ is $X=U\operatorname{diag}(s)V^*$ with $U,V$ frames and $s\ge0$ (`Expansion`).

**Lemma 1.1 (splitting, `split`).** Let $X=U\operatorname{diag}(s)V^*$ be an expansion, $R,S$ any matrices, $t\ge0$ and $a,b>0$ with $ab=1$. Then
$$2\operatorname{Re}\operatorname{tr}(R^*XS)\le t\big(\|R\|_F^2+\|S\|_F^2\big)+\sum_j(s_j-t)_+\big(a\operatorname{mass}(R^*U)_j+b\operatorname{mass}(S^*V)_j\big).$$

*Proof.* $\operatorname{Re}\operatorname{tr}(R^*XS)=\sum_j s_j\operatorname{Re}\langle (R^*U)_j,(S^*V)_j\rangle$. Write $s_j=\min(s_j,t)+(s_j-t)_+$. For the first part use $2\operatorname{Re}\bar zw\le|z|^2+|w|^2$ and Bessel: $\sum_j\operatorname{mass}(R^*U)_j=\|U^*R\|_F^2\le\|R\|_F^2$ since $U$ is a frame. For the second use $2\operatorname{Re}\bar zw\le a|z|^2+b|w|^2$ (`young`). $\square$

**Theorem 1.2 (`ky_formula`, `ky_trace`).** $\operatorname{ky}_k(X)$ is the largest sum of at most $k$ singular values of $X$; in particular $\operatorname{ky}_k(X)=\|X\|_{(k)}$ and $\operatorname{ky}_n(X)=\|X\|_1$.

*Proof.* The singular values are listed as `singular X`, the square roots of the eigenvalues of $X^*X$ in the order of an eigenbasis $W$; `normalize` produces $U$ with $X=U\operatorname{diag}(s)W^*$, $U^*XW=\operatorname{diag}(s)$ and $U$ a frame. Upper bound (`Expansion.upper`): Lemma 1.1 with $a=b=1$, column masses at most $1$ and $\|R\|_F^2,\|S\|_F^2\le k$ gives $\operatorname{Re}\operatorname{tr}(R^*XS)\le tk+\sum_j(s_j-t)_+$ for every $t\ge0$; choose $I$ indexing the $\min(k,n)$ largest values. Take $t=0$ if $I$ contains all indices and $t=\max_{j\notin I}s_j$ otherwise. Then $tk+\sum_j(s_j-t)_+=\sum_{i\in I}s_i$ (`top`, `threshold`). Lower bound (`singular_lower`): masking $U$ and $W$ to the columns in a set $I$ with $|I|\le k$ (`Frame.mask`) gives admissible frames with test value $\sum_{i\in I}s_i$. $\square$

## 2. Paired expansions (Frames)

**Lemma 2.1 (`paired`).** If $YY^*=X^*X$, there are frames $U,V,W$ with $X=V\operatorname{diag}(s)W^*$ and $Y=W\operatorname{diag}(s)U^*$, where $s$ = `singular X`.

*Proof.* Take an orthonormal eigenbasis $W$ of $X^*X=YY^*$ and apply `normalize` to $X$ (on the right of $W$) and to $Y^*$ (on the right of the same $W$). $\square$

In the common eigenbasis, write $A=\operatorname{diag}(a)$, $B=\operatorname{diag}(b)$, $\delta_i=a_ib_i$ and $\Delta=\operatorname{diag}(\delta)=AB$. If $Z$ is normal then $(\Delta Z)(\Delta Z)^*=\Delta ZZ^*\Delta=\Delta Z^*Z\Delta=(Z\Delta)^*(Z\Delta)$, so Lemma 2.1 gives
$$Z\Delta=V\operatorname{diag}(s)W^*,\qquad \Delta Z=W\operatorname{diag}(s)U^*,\qquad s=s(Z\Delta),$$
with one family $W$ shared: on the right of $Z\Delta$ and on the left of $\Delta Z$.

## 3. The scalar mixture (Scalar)

For $x>0$ and $w\ge0$ put $F_w(x)=x/(x+w)$ and $L_w(x)=w/(x+w)=1-F_w(x)$ (`F`, `L`). A *mixture* supported in $[0,u]$ is a pair $(H,P)$ of finite nonnegative combinations $H=\sum c_wF_w$, $P=\sum c_wF_wL_w$ with $0\le w\le u$ (`Mix`). Then $0\le P\le H$. Wherever $H>0$, write $p=P/H\in[0,1]$.

**Lemma 3.1 (one interval, `Mix.step`).** If $(H,P)$ is supported in $[0,u]$ and $0<u<v$, there is a mixture $(J,K)$ supported in $[0,v]$ with, for every $x>0$,
$$J=\gamma H,\qquad K=\gamma\big(P+H(L_v-L_u)\big),\qquad \gamma(x)=\frac vu\cdot\frac{x+u}{x+v}\quad(\texttt{gain}).$$

*Proof.* Replace each atom $c\,F_w$ ($w\le u$) by $c\frac vu\alpha F_w+c\frac vu\beta F_v$ with $\alpha=\frac{u-w}{v-w}$, $\beta=\frac{v-u}{v-w}$, both nonnegative. Clearing denominators gives $\alpha F_w+\beta F_v=F_w\frac{x+u}{x+v}$ and $\alpha F_wL_w+\beta F_vL_v=F_w\frac{x+u}{x+v}(L_w+L_v-L_u)$. $\square$

**Construction (`construction`).** Let $a,b$ be positive and nondecreasing and $x_i=\delta_i^2=(a_ib_i)^2$, a nondecreasing list. Start with $H=b_0^2F_0=b_0^2$, $P=0$. For $j=0,1,\dots$ apply Lemma 3.1 with $u=x_j=(a_jb_j)^2$ and $v=(a_jb_{j+1})^2$, so $u\le v\le x_{j+1}$ (when $u=v$ nothing changes). After the last step, for each data point $x=x_i$ every interval $[u,v]$ lies either below $x$ ($v\le x$, when $j<i$) or above it ($u\ge x$, when $j\ge i$); none straddles $x$. Since $b_{j+1}^2/b_j^2=v/u$, the product of $v/u$ over the intervals below $x_i$ is $b_i^2/b_0^2$, and
$$\frac{H(x_i)}{b_i^2}=\prod_{\text{below}}\frac{x+u}{x+v}\ \prod_{\text{above}}\frac vu\cdot\frac{x+u}{x+v},\qquad p_i=\frac{P(x_i)}{H(x_i)}=\sum_{\text{intervals}}\big(L_v(x_i)-L_u(x_i)\big).$$

**Lemma 3.2 (packing, `Pack`, `pack_bound`, `Fits`, `Fits.step`).** Let $Q_i=H(x_i)/b_i^2$ and $m_i=\min(p_i,1-p_i)$. Then $Q_i\le1+2m_i$ and $1/Q_i\le1+2m_i$.

*Proof.* Fix $x=x_i$ and send each interval to $[\ell,r]=[L_u(x),L_v(x)]\subset[0,1]$. These images have disjoint interiors and total length $p=p_i$. An interval above $x$ lands in the right half $[1/2,1]$ and contributes the factor $\frac vu\frac{x+u}{x+v}=r/\ell$; one below lands in $[0,1/2]$ and contributes $\frac{x+u}{x+v}=(1-r)/(1-\ell)$. In the right half, if the intervals to the left of $[\ell,r]$ have total length $S$, then $\ell\ge\frac12+S$, so $r/\ell\le\frac{1+2S+2h}{1+2S}$ with $h=r-\ell$; the product telescopes to at most $1+2R$, where $R$ is the total length in the right half. In the left half, $\ell\ge S$ gives $(1-r)/(1-\ell)\le\frac{1-S-h}{1-S}$, and the product is at most $1-L$, where $L$ is the total length there. So
$$Q\le(1+2R)(1-L)\le\min(1+2p,\ 3-2p)=1+2m,$$
because $p=R+L$ and $3-2p-(1+2R)(1-L)=(1-2R)(2-L)\ge0$. Reflecting $[0,1]$ by $y\mapsto1-y$ exchanges the two kinds of factor with their reciprocals, which gives the same bound for $1/Q$. In Lean the two halves are tracked as two packings (`Pack`, with `Pack.append` and `Pack.prepend` for a new interval), the invariant through the construction is `Fits`, and `pack_bound` is the final estimate. $\square$

**Lemma 3.3 (costs, `Costs`, `Fits.cost`).** With $Q=Q_i$, $p=p_i$, put
$$c=(1-p)Q,\quad e=pQ,\quad f=(1-p)/Q,\quad g=p/Q.$$
Then $c+e\le2$, $f+g\le2$, $e\le9/8$, $f\le9/8$ and $c+g\le4/3$.

*Proof* (`estimates`). Put $m=\min(p,1-p)$ and $U=1+2m$. By Lemma 3.2, $c+e=Q$ and $f+g=1/Q$ are at most $U\le2$. Since $p,1-p\le1-m$, both $e$ and $f$ are at most $(1-m)U=\tfrac98-2(m-\tfrac14)^2$.
For the shared sum, put $y=\max(Q,1/Q)$, $z=1/y$ and $D=U-y\ge0$. Pairing the larger coefficient with $y$ gives $c+g\le(1-m)y+mz$. Since $yz=1$, $z\le1$ and $U(1-m)=1+m(1-2m)\ge1$, we have
$$U(z-(1-m))\le (U-y)z\le D.$$
Dividing by $U\ge1$ gives $z-(1-m)\le D/U\le D$. Thus $m(z-(1-m))\le mD\le(1-m)D$, so
$$c+g\le(1-m)(1+2m)+m(1-m)=(1-m)(1+3m)=\tfrac43-3\big(m-\tfrac13\big)^2\le\tfrac43.\ \square$$

## 4. Two multipliers (Multiplier)

Let $a,b>0$ be nondecreasing, $(H,P)$ the mixture of Section 3, and put $d_i=1/b_i$ and $e_i=b_i/H(x_i)$, so that $d_i\delta_i=a_i$ and $e_iH(x_i)=b_i$. For an atom $w$ let $F_i=F_w(x_i)$ and $G_i=\delta_i\sqrt w/(x_i+w)$ (`G`); then $G_i^2=F_iL_w(x_i)$ (`Gsq`) and
$$\delta_iF_iF_j+\delta_jG_iG_j=\delta_iF_j\qquad(\texttt{reconstruct}),$$
since $\delta_j^2=x_j$. Entrywise this says (`identity`)
$$\operatorname{diag}(d\delta)\,Z\,\operatorname{diag}(e\,F)=\operatorname{diag}(dF)(\Delta Z)\operatorname{diag}(eF)+\operatorname{diag}(dG)(Z\Delta)\operatorname{diag}(eG).$$
Summing over the atoms with weights $c_w$ turns $\operatorname{diag}(eF)$ on the left side into $\operatorname{diag}(eH(x))=B$, so $AZB$ (`middle`) is a sum of diagonal compressions of $\Delta Z$ and of $Z\Delta$ (`output`). Across atoms, $\sum c_wF_i^2=H(x_i)-P(x_i)$ and $\sum c_wG_i^2=P(x_i)$. The weights met below are, in the notation of Lemma 3.3,
$$d_i^2(H-P)=c,\quad d_i^2P=e,\quad e_i^2(H-P)=f,\quad e_i^2P=g.$$

## 5. The main estimate (Multiplier)

**Theorem 5.1 (`positive_split`).** Let $a,b$ be positive and nondecreasing, $Z$ normal, $k\ge0$ and $t\ge0$. With $s=s(Z\Delta)$,
$$\operatorname{ky}_k\big(\operatorname{diag}(a)Z\operatorname{diag}(b)\big)\le 2tk+\sqrt3\sum_j(s_j-t)_+.$$

*Proof.* Let $R,S$ be frames with $\|R\|_F^2,\|S\|_F^2\le k$ (`ky_le`). Apply Lemma 1.1 to each compression of Section 4 (`atom_bound`, `mix_bound`): to $\Delta Z=W\operatorname{diag}(s)U^*$ with Young weights $(a_0,b_0)$, and to $Z\Delta=V\operatorname{diag}(s)W^*$ with the weights reversed, $(b_0,a_0)$, where $a_0=3\sqrt3/4$, $b_0=4\sqrt3/9$, $a_0b_0=1$. Sum over atoms (`bill`, `charge`) and bound with Lemma 3.3 (`two_charge`, `combined`):

- *Threshold part.* $R$ carries the weights $c+e\le2$ and $S$ the weights $f+g\le2$, so this part is at most $t(2k+2k)=4tk$.
- *Excess part.* The shared family $W$ appears on the left of $\Delta Z$ with weight $a_0c$ and on the right of $Z\Delta$ with weight $a_0g$, in total at most $a_0\cdot\frac43$; $U$ carries $b_0f\le b_0\cdot\frac98$ and $V$ carries $b_0e\le b_0\cdot\frac98$. Every column of a frame has mass at most $1$, so this part is at most $(\frac43a_0+\frac94b_0)\sum_j(s_j-t)_+=2\sqrt3\sum_j(s_j-t)_+$.

Hence $2\operatorname{Re}\operatorname{tr}(R^*AZBS)\le4tk+2\sqrt3\sum_j(s_j-t)_+$. $\square$

## 6. Proof of (A) (Bounds)

*Factor 2 (`diagonal_ky`).* Choose $t\ge0$ and a set $I$ with $|I|\le k$ such that $tk+\sum_j(s_j-t)_+=\sum_{i\in I}s_i$ (`threshold`). Theorem 5.1 and $\sqrt3\le2$ give $\operatorname{ky}_k(AZB)\le2\big(tk+\sum_j(s_j-t)_+\big)=2\sum_{i\in I}s_i\le2\operatorname{ky}_k(Z\Delta)$ (`singular_lower`).

*Trace norm (`diagonal_trace`).* Take $t=0$, $k=n$, and use `ky_trace`: $\operatorname{ky}_n(AZB)\le\sqrt3\sum_js_j=\sqrt3\operatorname{ky}_n(Z\Delta)$.

*Zero eigenvalues (`perturb`).* For $a,b\ge0$ nondecreasing, $a+\varepsilon$ and $b+\varepsilon$ are positive and nondecreasing. The source $Z\operatorname{diag}((a+\varepsilon)(b+\varepsilon))$ is $Z\Delta+\varepsilon Z\operatorname{diag}(a+b)+\varepsilon^2Z$, so its $\operatorname{ky}_k$ is at most $\operatorname{ky}_k(Z\Delta)$ plus a quadratic in $\varepsilon$ (`ky_add`, `ky_scale`). For fixed test frames the left side is continuous in $\varepsilon$; letting $\varepsilon\to0$ (`at_zero`) and taking the supremum over frames gives the bound at $\varepsilon=0$.

*General monotone pairs (`bourin`).* With $A=Q\operatorname{diag}(a)Q^*$, $B=Q\operatorname{diag}(b)Q^*$ (`MonotonePair`), $T=Q^*ZQ$ is normal, $AZB=Q\operatorname{diag}(a)T\operatorname{diag}(b)Q^*$ and $ZAB=Q\,T\operatorname{diag}(ab)\,Q^*$, and $\operatorname{ky}_k$ is unitarily invariant (`move_frame`, `ky_rotate`). $\square$

## 7. Proof of (B) (Dominance)

**Theorem 7.1 (`dominance`).** If $\operatorname{ky}_k(X)\le2\operatorname{ky}_k(Y)$ for all $k$, then $N(s(X))\le2N(s(Y))$ for every symmetric gauge $N$ (`Gauge`).

*Proof.* We may assume $x=s(X)\ne0$. Since $N$ is sublinear, Hahn–Banach (Mathlib's `exists_extension_of_le_sublinear`) gives $w\in\mathbb R^n$ with $\langle w,x\rangle=N(x)$ and $\langle w,y\rangle\le N(y)$ for all $y$ (`support`). Reorder $s(Y)$ to a list $y$ in the same order as $w$ (via `Tuple.sort`), and let $w^+=\max(w,0)$. For each level $\tau\ge0$ the set $I_\tau=\{i:w^+_i>\tau\}$ carries the $|I_\tau|$ largest entries of $y$, so
$$\sum_{i\in I_\tau}x_i\le\operatorname{ky}_{|I_\tau|}(X)\le2\operatorname{ky}_{|I_\tau|}(Y)\le2\sum_{i\in I_\tau}y_i$$
(`singular_lower`, `top_ky`). Summing over the level sets (`layers`) gives $\langle w^+,x\rangle\le2\langle w^+,y\rangle$. As $x\ge0$, $N(x)=\langle w,x\rangle\le\langle w^+,x\rangle$. Put $y'_i=\pm y_i$ with the sign of $w_i$; then $\langle w^+,y\rangle\le\langle w,y'\rangle\le N(y')=N(s(Y))$ by sign and permutation invariance. $\square$

(B) is `symmetric`: Theorem 7.1 applied to (A).

## 8. Proof of (C) (Sharp)

Fix $k\ge1$ and an integer $m\ge2$, put $t=m$ and $n=2mk$, and group the indices into $2m$ blocks of size $k$, block $r(i)=\lfloor i/k\rfloor$. Let
$$a_i=t^{\lfloor r/2\rfloor},\qquad b_i=t^{\lceil r/2\rceil}\qquad(\texttt{A},\ \texttt{B}),$$
both positive and nondecreasing, so $(\operatorname{diag}(a),\operatorname{diag}(b))$ is a monotone pair with $Q=I$, and $a_ib_i=t^{r}$. Let $S_k$ be the shift with ones at $(i,i+k)$ (`shift`), $H=S_k\operatorname{diag}(t^{-r(i)})$ and $Z=H+H^*$, real symmetric (`H`).

*Upper bound for $ZAB$ (`source_eq`, `shift_bound`, `right`).* $Z\operatorname{diag}(ab)=S_k+t^{-1}S_k^*$. A frame has $\operatorname{ky}_k\le k$, so $\operatorname{ky}_k(ZAB)\le k(1+1/t)$.

*Lower bound for $AZB$ (`indicator`, `admissible`, `edge`, `edge_sum`, `lower`).* Between consecutive blocks $r$ and $r+1$, for each $i$ in block $r$, $AZB$ has a unit entry at $(i,i+k)$ if $r$ is even and at $(i+k,i)$ if $r$ is odd: for $r$ even, $a_i\,t^{-(r+1)}\,b_{i+k}=t^{r/2}t^{-(r+1)}t^{r/2+1}=1$, and for $r$ odd the entry of $H^*$ gives $a_{i+k}\,t^{-(r+1)}\,b_i=1$ in the same way. Let $R$ have entry $c=m^{-1/2}$ at $(i,\,i\bmod k)$ for $i$ in even blocks, and $S$ the same for odd blocks. For either parity, distinct columns have disjoint supports. Each column with index $j<k$ contains one entry $c$ per block of that parity, giving squared length $mc^2=1$. The remaining columns vanish. Thus each Gram matrix is diagonal with entries at most one, giving the frame condition. The sum of its diagonal entries counts the ambient indices $j<k$, a subset of $\{0,\ldots,k-1\}$. Hence $\|R\|_F^2\le k$ and $\|S\|_F^2\le k$. Their test value counts the $(2m-1)k$ unit entries: $\operatorname{ky}_k(AZB)\ge(2m-1)k\,c^2=k(2-1/m)$.

*Conclusion (`sharp_hermitian`, `sharp`, `optimal`).* If $C<2$, choose $m>\max(1,(1+C^+)/(2-C^+))$; then $k(2-1/m)>C\,k(1+1/m)$, contradicting the assumed bound. This is Cao's staircase [4, Theorem 3.2, Corollary 3.3], with $k$ interleaved copies and explicit test frames in place of Cao’s singular value limit. With (A), `optimal` states that $2$ is the least constant for normal $Z$ and each $k\ge1$. $\square$

## 9. What this says about Conjecture A and Question 6.4; relation to earlier work

- **Conjecture A.** The constant $\sqrt2$ is false: Cao [4, Theorem 2.1] gives a $4\times4$ counterexample for the operator norm, He [5] another one, and Cao's staircase [4, Theorem 3.2, Corollary 3.3] shows that every universal constant is at least $2$ for the operator norm and each Ky Fan $k$-norm. (C) proves the necessary bound for constants valid on all Hermitian inputs and positive semidefinite pairs. Cao’s examples already force it on real symmetric inputs and positive definite pairs. Cao also proves that the conjecture holds for all symmetric norms when $n\le3$ [4, Theorem 5.1] and that $\sqrt2$ fails for the Schatten $p$-norms with $p>5.1571$ [4, Theorem 4.1]; neither is formalized here.
- **Question 6.4.** Cao's Theorem 6.1 proves the constant $2$ for the operator norm (all normal $Z$) and for all symmetric norms when $Z$ is Hermitian, and $2\sqrt2$ for all normal $Z$ and all symmetric norms, leaving $C_{\rm sym}\in[2,2\sqrt2]$. (A) and (B) give the upper bound $2$ for all normal $Z$; with the lower bound this gives $C_{\rm sym}=2$, as in the Corollary.
- **Ky Fan norms.** [4, Theorem 6.1(1)] proves $\|AZB\|_{(k)}\le2\|(ZD)\oplus(ZD)\|_{(k)}$ with $D=AB$. (A) proves $\|AZB\|_{(k)}\le2\|ZD\|_{(k)}$ for every $k$. The right sides agree for $k=1$ and the latter can be smaller for $k>1$.
- **Trace norm.** (A) gives $\sqrt3$. Cao's Schatten bound [4, Theorem 6.1(3)] at $p=1$ gives $2\sqrt2$ for normal $Z$ and $2$ for Hermitian $Z$. We do not claim that $\sqrt3$ is sharp; whether $\|AZB\|_1\le\sqrt2\|ZAB\|_1$ holds is left open here (the staircase lower bound concerns a fixed $k$ as $n\to\infty$, and Cao's Theorem 4.1 gives staircase counterexamples for $p>p_0$, where $p_0=5.15708663\ldots$).
- **Methods.** The proof adapts two ideas of Cao's Section 6 [4]. Cao’s harmonic-mean compression [4, Lemmas 6.2 and 6.3] uses the functions $sx/(s+x)$ of $D^2$ to write $H(ZD)H^{-1}$ as a sum of diagonal compressions of $ZD$ and $DZ$, and then compares $AZB=(AH^{-1})(HZDH^{-1})(HA^{-1})$; Sections 3 and 4 use the same family of functions, built by the interval construction of Lemma 3.1 instead of a concave envelope, with the cost bounds of Lemma 3.3. Cao’s shared-modulus trace contraction uses the identity $|ZAB|=|(ABZ)^*|$ [4, Theorem 6.1, Step 2]; Section 2 uses the same fact in the form of a shared vector family $W$. The difference from [4] is the bookkeeping of the three vector families, with the shared one at cost $4/3$, which gives the factor $2$ for all Ky Fan norms without doubling $ZD$. For $k=1$, Cao already obtained the sharp factor $2$ [4, Theorem 6.1(1)–(2)].

## From gauges to matrix norms

In `Bourin/Bridge.lean`, send a linear endomorphism of complex Euclidean space to its matrix in the standard orthonormal basis. Composition becomes multiplication and the adjoint becomes conjugate transpose. An isometric automorphism has adjoint equal to its inverse. Consequently `coords_unit` gives both unitary identities. Pulling the matrix norm back along this linear map gives a seminorm invariant under independent isometries on either side.

Apply Tau Ceti’s `exists_isSymmetricGauge_forall_map_eq` to this seminorm. Its gauge uses a list of length equal to the dimension. The right Gram operator has matrix $X^*X$. Mathlib defines the matrix eigenvalue list by reindexing the operator eigenvalues. Taking square roots entry by entry proves `spectrum_list` under the inverse reindexing `indices`. This bijection retains every multiplicity, including zeros, and works on the empty index set. No unitary completion of the left frame from `normalize` is needed.

Compose the gauge with the index change. Its seminorm laws give subadditivity and positive homogeneity, permutation invariance survives reindexing, and invariance under taking absolute values gives the signs condition. Thus `asGauge` supplies precisely the hypotheses of `symmetric`. Substitution for both products proves `cao`.

## 10. Relation to the Lean proof

The Lean proof follows Sections 1–8 and the section From gauges to matrix norms. Matrices are `Mat n`, complex matrices indexed by `Fin n`; `D a` is the diagonal matrix of a real list. `MonotonePair A B` is the unitary-diagonalization form of the definition above. `singular A` lists the singular values in the order of an eigenbasis of $A^*A$, unsorted; every statement is invariant under reordering. `ky k A` is the variational quantity of Section 1, so `ky_formula` is part of the statement: it identifies `ky` with the Ky Fan norm for every $k$, including $k=0$ and $k>n$, and `ky_trace` with the trace norm at $k=n$. `Gauge` is the symmetric gauge of (B); it allows seminorms, so (B) covers more than norms. The equivalence of the two definitions of a monotone pair is explained above and remains informal.

| Step | Lean |
|---|---|
| Statements | `cao`, `ky_formula`, `ky_trace`, `bourin`, `symmetric`, `sharp_hermitian`, `optimal` (`Challenge.lean`, `Solution.lean`) |
| Section 1 | `mass`, `total`, `Frame`, `Frame.col`, `frame_of_gram`, `frame_one`, `test`, `scores`, `ky`, `ky_le`, `Expansion`, `young`, `split`, `singular`, `normalize` (`Frames.lean`); `top`, `threshold`, `Frame.mask`, `Expansion.upper`, `test_le`, `singular_lower`, `ky_formula`, `ky_trace` (`KyFan.lean`) |
| Section 2 | `paired` (`Frames.lean`) |
| Section 3 | `F`, `L`, `Mix`, `gain`, `Mix.step`, `Pack`, `emptyPack`, `Pack.expand`, `Pack.append`, `Pack.prepend`, `pack_bound`, `Fits`, `Lmono`, `Lrange`, `Fits.expand`, `Fits.step`, `X`, `construction`, `Costs`, `Fits.cost` (`Scalar.lean`) |
| Section 4 | `G`, `Gsq`, `reconstruct`, `output`, `identity`, `middle`, `source` (`Multiplier.lean`) |
| Section 5 | `charge`, `bill`, `atom_bound`, `mix_bound`, `charge_le`, `two_charge`, `combined`, `positive_split` (`Multiplier.lean`) |
| Section 6 | `ky_add`, `ky_nonneg`, `ky_scale`, `at_zero`, `perturb`, `diagonal_ky`, `diagonal_trace`, `move_frame`, `ky_rotate_le`, `ky_rotate`, `MonotonePair`, `bourin` (`Bounds.lean`) |
| Section 7 | `Gauge`, `support`, `layers`, `top_ky`, `dominance`, `symmetric` (`Dominance.lean`) |
| Section 8 | `shift`, `shift_frame`, `shift_bound`, `A`, `B`, `H`, `source_eq`, `right`, `pick`, `count`, `indicator`, `admissible`, `term`, `by_edges`, `edge`, `edge_sum`, `lower`, `sharp_hermitian`, `sharp`, `optimal` (`Sharp.lean`) |
| From gauges to matrix norms | `Space`, `coords`, `coords_comp`, `coords_unit`, `indices`, `spectrum_list`, `asGauge`, `cao` (`Bridge.lean`) and Tau Ceti’s `TauCeti.UnitarilyInvariantSeminorm.exists_isSymmetricGauge_forall_map_eq` |

## References

1. J.-C. Bourin, *A Journey into Matrix Analysis*, arXiv:2307.03064v1 (2023), Section 1.1: monotone pair, printed p. 13; Conjecture A, printed p. 14. https://arxiv.org/pdf/2307.03064v1#page=14
2. J.-C. Bourin, *Some inequalities for norms on matrices and operators*, Linear Algebra Appl. 292 (1999), 139–154. https://doi.org/10.1016/S0024-3795(99)00024-5
3. J.-C. Bourin and T. Zhang, *Matrix triangle inequalities: past, present, and future*, Rev. Math. Phys. (2026). https://doi.org/10.1142/S0129055X26500236 (arXiv:2610.30538v1, Remark 3.17)
4. S. Cao, *Disproof of Bourin's 1999 Norm Inequality Conjecture and Sharp Universal Constants*, Zenodo (2026), CC BY 4.0. https://doi.org/10.5281/zenodo.24632884
5. Z. He, *A four-dimensional real symmetric counterexample to Bourin's Conjecture A*, Zenodo (2026). https://doi.org/10.5281/zenodo.24776509
