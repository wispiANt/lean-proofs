# The weighted Freewan–Hayajneh norm inequality for s, r ≥ 1 (Conjecture 3 of Freewan and Hayajneh, MIA 2024)

**Setting.** $P_n$ is the set of positive definite complex $n\times n$ matrices; real and complex powers of $X\in P_n$ are taken by the spectral theorem. For $X,Y\in P_n$ and $t\in[0,1]$ the weighted geometric mean is $X\sharp_tY=X^{1/2}(X^{-1/2}YX^{-1/2})^tX^{1/2}$. A norm $|||\cdot|||$ on $M_n(\mathbb C)$ is unitarily invariant if $|||UXV|||=|||X|||$ for all unitary $U,V$. $\lambda_1(X)\ge\lambda_2(X)\ge\dots$ are the eigenvalues of a Hermitian $X$, $\sigma_j(X)$ the singular values, $\|X\|_{(k)}=\sum_{j\le k}\sigma_j(X)$ the Ky Fan $k$-norm, and $P_k(X)=\prod_{j\le k}\sigma_j(X)$.

**Conjecture 3** [1, p. 195]: "Let $A_i,B_i\in P_n$ for all $i=1,\dots,m$ and let $t\in[0,1]$. Then
$$\Big|\Big|\Big|\sum_{i=1}^m(A_i^s\sharp_tB_i^s)^r\Big|\Big|\Big|\le\Big|\Big|\Big|\Big(\Big(\sum_{i=1}^mA_i\Big)^{\frac{(1-t)srp}2}\Big(\sum_{i=1}^mB_i\Big)^{tsrp}\Big(\sum_{i=1}^mA_i\Big)^{\frac{(1-t)srp}2}\Big)^{\frac1p}\Big|\Big|\Big|,$$
for all $p>0$, for all $r>0$ and $s>0$ such that $sr\ge1$ and for all unitarily invariant norms."

**Conjecture 3.7** [2, p. 12], with abbreviated sums on the right: Let $A_i,B_i\in P_n$ for all $i=1,\dots,m$. Let $1\le s\le2$. Then $|||\sum_{i=1}^m(A_i^s\sharp B_i^s)^r|||\le|||((\sum A_i)^{(1-t)srp/2}(\sum B_i)^{tsrp}(\sum A_i)^{(1-t)srp/2})^{1/p}|||$, for all $p>0$, for all $r\ge1$ such that $rp\ge1$ and for all unitarily invariant norms. Here $\sharp=\sharp_{1/2}$; section 9 explains why the unbound $t$ on the right must be $1/2$.

Throughout, $A=\sum_iA_i$, $B=\sum_iB_i$, $C_i=A_i^s\sharp_tB_i^s$, $C=\sum_iC_i$, $J=\bigoplus_iC_i$ (block diagonal, of size $nm$), $w=srp$ and
$$M=A^{(1-t)w/2}B^{tw}A^{(1-t)w/2}.$$
The right-hand matrix of Conjecture 3 is $M^{1/p}$.

**Theorem.** Let $A_i,B_i\in P_n$ ($i=1,\dots,m$), $t\in[0,1]$, $s\ge1$, $r\ge1$, $p>0$. Then for every $k\le n$
$$\sum_{j\le k}\lambda_j\Big(\sum_iC_i^r\Big)\le\sum_{j\le k}\lambda_j(M^{1/p}),\tag{A}$$
equivalently $\|\sum_iC_i^r\|_{(k)}\le\|M^{1/p}\|_{(k)}$; and $N(\sum_iC_i^r)\le N(M^{1/p})$ for every unitarily invariant seminorm $N$ on $M_n(\mathbb C)$. (B)

**Lean.** The statements are `freewanHayajneh_eigenSum` ((A)), `freewanHayajneh_kyFan` ((A) for Ky Fan norms, every $k$) and `freewanHayajneh` ((B)), in `Challenge.lean` and `Solution.lean`. All Lean names below are in the namespace `FH`; module names refer to `FH/`. In the library a positive definite matrix is bundled with its spectral data as `PD n` (`Power`): `X.ev` are its eigenvalues, `X.basis` a unitary eigenvector matrix, `X.flow z` $=X^z$ for complex $z$ and `X.pow x` $=X^x$ for real $x$. `total` forms $\sum_i$ of a family, `bp D x` $=\bigoplus_iD_i^x$, `row Z` $=[Z_1\ \cdots\ Z_m]$.

## 1. Framed determinant bounds (Strip, Power, Product, Volume)

An *isometry* is a matrix $U$ with $U^*U=I$ (`Iso`); for $k$ columns it is a $k$-frame. Say $X$ (any size) satisfies $\mathrm{Bound}_k(X,a)$ if $|\det(U^*XV)|\le a$ for all isometries $U,V$ with $k$ columns (`Bound`). For $k$ at most both dimensions, the best such $a$ is $P_k(X)$; only upper bounds are used, so this identity is never needed.

**Lemma 1.1 (elementary rules).**
- (a) $\mathrm{Bound}_k(X,a)\Rightarrow\mathrm{Bound}_k(X^*,a)$ (`Bound.adj`); left multiplication by a coisometry ($RR^*=I$) and right multiplication by an isometry preserve bounds (`Bound.left`, `Bound.right`).
- (b) $|\det(U^*V)|\le1$ for $k$-frames $U,V$ (`det_iso`); hence an isometry or the identity has bound $1$ (`Iso.bound`, `Bound.one`).
- (c) *Products* (`Bound.mul`). $\mathrm{Bound}_k(X,a)$ and $\mathrm{Bound}_k(Y,b)$ with $a,b\ge0$ give $\mathrm{Bound}_k(XY,ab)$.
- (d) *Similarity* (`Bound.eigen`, `PD.lower`). If $XS=SD$ with $S$ invertible, $D\in P_n$ and $\mathrm{Bound}_k(X,a)$, then $\prod_{j\le k}\lambda_j(D)\le a$.

*Proof.* (c) If $\det(U^*XYV)\ne0$ then $YV$ has full column rank, and the polar factorization $YV=FS$ (`polar`: $F$ a $k$-frame, $S=((YV)^*YV)^{1/2}$ invertible) gives $\det(U^*XYV)=\det(U^*XF)\det(F^*YV)$, bounded by $ab$. (d) Let $R$ be the $k$ top eigenvectors of $D$, so $DR=R\,\mathrm{diag}(\lambda_1,\dots,\lambda_k)$ and $X(SR)=(SR)\,\mathrm{diag}(\lambda_j)$. Write $SR=FG$ (polar, $G$ invertible). Then $(F^*XF)G=G\,\mathrm{diag}(\lambda_j)$, so $\det(F^*XF)=\prod_{j\le k}\lambda_j$ and the bound applies with $U=V=F$. No spectral theory of non-normal matrices is used. $\square$

**Lemma 1.2 (volume, `volume`).** If $XX^*=E\,\mathrm{diag}(d)E^*$ with $E$ unitary and $d>0$, then $\mathrm{Bound}_k(X,\exp(\frac12\sum_{i\in I}\log d_i))$ where $I$ indexes the $k$ largest $d_i$. In particular $\mathrm{Bound}_k(X,P_k(XX^*)^{1/2})$ when $XX^*$ is positive definite (`upper` in `Core`).

*Proof.* By (a) it suffices to bound $|\det(V^*R)|$ with $R=X^*U$. If it is nonzero, write $R=FS$ as above; $|\det(V^*F)|\le1$ and $|\det S|^2=\det G$ with $G=R^*R=U^*E\,\mathrm{diag}(d)E^*U$. Let $g_j>0$ be the eigenvalues of $G$ and $M'=E^*U\,G.\mathrm{basis}$, an isometry with $M'^*\mathrm{diag}(d)M'=\mathrm{diag}(g)$, so $g_j=\sum_i|M'_{ij}|^2d_i$. The weights $\phi_{ij}=|M'_{ij}|^2d_i/g_j$ sum to $1$ over $i$, and $\sum_i\phi_{ij}\,(g_j/d_i)=\sum_i|M'_{ij}|^2=1$; by concavity of $\log$ ("log Jensen", `compression`), $\log g_j\le\sum_i\phi_{ij}\log d_i$. The matrix $(\sqrt{d_i}M'_{ij}/\sqrt{g_j})$ is an isometry, so the row sums $\sum_j\phi_{ij}$ lie in $[0,1]$ and add up to $k$ (`Iso.row`, `Iso.mass_eq`). For such weights $\sum_i(\sum_j\phi_{ij})\log d_i\le\sum_{i\in I}\log d_i$ (`Top.weight`, `Iso.weights`). Hence $\det G\le\prod_{i\in I}d_i$. $\square$

**Lemma 1.3 (three lines, `Bound.interpolate`, `Bound.sandwich`).** Let $H,L$ be positive definite, $x,y\in\mathbb R$ and $u\in[0,1]$. If $\mathrm{Bound}_k(X,a)$ and $\mathrm{Bound}_k(H^xXL^y,b)$, then $\mathrm{Bound}_k(H^{xu}XL^{yu},a^{1-u}b^u)$. The same holds with $H$ or $L$ replaced by a block diagonal $\bigoplus_iH_i$, or by any mixture of the two (`Bound.blocks`, `Bound.mixed`).

*Proof.* Fix frames $U,V$ and put $f(z)=\det(U^*H^{xz}XL^{yz}V)$. Every entry of $H^{xz}=H.\mathrm{basis}\,\mathrm{diag}(\lambda_j^{xz})\,H.\mathrm{basis}^*$ is a finite sum of constants times $e^{\beta z}$ with $\beta$ real, and this class (`Strip`: entire and bounded on $0\le\mathrm{Re}\,z\le1$) is closed under sums and products, hence contains $f$ (`Regular`, `Regular.det`). On $\mathrm{Re}\,z=0$ the powers $H^{xz},L^{yz}$ are unitary (`PD.imaginary`) and are absorbed into the frames, so $|f|\le a$; on $\mathrm{Re}\,z=1$, $H^{xz}=H^{x(z-1)}H^x$ similarly gives $|f|\le b$. Hadamard's three-lines theorem (Mathlib's `norm_le_interp_of_mem_verticalClosedStrip₀₁'`, wrapped in `Strip.interpolate`) gives $|f(u)|\le a^{1-u}b^u$. $\square$

## 2. Sorting and summation by parts (Order, Prefix, Trace)

`desc d` lists the values of $d$ in decreasing order, followed by zeros; `pref k x` $=x_0+\dots+x_{k-1}$; `logs d k` $=\sum_{i<k}\log(\mathrm{desc}\,d)_i$. For $X\in P_n$, `ky X k` $=\sum_{j\le k}\lambda_j(X)$ (`Trace`).

**Lemma 2.1 (summation by parts, `abel`).** If $w_0\ge w_1\ge\dots\ge w_{k-1}\ge0$ and $\mathrm{pref}_l\,x\le\mathrm{pref}_l\,y$ for all $l\le k$, then $\sum_{i<k}w_ix_i\le\sum_{i<k}w_iy_i$. *Proof:* induction on $k$, subtracting $w_{k-1}$ from all weights. $\square$

**Lemma 2.2 (Ky Fan's variational bound, `variational`, `relaxed`, `contract_trace`).** For $D\in P_n$, $k\le n$ and weights $0\le\omega_i\le1$ with $\sum\omega_i\le k$, $\sum_i\omega_i\lambda_i(D)\le\mathrm{ky}(D,k)$. Consequently $\sum_{j\le k}\mathrm{Re}(U^*DU)_{jj}\le\mathrm{ky}(D,k)$ for every $k$-frame $U$, with equality for the top eigenvectors (`attain`), and for a coisometry $R$ ($RR^*=I$) any $k$ diagonal entries of $R^*DR$ add up to at most $\mathrm{ky}(D,k)$. *Proof.* Moving weight to the largest eigenvalues gives the first bound. In an eigenbasis of $D$, let $F$ consist of the columns of $U$ or the selected columns of $R$. The sum of the selected diagonal entries is $\sum_i\omega_i\lambda_i(D)$ with $\omega_i=\sum_j|F_{ij}|^2$. Each row has squared norm at most one and the $k$ columns have total squared norm at most $k$. Taking the top eigenvectors gives equality for the frame. $\square$

## 3. The factorization (Mean, Blocks)

For one pair $(A_i,B_i)$ put
$$T_i=A_i^{-s/2}B_i^sA_i^{-s/2}\ (\texttt{innerFactor}),\qquad C_i=A_i^{s/2}T_i^tA_i^{s/2}\ (\texttt{mean}),\qquad Z_i=A_i^{s/2}T_i^{t/2}\ (\texttt{factor}).$$
Since $(A_i^s)^{\pm1/2}=A_i^{\pm s/2}$, $C_i=A_i^s\sharp_tB_i^s$.

**Lemma 3.1 (`square`, `first`, `second`).** $Z_iZ_i^*=C_i$; $A_i^{-s/2}Z_iT_i^{-t/2}=I$; and $B_i^{-s/2}Z_iT_i^{(1-t)/2}=B_i^{-s/2}A_i^{s/2}T_i^{1/2}$ is unitary.

*Proof.* The first two are direct. For the third, $(B_i^{-s/2}A_i^{s/2}T_i^{1/2})^*(B_i^{-s/2}A_i^{s/2}T_i^{1/2})=T_i^{1/2}A_i^{s/2}B_i^{-s}A_i^{s/2}T_i^{1/2}=T_i^{1/2}T_i^{-1}T_i^{1/2}=I$. $\square$

Let $Z=[Z_1\ \cdots\ Z_m]$ ($n\times nm$) and $W=\bigoplus_iZ_i$. Then $ZZ^*=C$ (`row_square`) and $WW^*=J$ (`block_square`). The row $Q_A=[A^{-1/2}A_1^{1/2}\ \cdots\ A^{-1/2}A_m^{1/2}]$ is a coisometry, $Q_AQ_A^*=A^{-1/2}AA^{-1/2}=I$ (`coisometry`), and likewise $Q_B$.

## 4. The product estimate (Blocks, Mean, Core)

**Lemma 4.1 (`reduce`, `ends`).** Let $\alpha=1-1/s$ and $j_k=P_k(J)^{1/2}$. Then
$$\mathrm{Bound}_k\big(A^{-1/2}Z\,{\textstyle\bigoplus_i}T_i^{-t/(2s)},\,j_k^{\alpha}\big),\qquad\mathrm{Bound}_k\big(B^{-1/2}Z\,{\textstyle\bigoplus_i}T_i^{(1-t)/(2s)},\,j_k^{\alpha}\big).$$

*Proof.* $\mathrm{Bound}_k(W,j_k)$ by Lemma 1.2 (`block_upper`, applied in the block eigenbasis). By Lemma 3.1, $\bigoplus A_i^{-s/2}\,W\bigoplus T_i^{-t/2}=I$ has bound $1$. Lemma 1.3 at $u=1/s\in(0,1]$ (here $s\ge1$ is used) gives $\mathrm{Bound}_k(\bigoplus A_i^{-1/2}\,W\bigoplus T_i^{-t/(2s)},j_k^{\alpha})$. Left multiplication by $Q_A$ (Lemma 1.1(a)) turns $\bigoplus A_i^{-1/2}W$ into $A^{-1/2}Z$. The second bound is the same with the unitary of Lemma 3.1. $\square$

**Theorem 4.2 (`core`).** For $k\le n$,
$$\log P_k(C)\le\Big(1-\frac1s\Big)\log P_k(J)+\frac1w\log P_k(M).\tag{1}$$
In Lean: `logs (total (C A B s t)).ev k ≤ (1-1/s) * logs (spectrumList (C A B s t)) k + logs (target A B t w).ev k / w`, where `spectrumList C` lists the $nm$ eigenvalues of all the $C_i$ (the spectrum of $J$) and `target A B t w` is $M$.

*Proof.* Put $v=1/(1+w)$, $a=(1-t)wv$ and $b=twv$; then $a,b\in[0,1]$ because $wv\le1$. Interpolating (Lemma 1.3, `Bound.mixed`) between $\mathrm{Bound}_k(Z,P_k(C)^{1/2})$ (Lemma 1.2) and Lemma 4.1, at $u=a$ and $u=b$ respectively, gives
$$X=A^{-a/2}Z\textstyle\bigoplus T_i^{-ta/(2s)}:\ P_k(C)^{(1-a)/2}j_k^{\alpha a},\qquad Y=B^{-b/2}Z\textstyle\bigoplus T_i^{(1-t)b/(2s)}:\ P_k(C)^{(1-b)/2}j_k^{\alpha b}.$$
Next, $G=B^{tw/2}A^{(1-t)w/2}$ has $G^*G=M$, so $\mathrm{Bound}_k(G,P_k(M)^{1/2})$; Lemma 1.3 with middle term $I$ at $u=v$ gives $\mathrm{Bound}_k(V,P_k(M)^{v/2})$ for $V=B^{b/2}A^{a/2}$ (`sandwich_bound`). Since $ta=(1-t)b$, the powers of the $T_i$ cancel exactly in $XY^*=A^{-a/2}ZZ^*B^{-b/2}=A^{-a/2}CB^{-b/2}$, and so (`cancel_product`)
$$XY^*V\,A^{-a/2}=A^{-a/2}C.$$
By Lemma 1.1(c),(d), $P_k(C)\le P_k(C)^{1-(a+b)/2}\,j_k^{\alpha(a+b)}\,P_k(M)^{v/2}$. With $a+b=wv$, taking logarithms and dividing by $wv/2>0$ gives (1). $\square$

The free parameter $v$ is what removes the condition $rp\ge1$: the third factor is interpolated at $v=1/(1+w)$, which lies in $[0,1]$ for every $w>0$.

## 5. The first prefix comparison (Trace, Prefix, KyFan)

Let $c_j=\lambda_j(C)$, let $l_j$ be the eigenvalues of $J$ in decreasing order, and $z_j=\lambda_j(M)^{1/(rp)}$, so that $\frac1s\log z_j=\frac1w\log\lambda_j(M)$.

**Lemma 5.1 (`blocks_le`).** $\sum_{j\le k}l_j\le\sum_{j\le k}c_j$ for $k\le n$.

*Proof.* Let $E_i$ be the unitary eigenvector matrix of $C_i$ and put $F=[C_1^{1/2}E_1\ \cdots\ C_m^{1/2}E_m]$. Then $FF^*=C$, so $R=C^{-1/2}F$ is a coisometry. The diagonal of $R^*CR=F^*F$ lists the eigenvalues of the $C_i$. Apply Lemma 2.2 to the $k$ largest of them. $\square$

**Lemma 5.2 (`eliminate`).** Let $0<u\le1$; let $c,l,z$ be positive on $\{0,\dots,k-1\}$ with $c$ decreasing; suppose $\mathrm{pref}_k\,l\le\mathrm{pref}_k\,c$ and $\sum_{i<j}\log c_i\le\sum_{i<j}((1-u)\log l_i+u\log z_i)$ for every $j\le k$. Then $\mathrm{pref}_k\,c\le\mathrm{pref}_k\,z$.

*Proof.* Lemma 2.1 with the weights $c_i$ gives $\sum c_i\log c_i\le\sum c_i((1-u)\log l_i+u\log z_i)$. The tangent inequality $c(\log y-\log c)\le y-c$ (`tangent`, from $\log x\le x-1$) turns this into $0\le(1-u)(\mathrm{pref}_k l-\mathrm{pref}_k c)+u(\mathrm{pref}_k z-\mathrm{pref}_k c)$, and the first bracket is $\le0$. $\square$

**Corollary 5.3 (`base`).** $\sum_{j\le k}c_j\le\sum_{j\le k}z_j$ for $k\le n$.

*Proof.* Apply (1) at every $j\le k$ and Lemma 5.2 with $u=1/s$ and Lemma 5.1. $\square$

## 6. Powers (KyFan, Prefix)

**Theorem 6.1 (`kyFan`).** $\mathrm{ky}(\sum_iC_i^r,k)\le\mathrm{ky}(M^{1/p},k)$ for $k\le n$.

*Proof.* Let $U$ be a $k$-frame of top eigenvectors of $\sum_iC_i^r$ (`frame`, `attain`). For this proof index the decreasing lists $l,c,z$ and the corresponding eigenpairs starting at zero, so $z_j=\lambda_{j+1}(M)^{1/(rp)}$. List all $nm$ eigenpairs $(l_j,e_j)$ of the $C_i$ in decreasing order and put $p_j=l_j\|U^*e_j\|^2$ (`overlap`, `mass_data`). Then $0\le p_j\le l_j$, $\sum_jp_j=\sum_{j\le k}\mathrm{Re}(U^*CU)_{jj}\le\mathrm{ky}(C,k)\le\sum_{j<k}z_j$ (Lemma 2.2, Corollary 5.3), and $\mathrm{ky}(\sum_iC_i^r,k)=\sum_jl_j^{r-1}p_j$ (`decompose`).

Now apply `powered` (`lift_powers`) with the decreasing weights $\omega_j=l_j^{r-1}$ ($r\ge1$). Let $y=(z_0,\dots,z_{k-1},0,0,\dots)$. Every prefix of $p$ is at most the corresponding prefix of $y$: for $j\le k$ because $\mathrm{pref}_jp\le\mathrm{pref}_jl\le\mathrm{pref}_jc\le\mathrm{pref}_jz$ (Lemma 5.1, Corollary 5.3); beyond $k$ because the total mass is at most $\mathrm{pref}_kz$. Lemma 2.1 gives $\sum_jl_j^{r-1}p_j\le S:=\sum_{j<k}l_j^{r-1}z_j$, and also $\sum_{j<k}l_j^r\le S$. Young's inequality $l^{r-1}z\le(1-\frac1r)l^r+\frac1rz^r$ (`young`) gives $S\le(1-\frac1r)S+\frac1r\sum_{j<k}z_j^r$, so $S\le\sum_{j<k}z_j^r$. Finally $z_j^r=\lambda_{j+1}(M)^{1/p}$, and `ky_raise` gives $\sum_{j<k}z_j^r\le\mathrm{ky}(M^{1/p},k)$. $\square$

## 7. From the library to the statements (FH.lean, Singular)

`power X x` is $U\,\mathrm{diag}(\lambda_i^x)U^*$ for Hermitian $X$ (with Mathlib's eigenvector unitary) and $0$ otherwise; for $X\in P_n$ it agrees with `X.pow x` (`power_eq`). Hence the spectral power of `geometric (A i) (B i) s t` is $C_i^r$ (`geometric_eq`), and `lhs` $=\sum_iC_i^r$, `rhs` $=M^{1/p}$ (`identify`). `eigenSum k X` is the sum of the $k$ largest eigenvalues (zero padded) and equals `ky` on $P_n$ (`eigenSum_eq`), so Theorem 6.1 is `freewanHayajneh_eigenSum`. `singular X` lists the square roots of the decreasing eigenvalues of $X^*X$; for $X\in P_n$ these are the eigenvalues of $X$ (`ky_square`, `gram_desc`, `singular_pd`), so `kyFanNorm k X` $=\mathrm{ky}(X,\min(k,n))$ (`kyFanNorm_pd`) and Theorem 6.1 gives `freewanHayajneh_kyFan` for every $k$.

## 8. Unitarily invariant seminorms (Dominance)

**Theorem 8.1 (`dominance`).** Let $N$ be a seminorm on $M_n(\mathbb C)$ with $N(UXV)=N(X)$ for unitary $U,V$ (`Invariant`), $n\ge1$, and $X,Y\in P_n$ with $\mathrm{ky}(X,k)\le\mathrm{ky}(Y,k)$ for all $k\le n$. Then $N(X)\le N(Y)$.

*Proof.* $g(x)=N(\mathrm{diag}(x))$ is sublinear on $\mathbb R^n$ (`Invariant.sublinear`). By Hahn–Banach (Mathlib's `exists_extension_of_le_sublinear`, in `support`) there is $\omega\in\mathbb R^n$ with $\sum_i\omega_iy_i\le g(y)$ for all $y$ and equality at $x=$ `X.ev`. Unitary invariance gives $N(X)=g(X.\mathrm{ev})$ and $N(Y)=g(y)$ for every reordering $y$ of `Y.ev` (`Invariant.diag`), and $g$ is invariant under sign changes (`Invariant.sign`). Order the coordinates by decreasing $|\omega_i|$ and let $y$ place the eigenvalues of $Y$ in the same order. Any $j$ eigenvalues of $X$ add up to at most $\mathrm{ky}(X,j)\le\mathrm{ky}(Y,j)$ (`any_prefix`), so Lemma 2.1 with the weights $|\omega_i|$ gives
$$N(X)=\sum\omega_i\lambda_i(X)\le\sum|\omega_i|\lambda_i(X)\le\sum|\omega_i|y_i=\sum\omega_i(\pm y_i)\le g(\pm y)=N(Y).\ \square$$

With Theorem 6.1 and section 7, this proves `freewanHayajneh`. Definiteness of $N$ is never used, so seminorms are allowed.

## 9. What this says about the conjectures; relation to earlier work

**Scope.** The theorem proves Conjecture 3 [1] on the region $s\ge1$, $r\ge1$, every $t\in[0,1]$ and every $p>0$. This is a strict part of the conjectured range ($r,s>0$, $sr\ge1$), and Conjecture 3 is false in general. Colbrook [9, Theorem 16.1] gives an operator-norm counterexample with two $2\times2$ summands at $s=t=1/2$, $r=2$, for every $p>0$; the Open Problems in Numerical Linear Algebra repository dates Colbrook’s resolution of MI-21 to 11 September 2026 and Stepaniants’s Lean verification to 12 September 2026. Kang [7] gives counterexamples at $(s,r)=(2,1/2)$ and $(1/2,2)$ with $t=1/2$. Ma and Zhang [8] give, for each $s\ne1$ on $sr=1$, two pairs of order two arbitrarily close to the identity that violate the operator-norm bound simultaneously for every $0<t<1$ and every $p>0$. All of these have $s<1$ or $r<1$, outside the region proved here.

**Reading of Conjecture 3.7.** Its left side has the unweighted mean $\sharp=\sharp_{1/2}$, and its right side has an unbound $t$. Take $m=n=1$ and $B_1=1$: the left side is $(a^s\sharp1)^r=a^{sr/2}$ and the right side is $a^{(1-t)sr}$, so the inequality for all $a>0$ forces $t=1/2$. The case $s=2$ that the authors cite as known (their Theorem 3.6) is also at $t=1/2$, with right side $(A^{srp/4}B^{srp/2}A^{srp/4})^{1/p}$. With $t=1/2$ the theorem above proves Conjecture 3.7, for every $s\ge1$ (not only $1\le s\le2$) and without the condition $rp\ge1$. If instead one reads $\sharp_t$ on the left, Conjecture 3.7 is Conjecture 3 on $1\le s\le2$, $r\ge1$, $rp\ge1$, which is also covered.

**Known cases.**
- $s=1$, every $t$, $r\ge1$, $p>0$: Dinh [4], inequality (1.8) of [2]; it extends the result (1.7) of Dinh, Ahsani and Tam [5].
- $s=2$, $t=1/2$, $r\ge1$, $rp\ge1$: Freewan and Hayajneh [3] (as stated in [1, p. 194] and summarized in [2, p. 3, (1.10)], which also credits [3] with the trace-norm case at $t=1/2$; the earlier preprint of [3], arXiv:2210.14023v1, Theorem 4.1, proves that trace-norm case for all $p>0$, $r\ge1$); another proof in [1].
- $s\ge2$, $t=1/2$, $r\ge1$, $rp\ge1$: [2, Theorem 3.6].
- Trace norm, $s\ge1$, $sr\ge1$, every $t$ and $p$: Kang [7] (record abstract; the files were not accessible). Ma and Zhang [8] also state the trace-norm bound throughout $sr\ge1$.
- $m=1$, and commuting families, in every unitarily invariant norm: Kang [7]. The case $m=1$ already follows from Hiai [11, Proposition 5.1(a)], restated in [6, Theorem 3.1(e)], and from Dinh, Ahsani and Tam [5, Theorem 2.1] (apply it to $A^s,B^s$ with parameter $rp$ and raise to the power $r$).
- $t=0$ or $t=1$: the inequality reads $|||\sum_iA_i^{sr}|||\le|||(\sum_iA_i)^{sr}|||$ (or the same for the $B_i$), the convex-function inequality of Bourin and Uchiyama [12] for $x^{sr}$, convex since $sr\ge1$ (quoted as Theorem 2.2 in the arXiv version of [4], arXiv:1512.04585).

**Scope beyond the cited cases.** At $t=1/2$, Freewan and Hayajneh's Theorem 3.3 and Lemmas 2.1, 2.6 and 2.8 [2] together give the all-norm comparison for $s,r\ge1$ and $srp\ge2$. For arbitrary families with $m\ge2$, the ranges beyond these and the cases listed above are $s>1$, $r\ge1$, $p>0$ with either $0<t<1$ and $t\ne1/2$, or $t=1/2$ and $srp<2$.

**Search.** Ma and Zhang's record [8] appeared on 15 December 2026, while this package was being prepared. Zhao [10] cites [3] (its reference 7) and treats singular values and unitarily invariant norms of sums and products of matrices; its full text is paywalled and was not checked. An AI literature and prior-work search (arXiv, Crossref, OpenAlex forward citations of [1], [2] and [3], DataCite and Zenodo, GitHub repositories and READMEs, MathOverflow, as of 15 December 2026) found no other proof for every unitarily invariant norm throughout the full range $s\ge1$, $r\ge1$, $0\le t\le1$, $p>0$ for arbitrary finite families. Semantic Scholar and OpenAlex were partly rate-limited, so the search is not exhaustive. This is not a claim of priority. Other formalizations found (the Lean refutation of MI-21, and the Lean file linked from [8]) are counterexamples outside this region; only their descriptions were read. Two Lean4Human repositories created on 11 December 2026 register Conjectures 2 and 3 as Lean targets; neither README claims a proof for $s,r\ge1$, and the one for Conjecture 2 reports a refutation with two pairs of $2\times2$ matrices. These are targets, not proofs; no external proof files were read.

**Method.** The framed-determinant interpolation, the factorization of section 3 and the cancellation in Theorem 4.2 are not taken from the cited papers. The standard tools are Hadamard's three-lines theorem, the unitary factorization $A\sharp B=A^{1/2}UB^{1/2}$ of the geometric mean [1, Lemma 1], Ky Fan's variational principle and the Hahn–Banach theorem. Two steps adapt the [Lean package for Bourin’s monotone-pair inequality](https://github.com/wispiANt/lean-proofs/tree/3c9c45236276d1ed277e35fb9083cb11ceba0690/bourin-monotone-pair/Bourin). In Lemma 1.2, `FH/Volume.lean` extends the column masses of `Bourin/Frames.lean` to rectangular matrices. In Theorem 8.1, `FH/Dominance.lean` adapts the Hahn–Banach argument of `Bourin/Dominance.lean` to positive spectra and invariant seminorms.

## 10. Relation to the Lean proof

| Step | Lean |
|---|---|
| Lemma 1.1 | `Bound.adj`, `Bound.left`, `Bound.right`, `det_iso`, `Bound.one`, `Iso.bound`, `polar`, `Bound.mul`, `Bound.eigen`, `PD.lower` |
| Lemma 1.2 | `compression`, `Top.weight`, `Iso.weights`, `volume`, `upper`, `block_upper` |
| Lemma 1.3 | `Strip`, `Strip.interpolate`, `Regular.det`, `PD.regular`, `PD.imaginary`, `Bound.interpolate`, `Bound.sandwich`, `Bound.blocks`, `Bound.mixed` |
| Lemmas 2.1, 2.2 | `abel`, `variational`, `relaxed`, `contract_trace`, `attain` |
| Lemma 3.1 | `square`, `first`, `second`, `row_square`, `block_square`, `coisometry` |
| Lemma 4.1, Theorem 4.2 | `reduce`, `ends`, `sandwich_bound`, `cancel_product`, `core` |
| Section 5 | `blocks_le`, `tangent`, `eliminate`, `base` |
| Theorem 6.1 | `overlap`, `decompose`, `mass_data`, `young`, `powered`, `lift_powers`, `ky_raise`, `kyFan` |
| Section 7 | `power_eq`, `geometric_eq`, `identify`, `eigenSum_eq`, `kyFanNorm_pd`, `freewanHayajneh_eigenSum`, `freewanHayajneh_kyFan` |
| Theorem 8.1 | `support`, `Invariant.sublinear`, `Invariant.diag`, `Invariant.sign`, `any_prefix`, `dominance`, `freewanHayajneh` |

## References

1. S. Freewan, M. Hayajneh, *On a conjecture related to the geometric mean and norm inequalities*, Math. Inequal. Appl. 27(1) (2024), 193–200, [doi:10.7153/mia-2024-27-15](https://doi.org/10.7153/mia-2024-27-15); Conjectures 2 and 3, [pp. 194–195](https://files.ele-math.com/articles/mia-27-15.pdf#page=3).
2. S. Freewan, M. Hayajneh, *Norm inequalities involving geometric means*, [arXiv:2401.00337v1](https://arxiv.org/abs/2401.00337v1) (2023); Theorem 3.6 (p. 10) and [Conjecture 3.7, p. 12](https://arxiv.org/pdf/2401.00337v1#page=12).
3. S. Freewan, M. Hayajneh, *On norm inequalities related to the geometric mean*, Linear Algebra Appl. 670 (2023), 104–120, [doi:10.1016/j.laa.2023.04.012](https://doi.org/10.1016/j.laa.2023.04.012) (earlier, narrower preprint [arXiv:2210.14023v1](https://arxiv.org/abs/2210.14023v1)).
4. T. H. Dinh, *An inequality for t-geometric means*, Math. Inequal. Appl. 19(2) (2016), 765–768, [doi:10.7153/mia-19-56](https://doi.org/10.7153/mia-19-56).
5. T. H. Dinh, S. Ahsani, T.-Y. Tam, *Geometry and inequalities of geometric mean*, Czechoslovak Math. J. 66(3) (2016), 777–792, [doi:10.1007/s10587-016-0292-8](https://doi.org/10.1007/s10587-016-0292-8).
6. F. Hiai, *Log-majorizations between quasi-geometric type means for matrices*, Linear Algebra Appl. 735 (2026), 123–174, [doi:10.1016/j.laa.2026.01.003](https://doi.org/10.1016/j.laa.2026.01.003) ([arXiv:2510.04691](https://arxiv.org/abs/2510.04691)).
7. S. Kang, *Counterexamples to a conjecture on norms of sums of weighted geometric means*, Zenodo (2026), [doi:10.5281/zenodo.23591153](https://doi.org/10.5281/zenodo.23591153) (all versions; first version 23 October 2026, [doi:10.5281/zenodo.23591154](https://doi.org/10.5281/zenodo.23591154); version of 4 December 2026, [doi:10.5281/zenodo.24810640](https://doi.org/10.5281/zenodo.24810640)).
8. H. Ma, W. Zhang, *Sharp exponents in Freewan and Hayajneh's norm conjectures for geometric means*, Zenodo (15 December 2026), [doi:10.5281/zenodo.25249194](https://doi.org/10.5281/zenodo.25249194).
9. M. J. Colbrook, G. Stepaniants, *Numerical Linear Algebra, Explained: Twenty Problem Resolutions*, [arXiv:2611.40370v1](https://arxiv.org/abs/2611.40370v1) (2026), section 16, [pp. 58–59](https://arxiv.org/pdf/2611.40370v1#page=58); problem [MI-21](https://github.com/ajt60gaibb/OpenProblemsInNLA/tree/main/matrix-inequalities-and-norms/MI-21) of the Open Problems in Numerical Linear Algebra repository.
10. J. Zhao, *Inequalities of singular values and unitarily invariant norms for sums and products of matrices*, Positivity 28 (2024), article 33, [doi:10.1007/s11117-024-01053-4](https://doi.org/10.1007/s11117-024-01053-4) (reference list checked; full text paywalled).
11. F. Hiai, *Log-majorization related to Rényi divergences*, Linear Algebra Appl. 563 (2019), 255–276, [doi:10.1016/j.laa.2018.11.004](https://doi.org/10.1016/j.laa.2018.11.004) ([arXiv:1808.03866](https://arxiv.org/abs/1808.03866)); Proposition 5.1.
12. J.-C. Bourin, M. Uchiyama, *A matrix subadditivity inequality for f(A+B) and f(A)+f(B)*, Linear Algebra Appl. 423 (2007), 512–518, [doi:10.1016/j.laa.2007.02.019](https://doi.org/10.1016/j.laa.2007.02.019).
