# Most frequent sizes of iterated sumsets: three answers to Questions 1 and 2 of Awan et al.

## 0. Setting, source and statements

**Setting** (Awan, Miller, Nguyen, Senger and Wong [1], Section 2 and Introduction). For $q\ge k\ge1$, $\binom{[q]}{k}$ is the set of $k$-element subsets of $[q]=\{1,\dots,q\}$. For $h\ge1$, $hA$ is the $h$-fold sumset of $A$ (repetition allowed). Put
$$M_{h,k}=\binom{h+k-1}{k-1},\qquad M_{-1,k}=0,\qquad P_\ell=M_{h,k}-M_{\ell-1,k}\quad(0\le\ell<h).$$
$A$ is a *$B_h$-set* if $|hA|=M_{h,k}$, the largest possible value, and $\mathcal B_{h,k}(q)$ is the set of $B_h$-sets in $\binom{[q]}{k}$. For $h=0$ we extend the definition by $0A=\{0\}$ and $M_{0,k}=1$, so every $k$-set qualifies; this case arises only in (B), where $h(n)=0$ is allowed.

**Corollary 4.1** of [1] (quoted): "Fix $k\geq3$, and let $h=h(q)\geq2$ satisfy $h=o(q^{1/(2k-1)})$. For all sufficiently large $q$, the $h$ most frequent values of $|hA|$, with $A\in\binom{[q]}k$, are precisely $P_0,P_1,\ldots,P_{h-1}$. Moreover, $P_\ell-P_{\ell+1} = \binom{\ell+k-2}{k-2}$, $0\leq\ell<h-1$. In particular, the gaps are consecutive triangular numbers when $k=4$."

**Remark 4.2** of [1] (quoted in part): "we find that the conclusion of Corollary 4.1 holds whenever $q>2^k\,k!\,h\,(2h+1)^{2k-2}$. In particular, $h$ may grow with $q$, provided that $2^k\,k!\,3^{2k-2}h^{2k-1}<q$. This bound is far from sharp."

**Question 1** of [1] (quoted, first paragraph): "For $h\geq2$ and $k\geq3$, let $q_0(h,k)$ be the smallest integer such that Corollary 4.1 holds for every $q\geq q_0(h,k)$. By Remark 4.2, $q_0(h,k)\leq 2^k k!h(2h+1)^{2k-2}+1$. Can this bound be improved? How fast can $h$ grow with $q$ while the conclusion still holds?"

**Question 2** of [1] (quoted, first paragraph): "By Corollary 5.1, $q\left(1-\frac{|\mathcal B_{h,k}(q)|}{\binom qk}\right)$ is bounded above and below by positive constants. For $k=3$, it converges to $3\sum_{w=2}^h\varphi(w)/w$ by Remark 5.2. Does it converge for every $k\geq4$? If so, what is its limit $c_{h,k}$? Is it eventually monotone in $q$?" Its last paragraph asks whether $c_{h,k}$ is a sum of normalized $(k-1)$-dimensional volumes of hyperplane sections of the ordered simplex.

**Theorem.** Let $f_q(v)$ be the number of $A\in\binom{[q]}{k}$ with $|hA|=v$.

- **(A) Improved frequency bound** (`Sumsets.improved_frequency`). For every $k\ge4$ there is an integer $c_k>0$ such that for all $h\ge2$ and $q>c_kh^{2k-4}$: the values $P_0,\dots,P_{h-1}$ are distinct, and $f_q(y)<f_q(P_\ell)$ for every $\ell<h$ and every natural number $y$ not in the list.
- **(B) Sharp threshold for $B_h$-sets** (`Sumsets.sharp_threshold`). For every $k\ge4$ and all sequences $h(n),q(n)$ of natural numbers with $q(n)\to\infty$:
$$\frac{|\mathcal B_{h(n),k}(q(n))|}{\binom{q(n)}{k}}\to1\iff h(n)=o\bigl(q(n)^{1/(k-2)}\bigr).$$
  The quotient is read as $0$ when $q(n)<k$, which happens only finitely often.
- **(C) Question 2 is not eventually monotone at $(h,k)=(2,4)$** (`Sumsets.counterexample`). Let $U(q)$ be the number of $A\in\binom{[q]}{4}$ with $|A+A|<10$ and $F(q)=q\,U(q)/\binom q4$. For every $n\ge3$, $F(12n)<F(12n+1)>F(12n+2)$; hence $F$ is neither eventually nondecreasing nor eventually nonincreasing.

Since $M_{2,4}=10$, $U(q)=\binom q4-|\mathcal B_{2,4}(q)|$ and $F$ is the quantity of Question 2 for $(h,k)=(2,4)$ whenever $q\ge4$ (`Sumsets.Four.U_eq_failures`, `Sumsets.Four.F_eq_scaled_loss`).

**What each part answers.**

- (A) answers the first part of Question 1 for $k\ge4$: $q_0(h,k)\le c_kh^{2k-4}+1$, so the exponent of $h$ drops from $2k-1$ to $2k-4$. The constant $c_k$ (`(Sumsets.Packing.cutoff k).toNat + 1`, Section 6) is explicit but far larger than $2^kk!\,3^{2k-2}$, so (A) does not improve the bound for small $h$. The package does not treat $k=3$ or establish optimality of the exponent for $k\ge4$. (A) states that the list is distinct and that each listed value is strictly more frequent than every unlisted value, which is the statement that the $h$ most frequent values are exactly the list; it does not rank the list, and it omits the gap identity of Corollary 4.1, which is arithmetic. As a consequence, Corollary 4.1 holds for $k\ge4$ as $q\to\infty$ whenever $h\ge2$ eventually and $h=o(q^{1/(2k-4)})$: the eventual strict separation from all unlisted values is `Sumsets.Packing.gap_pattern_little_o` (not a Comparator target), and distinctness and the gaps are the vendored `P_strictAnti` and `gap_pattern_differences`.
- (B) settles a related growth question for $k\ge4$: the $B_h$ proportion tends to 1 exactly when $h=o(q^{1/(k-2)})$. Question 1 asks about the entire frequency list, and Corollary 4.1 does not require this proportion to tend to 1. (B) does not determine how fast $h$ can grow for the full conclusion of Corollary 4.1; for that the package gives only the sufficient condition above.
- (C) answers the monotonicity part of Question 2 negatively for $(h,k)=(2,4)$ only. It says nothing about convergence, the limit $c_{h,k}$ or the volume formula.

**Lean.** All Lean names below are in the namespace `Sumsets` (the package's modules use `Sumsets.Packing` and `Sumsets.Four`); module names refer to `Sumset/`, and `RequestProject/` holds the five vendored modules of Awan's formalization (Section 1). A *row* is an integer vector $u\in\mathbb Z^k$ (`Row k`), $\|u\|$ its sup norm (`radius`), $u\cdot x$ the dot product (`dot`), and $[1,q]^k$ the labelled tuples (`tuples q k`). A row is *short* for $h$ (`short`) if $u\ne0$, $\|u\|\le h$ and $\sum_iu_i=0$.

## 1. Ingredients from Awan et al.'s formalization (`RequestProject/`)

These are proved in the vendored modules and used as they are.

- *Coefficient vectors* $\mathcal R_{h,k}$ (`coeffVectors`, Definition 3.1 of [1]): nonzero, coordinate sum zero, weight $w(d)=\sum_i\max(d_i,0)\le h$, primitive, first nonzero coordinate positive. Every $d\in\mathcal R_{h,k}$ is short (`short_of_coeff`).
- *Equal-sum criterion* (Lemma 3.2, `equal_sum_criterion`, `card_sumsOf_eq_iff`): $|hA|<M_{h,k}$ if and only if $d\cdot\vec A=0$ for some $d\in\mathcal R_{h,k}$, where $\vec A$ lists $A$. In the package this is `fail_iff`.
- *Normalization* (`exists_coeffVector_of`): every nonzero zero-sum vector of weight $\le h$ is a nonzero integer multiple of some $d\in\mathcal R_{h,k}$.
- *Independence* (Proposition 3.5, `exists_minor_ne_zero`): two distinct coefficient vectors have a nonzero $2\times2$ minor.
- *Gap size lemma* (Lemma 3.6, `gap_size_lemma`, with `card_sumsOf_mem_P` and `P_eq_of_weight`): if exactly one $d\in\mathcal R_{h,k}$ vanishes on $\vec A$, then $|hA|=M_{h,k}-M_{h-w(d),k}=P_{h-w(d)+1}$. The list values are strictly decreasing in $\ell$ (`P_strictAnti`).

## 2. Lattice reduction (Lattice, Reduction)

Fix a tuple $x$ and $d\in\mathcal R_{h,k}$ with $d\cdot x=0$, and suppose a second $e\in\mathcal R_{h,k}$, $e\ne d$, also vanishes on $x$. A *candidate* (`Candidate`) is a pair $u,v$ of short rows vanishing on $x$ with positive *area* $D=\max|u_iv_j-u_jv_i|$ (`area`) and $d\in\mathbb Zu+\mathbb Zv$; $(d,e)$ is one. Choose a *best* candidate (`Best`, `choose_best`): one minimizing $\|u\|+\|v\|$, then the area, ordered so that $U=\|u\|\le V=\|v\|$.

**Lemma 2.1** (`best_area`, `area_le`). $UV\le2D$ and $D\le2UV$.

*Proof.* The upper bound is the triangle inequality for a minor. If $UV>2D$, take a coordinate $i$ with $|u_i|=U$ (`pivot`) and replace $v$ by $v-mu$ with $m$ the nearest integer to $v_i/u_i$ (`center`); each minor bounds $|v_j-mu_j|$ by $D/U+U/2<V$, contradicting minimality. $\square$

**Lemma 2.2** (`best_onto`, `Best.lift`, `Best.replace`). For a best pair, $x\mapsto(u\cdot x,v\cdot x)$ maps $\mathbb Z^k$ onto $\mathbb Z^2$ (`Onto`).

*Proof.* If $u$ had a common divisor $g\ge2$, $u/g$ would be a smaller candidate. So $u\cdot z=1$ for some $z$ (`bezout`, `primitive_lift`). Put $b=v\cdot z$ and $g=\gcd(v-bu)>0$. If $g\ge2$, centre $b$ modulo $g$ to $b'$ with $2|b'|\le g$ and replace $v$ by $(v-b'u)/g$: its norm is at most $V/g+U/2\le V$ and its area is $D/g<D$, contradicting the tie-break (`replace_area`, `Best.replace`). So $g=1$; with $(v-bu)\cdot w=1$, the vector $w-(u\cdot w)z$ maps to $(0,1)$ and $z-b(w-(u\cdot w)z)$ maps to $(1,0)$. $\square$

## 3. Bounded lifts and zero counts (Lifts, Zeros)

**Lemma 3.1** (`lift_one`, `lift_two`). Let $s_k=10(k+1)$ (`side`). If $u$ is primitive with $0<\|u\|\le q$ and $|a|\le q\|u\|$, some $y$ with $\|y\|\le s_kq$ has $u\cdot y=a$. If $(u,v)$ is onto with $0<D\le q$ and $UV\le2D$, then for $|a|\le qU$, $|b|\le qV$ some $y$ with $\|y\|\le s_kq$ has $(u\cdot y,v\cdot y)=(a,b)$.

*Proof.* Start from any lift and reduce all its coordinates modulo $D$ (`reduce`); the residual targets are multiples of $D$ bounded by $(k+1)qU$ and $(k+1)qV$ (`residual`). Correct two pivot coordinates with the adjugate of a minor of absolute value $D$; Lemma 2.1 bounds the correction by $4(k+1)q$ per coordinate (`cram`). The one-row case uses modulus $\|u\|$ and one pivot. $\square$

**Lemma 3.2** (`zeros_upper`, `common_upper`). With $C_k=(2(s_k+1)+1)^k$:
$$\|u\|\cdot\#\{x\in[1,q]^k:u\cdot x=0\}\le C_kq^{k-1},\qquad UV\cdot\#\{x\in[1,q]^k:u\cdot x=v\cdot x=0\}\le C_kq^{k-2},$$
the first for primitive $u$ with $0<\|u\|\le q$, the second for pairs as in Lemma 3.1.

*Proof.* Translating the zero set by the lifts of the $q\|u\|$ values $a\in[1,q\|u\|]$ (resp. the $q^2UV$ pairs) gives pairwise disjoint sets inside a box of side $O_k(q)$ (`pack`). $\square$

**Lemma 3.3** (`zeros_lower`). With $L_k=3^k(2k+1)$, for $q\ge2$, every short row $u$ with $\|u\|\le h$ has $q^{k-1}\le L_k\,h\,\#\{x\in[1,q]^k:u\cdot x=0\}$.

*Proof.* On $[1,\lfloor q/2\rfloor]^k$ the value $u\cdot x$ takes at most $2kqh+1$ values, so some fibre has at least $\lfloor q/2\rfloor^k/(2kqh+1)$ points. Subtracting a fixed member of the fibre and adding the constant $\lfloor q/2\rfloor$ maps it injectively into the zeros in $[1,q]^k$, since $\sum_iu_i=0$. $\square$

## 4. Shells and the packing bound (Shells, Packing)

**Lemma 4.1** (`shell_bound`, `shells`). There are at most $B_kr^{k-2}$ short rows of norm $r$, with $B_k=2k\cdot3^{k-2}$: fix a coordinate $i$ with $|u_i|=r$ and the sign of $u_i$, choose $k-2$ of the remaining coordinates in $[-r,r]$, and recover the last one from $\sum_iu_i=0$ (`face`). Consequently, for $k\ge4$, $t\le2$ and $\|u\|^tf(u)\le A$ on a set of short rows, $\sum_uf(u)\le B_kh^{k-1-t}A$.

**Lemma 4.2** (`coeffs_card`, `coeffs_mem`). If $(u,v)$ is a best pair and $d=mu+nv$ is short, then $|m|\le4h/U$ and $|n|\le4h/V$; there are at most $9h/U$ such $m$.

*Proof.* Compare one minor of $(d,v)$ with $D$ and use $UV\le2D$. $\square$

An *incidence* is a pair $(d,x)$ with $d\in\mathcal R_{h,k}$, $x\in[1,q]^k$ and $d\cdot x=0$ (`inc`); it is *multiple* if another $e\in\mathcal R_{h,k}$ vanishes on $x$ (`bad`).

**Theorem 4.3** (`multiple_incidence`, `first_moment`). For $k\ge4$, with $E_k=81B_k^2C_k$ and $A_k=B_kC_k$:
- if $2h^2\le q$, there are at most $E_kq^{k-2}h^{2k-4}$ multiple incidences;
- if $h\le q$, there are at most $A_kq^{k-1}h^{k-2}$ incidences.

*Proof.* Every multiple incidence $(d,x)$ lies in the *patch* of its best pair $(u,v)$: the pairs $(mu+nv,x)$ with $m,n$ as in Lemma 4.2 and $x$ a common zero (`patch`, `covered`). By Lemmas 4.2 and 3.2, $U^2V^2\cdot|\text{patch}|\le81C_kq^{k-2}h^2$ when $2h^2\le q$ (`patch_bound`). Summing over $u$ and then $v$ with Lemma 4.1 at $t=2$ gives the first bound. For the second, Lemma 3.2 gives $\|d\|\cdot\#\text{zeros}(d)\le C_kq^{k-1}$, and Lemma 4.1 at $t=1$ sums it. $\square$

## 5. From incidences to sets (Transfer, Witnesses)

Let $\mathrm{fail}(h,k,q)=\binom qk-|\mathcal B_{h,k}(q)|$ (`failures`, `partition`).

**Lemma 5.1.**
1. (`failures_upper`) $\mathrm{fail}(h,k,q)\le A_kq^{k-1}h^{k-2}$ for $k\ge4$, $0<q$, $h\le q$, by the equal-sum criterion applied to sorted vectors and Theorem 4.3.
2. (`failures_mono`) $\mathrm{fail}$ is nondecreasing in $h$, because $\mathcal R_{t,k}\subseteq\mathcal R_{h,k}$ for $t\le h$.
3. (`outside`) If $y\notin\{P_0,\dots,P_{h-1}\}$, then $f_q(y)$ is at most the number of multiple incidences: a set with $|hA|=y$ is not a $B_h$-set, and if only one coefficient vector vanished on $\vec A$ the gap size lemma would put $|hA|$ in the list.
4. (`transfer`, `unique_injective`) Let $S\subseteq\mathcal R_{h,k}$ consist of vectors of weight $\ge2$, and let $Q$ be a property of sets that holds for $\{x_1,\dots,x_k\}$ whenever $d\in S$ is the only coefficient vector vanishing on $x$. Then the incidences over $S$ number at most the multiple incidences plus $k!$ times the number of $A\in\binom{[q]}{k}$ with $Q$. Indeed, if $d$ is the only vanishing vector, $x$ has distinct coordinates, since a repeated coordinate gives the weight-one vector $e_i-e_j\ne d$; and each set has $k!$ orderings.

**Lemma 5.2** (`lower_at_weight`). For $k\ge4$, $q\ge2$ and $2\le s\le h$,
$$q^{k-1}\le L_k\bigl(\#\text{multiple incidences}+k!\,f_q(M_{h,k}-M_{h-s,k})\bigr).$$

*Proof.* The $s$ rows $(1,\,s-1,\,-i,\,i-s,\,0,\dots,0)$, $0\le i<s$, are distinct coefficient vectors of weight exactly $s$ (`witnesses`). By Lemma 3.3 each has at least $q^{k-1}/(L_ks)$ zeros, so together at least $q^{k-1}/L_k$ incidences. Apply Lemma 5.1(4) with the property $|hA|=M_{h,k}-M_{h-s,k}$, which holds by the gap size lemma. $\square$

**Lemma 5.3** (`heavy_lower`). Let $D_k=(2k)^{k-1}\cdot9L_k$. For $k\ge4$, $q\ge2$ and $h\ge k$, the incidences over the coefficient vectors of weight $\ge2$ (`heavy`) number at least $q^{k-1}h^{k-2}/D_k$.

*Proof.* Put $m=\lfloor h/(k-1)\rfloor\ge1$. Each of the $m^{k-1}$ rows $(-\sum_ix_i,\,x_1,\dots,x_{k-1})$ with $1\le x_i\le m$ (`balance`) has weight $\le h$ and full support, so by normalization it is $a\cdot d$ with $d\in\mathcal R_{h,k}$ of full support; then $w(d)\ge k/2\ge2$, and $a$ lies in the interval of Lemma 4.2 (`balanced`). Hence $m^{k-1}\le\sum_d9h/\|d\|$ over the heavy $d$. Each heavy $d$ has $\|d\|\cdot\#\text{zeros}(d)\ge q^{k-1}/L_k$ by Lemma 3.3 applied with $h=\|d\|$, so the weight $1/\|d\|$ cancels: $m^{k-1}q^{k-1}\le9hL_k\cdot\#\text{incidences}$. Finally $h\le2km$. $\square$

## 6. Proof of (A) (Finite)

Let $c_k$ be `cutoff k`$\,+1$, where `cutoff k` $=2k+2+L_k(1+k!)E_k+J_k(E_k+A_k)$ and $J_k=2^kk!$. Assume $h\ge2$ and $q>c_kh^{2k-4}$; then $q\ge2k$, $q\ge2h^2$ and $q\ge h$.

**Distinctness** (`gap_pattern_improved`): $P_\ell$ is strictly decreasing in $\ell$ (`P_strictAnti`).

**Separation** (`frequency`). Suppose $f_q(P_\ell)\le f_q(y)$ for some unlisted $y$. By Lemma 5.1(3), $f_q(P_\ell)$ is at most the number of multiple incidences, which is at most $E_kq^{k-2}h^{2k-4}$ by Theorem 4.3.

- If $\ell=0$, then $f_q(P_0)=|\mathcal B_{h,k}(q)|=\binom qk-\mathrm{fail}$, and $\binom qk\ge q^k/J_k$ for $q\ge2k$ (`choose_lower`). With Lemma 5.1(1), $q^k\le J_k(E_kq^{k-1}h^{2k-4}+A_kq^{k-1}h^{2k-4})$, contradicting $q>J_k(E_k+A_k)h^{2k-4}$.
- If $\ell\ge1$, put $s=h-\ell+1\in[2,h]$, so $P_\ell=M_{h,k}-M_{h-s,k}$. Lemma 5.2 gives $q^{k-1}\le L_k(1+k!)E_kq^{k-2}h^{2k-4}$, contradicting $q>L_k(1+k!)E_kh^{2k-4}$. $\square$

`gap_pattern_little_o` (Threshold) derives the sequence form: if $q(n)\to\infty$, $h(n)\ge2$ eventually and $h=o(q^{1/(2k-4)})$, then eventually `cutoff k`$\cdot h^{2k-4}<q$, and Separation gives $f_q(y)<f_q(P_\ell)$ for every $\ell<h$ and every unlisted $y$.

## 7. Proof of (B) (Probability, Limits, Threshold)

Write $\lambda=\mathrm{fail}/\binom qk$ (`loss`; $\lambda=1-$ the $B_h$ proportion for $q\ge k$, `loss_eq`) and $\rho=h^{k-2}/q$ (`ratio`).

**Lemma 7.1.**
1. (`loss_upper`) For $q\ge2k$ and $h\le q$: $\lambda\le J_kA_k\rho$, by Lemma 5.1(1) and $\binom qk\ge q^k/J_k$.
2. (`failures_lower`, `loss_lower`) With `threshold k` $=2+2D_kE_k$ and `cost k` $=2D_kk!$: if $h\ge k$ and $\text{threshold}_k\,h^{k-2}\le q$, then $q^{k-1}h^{k-2}\le\text{cost}_k\cdot\mathrm{fail}$, hence $\rho\le\text{cost}_k\,\lambda$. Proof: Lemma 5.3 and Lemma 5.1(4) with the property "not a $B_h$-set" give $q^{k-1}h^{k-2}\le D_k(\#\text{multiple}+k!\,\mathrm{fail})$, and Theorem 4.3 makes the multiple term at most half the left side in this range.
3. (`large_loss`) If $\text{threshold}_kk^{k-2}\le q<\text{threshold}_kh^{k-2}$, then $\lambda>1/\text{penalty}_k$ with $\text{penalty}_k=\text{threshold}_k2^{k-2}\text{cost}_k$. Proof: let $t$ be the largest $t\le h$ with $\text{threshold}_kt^{k-2}\le q$; then $k\le t<h$, part 2 applies at $t$, and $q<\text{threshold}_k2^{k-2}t^{k-2}$; finally $\lambda(h)\ge\lambda(t)$ by Lemma 5.1(2).

**Proof of (B)** (`maximal_probability_tendsto_iff`, `maximal_probability_little_o_iff`). Along $q(n)\to\infty$, the $B_h$ proportion tends to 1 iff $\lambda\to0$ (`loss_limit_iff`). If $\rho\to0$, then eventually $h^{k-2}<q$, so $h\le q$ and Lemma 7.1(1) gives $\lambda\to0$ (`loss_limit`). Conversely, if $\lambda\to0$, eventually $\lambda<1/\text{penalty}_k$, so Lemma 7.1(3) forces $\text{threshold}_kh^{k-2}\le q$; then either $h\ge k$ and $\rho\le\text{cost}_k\lambda$, or $h<k$ and $\rho\le k^{k-2}/q$; either way $\rho\to0$ (`ratio_limit`). The bounds hold pointwise, so no regularity of $h(n)$ is needed. Finally, $h^{k-2}/q\to0$ iff $h=o(q^{1/(k-2)})$, by taking $(k-2)$nd roots (`power_ratio_iff`). $\square$

## 8. Proof of (C) (Gaps, Counts, Polynomials, Peaks, QuestionTwo)

**Gap coordinates** (`count_gaps`). Writing $A=\{t,\,t+a,\,t+a+b,\,t+a+b+c\}$ with $t,a,b,c\ge1$ and $t+a+b+c\le q$ (`gaps`, `points`) is a bijection onto $\binom{[q]}{4}$.

**Lemma 8.1** (`collision`). $|A+A|<10$ iff $a=b$, $b=c$, $a=c$, $c=a+b$ or $a=b+c$ (`hit`). These are the five relations listed in Question 2.

*Proof.* List the ten sums $x_i+x_j$, $i\le j$, and compare them; the check is done by case analysis. $\square$

**Lemma 8.2** (`decomposition`). For positive integers $d$ and $e$, with $R_d(q)=\#\{(t,x)\ge1:t+dx\le q\}$ (`R`, `ray`) and $W_e(q)=\#\{(t,x,y)\ge1:t+2x+ey\le q\}$ (`W`, `plane`),
$$U(q)=3W_1(q)+2W_2(q)-2R_3(q)-2R_4(q).$$

*Proof.* Inclusion–exclusion over the five relations. The relations $a=b$, $b=c$, $a=c$ each count solutions of $t+2x+y\le q$; $c=a+b$ and $a=b+c$ each count $t+2x+2y\le q$. The equal-gap patterns $a=b=c$ are counted three times, and $(x,x,2x)$, $(2x,x,x)$ twice; the indicator identity is checked pointwise before summing (`family0`–`family7`). $\square$

**Lemma 8.3** (`ray_step`, `plane_step`, `Rformula`, `Wone`, `Wtwo`, `count0`, `count1`, `count2`). $R_d(q+d)=R_d(q)+q$ and $W_e(q+e)=W_e(q)+R_2(q)$, by splitting at $x=1$ (resp. $y=1$). Solving these recurrences by induction gives, for every $n\ge0$,
$$U(12n)=n(576n^2-318n+47),\quad U(12n+1)=3n(192n^2-58n+3),\quad U(12n+2)=n(6n-1)(96n+11).$$

**Proof of (C)** (`peaks`, `neither_eventually_monotone`). For $q\ge4$, the identity $\binom{q+1}4(q-3)=\binom q4(q+1)$ gives $F(q+1)-F(q)=\bigl((q-3)U(q+1)-qU(q)\bigr)/\binom q4$ (`difference`). Substituting Lemma 8.3 with $m=n-3\ge0$, the numerator for the step $12n\to12n+1$ is $66m^2+369m+513>0$, and minus the numerator for $12n+1\to12n+2$ is $6m^2+23m+15>0$. So $F$ has a strict peak at every $12n+1$ with $n\ge3$, and infinitely many peaks rule out both eventual monotonicity and eventual antitonicity. $\square$

For example, $U(36)=12831$, $U(37)=14013$, $U(38)=15249$, and $F$ takes the values $7332/935$, $4671/595$, $10166/1295$ there.

## 9. Relation to earlier work

- [1] proves Corollary 4.1 for fixed $k\ge3$ and $h=h(q)\ge2$ satisfying $h=o(q^{1/(2k-1)})$, the explicit bound of Remark 4.2, and Corollary 5.1 (the non-$B_h$ proportion is $\Theta(q^{-1})$ for fixed $h\ge2,k\ge3$), and formalizes these results in Lean (Remark 4.2 with a constant 70 times larger); this package reuses that formalization's definitions and lemmas (Section 1).
- Nathanson [2, Problem 5] observed the triangular gaps for $|A|=4$. Senger [3, Theorem 2] proved them for $k=4$ and $q$ large in terms of $h$; [3, Theorem 1] also states that the proportion of $B_h$-sets in $\binom{[q]}{4}$ is increasing in $q$. That concerns the proportion itself, while (C) concerns $q$ times its complement, so the two do not conflict.
- The repository slowjamz66/threefold-sumset-threshold (commit b0d852e9, 30 November 2026) reports $q_0(3,4)=16$ for the single pair $(h,k)=(3,4)$ of Question 1.
- Shin [4] proves the following. For fixed $k\ge3$ and $h\ge2$, Theorem 11.6 (pp. 91–92) gives frequency $\kappa_{k,r}q^{k-1}+O_{h,k}(q^{k-2})$ for $M_{h,k}-M_{h-r,k}$, $2\le r\le h$. The maximum has frequency $\binom qk-K_{h,k}q^{k-1}+O_{h,k}(q^{k-2})$, and every other size has frequency $O_{h,k}(q^{k-2})$. Here $K_{h,k}=\sum_{r=2}^h\kappa_{k,r}$, and each $\kappa_{k,r}$ sums the relative normalized $(k-1)$-volumes of the sections of the ordered chamber $0<x_1<\dots<x_k<1$ by the relation hyperplanes, over primitive directions modulo sign. Thus the limit in Question 2 exists for fixed $(h,k)$ and equals $c_{h,k}=k!\,K_{h,k}$ (Corollary 11.14, pp. 99–100). Proposition 11.8 (p. 93) gives $K_{h,k}\sim I_kh^{k-2}/(2\zeta(k-1))$ as $h\to\infty$, and Remark 11.13 (p. 99) names $q\asymp h^{k-2}$ as the natural critical scale and says the error terms are not uniform enough for a joint regime. These results fix $h$ before $q\to\infty$; they give neither the joint threshold (B), nor the uniform bound (A), nor eventual monotonicity.
- The public repository kolinhuang0427/open-math-results (commit f4fea05c, 28 November 2026) reports an informal answer to Question 2 with Python checks and no Lean proof for this target. It claims fixed-$(h,k)$ convergence, a volume formula for the limit, and counterexamples to eventual monotonicity of $q$ times the non-$B_h$ proportion at $(h,k)=(3,3)$ and $(2,4)$. For $(2,4)$ it claims an increase from $q$ to $q+1$ at every even $q\ge6$ and a decrease at every odd $q\ge71$. We did not use it and make no novelty claim for (C).
- We found no earlier proof of (A) or (B). This is not a claim of priority.

## References

[1] S. A. Awan, S. J. Miller, L. Nguyen, S. Senger and E. Wong, *Gaps in the Most Frequent Sizes of Integer Sumsets*, arXiv:2611.07303v2 (2026), with Lean ancillary files.

[2] M. B. Nathanson, *Triangular and tetrahedral number differences of sumset sizes in additive number theory*, Integers 26A (2026), Paper A18, doi:10.5281/zenodo.23018242.

[3] S. Senger, *Triangular gaps in the most frequent sizes of $hA$ for $|A|=4$*, arXiv:2511.03008 (2025).

[4] H. Shin, *Iterated-sumset spectra: The complete exponent law and its rank geometry*, arXiv:2609.01690 (2026).
