# Concave Hamming costs at four densities

Write $W(F)=\sum_{x,y\in F}a_{d_H(x,y)}$, counting ordered pairs with the diagonal. Assume $1\le k\le4$, $n\ge k$, and nonnegative, nondecreasing costs with nonincreasing slopes on $0,\ldots,n$. We prove $W(C)\le W(F)$ whenever $C$ fixes any $k$ coordinates and $|F|=2^{n-k}$. The bound is attained by $F=C$. When $n=k$ the singleton cost is $a_0$.

## 1. The half and quarter cases

For a coordinate set $S$, put $\chi_S(x)=(-1)^{\sum_{i\in S}x_i}$ and
$M_F(S)=(\sum_{x\in F}\chi_S(x))^2$. Expanding
$\prod_i(1+\chi_{\{i\}}(x)\chi_{\{i\}}(y))$ gives $2^n$ if $x=y$ and zero otherwise.
Summing over $F^2$ gives total mass $2^n|F|$. Replacing $y$ by its complement
gives $\sum_S(-1)^{|S|}M_F(S)\ge0$, so the mass on singletons is at most $2^{n-1}|F|$.

Define $\lambda_S=\sum_z -a_{|z|}\chi_S(z)$, where $|z|$ counts ones.
The same product identity applied to the bitwise sum of $x,y$ modulo two yields
$$-2^n W(F)=\sum_S\lambda_S M_F(S).$$
Permuting coordinates shows that the coefficients depend only on $|S|$.

For nonempty $S$, pair inputs differing in a chosen coordinate of $S$.
The new summand is $(a_{d+1}-a_d)$ times the character on the remaining indices,
with $d$ counting ones outside the chosen coordinate. The difference is
nonnegative, so replacing that character by one gives an upper bound $\lambda_1$.
If $|S|\ge2$, pair again in a second coordinate. The factor becomes
$2a_{d+1}-a_d-a_{d+2}\ge0$. Thus $\lambda_j\le\lambda_2\le\lambda_1$
for every $j\ge2$ present.

For a subcube $C$ fixing $Q$, any character involving a free coordinate sums to zero
by flipping that coordinate. Each fixed singleton has mass $|C|^2$.
The empty-set mass is the same for all competitors. For one fixed coordinate
all remaining subcube mass is at level one, which gives the maximum score.
For two, bound the nonconstant score by $\lambda_2$ times all nonconstant mass
plus $(\lambda_1-\lambda_2)$ times singleton mass. The subcube has singleton mass
$2|C|^2=2^{n-1}|C|$, and all remaining nonconstant mass at level two.
It attains the bound, proving the claimed minimum.

## 2. One eighth and the capped distances

Now fix three coordinates. At $n=3$ every competitor is a singleton. At $n=4,5$ replace each positive odd distance by 1 and each positive even distance by 2. This lowers or preserves the cost and is exact on the subcube. In this lower bound the only family-dependent term is $(a_2-a_1)M_F([n])/2$, since parity distinguishes odd from even distance. A free-coordinate flip makes this term zero on the subcube (`smallFaces`).

For $n\ge6$, set $d_i=a_{i+1}-a_i$ for $0\le i<n$ and $d_n=0$. Telescoping gives, for $0\le i\le n$,
$$a_i=a_0+\sum_{t=1}^n(d_{t-1}-d_t)\min(i,t).$$
The constant cancels and all coefficients are nonnegative. At $t=1$ the sum counts unequal ordered pairs. At $t=2$ it is twice that count minus the number of directed internal edges. For size $s\le2^j$ the directed count is at most $js-\min(s,2^j-s)$. Indeed, split on a varying bit. The cross edges form a matching, so they add at most twice the smaller part size. Applying the induction bounds to both parts and splitting at $2^{j-1}$ gives the stated estimate (`secant`, `edge_bound`). Singletons and empty families start the induction. The subcube attains the bound at $s=2^{n-3}$ by flipping free coordinates.

For each remaining cap, move a vertex with a one in a chosen coordinate down to zero when its partner is absent. Do this simultaneously along the coordinate. Between two fibres a full fibre gives unchanged total cost, while two singleton fibres can only get closer. Each nontrivial step decreases total Hamming weight and preserves size. We may therefore assume the family is down-closed (`exists_downClosed`).

## 3. Constraints on the Walsh levels

Write $c_S$ for the average of $\chi_S$ over the family and $W_j=\sum_{|S|=j}c_S^2$. Section 1 gives $W_0=1$ and $\sum W_j=8$. The subcube has levels $1,3,3,1$ and zeros thereafter, since exactly the characters supported on its fixed bits have nonzero average. Thus we seek to maximize $\sum_j\lambda_jW_j$ at this vector.

Put $w=W_1$, $v=W_3$, $p=W_n$, $\delta=3-w$ and $\tau=\sum_j(-1)^jW_j$. Pairing vertices along bit $i$ gives $|c_S|\le c_{\{i\}}$ whenever $i\in S$, since only unpaired zeros contribute. Thus $np\le w$. The antipodal identity gives $\tau=8|F\cap\bar F|/|F|$, where the bar flips all bits. The FKG inequality applied to the increasing sets outside $F$ and inside $\bar F$ gives $0\le\tau\le1$.

To control $w$, adapt Fang and Huang's Lemma 2.3. For $L=\sum b_i\chi_{\{i\}}$, use
$$8(|u|-2)_+\le u^2-1+\tfrac4\pi\cos(\pi u/2)-\tfrac{27}{200}(1+\cos(\pi u)).$$
The changed constant matters here. In `Majorant`, evenness and translation by four reduce the bound to nonnegativity of the right side. Expanding around 1 handles $u\ge1$ by $\sin x\le x$ and $\sin^2x\le x^2$. Below 1 the substitution $x=\pi(1-u)/2$ reduces it to the sign of $x^2/\pi-x+\sin x-(27\pi/400)\sin^2x$. The second derivative gives convex end intervals and a concave middle interval. The endpoint values and slopes give the bound on the ends, hence throughout.

Let $G(b)=\tfrac{27}{200}(1+\prod\cos(\pi b_i))-\tfrac4\pi\prod\cos(\pi b_i/2)$. Antipodal pairs in the family cancel in the sum of $L$. Bound the remaining terms by $2+(L-2)_+$ and sum the positive parts over the whole cube. Symmetry halves the absolute-value bound, and averaging the cosines over independent signs gives
$$\sum_i b_i c_{\{i\}}\le 2-\tau/4+(\sum b_i^2-1-G(b))/2.$$

For entries in $[0,1]$ with squared norm between $13/5$ and 3, `products` shows $G\ge0$. Here are the estimates used. Round entries above $1/2$ to 1 and the rest to 0, with squared error $u$ and rounded support $Q$. The second product in $G$ is at most $\exp(-\pi^2\sum b_i^2/8)$. The first has sign factor $(-1)^{|Q|}$ and magnitude at most $\exp(-\pi^2u/2)$, by reflection and the Gaussian bound on cosine. For even support this already gives $G\ge2/25$. For odd support split into sizes 1, 3, 5 and at least 7. Use $u=\sum b_i^2+|Q|-2\sum_Q b_i$ and rewrite each selected half-angle cosine as $\sin(\pi(1-b_i)/2)$. Bounding sine by its argument and the remaining factors by one gives $\prod_Q(\pi(1-b_i)/2)$ as an upper bound. AM–GM then bounds this product by the arithmetic mean of the selected factors raised to $|Q|$. The rational estimates in `Products.lean` bound exponentials by reciprocals of the first 14 Taylor terms of the positive exponential. They give either $G\ge2/25$, squared norm at most $71/25$, or $|Q|=3$, $u\le11/50$ with at least one of
$$3-\sum_Q b_i\le1/10,\quad G\ge1/16,\quad 3-\sum b_i^2\ge1/16.$$

If $w>3$, scaling the singleton averages to squared norm 3 gives $\sqrt{3w}\le3$, impossible. For $w>13/5$ take the singleton averages themselves, giving $\delta\ge\tau/2+G$. The following alternatives now suffice (`four_cases`).

1. $w\le13/5$.
2. $\delta\ge2/25$, $\delta\ge\tau/2$, $2\delta\ge\tau/2+4/25$.
3. $\delta\ge1/16$, $\delta\ge\tau/2$, $(n-3)p\le11/50$, $1-v\le11/50+\delta$.
4. $\delta\ge\tau/2$, $1-v\le6\delta$, $p\le3\delta/10$.

Indeed the first two product outcomes give alternative 2. In the three-coordinate outcome put $s=3-\sum_Q b_i$. Then $2s=u+\delta$ and $c_Q\ge1-s$ by counting negative signs. Hence $1-v\le2s$. The tail $T=\sum_{i\notin Q} b_i^2$ lies between $(n-3)p$ and $u$, yielding alternative 3 if $s>1/10$.

Otherwise compare with the subcube zero on $Q$. Their symmetric difference has size at most $s|F|$ by the union bound and equal sizes. This gives $p\le s^2$. The sign form on the tail sums to zero on that subcube and to $T|F|$ on $F$. Its fourth moment is at most $3T^2$ by cancellation of odd powers. Applying $|L|\le c+27L^4/(256c^3)$ on the difference gives $T\le cs+81T^2/(32c^3)$. If $s=0$ or $T=0$ the tail vanishes. Otherwise take $c=(14/15)\sqrt{T/s}$ to get $T\le31s/20$. The three large squares sum to at most $3-2s+s^2$, so $\delta\ge 0.35s$. These bounds imply alternative 4.

## 4. Comparing each cap

Set $N=n-2$, $m=t-1$. The sphere sums of the characters are coefficients of $(1-X)^j(1+X)^{n-j}$ by multiplying the single-bit contributions. Pairing the capped cost with two factors $1-X$ takes its second difference. Thus $\lambda_{i+2}=[X^m] (1-X)^i(1+X)^{N-i}$ and $\lambda_1=\binom Nm+2\sum_{r<m}\binom Nr$. At $t=n$ all levels above one vanish, so $w\le3$ settles the comparison.

Otherwise put $C=\binom Nm$, $q=(N-2m)/N$. The coefficient bound is $C$ on even indices and $C|q|$ on odd indices below the top. The latter follows by induction on the number of positive factors, starting with one by adjacent binomial identities, then adding adjacent coefficients. At the central index reflection cancels the odd coefficient (`kr_bound`). Level three is exactly $Cq$. At the top the coefficient is $(-1)^m C$, requiring an extra allowance only for odd $N$ and even $m$. Let $B$ indicate this event.

Set $A=NC(1-|q|)$, $Z=NC(|q|-q)$ and $M=2N\sum_{r<m}\binom Nr$. Summing with even and odd masses $(8\pm\tau)/2$ bounds $N$ times the score excess over the subcube by
$$A(\tau/2+Bp)-(A+M)\delta+Z(1-v).$$
Substituting the four alternatives and $np\le w$ gives the following sufficient tests in `Finish.lean`.
1. $10nZ+5nA+26AB\le4n(A+M)$.
2. $25nZ+73AB\le2n(A+M)$ and $A\le M$.
3. $88(n-3)Z+88AB\le25(n-3)(M-Z)$.
4. $60Z+3AB\le10M$.

For $N\ge21$, $N\sum_{r<m}\binom Nr\ge mC$ by the adjacent binomial ratio. This gives $A\le M$. Below the middle $Z=0$. Above it, the $2m-N$ terms from $N-m$ to $m-1$ are at least $C$ by symmetry and unimodality, giving $M\ge NZ$. Substitution with $B\le1$ and $N\ge21$ yields all four tests.

For $4\le N\le20$ and $2\le m\le N$, `small_crit` checks these integer tests except for 13 listed pairs in case 2 and $(4,3)$ in case 4. Each exception has a rational certificate. For any distance $d$ the row with entries $[X^d] (1-X)^j(1+X)^{n-j}$ has nonnegative scalar product with the levels by the ordered distance count. Add a nonnegative combination of these rows to the score coefficients. The certificate bounds the resulting vector coordinatewise by a constant plus a parity term and corrections at $0,1,3,n$. Summing gives an upper bound using only total mass, $\tau,1,w,v,p$. The relevant case inequalities bound it by the subcube score. SciPy proposed the multipliers. Lean checks each rational bound and the full exception split. Equal cardinalities and the negative sign in the Walsh identity convert this score maximum into the cost minimum. No uniqueness is asserted.

## 5. The one-sixteenth case

At $n=4$ every family of this size is a singleton with cost $a_0$. At $n=5,6$ the subcube has diameter one or two and the parity comparison of §2 applies (`smallFaces`). For $n\ge7$ use the same slope decomposition and compression. Cap 1 counts distinct ordered pairs. Cap 2 follows from the edge bound (`cap_two`). The subcube has diameter $n-4$. Decreasing a larger cap to $n-4$ therefore preserves the subcube cost and can only lower the competitor cost (`trunc_past_diameter`). Thus $3\le t\le n-4$ remains, just $t=3$ at $n=7$.

Write $c_S$ for the average of $\chi_S$ over the compressed family $F$, $b_i=c_{\{i\}}\ge0$, $w_j=\sum_{|S|=j}c_S^2$ and $\tau=\sum_j(-1)^jw_j$. Then $w_0=1$ and $\sum_jw_j=16$. Only characters supported on the four fixed coordinates have nonzero average on the subcube, with square one, so its levels are $1,4,6,4,1$. The same Walsh identity as above reduces each cap inequality to
$$\sum_j \lambda_j w_j\le \lambda_0+4\lambda_1+6\lambda_2+4\lambda_3+\lambda_4.$$
This is `Good` in [CertFar](OneSixteenth/CertFar.lean). The distance rows have nonnegative scalar product with the levels. The derivative rows have the same property by applying the distance count to each coordinate boundary of the down-set and summing. A character supported on $j$ bits is counted once per bit, so the row at distance $d$ has entries $j[X^d]\,(1-X)^{j-1}(1+X)^{n-j}$ for $j>0$, and zero at $j=0$. As in §3, $0\le\tau\le1$ and $nw_n\le w_1$.

### Families near a subcube

Suppose some subcube $C$ fixing four coordinates contains at least $15/16$ of the family. Let $\eta_i$ be the fraction violating exactly $i$ of its prescriptions for $1\le i\le4$, and $\eta=\sum_i\eta_i\le1/16$. Let $V_j$ be the level masses of $H=16(1_{F\setminus C}-1_{C\setminus F})$. They sum to $32\eta$ because the symmetric difference has size $2\eta|F|$. Expanding the squares about $C$ gives
$$w_1=4-4\sum_i i\eta_i+V_1,\qquad w_2=6-12\eta_1-16\eta_2-12\eta_3+V_2,$$
$$w_3=4-12\eta_1-8\eta_2-4\eta_3-16\eta_4+V_3,\qquad w_4=1-4\eta_1-4\eta_3+V_4,$$
and $w_j=V_j$ above them (`Near` in [CertNear](OneSixteenth/CertNear.lean), `near_fields` in [NearAlt](OneSixteenth/NearAlt.lean)). For $\eta>0$ a further Jensen bound on the symmetric difference gives $V_1\le8\eta^2\log(16/\eta)\le3\eta$. For $\eta=0$ the perturbation vanishes.

Put $P=16\cdot1_{F\setminus C}$, $M=16\cdot1_{C\setminus F}$, $H=P-M$ and $D=\eta_2+\eta_3+\eta_4$. We need
$$2V_1+V_2+V_n\le16\eta+16D.$$
Use the noise energy $\mathcal E(f)=\sum_S3^{-|S|}\widehat f(S)^2$, where $\widehat f(S)=\mathbb E[f\chi_S]$ under the uniform measure. Its kernel is nonnegative, so
$$3V_1+V_2\le9\mathcal E(H)\le9(\mathcal E(P)+\mathcal E(M)).$$
Each violation changes a fixed singleton character by two in absolute value and always in the same direction for that bit. Cauchy–Schwarz on the four changes gives $V_1\ge(\sum_i i\eta_i)^2\ge\eta^2$. Every coefficient of $H$ is at most $2\eta$ in magnitude. Hence the desired left side is at most $9(\mathcal E(P)+\mathcal E(M))+3\eta^2$.

The Bonami–Beckner bound $\mathcal E(f)\le(\mathbb E|f|^{4/3})^{3/2}$ (`bonami_dual`) gives $\mathcal E(P)\le4\eta^{3/2}$. For $M$, fixing the four bits contributes a factor $(4/3)^4$ and applying the bound on the free bits yields $\mathcal E(M)\le(4/3)^4\eta^{3/2}$.

* If $D\ge\eta/50$, the energies are at most $\eta$ and $64\eta/81$ because $\sqrt\eta\le1/4$. Thus the bound above is at most $(9+64/9+3/16)\eta\le16\eta+16D$ (`v12_of_large_d`).
* If $D<\eta/50$, split $P=P_1+P_2$ according to one or several violations. The one-error points lie in four neighbouring subcubes. Between distinct neighbours the four-bit kernel is a quarter of its diagonal value because two bits differ. Hölder’s inequality on the four masses yields $\mathcal E(P_1)\le(4/3)^4(131/125)\eta^{3/2}$ (`ent_P1`). The general bound on $P_2$ gives $\mathcal E(P_2)\le4D^{3/2}\le(3/250)\eta^{3/2}$. Cauchy–Schwarz bounds their bilinear term by $\eta^{3/2}/5$. Counting it twice, adding the bound on $M$ and using $\sqrt\eta\le1/4$ gives at most $16\eta$ for the desired left side (`v12_near`).

### The first level away from subcubes

Now every subcube fixing four coordinates contains less than $15/16$ of the family (`OffLocal`). Let $b$ be the largest $b_i$.

For independent uniform signs $\epsilon_i$, the sign estimate used throughout is $\mathbb E(|\sum a_i\epsilon_i|-3)_+\le1/8$ for $|a_i|\le1$ and $\sum a_i^2=4$ (`sign_general` in [SignGeneral](OneSixteenth/SignGeneral.lean)). When four coordinates carry at least $23/6$ of the squared norm it is [Koegler’s theorem](https://doi.org/10.5281/zenodo.24963700) (`regimeL`). Otherwise more than $1/6$ remains outside every four coordinates. We may take absolute coefficients by sign symmetry. A trigonometric majorant with frequencies $k\pi/3$, $1\le k\le6$, bounds the expectation in terms of products of cosines. Group the coefficients by the number above $1/2$, whether a remaining one exceeds $3/8$, and a cosine-product sign. Checked intervals for the remaining squared mass bound the six products and give the stronger upper bound $14849/120000$ (`sign_off`).

This yields $w_1\le3.98$ (`h1_offLocal` in [SplitAlt](OneSixteenth/SplitAlt.lean)). Suppose the bound fails. If $4b^2\le w_1$, scale the $b_i$ to squared norm four. The union bound gives $\sum_{i\in B}b_i<31/8$ for every four coordinates $B$, so the scaled four coefficients sum to at most $3.9$ and their squares to at most $3.81$. Thus `sign_off` applies. Correlating $F$ with the linear form gives $2\sqrt{w_1}\le3+8(14849/120000)$, a contradiction (`trig_small_h1`). If also $b\ge3/4$, the sharper table `sign_off2` gives $w_1\le3.97$. If $4b^2>w_1$, the completion estimate below gives $w_1\le3.97$ (`trig_large_bias`).

### The first two levels away from subcubes

**Largest bias below $37/100$.** Here $w_1+w_2\le10-9/250+\tau/4$ (`small_gap_final` in [Integrals](OneSixteenth/Integrals.lean)). For $w_1<5/2$ use $w_2\le7+\tau/2$ and $\tau\le1$. For $w_1\ge5/2$ the sign estimate gives $w_1\le4$ by scaling (`w_le_four`). Choose a random set $J$ containing each coordinate independently with probability $p=3/25$. For $x,x'$ uniform and independent, let $P_J$ average $16\cdot1_F$ over the coordinates outside $J$ and let $Q$ be the mean of $|P_J(x)-P_J(x')|$ over $J,x,x'$. The parity inequality for the projected family, averaged over $J$, gives (`ineq3`)
$$\bigl((1-p)^2-\tfrac4{81}\bigr)w_2\le7-4Q+\tfrac12\bigl(1-\tfrac{w_1}3+\tfrac{15}{162}\bigr).$$
Testing against the sign of $D=\sum_{i\in J}b_i(\chi_i(x)-\chi_i(x'))$ gives $Q\ge L-u$ for $0\le L\le\mathbb E|D|$ and $u>0$ satisfying $u^2\ge2p^3(8-w_1)(1-L^2/(2pw_1))$ (`ineq4`).

The identity $|z|=\frac2\pi\int_0^\infty(1-\cos tz)t^{-2}dt$ and the product formula $\mathbb E\cos(tD)=\prod_i(1-p\sin^2(b_it))$ reduce $\mathbb E|D|$ to one integral. Weighted arithmetic-geometric mean, periodization, integration by parts and monotonicity in the exponent bound it below by $\sqrt{w_1/m}$ times the rational amplitude $\sum_{k=1}^m(-1)^{k+1}p^k\binom mk\binom{2k-2}{k-1}4^{1-k}$, with $m=\lfloor w_1/(37/100)^2\rfloor$ (`thin_bound`, `thinIntegral'`). On each of 1,500 intervals of length $1/1000$ covering $[5/2,4]$, rational witnesses for $L,u$ give $w_1+w_2\le9.964$ (`cert_real`). The last interval includes 4. The separate first-level estimate supplies $w_1\le3.98$.

**Largest bias at least $37/100$.** On a maximizing coordinate take the sections at zero and one. Write $g,h$ for eight times their respective indicators, $W_1(g),W_1(h)$ for the sums of squared singleton Fourier coefficients, and $\tau_g,\tau_h$ for their antipodal correlations. Then (`ident_two`)
$$w_1+w_2\le b^2+2W_1(g)+2W_1(h)+7-4b+\tfrac12(\tau_g+\tau_h)+\tfrac\tau4.$$
For $b\le3/4$ the sign estimate on the sections and the FKG bounds on $\tau_g,\tau_h$ give a gap of $\min(4b-1-\tfrac{13}4b^2,\tfrac34+7b-\tfrac{83}8b^2)$ below $10+\tau/4$ (`split_h3`). Put $a=(1-b)/2$. For $3/4\le b<1$ we have $a>0$. The one-eighth majorant on $g$ and a logarithmic level-one bound on $h$ give the gap $4a-(\tfrac{43}6+4\log(8/a))a^2$ (`split_large`), checked on a table of intervals up to $b=.977$ (`split_h4_le977`). For larger $b$, including $b=1$, enlarge the support of $g$ to density one eighth. Being away from subcubes keeps at most $15/16+a$ of it in any subcube fixing three coordinates, so `products` gives first-level mass at most $2.946$ (`completion_W1`). Choose the added points to give at least the average total contribution over all such choices, testing against the first-level part of $g$. This transfers the bound to $W_1(g)\le2.946(1+a/7)^2$ (`section_W1_completion`). Combining the completion and one-eighth estimates on $g$ with weights $.45$ and $.55$ proves the remaining nine entries (`split_h4_high`).

For every $j$ group the coefficients $c_I,c_{I\cup\{i\}}$ with $|I|=j$ and $i\notin I$ on the maximizing bit $i$. The sums $X_j,Y_j$ of their respective squares and $Z_j$ of their products satisfy $Z_j^2\le X_jY_j$ and $w_{j+1}=X_{j+1}+Y_j$ (`Sect`). Also $8w_1\le b\sum_j j w_j$ by bounding each $b_i^2$ by $bb_i$ and counting the coordinate boundaries. These constraints and the gap estimates form the constructor `split` of `FarAlt` in [CertCell](OneSixteenth/CertCell.lean). The small-bias constraints form `small`, using $b\le3/8$ in the boundary bound. They are assembled in [farAlt_offLocal](OneSixteenth/Main.lean).

### Comparing the scores

For $7\le n<60$, [finite_comparison](OneSixteenth/Finite.lean) uses integer certificates for $3\le t\le n-4$. Each certificate combines the applicable constraints to bound each level coefficient. The recurrence in [CertCore](OneSixteenth/CertCore.lean) computes the Krawtchouk columns. For section certificates the inequalities $Z_j^2\le X_jY_j$ show that a negative semidefinite combination $xX_j+yY_j+zZ_j$ is nonpositive when $x,y\le0$ and $z^2\le4xy$. Multiplying the coefficient comparisons by the level masses and summing proves the score bound. Lean checks the supplied integers and case coverage.

For $n\ge60$ put $N=n-2$, $q=t-1$, $C=\binom Nq$ and $K_l=\lambda_{l+2}/C$. Then $K_0=1$, and reciprocity, reflection and the three-term recurrence give the envelope $|K_l|\le\max(|K_2|,|K_3|,1/(N-1))$ for $2\le l\le N-2$ (`envelope`). In the near case, [near_good](OneSixteenth/NearGood.lean) bounds $|\lambda_j|/C$ by $\max(|K_1|,1/(N-1))$ for $3\le j<n$ and by one at the top, substitutes the formulas for $w_j$ and the main estimate on $V$, and checks four scalar inequalities, one for each $\eta_i$ (`near_core`, `scalar`).

Away from subcubes there is a further constraint $w_1+3\tau/16\le4$ (`pad_sign` in [Pad](OneSixteenth/Uniform/Pad.lean)). For $w_1\le4$ append four equal coordinates $\sqrt{(4-w_1)/4}$ to the vector of $b_i$, giving squared norm four. Pairing each added sign vector with its opposite shows that this can only increase the positive-part expectation (`exc_pad`). Antipodal cancellation as in §3 bounds the mean linear form on $F$ by $3(1-\tau/16)+8/8=4-3\tau/16$ (`corr16`). With the original coefficients this mean is $w_1$. If $w_1>4$, rescale by $2/\sqrt{w_1}$ instead. Then $2\sqrt{w_1}\le4-3\tau/16\le4$, impossible.

Each quadratic gap is concave on $[.37,.75]$ and at least $.035$ at both endpoints. The table gives at least $.040$ above that range. Thus every far alternative supplies $w_1\le3.98$ and $w_1+w_2\le10-35/1000+\tau/4$ (`farAlt_rows`). Combine these with $w_1+3\tau/16\le4$, the odd and even masses $(16\mp\tau)/2$, $nw_n\le w_1$, $\tau\le1$ and $\sum_j(-1)^jjw_j\le0$, grouping levels 5 to $n-2$ by parity under the envelope. A dual solution combines the inequalities with nonnegative multipliers and the two mass identities with free multipliers. It dominates every score coefficient while keeping its upper bound at most the subcube score (`UDual`), proving `Good` (`uniform_compare`). The proof splits by dimension.

* For $60\le n<500$, 22 blocks of 20 dimensions give checked integer rows for every remaining cap outside two lists (`finite_dual`). The split at 300 in `uniform_good` uses the same rows on both sides up to 499. The listed pairs have separate certificates from the finite method (`leftover_good`, `leftover2_good`).
* For $n\ge500$ the solution is explicit (`tail_dual`). Write $y=K_1=1-2q/N$, $z=K_2=(Ny^2-1)/(N-1)$, $Z=\max(|K_2|,|K_3|,1/(N-1))$ and $x=\lambda_1/C=1+2\sum_{r<q}\binom Nr/C$. If $y<0$, symmetry and unimodality give $x\ge1+2(2q-N)$. Both parity multipliers are $\max(Z,|y|)$ and the overlap multiplier is zero. If $y\ge0$, Pascal’s identity gives $x\ge3-3y+z$. For even $n$ the odd and even multipliers are $\max(y,Z)$ and $Z$, again with zero overlap multiplier. For odd $n$ take $\omega=(y-z)/(N-3)$ on the overlap row. The parity multipliers become $Z+N\omega$ and $\max(z-4\omega,Z-6\omega)$. The adjustment accounts for the top odd level. In each case [Tail](OneSixteenth/Uniform/Tail.lean) checks the remaining multipliers and the bound on the resulting sum using $N\ge498$.

[Uniform/Final](OneSixteenth/Uniform/Final.lean) combines these ranges. Thus [Main](OneSixteenth/Main.lean) gets the score bound in both regions and reverses the reduction to recover the cost inequality. [Solution](Solution.lean) conjoins this result with the first three cases.
