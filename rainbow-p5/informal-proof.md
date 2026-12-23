# Four-colour rainbow paths of length four

## 1. A large free system

Write $r=2\sqrt2$, $L=3+r$ and $\tau=153-54r$. Then $r^2=8$ and $\tau L^2=9$. We count ordered pairs, so an edge contributes twice to each graph containing it. The same convention doubles edit distances. The empty system gives both finite bounds when $n=0$. For $n>0$ put $k=L/n$.

Use [Figure 9 of Antoniuk et al.](https://arxiv.org/pdf/2608.25079v2#page=26). Take three disjoint sets $A_i$ of size $m=\lfloor n/L\rfloor$ and a remainder $B$ of size $h=n-3m$. Lean finds $m$ by the inequalities $km\le1<k(m+1)$ and proves $3m\le n$. Colour 0 forms a clique on the union of the three sets. Each other colour $i$ forms separate cliques on $A_i$ and $B$. A rainbow path would use colour 0, hence stay in that union since no edge crosses to $B$. Removing its colour-0 edge leaves three edges in at most two runs. Two consecutive edges must then lie in the same small set and have the same colour.

The ordered counts $f$ are $9m^2-3m$ and $m^2+h^2-m-h$. In every colour
$$
9-24k\le k^2 f\le9+27k.
$$
Indeed $(km)^2$ lies between $1-2k$ and 1, since $(1-km)^2\ge0$. Also $r\le kh\le r+3k$ and $kh+r\le9$, giving $8\le(kh)^2\le8+27k$. The diagonal correction costs at most $k^2 n=kL\le6k$. Thus each count is at least $\tau n^2-24n$ since $k\le k^2 n$. This also works when the small sets are empty.

## 2. From paths to quadratic forms

In any free system put colour $c$ in the palette of $x$ if it has at least four neighbours there. Record $\{c,d\}$ for distinct colours when at least four $c$-neighbours of $x$ have $d$ in their palettes, or vice versa. Disjoint recorded pairs would give two arms $xyz$ and $xuv$ using all four colours. Choose $y,z,u,v$ successively avoiding the lists $(),(x),(y,z),(x,y,z)$ respectively. Looplessness prevents each immediate repetition. Reversing the first arm gives the forbidden path. Hence all recorded pairs fit in a star or triangle, as checked on the six possible pairs.

A raw type consists of a palette and one such family. Two types allow $c$ if both palettes contain it and, at each end, the family includes every pair of $c$ with a different colour in the opposite palette. Fix $x,c$. If the palette lacks $c$, there are at most three neighbours to exclude. For each of the three other colours $d$, if the corresponding pair is missing from the family, at most three $c$-neighbours have $d$ in their palettes. Thus each end has at most twelve exceptions. Use the same original assignment for every colour.

[Compression](RainbowP5/Compression.lean) checks the composite projection directly for every colour and every pair of the $16\cdot8=128$ raw codes. Empty palettes allow no edge. Permission implies permission on the two projected labels among 64 types. The generator's elimination order only specifies the data. Write $M_c$ for the resulting symmetric zero-one matrix, including diagonal permissions. If $g_c$ counts ordered edges, $C_c$ counts permitted ordered pairs and $E_c$ counts their symmetric difference, then
$$
g_c\le C_c+24n,\qquad E_c+g_c\le C_c+48n.
$$
Indeed at most $24n$ ordered edges fail permission, and each such edge adds two to $E_c+g_c-C_c$.

Give each vertex mass $k$. The resulting label masses $x$ sum to $L$ and $F_c=x^\top M_c x=k^2 C_c$. We will also use arbitrary nonnegative masses of total $L$. The formal measure version evaluates linear functionals on label functions. Point indicators recover the weights, and the exchange law allows repeated integration in either order.

## 3. Concentration by an integer certificate

Assume $F_c\ge9-e$ for all colours, with $0\le e\le10^{-6}$. For each $c$ relabel so it becomes 0. Let $p_c$ be its palette mass and $q_c$ the mass on the four core labels in this orientation. These are the three palettes $\{0,i\}$ with star centre 0 and the palette $\{1,2,3\}$ with triangle 123. Consider the tests at total mass $T=L$,
$$
D_c=264935T^2-10^6F_c,\quad P_c=514718T-10^6p_c,\quad Q_c=10^6q_c-948530T.
$$
The first two are nonpositive. Use $r\le2.828428$ for the first. For the second, $F_c\le p_c^2$ and $514718T<2999999$, while $(2.999999)^2<9-10^{-6}$.

Suppose all four $Q_c$ are also nonpositive. [The tables](RainbowP5/Tables.lean) supply nonnegative ordered multipliers. The generator combines the six permutations fixing 0 and symmetrizes the multiplier indices of the 802 certificate records. Lean takes the resulting integers as data. For a pair of labels, summing over the complementary pair gives a multiplier times $D_0$. For a triple, summing over the last label gives a nonnegative combination of $P_0,Q_0$. Each summation uses the corresponding label masses. Sum the six placements of the pair and four of the triple, then add the four colour orientations. Exchanging sums or integrals shows that the weighted sum of these signed scores is nonpositive.

But the combined integer score is positive on every ordered quadruple. [Sound](RainbowP5/Sound.lean) uses the 24-bit slot bounds to prevent truncation in natural subtraction. The computed total is the signed score plus $4(6\cdot20+4\cdot40)10^{12}$. For each $0\le c\le d<64$, [Sweep](RainbowP5/Sweep.lean) requires a strict excess over that offset for every $0\le a\le b\le c$. The generated proofs cover all 2,080 slices, or $\binom{67}{4}=766480$ sorted tuples. Checked symmetries of the pair and triple terms imply invariance under adjacent swaps, covering arbitrary orderings and ties. This check needs no calculation of a minimum over orbits.

The weighted sum is therefore at least $T^4>0$, a contradiction. Some $q_c>0.948530T$. The finite list proof uses the same homogeneous tests before scaling, giving an off-core fraction strictly below $0.051470$. In either formulation we may turn the labels so the off-core mass $s$ is at most $0.30$, since $0.051470L<0.30$.

## 4. Quantitative bounds near the core

Use exact rational decimals. In the chosen orientation write $A=p_0$, $R=L-A$ and let $a_i,b$ be the three small core masses and the fourth core mass. Put $w=R-b$. Among off-core labels with colour 0, let $h_i$ count mass with palette $\{0,i\}$. Assign each of these labels to one core neighbour it misses in colour 0 and write $v_j$ for the mass assigned to neighbour $j$. Put all remaining off-core mass containing 0 into $u_1$, with $u_2=u_3=0$. Thus $s=w+u+v$, where $u=\sum u_i$ and $v=\sum v_i$.

Let $m_i$ be the part of $w$ missing permission to the fourth core label in colour $i$. Put $z_i=a_i+h_i+u_i$ plus the mass of the singleton palette $\{i\}$. [Incidence](RainbowP5/Incidence.lean) checks on individual labels that $\sum m_i\ge w$, $a_i\le z_i\le a_i+s$ and $\sum z_i\le A+w$. Checking pairs and summing both orientations of each loss gives
$$
F_0+2\sum a_i v_i\le A^2,\qquad
F_i+2bm_i+2a_i u_i\le R^2+z_i^2+s^2.
$$
The outside square covers pairs outside the primary palette, with missing pairs at the fourth label charged separately. The small core label only needs neighbours in its own group or the indicated two palettes. The last square covers pairs with neither endpoint in the core.

Set $d=\max(A-3,0)$. From $A^2\ge9-e$ we get $3+d-e\le A\le3+d$. Then $0\le d\le r$ and $R^2\le(r-d)^2+7e$. With $t=s^2+8e\le0.091$ the secondary bounds imply
$$
9+2bm_i+2a_i u_i\le(r-d)^2+z_i^2+t.
$$
First $9-(r-d)^2\ge(1+0.65d)^2$ by $d\le r$ and $r\ge2.825$. Thus $z_i+t\ge1+0.65d$ by squaring, since for $y\ge1$ we have $(y-t)^2\le y^2-t$. Summing gives $0.95d\le w+3t$, hence $d\le0.61$. Now $9-(r-d)^2\ge(1+d)^2$, giving $z_i+t\ge1+d$ and $2d\le w+3t$, so $d\le0.29$.

Consequently $b\ge r-d-w\ge2.23$, $a_i\ge z_i-s\ge0.60$ and $0.90\le z_i\le1.49$, the upper bound by subtracting the two other lower bounds from the sum. The primary inequality gives $1.2v\le(6+d)d+e$, hence $19v\le100d+16e$. For $1+C\le z_i^2+t$ with $C\ge0$, use
$$
100C\le249(z_i-1)+132t.
$$
Above 1 this follows from $1+z_i\le2.49$. Below 1 use $1+z_i\ge1.90$ and $1.90(1-z_i)\le t$. Apply this with $C=(2r-d)d+2bm_i+2a_i u_i$ to obtain
$$
530d+446m_i+120u_i\le249(z_i-1)+132t.
$$
Summing gives $1341d+197w+120u\le396t$. Together with the bound on $v$ this implies $120s\le396t+102e$. Since $s^2\le0.30s$, we get $s\le2800e$, $d\le2700e$. Substitution in the bounds for $A,b,z_i$ gives $3-e\le A\le3+2700e$, $r-5500e\le b\le r+e$ and $1-3700e\le a_i\le1+7300e$.

## 5. Optimizers and the finite bounds

At $e=0$ all mass is on the core with $A=3$, $a_i=1$ and $b=r$. Conversely these masses give the primary contribution $3^2$ and the secondary contributions $1+r^2$, all 9. The four-atom measure realizes this value. Turns permute the forms and are bijective on labels since twelve iterations give the identity. Evaluating point indicators therefore gives the same equivalence for every coordinate of a nonnegative vector. Strict improvement in every colour is impossible since the rotated primary form is at most $A^2=9$.

For a free system some $k^2 C_c\le9$, so §2 gives $g_c\le\tau n^2+24n$. With §1 and reversal of ordered pairs this bounds the largest minimum edge count within $12n$ of $\tau n^2/2$. Since $0\le\tau\le1$, replacing $n^2$ by $n(n-1)$ costs at most another $n$ in either ordered bound. Thus $\varepsilon(n-1)\ge25$ gives both binomial bounds with error $\varepsilon$. Over the reals every positive tolerance eventually qualifies, and applying the bounds with half the desired tolerance yields the limit.

## 6. Editing to an exact rounded partition

Suppose $n>0$, the system is free, $D\ge0$ and every $g_c\ge\tau n^2-D$. Put $e=k^2(D+144n)$. Then $144k\le e$ and $k^2g_c+e\ge9+144k$. The loss $24k^2n\le144k$ in §2 leaves $k^2C_c\ge9-e$.

When $10^6e\le1$, apply §§3–4. Start the three small groups with their core vertices and put the rest in the fourth group. Move surplus vertices to fill deficits. Each small deficit costs at most $3700e$ in scaled mass. The fourth costs at most $3\cdot7300e+3k$ by the small upper bounds and rounding. Adding the off-core vertices gives a count $p$ of moves plus off-core vertices with $kp\le35800e+3k$.

Away from changed or off-core endpoints and the diagonal, permissions agree with the rounded figure. For each colour write $d'$ for ordered edit distance, $g$ for the original count and $f$ for the corresponding figure count. The second bound of §2 gives
$$
d'+g\le f+50n+4pn,
$$
allowing twice the number of affected pairs and $2n$ for the diagonal. Using $k^2f\le9+27k$, $k^2g\ge9-e$ and $kn\le6$ gives $k^2d'\le e+27k+300k+24(35800e+3k)\le900000e$.

If $10^6e>1$, choose any partition of the prescribed sizes. Then $k^2d'\le L^2\le36<36000000e$. In both cases cancel $k^2$ and halve to obtain at most $18000000(D+144n)$ unordered edits per colour for one common permutation and partition. Dividing by $n^2$ gives the stated asymptotic stability when $D=o(n^2)$.
