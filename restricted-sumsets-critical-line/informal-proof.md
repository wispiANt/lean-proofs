# Proof of the two bounds for restricted sumsets

Claude Opus 5.5, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon collaborated on the mathematical research, formalization, and verification.

The AI reviewers conducted one formal proof review and two literature reviews. No human review.

All sets are finite. We use natural logarithms unless a base is indicated. An arc of length $l$ in a prime field is $a+t[0,l)$ with integer indices and $t\ne0$. Its span is $l-1$ when both ends are occupied. An affine change of coordinates preserves all the counts below, with translations of the labels adjusted accordingly. The proof is deductive throughout. There is no search certificate or numerical experiment on which a conclusion depends.

## 1. Labels and translation loss

Put $X=A$, $Y=-B$, and let $D$ be any subset of the missing residues. Each pair $x-y=i\in D$ must have been forbidden. Thus at most $r$ such labels meet any one vertex on either side. Conversely one can delete exactly these pairs. Write $e_i=|E_i|$, where $E_i=X\cap(Y+i)$. The corresponding endpoints in $Y$ form $E_i-i$. In particular $\sum_D e_i\le r|X|$. The holes $H_i=X^c\cap(Y^c+i)$ number at most $e_i+h$ if $|X|+|Y|+h\ge |G|$, by inclusion-exclusion. This includes surplus with $h=0$. At total $p-h$ the loss is $d-h-1$ when $d$ counts **all** missing labels.

Write $\lambda_Z(s)=|(Z+s)\setminus Z|$. This is half the symmetric difference distance, so it is even, subadditive and unchanged on taking complements. Comparing $X-i$ and $X-j$ through $Y^c$ gives
$\lambda_X(i-j)\le e_i+e_j+h$, and likewise for $Y$. For $t,u\in D$ we also have

$$\sum_{i\in D\setminus\{t,u\}}\lambda_{E_i}(t-u)
 \le (2r-1)(e_t+e_u)+2rh.$$

Indeed take $x\in E_i$, $y=x-i$, with $x'=x+t-u\notin E_i$. If $x'\notin X$, either $x-u\notin Y$ and $x'$ is a hole of $t$, or $x\in E_u$. In the former case at most $r$ labels use this hole since it determines $x$. In the latter at most $r-1$ others use $x$. Otherwise $y+t-u\notin Y$. If $y+t\notin X$ it is a hole of $u$ determining $y$. Otherwise $y\in E_t-t$. The same two charges finish the count. Also

$$\sum_{a\in D\setminus\{i\}}(e_i-\lambda_{E_i}(i-a))\le(r-1)e_i.$$

Use evenness and count $x\in E_i$ with $x-i+a\in E_i$. Each $x-i$ already has neighbor $x$.

## 2. Coloring and a factor of the degree

Set aside the $q$ smallest multiplicities, or all labels if fewer. For each remaining $i$ choose an anchor $a_i$ there minimizing the last deficit. Put $v_i=i-a_i$ and $w_{ij}=\lambda_{E_i}(v_j)$. Then $qw_{ii}\ge(q-r+1)e_i$ and the off-diagonal column sum at $j$ is at most $(4r-2)e_j+2rh$. Here the removed anchors are essential.

If every off-diagonal column sum is strictly below $k b_j$, then every nonempty induced family has a row with sum below $k b_i$, by summing. Remove that row's index, recursively color the rest with $k$ colors, and reinsert it in a color to which its outgoing sum is below $b_i$. Every nonempty monochromatic subset therefore has such an index, by taking its earliest removal. With $b_i\le w_{ii}$, this rules out a signed zero sum with coefficients $\pm1$ on such a subset by subadditivity. Cancellation gives distinct subset sums. Each color has size at most $\lfloor\log_2|G|\rfloor$.

For $h<10000e_i$ take $q=100r$, $b_i=w_{ii}$ and $k=21000r$. For $0<e_i$ and $8rh\le e_i$ take $q=8r^2$ and $k=4r-1$, since $(4r-1)(1-1/(8r))>4r-2+1/4$. This is where charging only outgoing weights improves the coefficient.

Here is the stronger count used for Question 4.1. Assume $h=0$, retain only represented labels, and interchange sides to make $m=|X|\le |Y|$. Suppose there are at least $64rt+6r$ labels for some positive integer $t$. Reserve the smallest $2r$ in $P$ and let $b\in P$ maximize $e_b$. Use the next $4r$ as anchors. Color the remainder with $16r$ colors using weights $4w_{ij}$ and budgets $e_i$. Then $4w_{ii}\ge3e_i$. Put
$z=|P|e_b$ and $u_i=\sum_{a\in P}\lambda_{E_i}(a-b)$. Transport gives $\sum u_i\le4rz$, and $\sum e_i\le rm$. At most $8rt+32rt$ indices fail one of $8te_i\le m$, $8tu_i\le z$. One color thus has $t$ good indices $T$. In particular $8\sum_T e_i\le m$ and $8\sum_T u_i\le z$.

At least $r$ shifts $a-b$ have aggregate cost on these fibers at most $e_b/4$. Add one such shift to each subset sum on $T$. The resulting indexed sums are distinct. Otherwise cancel common terms and use the light row $i$ on the remaining support. Its diagonal costs at least $3e_i/4$, the other indices cost strictly less than $e_i/4$, and the two shifts cost at most $e_b/2\le e_i/2$. If the support is empty the shifts agree. All sums cost at most $2e_b+2\sum_T e_i\le m/2$ on $X$. At most $2m$ shifts can have so much overlap since all overlaps sum to $m^2$. Thus $r2^t\le2m$.

Taking $t=\lfloor\log_2\lfloor2m/r\rfloor\rfloor+1$ for $r\le m$ gives the bound $64rt+6r\le134r\log_2(2m/r)$. The integer bound still holds for $r>m$ with the integer logarithm of zero defined as zero, by the same packing contradiction. In prime order at most one further residue is absent before deletion. Indeed if $F$ consists of absent labels, $F+Y\subseteq X^c$, so Cauchy–Davenport gives $|F|\le1$ when $F$ is nonempty. Using $m\le p$ in the integer bound gives $134r\log_2(2p/r)+1$ for $r\le p$. This is at most $269r\ln p/\ln2$.

## 3. Attainment of logarithmic order

Adapt the construction of Duan, Ouyang and Wang. Let $k=\lfloor\log_9(p/r)\rfloor$, $q=3^k$, so $rq^2\le p$. Among representatives $0,\ldots,p-1$ take $Y$ with first nonzero ternary digit among the bottom $k$ positions equal to 1, and $X$ with that digit equal to 2, reading from the units place. Include multiples of $q$ in both. Retain in $Y$ only positions at most $p-rq$. Initially the total is $p+\lceil p/q\rceil$ and at most $rq-1$ sites were removed. Hence the total exceeds $p$.

Use labels $c+jq$ for $0\le j<r$ and $c\in\{0,1,3,\ldots,3^{k-1}\}$, meaning zero alone for $k=0$. No addition to a retained $y$ wraps. For each fixed $j$, $x=y+c+jq$ forces $c$ to be the place value of the first nonzero digit of both endpoints, or zero for multiples of $q$. A lower place would create a 1, a higher one would preserve a 1. Subtracting gives the reverse rule. Thus each block is a matching. The labels are distinct, and shrinking to any total from 2 to $p$ with both sides nonempty preserves the degree bounds. At equality this gives $r(k+1)>r\ln(2p/r)/\ln18$ since $2p/r<2\cdot9^{k+1}\le18^{k+1}$. For $p\ge r^2$ this exceeds $r\ln p/(2\ln18)$. This proves the first target.

## 4. Short progressions from small translation losses

We give details because the cutoff requires a statement with absolute constants. Write $z=\min(|H|,p-|H|)$. For $1\le w\le z/4$,

$$|\{s:\lambda_H(s)\le w\}|\le1+8w.$$

Indeed $a=\lfloor z/(2w)\rfloor\ge z/(4w)$. The $a$-fold sum of the displayed set has size at most $2z<p$ by the half-overlap count on the smaller side. Iterated Cauchy–Davenport now gives the claim. For zero loss only zero is possible when $0<|H|<p$, since every nonzero step generates the group. We recall the elementary reason for Cauchy–Davenport. If nonempty sets of sizes $a,b$ have $a+b>p$, every residue occurs by intersection. Otherwise if their sum is covered by $a+b-2$ residues $C$, the polynomial $\prod_{c\in C}(x+y-c)$ vanishes on their grid. Its coefficient of $x^{a-1}y^{b-1}$ must be zero by interpolation: sum the grid values divided by the products of differences from the other nodes in each coordinate. On monomials of this total degree or less this extracts exactly that coefficient by univariate interpolation. But the coefficient is a nonzero binomial modulo $p$.

**Two consequences.** Let $V$ have $v\ge2$ elements.

1. If $z\ge10^{25}v$ and each difference of $V$ costs at most $1.002(v-1)$ on $H$, there is a direction in which $H$ differs from an arc in at most $2000v$ sites and $V$ lies in an arc of span at most $1.003(v-1)$ with both endpoints in $V$.
2. Suppose $K\ge10^6$, $z\ge K^{10}$ and the differences cost at most $K$ on both $H$ and a second set $J$. There are a direction $t$ and a length $L$ with $0.999v\le L+1$, $1\le L\le100K$, such that $Lt$ costs at most $K$ on both sets and all $it$, $0\le i<L$, cost at most $1000K^2$ on both.

**Concentration.** Put $\phi(k)=v^{-1}\sum_{a\in V}\exp(2\pi ika/p)$. Orthogonality of roots of unity gives $\sum|\phi|^2=p/v$. For $W=(j+1)V$ the same identity applied to the distribution of a sum of $j+1$ independent uniform choices gives $\sum|\phi|^{2j+2}\ge p/|W|$ by Cauchy–Schwarz on its support. Thus if $|W|(v+p u^j)<pv$, some nonzero frequency has $|\phi|^2>u$. A translate of $W$ consists of shifts costing at most $(j+1)w$ when the difference bound is $w$.

In case 1 use $j=4\cdot10^{15}$, $w=2v$, $u=1-8/(2000^2\cdot1000)$. Then $|W|\le10^{17}v$ and $u^j\le10^{-18}$. In case 2 use $j=4K^8$, $w=K$, $u=1-8/((2000K)^2K^2)$. Here $4|W|\le K^{10}$ and $u^j\le K^{-10}$. Both power bounds follow from $u^{j/4}(1+(j/4)(1-u))\le1$ by Bernoulli's inequality. In both cases the preceding strict test holds.

In the dilated coordinates $1-|\phi|^2$ averages $1-\cos(2\pi d/p)$ over ordered pairs, where $d$ is their circular distance. The latter is at least $8(d/p)^2$ by the chord bound for sine. Some center therefore has more than $0.999v$ points within $p/2000$ in case 1. In case 2 fewer than $v/K^2$ points lie outside distance $p/(2000K)$, hence none since $v\le1+8K$. The resulting integer spans are at most $p/1000$ and $p/(1000K)$.

**Projection.** Subtract the first occupied site, divide the lifted coordinates by their gcd, and multiply the step by that gcd. This is valid since the gcd is positive and less than $p$. Write $S\subseteq[0,L]$ for the resulting set, with both endpoints present, and $R$ for its reduction modulo $L$. Only the endpoints coincide. The set $R-R$ generates this quotient. For $a=64$ or $128K$ respectively, put $T=a(R-R)$. Each of its sites lifts to a sum of $a$ differences in $[-aL,aL]$. Add $jL$ for $-a\le j\le a$. The lifts are all different modulo $p$ since $4aL<p$, hence
$$(2a+1)|T|\le 1+16aw,$$
using the actual difference bound $w$ (rounded down). If $T$ is proper, take a shortest path from zero to outside it using steps in $R-R$. The translates of $R$ at the even prefixes of lengths $0,2,\ldots,a-2$ lie in $T$ and are disjoint, since an intersection shortcuts two or more steps by one. In case 1 this would give $|T|\ge32|R|\ge32\cdot0.49v$, impossible. In case 2 even $|R|\ge1$ suffices. Thus $|T|=L$, giving $L\le10v$ or $L\le100K$. Correcting the chosen lift to $[0,L)$ takes at most $a$ further endpoint differences. This proves case 2 and in case 1 gives $L\ge0.998(v-1)$ and all shorter costs at most $130v$.

**Windows.** For a step $t$, count the sites of $H$ in the next $L$ positions starting at each point. Summing the one-step losses of its strict superlevel sets over integer thresholds $0,\ldots,L-1$ gives exactly $\lambda_H(Lt)$, since each window loses one site and gains one. If shorter costs are at most $W_0$, summing the number of misses at starts in $H$ gives at most $LW_0$, and similarly for the complement. Among thresholds from $\lfloor L/5\rfloor$ through $L-\lfloor L/5\rfloor-1$ some superlevel set $S'$ has
$$3L\lambda_{S'}(t)\le5\lambda_H(Lt),\qquad
|S'\setminus H|,\ |H\setminus S'|\le5W_0.$$
In case 1 it is nonempty and proper and the loss is below two. A single exit along the cycle means a single arc. This proves the approximation claim.

The loss of an arc under a shift of circular distance $d$ is the minimum of $d$, its length and its colength, by counting the ends. Changing a set changes its loss by at most its symmetric difference size. Thus the pairwise distances in $V$ are at most $2100v$ in this direction. Lift around one point and trim to occupied ends of span $D\le4200v$. The endpoint cost is at most $1.002(v-1)$, and division by $L$ with remainder bounds all shorter costs by $10^6v$. With window length $D$, the same averaging on $H$ and its complement gives a window with at most $(v-1)/2000$ misses and one with at most that many hits, since $z\ge10^{25}v$. Every intermediate integer level costs at least one exit. Hence $D\le1.002(v-1)+2(v-1)/2000$, as required.

## 5. A finite criterion for the exact upper bound

Put $K=10^{25}$ and $C=K^{62}$. Assume $h\ge Cr$, $h\ge25r^2$, $p>5^{Cr}$ and $x=|X|\le y=|Y|$, $x+y=p-h$. Interchanging sides negates the labels. We claim that if at most $h/10000$ labels have $10000e_i>h$, then at most $h+2r+1$ labels are missing.

Suppose otherwise and select $d=h+2r+2$ missing labels as $D$. A single row gives $d\le p-y+r$, so $x\ge r+2$. A common direction giving integer lifts of $X,-Y$ with sum of spans less than $p$ is impossible. In the sorted addition table the first row followed by the last column gives $x+y-1$ strictly increasing sums distinct modulo $p$. At most $2r$ entries can be forbidden along this path. This contradicts $p-d=x+y-2r-2$. In particular a gap of at least the span of $X$ in $Y$ suffices. If $x+y<Cr$, record for each multiplier the fifth of the residue interval occupied by each multiplied site of the two sets. Two of the $p$ records coincide. Their nonzero multiplier difference gives lifts of absolute value below $p/5$. Hence assume $x+y\ge Cr$.

**Small first set.** Suppose $Kx\le\min(d,y)$. Then $p-d=x+y-2r-2\ge Kx$ by the total size bound if $x\le2r+2$, and directly otherwise. For $a,b\in X$, the union of $a-D,b-D$ is inside $Y^c$ with at most $2r$ exceptions. Thus $\lambda_D(a-b)\le x-2$. Section 4 gives lifts of $X$ with ends $0,L$ and $L\le1.003(x-1)$. Every distance up to $\lceil L/2\rceil$ occurs by overlap of $X$ with its translate (or directly for $L=1$). Hence all shifts in $[-L,L]$ cost at most $2x$ on $D$. Averaging gives a $b\in D$ with fewer than $6x^2/d$ missing neighbors among those shifts. For every $0\le j\le L$, all but that many $a\in X$ give $b+a-j\in D$. This leaves more than $r$ choices since $d\ge Kx$ when $x\ge2r$, and $d>6x^2$ otherwise. Consequently $j-b\notin Y$, giving the required gap.

**Small label set.** Suppose $Kd\le x$. The low labels $F$ with $10000e_i\le h$ number at least $0.9999h$. Their differences cost at most $1.0002h$ on $Y$. Apply Section 4, case 1, and translate $X$ and the labels together to put $F$ in $[0,L]$ with occupied ends. Thus $0.9999h-1\le L\le1.004h$. For each $a\in X$ there are at most $q=\lfloor h/100\rfloor$ sites of $Y$ in $[a-L,a]$, since $L+1-|F|+r\le q$. The forward window from any $Y$ site likewise contains at most $q$ sites of $X$. Also $|X\cap Y|\le h/10000$ since $0\in F$.

There is a run of $L$ sites missing $X$. Otherwise choose a window of length $L$ with more than $2q$ sites of $Y$ by averaging ($y\ge p/3$). Its last $X$ and the next $X$ cover it by their backward windows, a contradiction. Rotate to place the first $X$ after such a run at $L$. In $J=[L,p)$ at most $E=\lfloor h/25\rfloor$ sites miss both sets, since globally at most $h+h/10000$ do and the initial run accounts for at least $L-q$.

Put $M=\lfloor h/10\rfloor>E+2q$. For $v\in Y\cap J$ there cannot be a least $w\in X$ with $w\ge v+M$. If $w-v\le L$, the two local bounds and omissions cannot cover $[v,w]$. Otherwise $[\max(v+M,w-L),w-M]$ has more than $E$ sites and no $X$. A $Y$ there gives the previous contradiction with $w$. Thus with $b=\max X$, all $Y$ in $J$ are above $b-M$, excluding $[L,2L]$ since $x\ge3h$. For $v\in Y$ below $L$, $[L,L+v]$ contains no $Y$ and at most $q$ sites of $X$, so $v\le q+E$. Lift these early sites by $p$. The sum of spans is at most $p-L+M+q+E<p$.

**Comparable sizes.** Otherwise put $k=\min(x,y,d)$. The preceding splits and $x+y,h\ge Cr$ give $k\ge K^{60}r$. Use $A=X$ and take $(B,H)=(-D,Y^c)$ if $d\le y$, $(-Y,D^c)$ otherwise. Write $a=|A|, b=|B|$. Then $k\le a,b\le Kk$, $|H|=a+b-2r-2$, $p-|H|\ge\max(a,b)$, and each row of $A+B$ has at most $r$ entries outside $H$. Call these entries bad.

Discard columns with more than $a/4$ bad entries, at most $4r$ columns, leaving $B'$. Then $|A+B'|\le 2|H|^3/(ab)\le K^4k$. Indeed for each sum fix a representation $x+z$ and vary $(u,v)\in A\times B$. At least half the choices have $x+v,u+v,u+z$ all in $H$, by excluding at most $2ar+ab/4$ choices. The triple recovers the sum by alternating addition, then the chosen representation and both variables.

Start with $U,V=A,B'$ ordered by size $u\le v$. Replace them by $U\cap(V+t),U\cup(V+t)$, translating the allowed set by $t$. The new table injects into the old translated table preserving sums, by swapping coordinates when the second lies outside $V+t$. Hence total size is preserved, the bad count stays at most $ar$ and sumset size at most $K^4k$.

While $u\ge k/K^2$ one can choose overlap $w_t=|U\cap(V+t)|$ with $k/K^{25}\le w_t<u$. Indeed
$$\sum_t w_t(u-w_t)=\sum_{i,j\in U}\lambda_V(i-j)\ge u^3/200.$$
This counts pairs with just the first site in the translate. Section 4 bounds the number of shifts costing at most $u/100$ by $1+8u/100$ since $v,p-v\ge u$ (the initial total is below $p$). Also
$$|U-V|\le |U+V|^3/(uv)\le K^{16}k.$$
The bound on $|Z+P+U|$ below is [Petridis’s Proposition 2.1](https://arxiv.org/pdf/1101.3507v3#page=5) in additive notation. To see it, minimize $\rho=|Z+U|/|Z|$ over nonempty $Z\subseteq V$. For any finite $P$, $|Z+P+U|\le\rho|Z+P|$. Add translates $Z+y$ one at a time. If the overlap with previous translates is $Z'+y$, the new contribution after adding $U$ is at most $|Z+U|-|Z'+U|\le\rho(|Z|-|Z'|)$. Taking $P=U$ gives $|U+U|\le |U+V|^2/v$. Fixing one representation $i-j$ of each difference, the pairs $(i+s,j+s)$ for $s\in U$ recover the difference and $s$, proving the bound. Thus overlaps below $k/K^{25}$ contribute at most $2K^{-8}k^3$, proving the choice.

Strict descent ends at $k/K^{25}\le u<k/K^2$. Remove rows with more than $u/10000$ bad entries. At least $f\ge0.9999u$ rows remain since $ar\le K^{-59}k^2$. Any two remaining translates of $V$ have at least $v-0.0002u$ corresponding sites both in the translated allowed set. Hence their difference costs at most $u+4r+0.0002u\le1.002(f-1)$ on $H$. Section 4 applies since both sides of $H$ have size at least $k$. It gives an arc differing from $H$ in at most $2000f<k/10^6$ sites.

Let $J$ be its complementary arc of length $l\ge p/4$ (use $p-|H|\ge\max(a,b)$). Each $J-i$ for $i\in A$ meets $B$ in at most $2k/10^6$ sites. Their union meets $B$ in at most $16k/10^6$, since partitioning starts into at most four blocks of length $l$ leaves the two extreme arcs covering each block's family. Its size is at most $p-b+16k/10^6$, strictly below both $p$ and $a+2(l-1)$ by the arc approximation. Cut at an uncovered point. An internal distance of at least $l$ between consecutive starts would give at least $a+2(l-1)$ sites by counting the two components. Thus the union is one interval and its size minus $l-1$ bounds the length covering $A$ by $a+0.001k$. The same argument covers columns having at most $k/10^6$ bad entries by length $b+0.001k$, with at most $0.0001k$ exceptions by the total bad count.

For $B=-Y$ every column qualifies and the sum of spans is below $p$. For $B=-D$ consider the sum of the two covering arcs. Trim $\lfloor k/4\rfloor$ sites at each end of this sum interval. Each remaining site has at least $\lfloor k/4\rfloor$ representations before removing holes, by intersecting the first interval with a reflected translate of the second. At most $0.0021k$ representations are lost. More than $r$ remain, excluding that site from $Y$ by the column degree at a putative $Y$ site. The remaining interval has length at least the span of $X$, again impossible. This finishes the criterion.


## 6. From the logarithmic cutoff to the criterion

Fix $r\ge1$ and put $g=\lfloor\log_2 p\rfloor$. Take $p$ large enough that $g\ge10^{1550}(r+1)^2$, $p>5^{Cr}$ and the medium count below holds. This is independent of $h$. Put $B_r=10^{12}(r+1)^2$. Assume
$$h\ge B_r+8r^2+8200+
\begin{cases}
\log_2 p+\tfrac12\log_2\lceil\log_2 p\rceil & r=1,\\
(4r-1)\log_2 p & r\ge2.
\end{cases}$$
Then $h\ge g$. Suppose again that $d=h+2r+2$ labels can be selected. For $h\ge10^{10}(r+1)g$ the first coloring in Section 2 bounds the exceptional count by $100r+21000rg\le h/10000$, impossible by Section 5. Assume henceforth the opposite inequality.

**Medium multiplicities.** There are at most $g/100000$ labels with $h<10000e_i$ and $e_i\le g^{20}$ for sufficiently large $p$. Apply the same coloring to just these labels. In a class of size $b\le g$ take the $\lfloor b/(40008r+1)\rfloor$ smallest multiplicities. Their sum is at most $x/40008$ by comparison with the class total $\le rx$. The corresponding shifts cost at most $10002e_i$ on $X$ since anchors have no larger multiplicity. All subset sums are distinct and cost at most both $x/4$ and $10002g^{21}$. Section 4 bounds their number by $1+80016g^{21}$. Thus the total including anchors is at most
$$100r+21000r(40008r+1)(1+\log_2(1+80016g^{21}))=o(g),$$
using $\ln g/g\to0$.

**Very high multiplicities.** If at least $B_r$ labels have $e_i\le8rh$, use these as $V$. We claim that the number $N$ with $e_i>g^{20}$ is at most $(h+g)/100000$. If any exists then $p-x\ge x>g^{20}$. Use Section 4, case 2, on $X,Y$ with $K'=10^6+17(r+1)h\le g^2$, valid by Section 1. It gives $L\ge10^{11}(r+1)^2$. Smooth both sets by the window argument, obtaining $S,T$ with each one-sided change at most $5W$, $W=1000(K')^2$, and each one-step loss at most $5K'/(3L)$.

For a very high label $i$, $S\cap(T+i)$ has size at least $e_i-10W$ and is proper since $x+5W<p$. Retain in each smoothed set only sites whose next $m=20W+2$ steps also lie in it. This operation commutes with intersection and translation. It removes at least the smaller of $m$ and the size of a proper intersection, by trimming the ends of its runs. Thus at least $10W+1$ original pairs have an endpoint outside the retained sets. Indeed either the new intersection is empty, or its size is at most $e_i+10W-m$. On the first side at most $5W+m\lambda_S(t)$ original sites were discarded, by counting the last $m$ sites of each run, and similarly on the other. The degree bound gives
$$N\le2r(1+\lambda_S(t)+\lambda_T(t))\le2r(1+10K'/(3L))\le(h+g)/100000.$$
Here $g^{20}>20W+2$ and the final estimate follows by substituting the bounds on $L,g$. Together with the medium estimate this would give at most $h/10000$ exceptions, contradicting Section 5.

Hence fewer than $B_r$ labels have $e_i\le8rh$. For $r\ge2$ the second coloring of Section 2 gives $d\le B_r+8r^2+(4r-1)g$, contradicting the cutoff.

**Matching.** For $r=1$ we have $d=h+4$. At least half of $D$, and at least 2048 labels, have $e_i>8h$, so $d\le e_i\le p-d$ using $e_i\le x\le p/2$. Call these high. Take two disjoint sets of labels of equal size $n>0$ and equal sum. Pair them arbitrarily and form the $n$ first-minus-second differences. They sum to zero. Each difference costs the full fiber size on both its endpoint fibers by the diagonal deficit bound. On each such fiber the other differences together cost at least that much again by subadditivity. Summing the transport bound including the two endpoints gives at most twice the sum of all endpoint sizes plus $2nh$. This extends the strict-surplus transport argument cited in the README to a positive gap. Thus on all external fibers together at most $2nh$ remains.

Use $n$ cyclic pairings so that every cross pair occurs once. Each external high fiber costs at least $n^3/128$ across these pairings. Indeed for each first endpoint the $n$ shifts are distinct and nonzero. For $n\ge32$ at most $1+n/4$ cost at most $\lfloor n/32\rfloor$ by Section 4. For smaller $n$ every cost is positive. Consequently if $H$ high labels are external, $nH\le256h$.

Reserve 2048 high labels and maximize $n$ outside the reserve, allowing the empty relation. Then $n\le h/8\le d/8$, so at least $d/4$ high labels are external, giving $n\le1024$. Removing the reserve and the relation deletes at most 4096 sites. Among the remaining $s$ sites all equal-cardinality subset sums on any one layer are distinct. After cancellation a collision would give another disjoint relation to append to the maximal one.

Put $a=\lfloor s/2\rfloor$. Then $2^a\le\binom{2a}{a}\le p$ and for $a\ge1$, $16^a\le4a\binom{2a}{a}^2$. Both lower estimates follow by induction from the successive ratio $2(2a+1)/(a+1)$, using $(2a+1)^2\ge4a(a+1)$. Thus $a\le g$ and $16^a\le4gp^2$. Rounding the binary logarithms up by at most one gives $2s\le2g+\lfloor\log_2 g\rfloor+7$, also true for $a=0$. Hence $2d\le2g+\lfloor\log_2 g\rfloor+8199$, contradicting the matching cutoff. This proves the upper bound $2r$ on the signed loss.

## 7. The endpoints and attainment

Let $n=p-h\ge2$. Take initial intervals starting at zero of lengths $\min(r+1,\lfloor n/2\rfloor)$ and the remainder. No sums wrap. For $n\le2r$ delete all pairs, attaining the trivial maximum $n-1$. For $n=2r+1$ the lengths are $r,r+1$. Retain just the pairs with sum $r$, one in each row, leaving column deletion degrees at most $r$. Every admissible example at that total has a side of size at least $r+1$, forcing a surviving pair. Thus the maximum is $2r-1$.

For $n\ge2r+2$ delete pairs giving the first or last $r$ sum values. Each row and column spans at least $r+1$ consecutive values inside $[0,n-2]$. If it meets both ends it contains the entire middle, of length $n-1-2r$, and the longer side has length $n-r-1$, so at most $r$ entries are deleted. If it meets just one end the same bound is immediate. Every middle value occurs. This attains $2r$ and completes the second target.

Finally Section 3 yields loss at least $r(\lfloor\log_9(p/r)\rfloor+1)-h-1$, logarithmic for $h\le c\ln p$ with fixed $c<r/\ln9$. To bound the original missing count directly, labels with $10000e_i>h$ are controlled by Section 2. For the rest, if none is represented there are at most $h+1$ by Cauchy–Davenport. Otherwise fix a represented low label $f=x-y$. For each ordered pair $i,j$ of low labels consider $x-i,y+j$ and $z=x-i+j$. At most $2r$ times the low count have $x-i\in Y$ or $y+j\in X$. For the remaining pairs, if $z\in X$ and $z\in Y+f$ it belongs to $E_f$ and either index determines the other given $z$. If $z\notin X$ it is a hole of $j$. Otherwise $z-f\notin Y$ and $y+j$ is a hole of $i$. In each hole case the hole and label recover both indices. Dividing by the low count bounds it by $2r+3h/10000+2h$. Below the cutoff we have $h=O_r(\log p)$, so the low-label bound and Section 2 give $L_r(p,h)=O_r(\log p)$. At or above the cutoff the exact formula gives $L_r(p,h)\le2r$. Thus the logarithmic upper bound holds uniformly in $h$. These bounds leave the intervening window open.
