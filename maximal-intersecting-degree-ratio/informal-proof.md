# The ratio of maximum to minimum degree in maximal intersecting families

**Setting.** We work with $2\le r$ and $2r\le n$. Sublinearity implies the latter eventually, and ranks below two admit no such family for $n\ge2$. We use the definitions of [1, preprint p. 2]. Call a family $\mathcal F$ of $r$-subsets of $[n]$ *admissible* if any two members meet, every $r$-set outside $\mathcal F$ is disjoint from some member, and every point lies on a member. Write $d(x)$ for the number of members through $x$, and let $\Delta$ and $\delta$ be the largest and smallest of these degrees. Then
$$M(n,r)=\max\Delta(\mathcal F)/\delta(\mathcal F)\ \text{ over admissible }\mathcal F,\qquad E(n,r)=M(n,r)-(n-r+1).$$

**Conjecture 2.3** of Z. L. Nagy, L. Özkahya, B. Patkós and M. Vizer [1]: *If $r=o(n)$ holds, then the order of magnitude of $M(n,r)$ is $\Theta(n)$.*

**Theorem.**

- **(A) Construction.** For $r\ge4$ and $n\ge\binom{r+1}2-2$ there is an admissible family with a point of degree $3$ and a point of degree $3(n-r+1)+(r-3)!\,(r-2)^3$.
- **(B) Disproof.** Conjecture 2.3 is false. For $r=\lfloor\sqrt n\rfloor$, which is $o(n)$, $M(n,r)/n\to\infty$.
- **(C) Fixed rank.** For each fixed $r\ge2$, $M(n,r)=\Theta(n)$.
- **(D) Upper bound of [1].** $M(n,r)\le n-r+1+r^r$ for $r\ge2$ and $n\ge2r$.
- **(E) Size of the excess.** For $r\ge4$ and $n\ge8r$, $E(n,r)>0$ and, with $L=r\log\min(r,n/r)$, $L-4r\le\log E(n,r)\le L+r$.
- **(F) Eventual exact linearity.** For each $r\ge4$ there is a positive rational $C_r$ with $M(n,r)=n-r+1+C_r$ for every $n\ge2r^{r+1}$.

So the conjecture fails when $r$ grows suitably with $n$, and its conclusion holds for constant $r\ge2$. The value of $C_r$ is not determined. Section 8 compares the proofs of (B) and (C) with deductions from earlier work and distinguishes estimates for $M$ from those for $E$.

Each section names the Lean declarations that prove it, all in the namespace `DegreeRatio`. The final statements are in `Solution.lean`.

## 1. Families given by a monotone property

`DegreeRatio/Basic.lean`: `layer_admissible`, `star_admissible`, `Admissible.minDegree_pos`, `ratio_transport`, `div_le_M`. `DegreeRatio/Upper.lean`: `isGreatest_M_aux`.

Let $P$ be a property of subsets of a finite set $V$ with $|V|\ge2r$. Call $S$ *winning* if $P(S)$ holds. Suppose

1. every superset of a winning set wins,
2. any two winning $r$-sets meet,
3. every losing $r$-set is disjoint from a winning set of size at most $r$,
4. every point lies in a winning set of size at most $r$.

Then the winning $r$-sets form an admissible family. For maximality, take a losing $r$-set $G$ and a winning $T$ disjoint from it with $|T|\le r$. The complement of $G$ has at least $r$ points, so $T$ extends inside it to an $r$-set, which wins and misses $G$. For support, extend the set in 4 to size $r$.

*Example.* All $r$-sets through a fixed point $v$ are admissible for $r\ge2$, $n\ge2r$. A losing set misses $\{v\}$, and any $x$ lies in $\{v,x\}$.

*$M$ is a maximum.* There are finitely many families on $[n]$, and the example shows that at least one is admissible. Full support gives $\delta\ge1$ for $n\ge1$, so no ratio divides by zero. Degrees are unchanged under relabelling, so an admissible family on any $n$-point set can be used to bound $M(n,r)$ from below. In particular $d(y)/d(x)\le M(n,r)$ for any points $x,y$ of such a family.

## 2. The upper bound

`DegreeRatio/Upper.lean`: `card_minCovers_above`, `card_minCovers`, `Admissible.card_le`, `Admissible.ratio_le`, `M_le_aux`, `M_le_choose`.

This is the counting argument of [1, proof of Theorem 1.1(i)]. Fix an admissible $\mathcal F$. A *cover* is a set meeting every member. An $r$-set belongs to $\mathcal F$ exactly when it is a cover, by the two defining properties.

*There are at most $r^r$ inclusion-minimal covers of size at most $r$.* More generally at most $r^k$ of them contain a given set $Q$ of size $r-k$. For $k=0$ only $Q$ is possible. For $k\ge1$, if $Q$ is a cover then minimality again leaves only $Q$. Otherwise some member $S$ misses $Q$. Every cover containing $Q$ contains $Q\cup\{x\}$ for one of the $r$ points $x\in S$, and induction applies to each.

*For every point $y$, $|\mathcal F|\le(n-r+1)\,d(y)+r^r$.* At most $r^r$ members are minimal covers. Any other member $S$ has a point $x$ with $S\setminus\{x\}$ still a cover. Map $S$ to itself if $y\in S$, and to $(S\setminus\{x\})\cup\{y\}$ otherwise. The image is an $r$-set and a cover, so it is a member through $y$. All sets with the same image $G$ contain $G\setminus\{y\}$, and there are only $n-r+1$ sets of size $r$ that do.

Take $y$ of minimum degree and use $\Delta\le|\mathcal F|$. Then
$$\Delta/\delta\le n-r+1+r^r/\delta\le n-r+1+r^r ,$$
which is (D). Also $\Delta/\delta\le|\mathcal F|\le\binom nr$, so $M(n,r)\le\binom nr$.

## 3. Self-dual systems

`DegreeRatio/System.lean`: `Sys`, `Good`, `Sys.raise`, `degree_raise`, `good_factorial`, `Sys.maj`, `degree_maj`, `Good.maj`, `Good.raise_many`.

A *system of rank $m$* on a finite set $U$ is a monotone property $A$ such that exactly one of $S$ and $U\setminus S$ wins for every $S$, every winning set has size at least $m$, and every winning set contains a winning set of size $m$. We record the size $N$ of $U$ and the number $D$ of winning $m$-sets through a marked point $z$. One point, winning when it is present, gives rank $1$ with $N=D=1$.

*Adding a block.* Given rank $m$, adjoin a new block $X$ of size $m+1$. A set wins if it contains $X$, or if it meets $X$ and its old part wins. This is self-dual. If the block is full on one side it is empty on the other, and if it is split the old system decides. The minimal size becomes $m+1$. A winning $(m+1)$-set through the old point $z$ cannot contain all of $X$, so it is a winning $m$-set through $z$ with one point of $X$. The new parameters are $N+m+1$ and $D(m+1)$.

Starting from one point and adding blocks of sizes $2,\dots,m$ gives $N=\binom{m+1}2$ and $D=m!$. This is the family of Erdős and Lovász, see [2, Example 6].

*Majority.* Take $2c+1$ disjoint copies of a system of rank $m$ and let a set win if it wins at least $c+1$ copies. Complementation exchanges won and lost copies, so this is self-dual. Its rank is $(c+1)m$ and its ground set has $(2c+1)N$ points. Choosing one winning $m$-set through the copy of $z$ in each of the first $c+1$ copies gives at least $D^{c+1}$ winning sets of minimal size through $z$ in the first copy. Majumder's composition theorem [3, Theorem 2.11] contains this step as a special case. The Lean proof argues directly.

*Several blocks.* Adding $b$ blocks one after another to a system with parameters $(m,N,D)$ gives rank $m+b$, at most $N+b(m+b)$ points, and at least $D(m+1)^b$ minimal winning sets through $z$.

## 4. The three-group construction

`DegreeRatio/Groups.lean`: `win_dual`, `win_small`, `win_admissible`, `degree_remainder`, `degree_marked`, `Good.family`.

Let $A$ be a system of rank $m\ge1$ on $U$ with parameters $N$, $D$ and marked point $z$. Put $r=m+3$ and $s=m+1=r-2$. Add three groups of size $s$ and a nonempty remainder $R$, all disjoint, so that the ground set has $n\ge2r$ points. This is possible when $n\ge N+3s+1$. For a set $S$ let

- $A$ mean that $S\cap U$ wins, and $Z$ that $z\in S$,
- $B$ mean that $S$ contains a whole group,
- $C$ mean that $S$ meets every group.

Let $S$ win if $(A\wedge C)\vee(B\wedge Z)\vee(B\wedge C)$.

*Self-duality.* Passing to the complement negates $A$ and $Z$, turns $B$ into $\neg C$ and $C$ into $\neg B$. A check of the truth table shows that exactly one of $S$ and its complement wins.

*Small winning sets.* Every winning set contains a winning set of one of these forms: a winning $m$-set of $A$ with one point of each group (size $r$), a whole group with $z$ (size $r-1$), or a whole group with one point of each other group (size $r$).

*Admissibility.* Use the criterion of Section 1. If two winning sets were disjoint, the complement of the first would contain the second and so would win, against self-duality. If $S$ loses then its complement wins and contains a winning set of size at most $r$. Any point can be added to a group with $z$, which gives a winning set of size at most $r$.

*A point $y\in R$ has degree exactly $3$.* Let $S$ be a winning $r$-set with $y\in S$. If $A\wedge C$ holds then $|S|\ge m+3+1$. If $B\wedge C$ holds then $|S|\ge s+2+1$. Both exceed $r$. So $B\wedge Z$ holds and $S$ consists of $y$, $z$ and one group. The three choices are different and all win.

*The point $z$ has degree $3(n-r+1)+Ds^3$.* The $r$-sets containing $z$ and a given group are the $n-r+1$ one-point extensions of a set of size $r-1$. No $r$-set contains $z$ and two groups, since $2s+1>r$. This gives $3(n-r+1)$ winning sets. A winning $r$-set through $z$ with no whole group satisfies $A\wedge C$. By size it is one of the $D$ winning $m$-sets of $A$ through $z$ with exactly one point of each group. There are $Ds^3$ of these, and none contains a whole group because $s\ge2$.

Comparing the two points gives
$$E(n,r)\ \ge\ D\,(r-2)^3/3. \tag{1}$$

## 5. The disproof and the case of fixed rank

`DegreeRatio/Disproof.lean`: `construction_aux`, `Good.excess`, `excess_el`, `sqrt_isLittleO`, `sqrt_lower`, `superlinear_sqrt_aux`, `not_conjecture23_aux`, `star_lower`, `fixed_rank_theta_aux`.

*(A).* Use the Erdős–Lovász system of rank $m=r-3$, with $N=\binom{m+1}2$ and $D=m!$. The space needed is $\binom{m+1}2+3(m+1)+1=\binom{r+1}2-2$, and this is at least $2r$ for $r\ge4$.

*(B).* Let $n\ge16$ and $r=\lfloor\sqrt n\rfloor=m+3\ge4$. Then $\binom{r+1}2-2\le r^2\le n$, so (1) applies. Using only $m!\ge1$ it gives $M(n,r)\ge(m+1)^3/3$. Also $n\le(r+1)^2=(m+4)^2\le\frac{19}3(m+1)^2$ for $m\ge1$. Hence
$$\frac{M(n,\lfloor\sqrt n\rfloor)}n\ \ge\ \frac{m+1}{19}=\frac{\lfloor\sqrt n\rfloor-2}{19}\ \longrightarrow\ \infty .$$
Since $\lfloor\sqrt n\rfloor=o(n)$ and $2\le\lfloor\sqrt n\rfloor\le n/2$ for $n\ge4$, this function $r(n)$ satisfies the hypotheses of the conjecture and violates its conclusion.

*(C).* Let $r\ge2$ be fixed and $n\ge2r$. By (D), $M(n,r)\le(1+r^r)\,n$. For the lower bound take all $r$-sets through a point $v$. Counting incidences, $r|\mathcal F|\ge|\mathcal F|+(n-1)\delta$. Since $\Delta\ge|\mathcal F|$ this gives $M(n,r)\ge(n-1)/(r-1)\ge n/(2r)$.

## 6. The size of the excess

`DegreeRatio/Growth.lean`: `exists_seed`, `log_seed`, `excess_lower`, `excess_upper`, `excess_log_aux`.

Let $r=m+3\ge4$, $n\ge8r$ and $t=\min(r,n/r)$.

*Lower bound.* Put $k=\min(m,\lfloor n/(4r)\rfloor)\ge1$ and write $m=ak+b$ with $0\le b<k$, so $a\ge1$. Take the Erdős–Lovász system of rank $k$, then the majority of $2a-1$ copies, then add $b$ blocks. The result has rank $m$, at most $m(k+1)+bm\le2mk\le n/2$ points, and
$$D\ \ge\ (k!)^a\,k^b .$$
The three groups and one more point need $3(m+1)+1\le n/2$ further points, so the construction fits. From $k^k/k!\le e^k$ we get $\log k!\ge k\log k-k$ and hence $\log D\ge m\log k-m$.

Next, $k\ge t/8$. This is clear if $k=m$, as $m\ge r/8$. Otherwise $n/(4r)\ge2$ and rounding down loses at most half. Also $m+1\ge t/2$. By (1), $E(n,r)>0$ and
$$\log E\ \ge\ m\log\tfrac t8-m+3\log\tfrac t2-\log3\ =\ r\log t-3(m+1)\log2-m-\log3\ \ge\ r\log t-4r ,$$
using $\log2<0.7$ and $\log3<1.2$.

*Upper bound.* If $r\le n/r$, then (D) gives $E\le r^r$ and $\log E\le r\log t$. If $n/r\le r$, then $E\le M\le\binom nr\le n^r/r!$, and $\log r!\ge r\log r-r$ gives $\log E\le r\log(n/r)+r$.

The lower bound on $\log E$ is positive only for $t>e^4$. For smaller $t$ the statement $E>0$ carries the information.

## 7. Eventual exact linearity

`DegreeRatio/Exact.lean`: `Cand`, `Cand.admissible`, `Cand.degree_out`, `Cand.degree_in`, `Admissible.mem_iff`, `Admissible.minCovers_inter`, `no_small_cover`, `pat_cand`, `card_cores`, `degree_inside_le`, `Cand.degree_ge`, `Cand.optimum`, `exists_cand`, `excess_le`, `eventually_exact_aux`.

Fix $r\ge4$ and let $n\ge2r^{r+1}$. Then $n-r+1\ge r^r$ and $n\ge r^2\ge\binom{r+1}2-2$, so (1) gives $E(n,r)\ge(r-3)!\,(r-2)^3/3\ge8/3>1$. Let $\mathcal F$ attain $M(n,r)$.

*The support.* Let $\mathcal H$ be the set of minimal covers of size at most $r$ and $X$ their union. By Section 2, $|\mathcal H|\le r^r$ and $|X|\le r^{r+1}$. An $r$-set is in $\mathcal F$ exactly when it contains a member of $\mathcal H$. Two members $S,T$ of $\mathcal H$ meet. Otherwise $T$ extends to an $r$-set disjoint from $S$. This set is a cover, so it lies in $\mathcal F$, but $S$ meets every member of $\mathcal F$.

*No cover has size at most $r-2$.* If $T$ were one, then for every point $x$ the set $T\cup\{x\}$ extends to a cover $K$ of size $r-1$. All $n-r+1$ one-point extensions of $K$ are members through $x$. So $\delta\ge n-r+1\ge r^r$, and Section 2 gives $M\le n-r+1+1$, against $E>1$.

*The pattern on $X$.* Call $Y\subseteq X$ winning if it contains a member of $\mathcal H$. Winning sets have size at least $r-1$ and any two meet. A losing set of size at most $r$ is not a cover, so it misses some member of $\mathcal F$ and hence a member of $\mathcal H$ inside it. As $n>|X|$ there is a point $y\notin X$. It lies on a member of $\mathcal F$, which contains a member of $\mathcal H$ not containing $y$, of size $r-1$. Let $h\ge1$ be the number of winning $(r-1)$-sets, called *cores*. Each is a minimal cover, so $h\le r^r$.

*Degrees.* An edge is an $r$-set whose trace on $X$ wins. The trace has size $r$ or $r-1$. For $x\in X$ let $h_x$ be the number of cores through $x$ and $a_x$ the number of winning $r$-subsets of $X$ through $x$. Then
$$d(y)=h\quad(y\notin X),\qquad d(x)=a_x+h_x\,(n-|X|)\quad(x\in X).$$

*The minimum degree is $h$.* If $h_x\ge1$ then $d(x)\ge n-|X|\ge r^r\ge h$. If $h_x=0$, adding $x$ to each core gives $h$ different winning $r$-sets through $x$.

*A bound for $a_x$.* We have $a_x\le h_x(|X|-r+1)+r^r$. A winning $r$-set $S\ni x$ containing a core through $x$ is one of its $|X|-r+1$ extensions in $X$. Otherwise let $T\subseteq S$ be in $\mathcal H$. If $x\in T$ then $|T|=r$, because $T$ is not a core. If $x\notin T$ then $|T|=r-1$. In both cases $S=T\cup\{x\}$, so $T$ determines $S$.

*The maximum degree is at a point common to all cores.* The ratio exceeds $n-r+1>1$, so a point of maximum degree is some $p\in X$. If $h_p\le h-1$, then
$$d(p)\le(h-1)(n-r+1)+r^r\le h\,(n-r+1),$$
and the ratio would be at most $n-r+1$, against $E>1$. So $h_p=h$ and
$$M(n,r)=\frac{a_p}h+n-|X| . \tag{2}$$

*Moving the pattern.* Let $n'\ge2r^{r+1}$ be any other value. Put the same pattern on $X$ together with $n'-|X|$ new points. The criterion of Section 1 still holds. For support, add any point to a core. The degree formulas give a family with ratio at least $a_p/h+n'-|X|$. So $E(n',r)\ge E(n,r)$, and by symmetry equality holds. The common value $C_r$ is rational, since $M(n,r)$ is a quotient of two degrees, and it is positive.

This argument does not evaluate $C_r$. No numerical value of $C_r$ is claimed.

## 8. Earlier work

The alternative arguments below are deductions from earlier work. Sections 5 and 6 give the formal proofs.

The question, the definitions, Conjecture 2.3 and the upper bound (D) are due to Nagy, Özkahya, Patkós and Vizer [1]. The article states the bound as $M(n,r)\le n+r^r$. Its proof gives the form used here. The conjecture is the same in the article (p. 209) and in the authors' manuscript of March 2013.

**Fixed rank (C).** Section 5 counts incidences in a star to obtain $M(n,r)\ge(n-1)/(r-1)$ for every $r\ge2$ and $n\ge2r$. The upper bound (D) then gives linear order for fixed rank.

**Alternative argument (not formalized)** for (C). Theorem 1.1(ii) of [1] gives a linear lower bound for $r\ge3$ with $r=o(n)$ in the common range $n>2r+2$, since $\binom{2r-3}{r-2}\ge3$. At rank two the star has ratio $n-1$. Combining these lower bounds with (D) gives (C).

**Disproof (B).** At $r=\lfloor\sqrt n\rfloor$ and $n\ge16$, Section 5 uses the two degrees in (A) to get $M(n,r)\ge(r-2)^3/3$, hence $M(n,r)/n\ge(r-2)/19$.

The disproof (B) already follows from earlier work. None of the papers below states this consequence. The deductions are ours.

**Alternative argument (not formalized)** for (B) from the authors’ example. On p. 210 of the article they give an example with exponential ratio at $n=2r$. It extends to every $n\ge2r$, $r\ge2$. Let $|K|=r-1$ and $K\subset U$ with $|U|=2r-1$. Take all $r$-subsets of $U$ that meet $K$, together with $K\cup\{y\}$ for each $y\notin U$. Two subsets of $U$ of size $r$ meet, and $K\cup\{y\}$ meets every member. The only omitted $r$-subset of $U$ is $U\setminus K$, which misses each $K\cup\{y\}$. An omitted $r$-set $G$ with a point outside $U$ misses a point $c\in K$, and $|U\setminus G|\ge r$, so there is an $r$-set in $U\setminus G$ through $c$. Each $y\notin U$ has degree $1$, and each point of $K$ has degree $\binom{2r-2}{r-1}+n-2r+1$. So $M(n,r)/n\to\infty$ whenever $n=o(4^r/\sqrt r)$ and $r\to\infty$. After relabelling, this extension is an instance of Barber's extension lemma for maximal left-compressed intersecting families [4, Lemma 8].

**Alternative argument (not formalized)** for (B) by composition. Majumder [3, Theorem 2.11(a)] describes the minimum transversals of a composition of intersecting families. Applied to projective planes and to Erdős–Lovász families, it gives $M(n,r)/n\to\infty$ for $r\to\infty$, $r=o(n)$ and $n\le2^{cr}$ with a suitable constant $c>0$. With the upper bound of [1] and the layer bound it gives $\log M(n,r)\sim r\log\min(r,n/r)$ for $r=o(n)$ and $n\le2^{o(r)}$.

Both routes apply to $r=\lfloor\sqrt n\rfloor$. The asymptotic formula above concerns $\log M$. Section 6 proves (E) for the excess $E=M-(n-r+1)$ throughout $r\ge4$, $n\ge8r$. It proves positivity and bounds the error in $\log E$ between $-4r$ and $r$ using a constructed family and two upper bounds.

The family used in Section 3 is due to Erdős and Lovász [5], as presented by Frankl and Kupavskii [2, Example 6, p. 3]. The majority step is a case of Majumder's composition.

## References

1. Z. L. Nagy, L. Özkahya, B. Patkós and M. Vizer, *On the ratio of maximum and minimum degree in maximal intersecting families*, Discrete Math. 313 (2013), 207–211, [doi:10.1016/j.disc.2012.10.007](https://doi.org/10.1016/j.disc.2012.10.007). Preprint [arXiv:1109.1079v1](https://arxiv.org/abs/1109.1079v1).
2. P. Frankl and A. Kupavskii, *Uniform intersecting families with large covering number*, [arXiv:2106.05344v3](https://arxiv.org/abs/2106.05344v3).
3. K. Majumder, *Closed intersecting families of finite sets and their applications*, [arXiv:1411.1480v2](https://arxiv.org/abs/1411.1480v2).
4. B. Barber, *Maximum hitting for n sufficiently large*, [arXiv:1203.4188v2](https://arxiv.org/abs/1203.4188v2).
5. P. Erdős and L. Lovász, *Problems and results on 3-chromatic hypergraphs and some related questions*, in: Infinite and Finite Sets (Keszthely, 1973), North-Holland, 1974, 609–627. Cited as given in [2], not read directly.
