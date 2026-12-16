# Weighted diversity under a linear constraint

Let $F$ be an intersecting family of $k$-subsets of an $n$-point ground set. Write $f=|F|$, $d=\Delta(F)$ for its largest point degree and $\gamma_C(F)=f-Cd$. Assume
$$
k\ge3,\quad \tfrac32\le C<\tfrac73,\quad
\delta=7-3C,\qquad \delta n\ge10^{18} k.
$$
Put $A=\binom{n-7}{k-3}$ and $D=\binom{n-7}{k-4}$, taking a negative lower index to give zero. We prove the maximum is
$$
M=\delta A+\max(0,28-16C)D
$$
and determine all cases of equality. We use the constructions and triple-system analysis of Magnan, Palmer and Wood, and adapt Zhang's constrained shifts and missing-line argument for double diversity. The threshold is sufficient. We make no claim of optimality for its constant.

## 1. Scales and constructions

For $k\ge4$ put $E_t=\binom{n-t}{k-t}$ for $0\le t\le k$ and $E_t=0$ for $t>k$. Set $B=E_4$, $L=10^{12}$. Then
$$
n\ge10^{17}k,\quad 10^{16}E_{t+1}\le E_t,\quad E_3\le A+4B,\quad
0<D\le B\le 2D,\quad nB\le 2kA.
$$
Indeed $E_t$ counts extensions of a fixed $t$-set, and the successive ratio is $(k-t)/(n-t)\le k/n$ while $t<k$. For the third estimate exclude four more points from the extensions of a triple. Excluding three points from extensions of a quartet costs at most $3E_5$. Finally $nB\le kE_3\le k(A+4B)$ gives the last estimate. In particular
$$
10^{16}B\le A,\qquad 10^{17}B\le\delta A.
$$
At $k=3$ put $B=0$, $E_3=A=1$. All estimates involving $B$ below that require its positivity will be used only for $k\ge4$.

Take a seven-point core $S$ with lines
$$012,\ 034,\ 056,\ 135,\ 146,\ 236,\ 245.$$
Every two points lie on a unique line, each point has degree three, and distinct lines meet once. Call a trace the intersection of a set with $S$. A subset $R$ of the core meets all lines exactly when it contains a line. Indeed, if it meets all lines without containing one, every line meets it in one or two points. Counting incident points and then pairs gives $3|R|=7+\binom{|R|}{2}$, impossible since $x^2-7x+14$ is positive. The converse follows from intersection. Thus the allowed quartets, those containing a line, are the $35-7=28$ four-sets other than line complements. Each core point belongs to $20-4=16$ of them.

Take all sets with trace a line, and any selection $G$ of sets with allowed quartet traces. The family intersects. Removal of the trace is a bijection onto the outside subsets of the remaining rank for each prescribed trace. There are $7A$ line extensions, of degree $3A$ on the core, and $28D$ possible additions, of full core degree $16D$. An outside point occurs in at most $7B+28D<3A$ members by prescribing it with a line, then counting all additions. This also holds at rank three. If $G$ is regular on the core, its common core degree is $4|G|/7$. Hence the score is
$$
\delta A+(1-4C/7)|G|.
$$
This gives $M$ by taking all additions below $7/4$, none above, and any core-regular selection at $7/4$. At $k=3,C=3/2$, ten regular triples on six points, one per complementary pair, also give $M$. The triples $123,124,135,146,156,236,245,256,345,346$ have five triples at each point and no complementary pair. On six points disjoint triples must be complements, so this is an intersecting example.

We now assume $\gamma_C(F)\ge M$. Sections 2–4 produce a small intersecting system $H$ covering almost all members by containment. At rank three simply take $H=F$ and go to Section 5.

## 2. Missing sets and heavy triples

We use the classical integer Kruskal–Katona theorem in the following form. A family of at least $\binom tR$ distinct $R$-sets, $R\le t$, contains among their subsets at least $\binom ta$ distinct $a$-sets for $1\le a\le R$.

For completeness, shift the family towards smaller labels as in Section 3. A shift from $j$ to $i$ cannot increase the size of the $a$-shadow. Any newly present $a$-set contains $i$ but lacks $j$, and exchanging $i$ back to $j$ gives a set in the old shadow. This exchanged set cannot still be in the new shadow. An edge witnessing it would contain $j$ and would therefore be old. If that edge also contained $i$, or if its shift were present before the shift, the supposed new $a$-set would already have been present. These two alternatives exhaust the retained edges containing $j$. This pairs new shadow members injectively with lost ones. Iterate to a shifted family, terminating by the sum of labels.

Now prove the bound by induction on $t$. For $a=1$, fewer than $t$ support points cannot carry the given number of $R$-sets. For $a=R$ the bound is immediate, as it is for $t=R$ by taking any one edge. Otherwise the link at the first point has at least $\binom{t-1}{R-1}$ members. Indeed, if it had fewer, more than $\binom{t-1}R$ edges would avoid that point by Pascal's identity. Their $(R-1)$-shadow belongs to the link by shiftedness, contradicting induction. The link's $a$-shadow contributes at least $\binom{t-1}a$ sets avoiding the first point, while its $(a-1)$-shadow contributes at least $\binom{t-1}{a-1}$ after adjoining the point. Induction and Pascal's identity finish the argument.

For two cross-intersecting families of $a$-sets and $b$-sets on $N$ points let $m$ count the missing $a$-sets and $q$ the present $b$-sets. **Assume $1\le a\le R=N-b$.** Complements of the $b$-sets are $R$-sets whose entire $a$-shadow is missing. Thus
$$
R\le t\le N,\quad m<\binom ta\quad\Longrightarrow\quad q<\binom tR.
$$
If $q>0$, a single complement already gives $m\ge\binom Ra$. Only positive first rank $a=k-3$ occurs in these applications.

Call a triple heavy if it has at least $10B$ extensions in $F$. Delete the triple from its extensions, and take as the other family all members avoiding the triple. These cross-intersect on $N=n-3$ points with $b=k$. Since at most $5B$ possible tails meet five prescribed points, $m<\binom{N-5}a$. If $q>0$, then $R<N-5$, so $k>5$. Applying the preceding bound at $t=N-5$ gives
$$q<\binom{n-8}{k-5}\le E_5\le B/10^{16}.$$
In particular the last weak bound holds for all $k\ge4$.

For later use suppose $N\ge n-7$, $b\le k$ and again $m<\binom{N-5}a$. Then
$$nq\le2km.$$
For $q>0$ choose the least $t$ with $\binom ta>m$. We have $R<t\le N-5$, hence $j=t-R\le b-5\le a-2$, $t\ge4a$ and $t-a\ge n/2$. By increasing binomial coefficients up to the middle, Pascal's identity and consecutive ratios,
$$
q<\binom tj\le\binom t{a-2}\le2\binom{t-1}{a-2}
\le\binom{t-1}{a-1}=\frac a{t-a}\binom{t-1}a\le\frac{2k}n m.
$$
Here $j\ge1$ implies $a\ge3$. The last comparison uses minimality of $t$.

## 3. Simultaneous shifts at different ranks

Consider two cross-intersecting families on a shared ordered set $U$. For each family $P$ of rank $r\le k$ suppose
$$
|U|+k-r\le n,\qquad |P|\ge500B,\qquad r=k\ \Longrightarrow\ |P|\ge LB.
$$
We claim that in at least one family a point has degree greater than one tenth its size.

Suppose both obey the contrary caps. For $i<j$ in $U$, replace $j$ by $i$ in each member containing $j$ but lacking $i$ if the replacement is absent. Shift both families together. Distinct moved sets have distinct new images and none collides with a retained member. Two new sets meet at $i$. If a new member and a retained opposite member were disjoint, the latter would lack $i$. It must contain $j$ to meet the predecessor. Its replacement was therefore present and disjoint from the predecessor, impossible. Thus ranks, sizes and cross-intersection are preserved.

Among pairs of the same ranks and sizes satisfying the caps and cross-intersection, minimize the sum of all labels in both families. A changing shift strictly reduces this sum. Mark every point with degree greater than $|P|/20$ in either respective family. Any shift between unmarked points preserves both caps, since the new degree of $i$ is at most the sum of the two old degrees and no other degree increases. Thus each family is closed under shifts on the unmarked points $V$.

For a fixed $t$-set the number of extensions in $P$ is at most $E_{t+k-r}$ by counting the remaining $r-t$ points in at most $n-(k-r)-t$ places, or zero for $t>r$. Therefore at most $\binom{|J|}t E_{t+k-r}$ members meet a given $J$ in at least $t$ points. If 100 points were marked by $P$ alone they would have over $5|P|$ incidences. The total is at most $4|P|+100\cdot100^5 E_5<5|P|$, counting separately members meeting at least five. Hence the union of marks has fewer than 200 points.

Let $J$ consist of the marks and the first seven points of $V$ (or all if fewer). In each family discard members meeting $J$ at least four times. This discards at most $207^4 B$ at full rank and $207^4 E_5$ otherwise, less than a quarter in either case. Also discard members having at least $t$ points among the first $2t$ points of $V$ for some $t\ge5$. The count is at most
$$
\sum_{t\ge5}4^t E_t\le 2\cdot4^5 E_5,
$$
by the successive decay. More than half remain in each family. In any prefix of $V$ of length $l\ge8$ a survivor uses at most $l/2$ points. Indeed a strict majority $t$ would satisfy $t\ge5$ and $l<2t$.

If two opposite survivors have disjoint traces on $J$, all shared points belong to $V$ beyond its first seven positions. At every shared point, the combined counts in the prefix ending there are at most its length. At the earliest shared point $y$, counted twice, some earlier point $i$ is absent from both. Shift $y$ to $i$ in the second member. Closure keeps the new member in its family. There is one fewer collision, none earlier, and all later collision-prefix counts are unchanged. Repetition gives disjoint members. This contradiction proves that the surviving traces cross-intersect. But one such trace has at most three points and therefore meets at most three tenths of the opposite family. This proves the claim.

## 4. Heavy stops

For $k\ge4$ call a set $S$ of one, two or three points a stop if some subfamily $P\subseteq F$ through $S$ has the following size and degree bounds in units of $B$.

| Size of $S$ | Minimum size of $P$ | Maximum degree in $P$ outside $S$ |
|---|---:|---:|
| 1 | 100000 | 1000 |
| 2 | 1000 | 10 |
| 3 | 10 | 1 |

Take $H$ to consist of all stops. Every subfamily with at least $LB$ members contains witnesses for a stop. Indeed, apply Section 3 to two copies, take a point of degree greater than a tenth and restrict to members through it. Whenever the outside cap fails, adjoin the offending point and restrict again. At three points the cap follows from $E_4=B$. Thus the number $e$ of members of $F$ containing no member of $H$ is at most $LB$. Every triple in $H$ is heavy.

Suppose stops $S,T$ were disjoint. Restrict the witnesses of $S$ to members avoiding $T$. The retained counts for the three rows are at least $97000B,970B,7B$, respectively. If $T$ is a triple this contradicts Section 2. By symmetry both stops must therefore have size at most two. Make the restriction on both sides, then delete the prescribed stop from each retained member. The resulting families live on the complement of $S\cup T$, have ranks $k-|S|,k-|T|$, and cross-intersect since no common point could have been deleted. Each deletion map is injective on its family. The displayed bounds give at least $500B$ tails per side and all relative degrees at most $1/10$. The remaining ground set satisfies both room conditions in Section 3, a contradiction.

## 5. No two points cover the small system

This section works also with $H=F$ and $e=0$ at rank three. A cover is a set meeting every member of $H$. If $x,y$ cover, allowing $x=y$, then $f\le2d+e$. Since $\delta A>e$, this forces $C<2$. Moreover
$$f>d+4E_3+e.$$
Otherwise combine the two upper bounds on $f$ with weights $C-1$ and $2-C$ respectively. This gives $f-Cd\le4(2-C)E_3+e<\delta A$ since $\delta-4(2-C)=C-1\ge1/2$ and $E_3\le A+4B$. In particular if all members of $H$ missing $x$ are triples there must be at least five of them. They cover at least $f-d-e$ members of $F$, and one triple covers at most $E_3$.

Three pairs $xy,xz,yz$ cannot all be covers. Then each covered member of $F$ contributes at least two incidences on the three points, with multiplicity if labels repeat. Hence $2(f-e)\le3d$ and $f-Cd\le e$. In particular no singleton covers.

In fact $xy$ and $xz$ cannot both cover for distinct $y,z$. Some $T\in H$ misses $y,z$ by the preceding paragraph. Each member of $H$ missing $x$ must contain both $y,z$ and meet $T$. Thus all are triples and there are at most $|T|\le3$, contradicting the five required.

Now suppose $xy$ covers. Every member missing $x$ is a triple through $y$, since a smaller one would itself be a cover through $y$ with second point different from $x$. The same holds with $x,y$ exchanged. Both sides have at least five triples. Fix one missing $x$, say $yab$. The triples missing $y$ must contain $a$ or $b$, so at least three have the form $xzi$ for a common $z\in\{a,b\}$ and distinct $i$. Each triple missing $x$ already contains $y$ and cannot contain all three such $i$, since none equals $y$. It must contain $z$. Thus $xz$ also covers, impossible. This proves the assertion. Every member of $H$ is itself a cover, so all members are triples and the covering number is three.

## 6. The support alternatives

Let $S$ be the union of the triples of $H$. At each $x\in S$ its link consists of the pairs $ab$ for which $xab\in H$. Given any such pair, a triple missing $a,b$ must meet $xab$ at $x$. Hence the link contains two disjoint edges. In particular, for a star link the center and **one leaf** would cover $H$. A triple avoiding the center cannot contain $x$ and must meet each spoke at its leaf.

Suppose $|S|\ge7$ and no triple contains $x,y\in S$ together. Take disjoint link edges $ab,cd$ at $x$. Each link edge at $y$ meets both, so two disjoint ones can be labeled $ac,bd$. For any $z$ outside these six points in $S$, a triple through $z$ cannot use $x$ since it would have to meet both $yac,ybd$ without using $y$. Likewise it cannot use $y$. The remaining two points must cover the cycle $ab,cd,ac,bd$, giving exactly $ad$ or $bc$. Both occur by the link property. A second outside vertex is impossible since its $ad$ triple would miss $zbc$. Applying the same cycle argument at $x$ against the lines at $y,z$, and at $y$ against those at $x,z$, gives exactly two triples through each of $x,y,z$. This alternative has seven support points and three degrees two.

Otherwise every pair is covered. If two distinct triples contained $x,y$, choose a triple $U$ missing them. Both original triples lie in $\{x,y\}\cup U$. Two outside points exist and occur together in a triple. Its third point must meet $U$ and both original triples, which is impossible since their only common points are $x,y$. Consequently each pair occurs once. Through any point the link pairs partition all other points. A triple avoiding the point meets every link pair, so there are at most three pairs. Thus $|S|=7$, all degrees are three and there are seven lines. These incidence conditions describe the Fano plane. To see uniqueness, label the three pairs through one point by bits within each pair. Each other line takes one point from each pair. Label one such line $000$. The other three must agree with it in exactly one place, hence they are $011,101,110$.

We rule out the missing-pair alternative using the score. For each of the $f-e$ covered sets assign a contained triple of $H$. Its incidences at a point are bounded by $d$ and, at each of the three degree-two points, also by $2E_3$. Thus
$$
3f\le7d+3e,\qquad 3f\le4d+6E_3+3e.
$$
At rank three, the first bound gives $d\ge3$ from $f-Cd\ge\delta$. The second gives $f-Cd\le 2+(4/3-C)d\le6-3C<\delta$.
For larger ranks the first bound gives $\delta d\ge3\delta A-3e$, so $d\ge2.9A$. The second yields
$$
f-Cd\le 2A+(4/3-C)2.9A+8B+e<\delta A.
$$
Indeed the gap before the errors is $(17/15-C/10)A$, at least $0.9A$. This leaves the Fano plane or support of size at most six.

## 7. Six support points

Pad to a six-set $S$ if necessary. The twenty triples come in ten complementary pairs. Thus $|H|\le10$ and at equality exactly one from each pair occurs.

For $k=3$, $f\le10$ and $3f\le6d$. Positive score requires $C<2$. Therefore $f-Cd\le 10-5C\le\delta$, with equality only for $C=3/2$, $f=10$ and $d=5$. The degree sum forces all six degrees five. Section 1 proves sufficiency.

For $k\ge4$ retain only members whose trace on $S$ is in $H$ or has size at least four. Write $g$ for their count, $u=f-g$ and $\ell=|H|(A+D)$ for the number of possible extensions with trace in $H$, by Pascal's identity. We have $u\le e$, $3g\le6d$ and $4g\le6d+\ell$ by incidence counting. For $C\ge2$ this already gives score at most $e<M$. Otherwise multiply the last two inequalities by $(2C-3)/3$ and $1-C/2$, respectively. This yields
$$f-Cd\le u+(1-C/2)\ell.$$
If $|H|\le9$, the difference $\delta-9(1-C/2)=3C/2-2\ge1/4$ absorbs $u$ and the $D$ term by Section 1.

For ten triples, any discarded member misses some triple in $H$. For trace size at most two use the covering number. For a triple outside $H$ use its complement. Section 2 now gives $u\le10B/10^{16}\le D/100$. This stronger estimate matters at $C=3/2$. Using $\max(0,28-16C)\ge28-16C$, the gap between $M$ and $10(1-C/2)(A+D)$ is at least
$$
\tfrac32 D+(C-\tfrac32)(2A-11D)>u.
$$
Thus the six-point alternative is impossible for higher ranks.

## 8. Recovering the exact line and quartet layers

At rank three the Fano alternative already gives the whole family. Assume $k\ge4$ and $H$ is the plane with core $S$. Let $m$ count missing extensions with trace exactly a line, $q$ count present allowed quartet extensions, $z$ count remaining members of $F$ outside both layers, and $w$ count members containing no line. Then $w=e\le LB$, $q\le28D$ and
$$
f=7A-m+q+z.
$$
Let $I=\sum_{i\in S}d_F(i)$. Every member counted by $z$ except those counted by $w$ meets $S$ at least five times. Hence
$$
3(7A-m)+4q+5(z-w)\le I\le7d.
$$
Substitute this in $7M\le7f-7Cd$ and retain the averaging loss. The result is
$$
\delta m+(5C-7)z+
\big[7\max(0,28-16C)D-(7-4C)q\big]+C(7d-I)\le5Cw.
$$
Each summand on the left is nonnegative. In particular $\delta m\le12LB$ gives $2m\le A$.

Fix a trace $R$ containing no line. By Section 1 there is a line $T$ disjoint from $R$. On the $N=n-7$ outside points consider tails of exact $T$ extensions and tails of exact $R$ extensions. They cross-intersect since the traces are disjoint. Empty sections contribute nothing. Otherwise the ranks are $a=k-3$ and $b=k-|R|\le k$. The first section omits at most $m$ tails, and
$$
\binom{N-5}{a}\ge A-5B>m
$$
by excluding five points. Section 2 gives at most $2km/n$ tails in the second section. Summing over at most $128$ traces gives $nw\le256km$. Combining with $\delta m\le12w$ forces $m=0$ since $\delta n\ge10^{18}k$. Then $w=0$ as well.

The inequality above now forces $z=0$, $I=7d$ and a zero bracket. Thus every line extension is present. The bracket requires every allowed quartet extension for $C<7/4$ and none for $C>7/4$. At $C=7/4$ all core degrees equal $d$. Subtracting the common contribution $3A$ of the line layer leaves equal degrees on the core for the additions. Section 1 gave the converse, including the outside-degree bound, so this proves the stated classification.

The fixed-rank constructions and triple-system arguments originate in [Magnan, Palmer and Wood](https://arxiv.org/abs/2306.00384v1). For the constrained-shift and exact-recovery strategy see [Zhang, Section 3](https://arxiv.org/abs/2612.08871v1). Frankl and Wang state the linear theorem for $1<C<3/2$ on [p. 3](https://arxiv.org/pdf/2308.14028v2#page=3) and ask the linear-threshold question for the Fano range on [p. 15](https://arxiv.org/pdf/2308.14028v2#page=15).
