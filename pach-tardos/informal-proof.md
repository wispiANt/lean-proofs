# Agreement in products and intersection with unequal probabilities

This guide follows the Lean proofs. The questions are [Wu and Feng, Problem 4.2, p. 11](https://arxiv.org/abs/2606.26521v1) and [Pach and Tardos, Conjecture 3, p. 4](https://arxiv.org/abs/1405.2805v2). The one-family bound holds up to and including probability $1/2$ in every coordinate. Section 4 gives a counterexample to the unrestricted bound. The word conjecture allows all alphabet sizes at least two, in any order. We give the equality cases as well.

## 1. Cuts, shifts and the two objectives

Write $[m]=\{1,\ldots,m\}$, numbering coordinates from one here and from zero in Lean. Take $1\le t\le n$ and initially $1/2\ge p_1\ge\cdots\ge p_n>0$. A set includes coordinate $i$ independently with probability $p_i$. Two families are cross-$t$ if every member of one meets every member of the other in at least $t$ points. Using the same family twice includes testing a member against itself.

A cut on a block $I$ with cap $a$ allows at most $a$ omissions from $I$, with everything else free. A best block has no smaller probability inside than outside. At any given size its cut probabilities equal those of the initial block, since only ties can change the list of probabilities. Write $H_m(a)$ for this probability on $[m]$. The finite lists to maximize are

$$
G_s=H_{t+2s}(s),\qquad
P_m=H_m(\lfloor(m-t)/2\rfloor)H_m(\lceil(m-t)/2\rceil).
$$

Use $s\ge0$ with $t+2s\le n$ and $t\le m\le n$. Both lists have winners. Every candidate is attained by the indicated cut or pair of cuts, since at most the sum of the caps can be missing from the intersection on the block. For $t=n$ this requires the full set. We prove the single-family maximum for real probabilities and the cross-family product maximum for $t\ge2$ and $p_i=1/b_i$ with integers $b_i\ge2$. Section 6 compares the numbers $P_m$ for real probabilities without extending the product theorem to that range.

Maximizers exist by finiteness and have positive value. They are increasing, since supersets can be added and every atom is positive. Simultaneously shift inclusions from $j$ to $i<j$ in both rows whenever the exchanged set is missing from its row. An intersection could fall only if one set moved and its partner retained $j$ without $i$. The partner's exchanged copy was already present and would have violated the old condition. Neither measure decreases, so any actual move at an optimum exchanges equal probabilities. The sum of the labels in the members decreases until both rows are shifted.

In omission coordinates the rows are downsets closed under shifts to the right. Opposite omissions satisfy $|E\cup P|\le m-t$ on $m$ points. Write plus and minus for the sections with the last point $b=m$ included and absent, respectively, recording omissions on $[m-1]$. The pivots belong to plus only. Every proper subset of a plus pattern belongs to minus by shifting an omission to $b$. Hence two plus patterns attaining the union bound are disjoint pivots. Otherwise one could omit $b$ on one side while retaining the union on the other points.

**Undoing shifts.** Suppose a move at an optimum produced cuts on the same block of size $m=t+a+c$, where $t\ge2$ and the caps $a,c$ differ by at most one. Thus $2a,2c\le m$. A genuine move forces $i$ inside and $j$ outside the block. The only ambiguous members have exactly the cap of omissions on the other block points and include just one of $i,j$. Opposite choices must agree when the block omissions are disjoint and the included sets outside the block and $\{j\}$ are disjoint. Different choices would leave just $t-1$ common points. Two omission sets differing by one exchange have a common disjoint opposite set because $t+a+c-1\ge a+c+1$. Give the partner empty outside inclusions. This also links all outside choices with the same omissions, even at cap zero. Single exchanges connect each rank, and an opposite pair links the rows. Thus the preimage is again a cut pair, possibly exchanging the two labels in the block. This preserves best blocks and applies to identical rows as well.

## 2. The finite weighted identity

Put $w_i=(1-p_i)/p_i$, $w(E)=\prod_{i\in E}w_i$ and sum these weights over a family. On a fixed ground set $I$ write

$$
e_j=\sum_{|E|=j}w(E),\quad F_j=\sum_{r=0}^j e_r,\quad
R_j=e_j/e_{j-1},\quad S_j=jR_j.
$$

Take out-of-range coefficients and empty sums as zero and use ratios only with positive denominators. Lean's prefix sum uses an exclusive endpoint. The probability of a family of omissions is its weight times $\prod_{i\in I}p_i$.

Draw independent $E,T$ of ranks $j,j-1$ with probabilities proportional to weight. Choose $x$ uniformly from $E\setminus T$. The involution

$$
(E,T,x)\longleftrightarrow(T+x,E-x,x)
$$

preserves $w(E)w(T)$ and the number of choices for $x$. Summing over triples shows that deleting $x$ gives exactly the weighted lower-rank law. In reverse, from $P=E-x$ draw an independent upper-rank set and add a uniformly selected point of it outside $P$. The two calculations agree on every incidence edge, and every edge has positive probability. If $1\le w_i\le B$, transposing two prospective deletions in the auxiliary set preserves the denominator and changes weight by a factor at most $B$. The same comparison holds for additions.

Marking one point of a $j$-set gives $S_j$ as the expected total weight outside a weighted $(j-1)$-set. Coupling successive ranks therefore gives $1\le S_j-S_{j+1}\le B$. In particular the $R_j$ strictly decrease. The prefix estimates can be made without division. For a fixed $c>1$, set $D_j=F_j-cF_{j-1}$. Inserting weight $z$ gives $D_j=D'_j+zD'_{j-1}$, with primes denoting the shorter list. Induction from $D_0=1$ shows that $D_j\ge0$ forces $D'_{j-1}\ge0$ for $j\ge1$ and propagates back to earlier ranks. Indeed a negative preceding term forces the next term negative on the shorter list. With positive weights the preceding full-list term is strictly positive, by the same recurrence and induction. Thus $F_j/F_{j-1}$ decreases strictly through the occupied ranks, and increasing any weight preserves $F_j\ge cF_{j-1}$.

## 3. A single family for $t\ge2$

**Candidate changes and SingleTies.** At $m=t+2d$, $d\ge1$, let $a=m-1$, $b=m$, $A=w_a$, $B=w_b$. Use the ranks of $[m-2]$ and let $U=e_d$, $V=e_{d-1}$, $K=U/V$. The new cut gains the patterns of rank $d$ with both points included and loses rank $d-1$ with both omitted. Hence

$$
G_d-G_{d-1}=\left(\prod_{i\le m}p_i\right)(U-ABV).
$$

After a nonpositive change every subsequent change is strictly negative. Here is the direct estimate used in Lean. On the shorter list $[t+2k]$ put $L=R_{k+1}$, $Z=R_{k+2}$, $q=e_{k-1}/e_k$. Suppose the next weights $a',h$ give $L\le a'h$. Then $1<L\le a'h\le h^2$ by the outside-weight bound. The forward and backward rank drops give

$$
(k+2)Z\le(k+1)L-1,\qquad (k+2)(1-Lq)\le 1+h.
$$

For the second, when $k>0$ use $k/q\le(k+1)L+h$ and $L\ge1$, and when $k=0$ use $q=0$. The extended ratio is $[ZL+(a'+h)L+a'h]/M$ with $M=L+a'+h+a'hq$. Subtract its numerator from $h^2M$ and multiply by $k+2$. The result is at least

$$
(h^2-L)(L+1+h)+L(L+1)-h^2(1+h)=Lh(h-1)>0.
$$

The following pair of weights has product at least $h^2$. This proves the strict turn and leaves at most two consecutive winners.

**Projecting a shifted optimum.** Put $\ell=m-t$. Promote selected pivots by allowing them with $b$ absent, erasing conflicting pivots. Only disjoint pivots whose ranks sum to $\ell$ can conflict by Section 1. If the selection has no internal conflict, optimality bounds $B$ times its weight by the erased weight. Group all pivots of rank above $\ell/2$ together and all those below $\ell/2$ together. One may promote either group and erase the other. Both groups are empty if $B>1$ and have equal weight if $B=1$. Promoting the high group frees $b$ at no loss when $\ell$ is odd.

For $\ell=2d>0$ split the middle pivots into $\mathcal C$ avoiding $a$ and $P+a$ for $P\in\mathcal L$. Write $C,L$ for their respective weights on $[m-2]$, excluding the factor $A$. Promote the second part and erase the first. The unnormalized loss is $C-AB L$. The key estimate is

$$
C-AB L\le\max(0,U-ABV).
$$

A witness in $E\in\mathcal C$ is an $x$ with $E-x\notin\mathcal L$. Shifting shows $(E-x)+a$ is in plus and hence in minus, so $E-x$ meets every member of $\mathcal C$ by the union bound. Any collection of witnessed sets can therefore be promoted by erasing only its disjoint neighbors in $\mathcal L$ with $a$ adjoined. For each such collection $\mathcal I$ we get $B w(\mathcal I)\le A w(N(\mathcal I))$.

Let $r_E$ be the probability of deleting a witness and $s_P$ the reverse probability of adding outside $\mathcal C$. Let $R,S$ be their weighted sums on the respective families. Section 2 counts the surviving incidences from both sides, giving $(C-R)/U=(L-S)/V$. For disjoint $E,P$ with $k>0$ witnesses in $E$, an addition to $P$ landing in $\mathcal C$ must be one of the $d-k$ nonwitnesses in $E$. There are $t+d-1\ge d$ possible additions. The factor-$A$ comparison gives $s_P\ge k/(Ad)$. Each deletion probability is at most $B/d$ by summing the comparisons against all $d$ choices, since $A\le B$. When $B>1$, comparison with the same choice is strict because that probability is positive. Thus we may use $\beta=B$ in general and, for $B>1$, take $\beta<B$ to be the maximum of $d$ times a deletion probability over the finite set of upper-rank sets and their points. In either case $r_E\le \beta k/d\le A\beta s_P$.

Since $A\le B$, promotion gives $w(\mathcal I)\le w(N(\mathcal I))$. For each $z\ge0$, all neighbors of sets with $r_E>z$ have $A\beta s_P>z$. Weighting each superlevel inequality by the gap to the next level and summing gives $R\le A\beta S\le AB S$, with the last inequality strict if $B>1$ and $S>0$. Consequently

$$
C-AB L=(K-AB)(L-S)+R-AB S\le(K-AB)(L-S),
$$

which proves the claim since $0\le L-S\le V$. Equality for $K>AB$ forces $L-S=V$. The incidence identity, nonnegative losses and rank bounds then give $L=V$ and $C=U$. Positive set weights force both ranks full. For $K\le AB$ we have $B>1$, since for $B=1$ the outside-weight bound gives $K\ge(t+d-1)/d>1$. Equality forces $R=S=0$. Positivity on incidence edges makes both families closed across those edges, so single exchanges force both full or both empty. Only empty works for $K<AB$.

**Induction.** Start at $m=t$. Freeing $b$ projects to dimension $m-1$. In even excess the loss in probability is at most $\max(0,G_d-G_{d-1})$ and a positive change implies the previous maximum was $G_{d-1}$. In odd excess the candidate list is unchanged. Attainment by cuts forces equality throughout and an optimal projection. In odd excess with $B=1$ the fair candidates increase strictly, so the projection allows at most $(m-1-t)/2$ omissions. Thus the promoted high group was empty, and the equal-weight low group was empty as well. With no pivots the original family is just the free extension. Full middle pivots give every $d$-set avoiding $b$. Shifting gives those containing $b$, and down-closure gives all smaller sets. Any larger pattern contains a $(d+1)$-set. Its complement in $[m]$ contains a $d$-set, already present, violating the union bound. Thus the new cut is forced. Undoing shifts yields exactly the cuts on best blocks of winning lengths.

## 4. OneFamily at $t=1$, WithZeros and AboveHalf

Let $p_*=\max_i p_i$. If $p_*<1/2$, raise every probability to $p_*$ in an increasing optimal pair. The measures can only increase. The uniform theorem `LST.star_product` bounds their product by $p_*^2$ with equality only for two copies of one star. A star on a top coordinate already attains this value, so every original maximizing pair is such a common star. This applies to the one-family problem by squaring its measure.

If $p_*=1/2$, raising to fair probabilities bounds an increasing intersecting family's measure by $1/2$, by pairing complements. Raising a used coordinate strictly increases the measure since some section difference has positive mass. Thus equality requires ignoring all nonfair coordinates and selecting exactly one of each complementary pair on the fair ones. The selection must be increasing. Conversely an increasing selection with this property is intersecting, since disjoint members would force complementary members. A top star attains $p_*$ in both cases. Each candidate cut uses every block coordinate, and a majority on a fair odd block selects one of each complementary pair. Thus the winning indices are exactly $s=0$ or $1+2s$ at most the number of fair coordinates.

For nonnegative probabilities let $S$ be the positive support. If $|S|<t$ every feasible family has mass zero by self-intersection. Otherwise replace the zeros by a common tiny positive probability smaller than every supported probability, with omission odds greater than $n$. Every candidate change ending beyond $S$ is then strictly negative by Section 3's change formula and the outside-weight bound. The new optimum has a winning block within $S$, with unchanged value there.

For any feasible family $\mathcal A$, take its trace $\mathcal A\cap 2^S$ and free all coordinates outside $S$. This preserves feasibility and gives the same mass in the new measure as the original family had in the old measure. Thus the supported winner bounds every old family and is attained. At equality the lifted trace is an optimal family $C$ of the preceding classification. Its block or fair coordinates lie in $S$. For every $X\in\mathcal A$, each member of $C\cup\{X\}$ contains a member of $\mathcal A$, either its supported trace or $X$ itself. Thus adjoining $X$ preserves $t$-intersection, and positive atom weights in the perturbed measure force $X\in C$ by optimality. Conversely every classified optimal $C$ gives precisely the freedom

$$
C\cap 2^S\subseteq\mathcal A\subseteq C .
$$

Indeed the lower inclusion retains the entire mass and the upper one preserves intersection.

For the unrestricted question take $(17/20,7/10,7/10,7/10)$ and the upward closure of $\{1,2\},\{1,3\},\{1,4\},\{2,3,4\}$. The generators intersect pairwise. Enumerating the eight accepted sets gives $1757/2000$, strictly above the only two candidate values $17/20$ and $847/1000$. This finite computation suffices for the counterexample.

## 5. TwoFamilies for reciprocal integer probabilities

Here $t\ge2$ and $w_i=b_i-1$ are positive integers. A coordinate is active if changing it can change membership. If one row ignores it, the other can safely remove it from any inclusion by testing against the first row with that point absent. Maximality makes the active sets equal. Shiftedness makes this common set an initial segment, since shifting to an earlier unused coordinate and removing it would also remove the original point. Delete free coordinates. The remaining pair is optimal by free extension, in dimension $m\ge t$.

If all remaining weights are one, relabel the active set and apply the finite equal-bias theorem `LST.fixed_dimension_proof` at $1/2$. Its common block must contain every active coordinate, and its other possibility already consists of full-dimensional cuts of adjacent caps. In either case we have balanced cuts. The shift argument in Section 1 extends the reversal argument in `LST.Reverse` to unequal caps.

Otherwise the last weight $B=w_b$ is at least two. We show that both rows are symmetric on the active segment.

**A lower bound from the last coordinate.** At any active point of probability $p$, let $x,y$ be its conditional inclusion probabilities in the two rows. Opposite-sign sections can be extended freely as a feasible pair. Comparing products gives $x(1-y),(1-x)y\le p(1-p)$. Taking their weighted average with weights $1-x,x$ gives $x(1-x)\le p(1-p)$. Activity and increasingness give $x>p$, so both conditional probabilities are at least $1-p$. The minus section weight, measured on the remaining coordinates, is therefore at most the plus weight divided by the squared omission odds.

Suppose $m>t$. A pivot at $b$ must have an opposite tight partner by maximality. Their ranks sum to $m-t$. Write $h$ for the larger rank and $r,s$ for the two pivot ranks' fractions of their own rows, counting only pivots and putting rank $h$ first. Promoting either group and deleting the opposite group gives

$$
(1+Br)(1-s)\le1,\qquad(1-r)(1+Bs)\le1.
$$

Elimination gives $r\ge1-1/B$. If these first pivots have relative weight $\delta$ in rank $h$, repeated weighted deletion puts at least fraction $\delta$ of every lower rank in minus and hence also in plus. Thus on $[m-1]$

$$
1-1/B\le r\le\frac{e_h}{e_h+(1+B)F_{h-1}},
\qquad F_h\ge B^2 F_{h-1}. \tag{1}
$$

**Extending symmetry.** The first $t$ points are interchangeable. For opposite omission sets $E,F$, let $u,v$ count their respective omissions among these $t$ points and let $q$ count tail points included by both. The bound on $|E\cup F|$ gives $u\le q$ and $v\le q$. In fact $u+v\le q$, by induction on $u$. The case $u=0$ follows immediately. Otherwise $q>0$, so shift one omission of $E$ from the first $t$ points to a tail point included by both. This decreases $u$ and $q$ by one each, giving the claim by induction. Rearranging those $u$ omissions among the first $t$ points therefore preserves the union bound against every $F$. Maximality admits every such rearrangement. Repeat with the rows exchanged. This settles $m=t$. Suppose an interchangeable initial block of size $L\ge t$ fails to extend to $i=L+1$. Write $T=[m]\setminus[L]$, $K=L-t$, $A=w_i$, $D=|T|-1$.

For each occurring tail of inclusions $X$ let $\alpha(X)$ be the greatest allowed number of core omissions, and similarly $\beta(Y)$ in the other row. Then $\alpha(X)+\beta(Y)\le K+|X\cap Y|$. Indeed minimize the core intersection by symmetry. If the omissions sum to more than $L$, use disjoint core inclusions and shift common tail points into the positions unused by both until those positions are filled or the intersection is exhausted. The required $t$ common points still have to remain. Define on all tails

$$
f(X)=\min\bigl(\{L\}\cup\{K-\beta(Y)+|X\cap Y|:Y\text{ occurs}\}\bigr),
\qquad g(Y)=K-f(T\setminus Y).
$$

These heights range from $-t$ to $L$ and increase by zero or one on adding a point. They describe feasible rows allowing at most the indicated number of core omissions, since $f(X)-f(T\setminus Y)\le |X\cap Y|$. They contain the original rows and hence equal them. Shifting a tail inclusion earlier cannot decrease $f$, since a minimizing opposite pattern causing a decrease could itself be shifted to contradict the original minimum.

A unit increase at $i$ counts it as a core point. A constant edge at either extreme has no effect on interchangeability. Thus extension can fail only if $f(Z)=f(Z+i)=k$ for some $-t<k<L$. With just one tail point this would make $i$ inactive. With two tail points $i,b$, take the dual if necessary so the edge is at $b$ absent. Shifting forces the same height at $\{b\}$, and activity forces the increase at $\{i,b\}$. The dual row then allows its entire plus cut at $b$ also in minus whenever $i$ is present. The minus-to-plus ratio is at least $1/(1+A)>1/B^2$, impossible. Hence $D\ge2$.

**The bound from the first tail point.** On all constant edges at the chosen level $k$, raise the upper endpoint by one, or lower the lower endpoint by one. For the raise, each predecessor of a changed endpoint has old height $k$ by shifting toward $i$. Each successor still at $k$ is changed as well. For lowering, each successor of a changed lower endpoint has old height $k$ by shifting toward $i$. Each predecessor still at $k$ is lowered as well. The corresponding level in the other row is $l=K-k$. Both operations preserve feasible increments. A negative $k$ or $l$ would allow a strict gain in one row at no cost to the other. Order the rows so $u=k+1\le v=l+1$.

Let $a,c$ be the fractions of the respective rows with $i$ absent on these edges and exactly $k,l$ core omissions, using complementary tails for the dual. They are positive and at most $1/(1+A)$ by activity. For the core ratios $R_u,R_v$ the two changes imply

$$
(1+aR_u/A)(1-c)\le1,\qquad(1-a)(1+cR_v/A)\le1.
$$

We may take $c<1/(1+A)$. If $l>0$, fewer omissions occur in the same absent slice. If $k=l=0$, an active edge has a unit increment, so at least one row has extra absent mass there and we may exchange rows. Eliminating $a$ gives $(R_u-1)R_v<A(A+1)$. For the core weight sum $W$, Section 2 gives $jR_j\ge W-B(j-1)$. If $W\ge B(u+v-1)+u$, then $u(R_u-1)\ge Bv$ and $vR_v\ge(B+1)u$, impossible. Integrality gives $W\le B(u+v-1)+u-1$.

**Contradiction by counting extensions.** Since $u+v+D-1=m-t\le2h$, we have $h\ge2$ and $u\le h-1$. Raise the $D$ tail weights on $[m-1]$ to $B$. This preserves (1) by Section 2, while the new total $Z=W+BD$ is at most $(2B+1)h-2$. Set $\Delta=\sum_{j=0}^{h-2}F_j$. Mark two distinct raised positions. For either one, omit it in the primed sums. Removing a point in the growth inequality (1) and propagating backwards gives $(B^2-1)\sum_{j=0}^{h-3}F'_j<F'_{h-2}$ by telescoping, including an empty sum for $h=2$. Hence

$$
\Delta=F'_{h-2}+(1+B)\sum_{j=0}^{h-3}F'_j
<2F'_{h-2}\le B(B-1)F'_{h-2}.
$$

The last quantity is exactly that point's contribution to the penalty in the identity

$$
h e_h=(Z-2h+2)F_{h-1}+2\Delta-
\sum_{|E|<h}w(E)\sum_{j\in E}(w_j-1).
$$

To see the identity, count all one-point extensions from ranks below $h$ with the larger set's weight, then subtract those still below $h$. The two marks alone exceed $2\Delta$, so $h e_h<(2B-1)hF_{h-1}\le(B^2-1)hF_{h-1}$, contradicting (1).

Symmetry therefore extends to the entire active segment. Symmetric downsets are cuts, whose caps sum to $m-t$ by maximality. Strict decrease of the prefix ratios makes moving one unit from a larger cap to a smaller one profitable whenever the gap exceeds one. Restoring free points and reversing the shifts gives exactly the balanced cut pairs, in either order, on a common best block of any winning length. Section 1 supplies the converse.

## 6. PairTies and ThreeWay

Return to arbitrary positive capped probabilities, with $t\ge2$. Call a length even or odd according to its excess over $t$. At $m=t+2s$ the product is $G_s^2$. For an available $m+1$ put $A=w_{m+1}$, $R=R_{s+1}$ and $z=e_s/F_s$ on $[m]$. Its two factors are

$$
X=G_s(1+A-Az)/(1+A),\qquad
Y=G_s(1+A+Rz)/(1+A).
$$

If $XY\ge G_s^2$, then $R(1+A-Az)\ge A(1+A)$. Set $c=F_{s+1}/F_s>1$. Then $D_{s+1}=0$, so Section 2 gives $D_s>0$. Expanding yields $e_{s+1}F_{s-1}<e_sF_s$, or $R(1-z)<1$, also for $s=0$ with $F_{-1}=0$. Thus $A(1+A)\le R+AR(1-z)<R+A$, giving $R>A^2$. Section 3's strict turn now excludes any earlier nonpositive change up through $G_s$.

If $m+2$ fits, put $B=w_{m+2}$. Then $G_{s+1}=(Y+BX)/(1+B)$ and $Y>X$, so $XY\ge G_{s+1}^2$ exactly when $Y/X\le B^2$. In that case the same prefix comparison on $[m+1]$ gives $R_{s+1}([m+1])<Y/X\le B^2$. The next rank ratio is smaller still. Hence, with coefficients taken on $[m+1]$,

$$
e_{s+2}+B e_{s+1}< B^2(e_{s+1}+B e_s).
$$

Inserting $B$ therefore gives $R_{s+2}([m+2])<B^2$. This excludes a local maximum at the next odd length and forces the next available even change to be strictly negative, hence all later ones too.

Consequently at most one odd length can dominate its available even neighbors. Consecutive odd candidates are excluded by the strict ratio test, and more distant ones would force opposite strict comparisons on the intervening even values. If one dominates, every global winner is that length or an adjacent even length, by the strict comparisons on either side. A global winner exists, so domination is also sufficient, including at a terminal odd length. With no odd winner the even winners are precisely the squares of the winning single values. This gives at most three lengths.

Three require both local equalities, equivalent to $R=AB$ and $z=(B-1)(A+1)/(AB)$. The strict left test gives $B>A$ and $z\le1$ gives $B\le A+1$. For integer odds this forces $B=A+1$ and $z=1$, hence $s=0$. Conversely, when $n\ge t+2$, $w_{t+2}=w_{t+1}+1$ and $\sum_{j\le t}w_j=w_{t+1}(w_{t+1}+1)$ give both equalities. The winning lengths are then exactly $t,t+1,t+2$.

## 7. Words and the sharp values

Take alphabet sizes $2\le b_1\le\cdots\le b_n$, $p_i=1/b_i$ and $Q=\prod_i b_i$. Agreement requires at least $t$ equal coordinates for every opposite pair. A ball on $I$ about a word $z$ allows at most its radius of disagreements with $z$ on $I$ and leaves all other letters free.

Use the simultaneous compression of Pach and Tardos, Lemma 10. Choose preferred letters. In one coordinate replace one specified other letter by the preferred one whenever the new word is missing from its row. This preserves sizes. A lost agreement critical to feasibility would involve a moved word and a partner retaining the old letter. The preferred mate of that partner already belonged to its row, giving an earlier violation. The total number of nonpreferred letters decreases until the rows are stable.

Record each word's set of preferred coordinates. Opposite records are cross-$t$, since on one side we can change all common nonpreferred letters to preferred ones, leaving exactly the common preferred agreements. Conversely lifting records to all words with those records preserves feasibility. The uniform distribution on words gives independent preferred positions with probabilities $p_i$, so a lifted family has size $Q$ times its measure. Filling the lifts is compulsory at equality since the maximum is positive. A lifted cut is a ball. Thus for $t\ge2$ the product maximum is $Q^2\max_m P_m$, attained by balanced balls on a common winning best block with a common center. Two copies of a single row compress identically and Section 3 gives the single maximum $Q\max_s G_s$, attained by radius-$s$ balls on best blocks of winning length $t+2s$.

## 8. Reversing compression and the parity cases

Within a fibre obtained by fixing all other letters, compression preserves cardinality. Ball fibres are empty, full or singleton. Only singleton fibres may change on reversal, and only at a restricted coordinate with preferred center letter. Such fibres have exactly the allowed number of errors elsewhere on the block.

Join opposite singleton fibres whose errors are disjoint and whose free words differ everywhere. They have just $t-1$ agreements outside the coordinate being reversed. Thus the preimage singleton letters must agree along edges. With no free binary coordinate the graph is connected. As in Section 1, error sets differing by one exchange have a common disjoint opposite error set. The same reasoning connects different letters with the same error set. At each free position a third letter can avoid two given letters. A partner linking the rows now forces a common choice, which simply changes the center. The argument also works for $t=1$ and both radii zero.

If a binary coordinate is free, best-block choice forces all restricted coordinates to be binary. An odd winning excess is impossible by the right test in Section 6, which would require $Y/X\le1$. An even product winner gives a single winner by comparison of squares. Two free bits would strictly improve that single value by the fair change formula. Hence for either objective there is just one free bit, the block has size $t+2s$ and both radii are $s$.

Now opposite free-bit values must differ. For each fixed first-row free bit, the preceding common-neighbor argument forces a single choice in that row and the same choice at the opposite free bit in the other row. Equal choices across the two components yield balls. Distinct choices give the two orientations of a parity pair. They are impossible for identical rows, proving the single-row classification for $t\ge2$.

Explicitly, among exactly $t+2s+1$ binary positions choose two distinct positions $i,j$. Count ordinary center errors on the other binary positions and add one penalty if the sum of the two selected bits modulo two differs from the row's prescribed parity. The two rows prescribe opposite parities and each allows total cost at most $s$. Nonbinary coordinates are free. For fixed other letters, map the unique letter at $i$ giving the prescribed parity to the center letter there and the other letter to its opposite. This bijection turns the penalty into an ordinary center error at $i$ and leaves $j$ free, so both densities are $G_s$. The two selected positions contribute at most one disagreement plus the two penalties. Thus opposite words differ on at most $2s+1$ binary positions, as required. These pairs attain the optimum whenever $t+2s$ wins the product comparison.

It remains to reverse a step from a parity pair. A free coordinate cannot change. A parity position cannot be the compressed coordinate because singleton fibres there use both letters in the same row, by fixing $s$ ordinary errors and varying the other parity bit. At an ordinary binary position, there remain $N=t+2s-2$ ordinary positions. Singleton fibres have $s$ errors there with correct parity or $s-1$ with incorrect parity, the latter only for $s\ge1$.

Two opposite correct fibres force equal choices when errors are disjoint and free words differ everywhere, since their two-bit patterns agree once and $N-2s+1=t-1$. A correct and an opposite incorrect fibre force equality with complementary two-bit patterns, since $N-(2s-1)=t-1$. For $s=0$ there is only one error set. For $s\ge1$, adjacent $s$-sets leave $N-(s+1)=t+s-3\ge s-1$ positions. With the correct two-bit pattern fixed, choose a common partner in the opposite row with the complementary pattern and $s-1$ errors among those positions. Its parity is incorrect for that row. This works even at $t=2$. Different correct patterns with the same support share a correct partner. We may thus change the support by single exchanges and then change the pattern. Every incorrect fibre attaches to a correct one. Free coordinates admit third letters throughout. Thus all choices agree, changing only an ordinary center bit. This proves closure under every reversal and completes the equality list for $t\ge2$.

## 9. One agreement, OneRow and Conjecture3

When $t=1$ and every alphabet has at least three letters, apply Section 4's common-star bound to compressed records and reverse as for radius zero. Both rows must fix the same letter at one smallest-alphabet position, and every such choice attains $Q^2/b_1^2$.

With binary positions count ordered everywhere-different pairs of words. Each word has $\prod_i(b_i-1)>0$ partners. At most one designated membership can occur on each pair, so the row sizes sum to at most $Q$. Their product is at most $Q^2/4$, attained by a common binary star. Equality requires both sizes $Q/2$ and exactly one membership on every such pair. Two words with the same binary pattern have a common everywhere-different partner, so membership depends only on this pattern. Choose any half of the binary patterns for the first row. The second takes precisely the patterns whose binary complements were omitted by the first. Each pattern has the same number of extensions, and this rule excludes every everywhere-different pair, proving sufficiency. Identical rows select exactly one of each complementary pair. Together with Section 8 this gives OneRow for all $t$, with maximum $Q\max_s G_s$.

Finally sort any alphabet-size vector by a permutation and transport words, blocks and centers along this bijection. It preserves cardinalities, agreement counts and ball membership, so it preserves maximality in both directions. In sorted order a maximizing ball pair exists for every $t$, including a common star for $t=1$. If every alphabet has at least three letters, every maximizing pair consists of balls. Transporting both conclusions back gives exactly Conjecture 3 for the unordered vector.
