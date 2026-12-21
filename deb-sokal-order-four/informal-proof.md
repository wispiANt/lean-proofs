# Higher-order Eulerian minors through size four

[Deb and Sokal, Conjecture 1.7(a,b)](https://arxiv.org/pdf/2507.18959v1#page=12) asks for nonnegative minors of every size. We prove the assertion through size four, extending the parameter to real $r\ge1$ and determining exactly when a minor vanishes. These are numerical inequalities. We draw no conclusion about larger minors or coefficientwise signs.

## The paired theorem

Write $E$ for the triangle of equation (1.25) and $R$ for its shifted reversal. For $u>0$, take $R(u,c)=E(u,u-c-1)$ when $c<u$ and zero otherwise. Give both triangles initial row $(1,0,\ldots)$, extending the convention on pp. 8–9 for the reversal at $r=2$ by analogy. For any strictly increasing natural row and column lists $u,c$ of the same length $m\le4$, [EulerianMinors.both_four](Solution.lean) gives nonnegative determinants in both triangles. Each is positive exactly when, for every $i$,
$$
c_i<u_i \quad\text{or}\quad c_i=u_i=0.
$$
The empty determinant is one.

### Remove the initial row

Delete row zero and renumber row $n+1$ as $n$. Each new row vanishes beyond column $n$. For selected new rows $a_i$, the support condition becomes $c_i\le a_i$. If it fails at position $i$ (counting from zero), the first $i+1$ selected rows can be nonzero only in the first $i$ selected columns. Every determinant term then vanishes by the [zero block argument](DebSokal/Foundation/ZeroBlock.lean).

It remains to prove positivity on this support. Put $t=r-1$, $s_n=1+(n+1)t$. For a coefficient row $f$, extended by zero outside its range, set
$$
(Sf)_k=f_{k-1},\qquad (T_nf)_k=k f_k+(n+2-k)f_{k-1}.
$$
Starting at $(1,0,\ldots)$, the [forward update](DebSokal/Forward/Rows.lean) is $f+T_nf+(s_n-1)Sf$. The [reversed update](DebSokal/OrderThree/VariableWeights.lean) is $s_nf+T_nf$. Thus the same weight changes different terms in the two recurrences.

The proof adapts [Mao’s expansion over roots](https://arxiv.org/pdf/2608.29224v1). After dividing out positive leading coefficients where necessary, the degree-$n$ row polynomial factors as $\prod_{h=1}^n(x+\alpha_h)$ with $\alpha_h>0$. The [forward](DebSokal/Monic/Factorization.lean) and [reversed](DebSokal/OrderThree/Factorization.lean) factorizations are proved separately. To see why the roots stay negative, start with the constant polynomial one. The first update produces a linear polynomial with positive constant and leading coefficients. At each simple old root $z<0$ of $f$, either update gives $z(1-z)f'(z)$ up to a positive normalization. These values alternate in sign. The positive constant and leading coefficients give the two outer sign changes, one between the largest root and zero and one to the left of the smallest root. Thus a degree-$n$ row with $n$ distinct negative roots gives a degree-$(n+1)$ row with $n+1$ distinct negative roots.

[Rescaling](DebSokal/Forward/Rescaling.lean) multiplies each minor by a product of positive row factors and preserves both sign and vanishing.

### Minors of size at most three

The positive factor parameters give positive entries throughout the support. For three consecutive rows we can combine the [forward](DebSokal/Monic/Consecutive.lean) and [reversed](DebSokal/OrderThree/Consecutive.lean) calculations. Put $(p,q,w)=(s_n,s_{n+1},1)$ forward and $(1,1,s_n)$ reversed. Write $d=q+1-p\ge0$ and $U_i(v)=T_i+(v-1)S$. For the monic starting row $f$, define
$$
Sg=U_n(p)f,\qquad S^2h=U_{n+1}(q)Sg-Sg.
$$
After clearing positive normalization factors the second row is $wf+Sg$. Subtracting a multiple of that row from the third leaves $(w+1)Sg+wdSf+S^2h$. Thus the determinant becomes
$$
E+wdX,\qquad E=\det(f,Sg,S^2h),\qquad X=\det(f,Sg,Sf).
$$

Let $e_i$ denote the unit row at position $i$. Start with $(f,g,h)=(e_0,pe_0,pqe_0)$. For a new factor $x+a$, write $A_a=aI+S$. The [operator identities](DebSokal/Monic/Operators.lean) give the replacement
$$
(f,g,h)\longmapsto (A_af,A_ag+(1+a)f,A_ah+(1+a)(df+2g)).
$$
Let $L_a$ multiply the polynomials of all determinant rows by $x+a$ simultaneously. This preserves nonnegativity on increasing columns by the column expansion below, which works for both three and four rows. The [auxiliary form](DebSokal/OrderThree/Strictness.lean) becomes $L_aX+a(1+a)\det(f,Sf,S^2f)$. The added determinant itself evolves by $L_a$ and starts at $\det(e_0,e_1,e_2)$. Since $X$ starts at zero, both are nonnegative on increasing columns.

For any form take its value after the replacement and subtract its simultaneous lift. Applied repeatedly to $E$ with fresh positive parameters, this yields the [successive remainders](DebSokal/Monic/Expansion.lean) $I,J,K$ and then zero. In fact, assigning weights $0,1,2$ to $f,g,h$ makes every surviving term have smaller weight than before, starting at three. At the initial triple, the [first two remainders](DebSokal/Monic/Base.lean) and the [third](DebSokal/OrderThree/BaseK.lean) are nonnegative. This finite test substitutes the unit rows, expands on the four increasing triples in $0,1,2,3$ and collects nonnegative monomials in $p,q,d$ and the factor parameters. All other triples give zero. Thus [induction](DebSokal/Monic/Invariant.lean) preserves all four signs. On columns $0,1,2$ the initial $E$ equals $p^2q>0$, so the positive lift term described below gives strictness throughout the supported range.

To prove positivity for a supported pair of adjacent rows $n,n+1$, append row and column $n+2$. The resulting triple equals the pair determinant times a positive diagonal entry. For fixed columns $i<j$, this shows that the ratio of column $j$ to column $i$ increases strictly from row $j-1$ onward. Hence [arbitrary supported pairs](DebSokal/OrderThree/Pairs.lean) in this range are positive. For an earlier first row the top right entry vanishes and the diagonal entries are positive. Finally [insert rows in triple gaps](DebSokal/OrderThree/Gaps.lean) as in the four-row induction below, using positive pairs as pivots.

### Four consecutive rows

Fix rows $n,n+1,n+2,n+3$ and columns $0\le i<j<k<\ell\le n+3$. These bounds are equivalent to the four support inequalities because the columns increase strictly. Fix any monic product $f$ of $n$ such factors. Expand the determinant of its coefficient row and the next three updates by multilinearity. In either orientation the constant term $C(f)$ is the determinant obtained by applying three unit-weight updates to $f$. We hold $f$ fixed for the coefficient and endpoint calculations and abbreviate $C(f)$ to $C$. Each orientation later substitutes its own starting polynomial. For example, at $n=1$ the normalized forward row gives $x+1/r$ and the reversed row gives $x+r$. The [unit-weight reduction](DebSokal/OrderFour/Seed.lean) subtracts combinations of earlier rows, and [decoding](DebSokal/OrderFour/Decode.lean) identifies the result with the signed form called `st`.

Here is how the finite calculation proves $C>0$ for unbounded $n$. A form is an integer linear combination of four-row determinants. To describe their rows, start with $G_0=(1,0,\ldots)$ and $G_j=0$ for $j>0$. Adding a factor $x+\alpha$ replaces each vector by
$$
G'_j=(\alpha I+S)G_j+(1+\alpha)G_{j-1},\qquad G_{-1}=0.
$$
In particular $G_0$ always lists the product coefficients. The [encoding](DebSokal/Certificate/Action.lean) uses index $4d+j$ for $S^dG_j$, $0\le j<4$. Expanding this update in the four determinant rows gives the simultaneous multiplication by $x+\alpha$ and a correction grouped by powers $1,\alpha,\alpha^2,\alpha^3$ with common factor $1+\alpha$.

For an explicit way to recover the forms, put $X_{dj}=S^dG_j$. The [root identity](DebSokal/OrderFour/Jets.lean) and [shift rules](DebSokal/OrderFour/Updates.lean) give
$$
T_{n+h}X_{dj}=dX_{dj}+(h-d+j+1)X_{d+1,j}+(j+1)X_{d+1,j+1}.
$$
Start with $G_0$ and use the three row updates at $h=0,1,2$ with successive weights $1+y+ht$ forward or $1+b+ht$ reversed. Collect the determinant coefficients, sorting each term by increasing row code $4d+j$ with the permutation sign and dropping repeated rows. Here $y$ and $b$ denote the respective starting offsets.

The [transition checks](DebSokal/Certificate/Transitions.lean) identify the four coefficients of the factor correction with four successor forms, each incrementing one coordinate of a nonnegative index quadruple. There are $\binom{10}{4}=210$ quadruples of sum at most six. Beyond that range the table and its successors vanish. Thus the checked identities apply at every index. [Induction over the factor list](DebSokal/Certificate/Propagation.lean) now recovers the evaluated family from its values at the empty list. The bound six limits the auxiliary table, with no bound on the number of factors.

To generate the four successors of a form, subtract its simultaneous lift from its factor update, divide by $1+a$ and collect the coefficients of $a^0,a^1,a^2,a^3$. Proceed by increasing total index, checking equality whenever two paths reach the same state. In every surviving term at least one $j$ decreases, and the initial sum of the four $j$ indices is at most $0+1+2+3=6$. For a coefficient form $Z$ let $F_Z$ be the resulting table evaluated at the empty list. Discard any determinant containing a positive $j$ and replace $X_{d0}$ by $e_d$.

For [strictness](DebSokal/Certificate/Positivity.lean), the initial family splits into a residual family and a correction. The residual is nonnegative on ordered columns. At the starting index its value on columns $0,1,2,3$ is one. For the [simultaneous multiplication](DebSokal/OrderFour/Lift.lean) by $x+\alpha$, each column index either stays fixed with weight $\alpha$ or decreases by one with weight one. Starting from strictly increasing indices gives weakly increasing indices, and ties yield zero. To obtain a strictly increasing tuple in the old range, keep the initial consecutive block starting at zero, possibly empty, and decrease every other index by one. Its weight is positive. The successor terms for the residual are nonnegative, so this one term propagates strictness.

For the signed correction, number coordinates from zero and let $m_r$ act by $(m_rF)_u=u_rF_{u-e_r}$, taken as zero when $u_r=0$. The [factor update](DebSokal/Certificate/Families.lean) satisfies
$$
(V_aF)_u=L_aF_u+(1+a)\sum_{r=0}^3a^rF_{u+e_r},\qquad V_am_r-m_rV_a=(1+a)a^rI.
$$
Use the correction operator $Q=m_1m_3-m_2^2$. Moving $Q$ through $V_b$ gives $QV_b$ plus $(1+b)J_b$, where $J_b=bm_3+b^3m_1-2b^2m_2$. Moving $J_b$ through $V_a$ gives $J_bV_a$ plus $(1+a)ab(a-b)^2I$. Thus each pair of factor positions contributes the underlying family updated at the other positions, with multiplier
$$
(1+a)(1+b)ab(a-b)^2
$$
for the two factor parameters $a,b$. The outer marks in the commuted expression vanish at the zero index $(0,0,0,0)$. There the total correction is a sum of nonnegative multiples of squared differences, even though some intermediate entries can be signed. Adding this to the strict residual gives $C>0$.

### Forward signs

Set $y=s_n-1$. The next three offsets are $y,y+t,y+2t$. The [forward expansion](DebSokal/Forward/Expansion.lean) gives a polynomial in $y,t$ with constant term $C$. The 21 other monomials are $y^pt^q$ with $1\le p+q\le6$ and $0\le q\le3$. The [coefficient checks](DebSokal/Forward/Minors.lean) use a [decomposition](DebSokal/Forward/Correction.lean) into a residual and two square corrections. At the empty list, the residual and the families underlying the two corrections reduce to nonnegative combinations of determinants of ordered unit vectors. One correction uses the multiplier above. The [second correction](DebSokal/Forward/Square.lean) uses $Q'=m_0m_2-m_1^2$ and the same commutation rule to produce $(1+a)(1+b)(a-b)^2$ for a pair of factors. Iteration therefore gives nonnegative coefficients on the chosen columns.

Since $y,t\ge0$, the full determinant is positive, including at $r=1$. The [monic normalization](DebSokal/Forward/Monic.lean) preserves the sign because the successive row multipliers $1,s_n,s_ns_{n+1},s_ns_{n+1}s_{n+2}$ are positive.

### Reversed signs

Put $A=s_n$ and $b=A-1$. After [cancellation of earlier rows](DebSokal/Reversed/Reduction.lean), the [reversed expansion](DebSokal/Reversed/Expansion.lean) has the form
$$
C+tD_{01}+b(D_{10}+tD_{11})+b^2D_{20}.
$$
Each $D$ denotes a signed form evaluated on the same factors and columns. The [four transition proofs](DebSokal/Reversed/Propagation.lean) allow estimates on combinations of these forms.

For $0\le t\le8$, [endpoint checks](DebSokal/Reversed/SmallIncrements.lean) prove that $C+tD_{01}$ is positive and $D_{10}+tD_{11}$ is nonnegative at both zero and eight. Each expression is affine in $t$ for fixed factors, so interpolation gives the signs throughout this interval. Also $D_{20}\ge0$ and $b\ge0$.

For $t>8$, the [weight bounds](DebSokal/Reversed/LargeIncrements.lean) give $s_i\ge2i+1$ for $i<n$. The ratio of the linear to constant coefficient of the factored row equals $\sum_h1/\alpha_h$. The [reversed recurrence](DebSokal/Reversed/ReciprocalRoots.lean) bounds this ratio by $n$ by induction. Indeed, if it is at most $i$ at row $i$, the next ratio is at most $((s_i+1)i+i+1)/s_i\le i+1$.

### Finite sign checks

The following data specify the checks for both orientations. Write $u/w$ for a table supported at the single four-digit index $u$ with value the determinant of the four unit rows indexed by the digits of $w$. Omitted values vanish. For each row of the table collect equal ordered unit determinants in $F_Z-QP-Q'P'$ at each of the 210 indices. The resulting coefficients are all nonnegative. Each ordered unit determinant is itself zero or one on increasing columns. For $C$ and $C+8D_{01}$ the residual at index zero is exactly the determinant on unit rows $0,1,2,3$. The data correspond to the [constant](DebSokal/Certificate/Correction.lean), [forward](DebSokal/Forward/Tables/Increment.lean) and [reversed](DebSokal/Reversed/Corrections.lean) checks. Brackets in the forward rows denote coefficient extraction.

| $Z$ | $P$ | $P'$ |
|---|---|---|
| $C$ or $C+8D_{01}$ | $6(2000/2345)+5(1110/2345)+4(1020/1345)+82(0020/1234)+36(0030/1235)+24(0021/1234)$ | 0 |
| forward $[t]$ | $12(2000/2345)+5(1110/2345)+4(1020/1345)+48(0020/1234)+12(0030/1235)+8(0021/1234)$ | $6(0200/2345)$ |
| forward $[y]$ | $24(0020/1234)$ | 0 |
| forward $[yt]$ | $8(0020/1234)$ | 0 |
| forward $[t^2]$ | $6(2000/2345)+8(1000/1234)+(1010/1245)+6(0020/1234)$ | 0 |
| other nonconstant forward coefficients | 0 | 0 |
| $D_{10}$ or $D_{10}+8D_{11}$ | $6(1000/1234)+5(0110/1234)+4(0020/0234)$ | 0 |
| $D_{20}$ | $3(0000/0123)$ | 0 |

### Two estimates for large increments

We now bound the two combinations needed when $t>8$. We distinguish coefficient checks at the empty list from the resulting inequalities on the fixed columns after iteration at index zero. A mark records one factor position in the iteration. Commuting the mark through an update produces one additional term for that factor.

**Linear estimate.** Let $H$ be the iterated residual of $D_{10}$ at index zero. The square correction gives $0\le H\le D_{10}$. At each of $0101,0102$ set $W=2[1234]$ and $Y=2([0123]+[0124])$, taking brackets here to mean unit determinants. Set both tables to zero elsewhere. The [finite checks](DebSokal/Reversed/Linear/Check.lean) give
$$
F_{D_{01}}+m_0W\ge0,\qquad F_{D_{10}}-QP-Y\ge0
$$
coefficient by coefficient, using the $D_{10}$ row for $P$. Write $M$ for the iterated value of $m_0W$ at index zero. Then $D_{01}+M\ge0$. Commuting the mark past a factor $a$ adds $(1+a)W$. The [lift of $Y$](DebSokal/Reversed/Linear/Lift.lean) dominates this term. Shifting all four unit rows of $[0123]$ gives $[1234]$, and shifting just the first three of $[0124]$ gives $a[1234]$. Simultaneous multiplications commute, so the [induction on marks](DebSokal/Reversed/Linear/Mark.lean) bounds each of the $n$ possible contributions by $H$. Thus $M\le nH$, and the [linear bound](DebSokal/Reversed/Linear/Bound.lean) follows from
$$
D_{01}+(n+1)D_{10}\ge -nH+(n+1)D_{10}\ge0.
$$

**Quadratic estimate.** Split $D_{20}=R+B$ into a nonnegative residual $R$ and a nonnegative square contribution $B$. This time mark the fourth coordinate of the square family and call the iterated value $N$. The [residual check](DebSokal/Reversed/Quadratic/Residual.lean) verifies $3F_{D_{11}}+(2I+m_3)QP\ge0$ coefficientwise with the last table row. Iterating gives $3D_{11}+2B+N\ge0$. For a factor $a$ the extra marked term has multiplier $(1+a)a^3=(1+1/a)a^4$. The [closure argument](DebSokal/Reversed/Quadratic/Cone.lean) shows that subtracting $a^4$ times the previous family from its update still gives a nonnegative value after the remaining iterations. For an ordinary nonnegative family this removes the term that leaves all four columns fixed. For a square correction the same expansion also produces the single marks and nonnegative pair terms described above. More precisely, both $V_a$ and $V_a-a^4I$ preserve the class of nonnegative combinations of ordinary nonnegative determinant families, their $Q$ corrections and their $J_b$ terms for $b>0$. This follows by commuting the marks as above. Consequently the [fourth-coordinate induction](DebSokal/Reversed/Quadratic/Mark.lean) gives
$$
N\le \left(n+\sum_h 1/\alpha_h\right)B.
$$
Since $2+n+\sum_h 1/\alpha_h\le 2+2n\le3(n+1)$, adding the inequalities yields $3D_{11}+3(n+1)B\ge0$. Adding $3(n+1)R$ and dividing by three proves the [quadratic bound](DebSokal/Reversed/Quadratic/Bound.lean), $D_{11}+(n+1)D_{20}\ge0$.

The [Eulerian weights](DebSokal/Reversed/EulerianWeights.lean) satisfy $b=(n+1)t$. Consequently the contribution beyond $C$ is exactly
$$
t\big((n+1)D_{10}+D_{01}\big)+bt\big((n+1)D_{20}+D_{11}\big)\ge0.
$$
This specialization of the [regular-weight argument](DebSokal/Reversed/Local.lean) proves strictness for every remaining parameter.

### Arbitrary rows and restoration

Keep the four columns fixed. Write $Q$ for a minor on all four columns and $P$ for a minor on the first three. [Induct on the span](DebSokal/OrderFour/FillGaps.lean) of four supported rows. For instance, if $a<b<c<e$ and $d=c+1<e$, the [insertion identity](DebSokal/OrderFour/Identities.lean) is
$$
Q(a,b,c,e)P(b,c,d)=Q(a,b,c,d)P(b,c,e)+P(a,b,c)Q(b,c,d,e).
$$
Both quadruples on the right have smaller span. The first product is nonnegative even if its last column is out of range. The second product and the pivot $P(b,c,d)$ are positive by support, the shorter-span induction for $Q(b,c,d,e)$ and the triple result for the pivots. The two other insertion identities handle gaps in the middle or at the start. With no gaps the consecutive-row proof applies.

[Restore the initial row](DebSokal/Recurrence/Restore.lean). If selected without column zero, it vanishes on the chosen columns. If both are selected, expansion at the upper left leaves the smaller determinant with positive cofactor sign. If row zero is absent, only the index shift remains. This proves the paired criterion via [forward_four](DebSokal/Eulerian/Main.lean) and [shifted_four](DebSokal/Eulerian/Definitions.lean).

## The literal reversal

[EulerianMinors.zero_row](Solution.lean) instead uses the reversed entry only when $c<u$ and zero elsewhere. This guard avoids truncated subtraction at out-of-range indices. If row zero is absent, every chosen entry agrees with the paired theorem and its exceptional diagonal case is impossible. If row zero is selected, the entire selected row is zero and $c_i<u_i$ fails there. Thus the determinant is always nonnegative and is positive exactly when $c_i<u_i$ everywhere.
