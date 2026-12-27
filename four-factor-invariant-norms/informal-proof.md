# Proof guide for the four-factor comparison

Use the notation of the [statement](README.md). The two ingredients for the
seminorm inequality are a signed trace estimate and Ky Fan dominance. In
particular, an operator norm estimate alone controls only the first prefix.

## Dilation and frequencies

Stack the positive square roots of the inputs into a block column $D$. With
$E_i$ the coordinate projections we have $D^*E_iD=A_i$ and $D^*D=S$.
Put $X=DD^*$ and

$$
T(X)=c^{-1}\sum_{i,j,k,l\text{ distinct}} E_i X E_j X E_k X E_l.
$$

Word reversal shows that $T(X)$ is Hermitian. Multiplying out gives
$D^*T(X)D=F_4/c$. For a Hermitian matrix the sum of its first $k$ singular
values is obtained by choosing eigenvectors with the largest absolute
eigenvalues and assigning their signs. Thus we test the compression against
$J=P-Q$ where $P,Q$ are orthogonal projections with mutually orthogonal
ranges and total rank $k$. Here we truncate $k$ at the dimension. Write $B=DJD^*$, so $-X\le B\le X$. The needed
bound is $\operatorname{tr}(BT(X))\le K_k(S^4)$.

For real inputs first embed these equations and tests into complex matrices.
Over the complex numbers let $L_a$ multiply each block by the corresponding
character of the label group, and $X_a=L_aXL_a^*$. Use cyclic labels except
for the four-label trace certificate, which uses the Klein group. Then

$$
T(X)=\sum_{a,b,d}C_b[a,d]X_aX_bX_d. \tag{3}
$$

For $w=(a,b-a,d-b,-d)$ let $r$ count zero components and let $p$ count
indices $j=2,3,4$ with $w_1+w_j=0$. Put $m=n-1$ and $L=m(n-2)(n-3)$. Then

$$
L C_b[a,d]=n^3 [r=4]-n^2\binom r2+np+2nr-6.
$$

Indeed the character sum over distinct labels is inclusion-exclusion over
partitions. A block gives $n$ precisely when its frequency sum vanishes,
and zero otherwise. The five terms correspond to four singletons, one pair,
two pairs, a triple and a single block. The formula also shows symmetry in
the outside variables. Summing over any one of $a,b,d$ forces two consecutive
labels to coincide, hence gives zero.

See [Dilation](Four/Dilation.lean), [Expansion](Four/Expansion.lean),
[Coefficients](Four/Coefficients.lean) and [Klein](Four/Klein.lean).

## Relative bounds

Let $u$ average the basis vectors with nonzero index, $q=e_0-u$,
$z=n/(n-2)$ and $w_b=q+z(e_b-u)$ for $b\ne0$. Substitution gives

$$
C_0=qq^*+R_0,\qquad C_b=-w_bw_b^*/m+R_b\quad(b\ne0).
$$

On the indices outside $\{0,b\}$ the remainder has entries
$n([a=d]+[a+d=b]-2/|\{0,b\}^c|)/L$, and vanishes elsewhere. It is
$2n/L$ times the projection onto mean-zero vectors symmetric under
$a\mapsto b-a$ there. In particular it is positive. The remainders sum to
$z^2/m$ times the projection onto mean-zero vectors supported off zero.

Normalize $0\le X\le I$ and let $Y$ average the $X_b$ for $b\ne0$.
Each of the positive and negative parts of this decomposition is bounded
by replacing its middle factors by $I$. The bounds agree since $\sum_b C_b=0$.
Their value is $G=(X-Y)^2+z^2(\operatorname{avg}_{b\ne0}X_b^2-Y^2)$. For
$n\ge7$, $z^2\le2$ and

$$
I-G=(I-X-Y)^2+2(X-X^2)+(2-z^2)(Y-Y^2)
       +z^2\operatorname{avg}_{b\ne0}(X_b-X_b^2)\ge0.
$$

For $n=4,5,6$ the sandwich tables supply positive Gram decompositions of
$I-T(X)$. Complementing all the variables negates the cubic by the vanishing
sums above, giving the other sign. Scaling by $\|DD^*\|=\|S\|$, then
compressing by $D$, gives the two asserted bounds. Zero data are immediate.
Taking $A_i=I/n$ in positive dimension attains the upper constant.
For the lower side let $Q$ project onto the constant vector in dimension $n$,
let $E_i$ be the coordinate projections and put
$H=I+(\sqrt{\delta}-1)Q$, $A_i=HE_iH$ for $0<\delta\le 1/2$.
Then $S=I-(1-\delta)Q$ has norm one. For distinct adjacent labels,
$E_iH^2E_j=-(1-\delta)E_iQE_j$. Using $QE_iQ=Q/n$ in each word gives

$$
QF_4Q=-c(1-\delta)^3\delta Q,\qquad QSQ=\delta Q.
$$

Given any smaller nonnegative coefficient $b<c$, choose $\delta$ small enough
that $b<c(1-\delta)^3$. Compression by $Q$ contradicts the proposed lower
bound with $b$. This proves optimality without asserting attainment on the
negative side. See [Sharp](UI4/Sharp.lean).

See [Factor](Four/Factor.lean), [Complement](Four/Complement.lean),
[Sandwich](Four/Sandwich.lean) and [Certificates](UI4/Certificates.lean).

## Spectral comparison and equality for eight or more labels

Order the eigenvalues $x_j$ of $S$ decreasingly and fix a positive rank
within the dimension. Starting at $t=x_k^4$, clip the spectrum at
$h=t^{1/4}$ by multiplying column $j$ of $D$ in that eigenbasis by
$\min(1,\sqrt{h/x_j})$, using 1 at zero. Denote the resulting matrices
by $D_t,X_t,B_t$ and put $g(t)=\operatorname{tr}(B_tT(X_t))$.
If the starting cutoff vanishes, so does the clipped column map. Otherwise
divide each clipped input by $h$. Their sum is at most $I$, so the inherited
[normalized bounds](Recht/Norm.lean) place their ordered sum between
$-cI$ and $cI$. Testing the upper and lower bounds on $P$ and $Q$ respectively
and restoring the fourth power gives $g(t)\le kt$.

Off the breakpoints, each active column ($x_j^4>t$) contributes at most
one to $g'(t)$. Here is the certificate argument for that estimate.
Divide $X_t,B_t$ by $h$ and call the results $X,B$ for this paragraph.
An active column divided by $\sqrt h$ is a unit vector $v$ with $Xv=v$.
Write $y=Bv$ and polarize $T$ by filling its three slots in order.
Differentiating the two outer factors and the three inner slots, and
rotating the trace, reduces the estimate to

$$
\operatorname{Re}\langle v,T(X)y+2T(X,X,B)v+T(X,B,X)v\rangle\le4. \tag{6}
$$

Indeed $h^4=t$ and the derivative of the column scale divided by that
scale is $1/(8t)$. Inserting the frequency decomposition makes the
left side a quadratic in $z$ with the remaining operators held fixed.
For its gap from 4, the three rows of weights
$(36,36,36),(36,42,48),(36,48,64)$ applied to the constant, linear and
quadratic coefficients give nonnegative Gram forms. Dividing by 36 gives
the Bernstein coefficients on $[1,4/3]$. Their interpolation weights are
$(1-s)^2,2s(1-s),s^2$ for $s=3(z-1)$. This covers $n\ge8$.
The vanishing conditions force $X_av=0$ for all $a\ne0$ at equality.

Consequently $g(t)+\sum_j(x_j^4-t)_+$ is nonincreasing, using continuity
at the finitely many breakpoints. At the sum of the fourth powers the clipping is
gone. At the starting cutoff the resulting upper bound is $K_k(S^4)$.
Equality forces saturation on each active column away from the breakpoints.
For every eigenvalue strictly above the starting cutoff, take a regular point
between the corresponding fourth powers. Positive clipping preserves the
kernel of each translate. Character inversion as described below therefore
gives $A_iH=SH/n$ for the projection $H$ onto all these higher eigenspaces.

At a zero starting cutoff this gives $A_i=S/n$, since the inputs kill
the kernel of $S$. Otherwise equality forces the two nonnegative traces
of the normalized certificate gaps to vanish. The lower gap has trivial
kernel, so $Q=0$. The upper gap gives $RA_iRP=RSRP/n$ with $R$ the
starting clipping multiplier. Put $Z_i=A_i-S/n$. We have $Z_iH=HZ_i=0$
by self-adjointness, and $R-I$ is supported on $H$. Thus $RZ_iR=Z_i$
and $A_iP=SP/n$. See [Base](Four/Base.lean) and [SmallLarge](Four/SmallLarge.lean).

See [DerivBound](Four/DerivBound.lean), [DerivSlope](Four/DerivSlope.lean),
[Calculus](Four/Calculus.lean), [Moving](Four/Moving.lean) and
[LargeEquality](Four/LargeEquality.lean).

## Four through seven labels

Translate $T$ by replacing every $X_a$ by $X_{i+a}$ and call the result
$T_i$. Decompose each $X_i=U_i+V_i+W_i$ into positive terms. Write
$D_i=U_i+V_i$, $K_i=(I-X_i)_+$ and $H_i=(X_i-I)_+$. The trace certificate
gives the following bound, suppressing $i$ inside the right-hand sum.

$$
20\sum_i\operatorname{tr}((U_i-V_i)T_i)\le
\sum_i\operatorname{tr}\big[D(20X^3+78K-46K^2+16K^3)
 +W(20H^3+55H^2+60H)+8DW\big]. \tag{8}
$$

At equality $V_i=0$ and $X_jU_i=0$ for $j\ne i$. The integer tables
encode Gram matrices. Fraction-free elimination checks their positivity.
The expansion groups trace words under cyclic permutation, adjoint and
label symmetries. Exact cancellation is checked separately for each size.
[CertLDL](Four/CertLDL.lean), [CertOrbit](Four/CertOrbit.lean),
[CertPacked](Four/CertPacked.lean) and [CertSharp](Four/CertSharp.lean)
connect these computations to [SmallGoal](Four/SmallGoal.lean).

To see the spectral consequence take the translates of the compressions of
$P,Q,I-P-Q$ by $D$ and scale to cutoff 1. For a scaled translated column
$C$ put $X=C^*C$ on the input space and write $E=P+Q$, $R=I-E$.
Use $K=(I-X)_+$ and $H=(X-I)_+$ on this space. Rotating the trace gives

$$
\operatorname{tr}(D_iW_i)=\operatorname{tr}(EXRX)
\le\operatorname{tr}(EK^2)+\operatorname{tr}(R(H^2+2H)).
$$

Indeed $X=I-K+H$ and $ER=0$. The two square terms in
$\operatorname{tr}(E(H-K)R(H-K))$ are bounded by
$\operatorname{tr}(EK^2)$ and $\operatorname{tr}(RH^2)$ because projections
are contractions. Since $KH=0$ and $E=I-R$, the signed mixed terms sum
to $2\operatorname{tr}(RKRH)\le 2\operatorname{tr}(RH)$ by $RKR\le R$.
See [Cutoff](UI4/Cutoff.lean).

Substitution bounds the weights on $E,R$ respectively by
$20(1+(x^4-1)_+)$ and $20(x^4-1)_+$. The first bound is strict below
1 and the second strict above 1. Rescaling to cutoff $h>0$ and dividing
out the identical translates gives

$$
\operatorname{tr}((P-Q)F_4/c)\le kh^4+\sum_j(x_j^4-h^4)_+. \tag{9}
$$

Here $x_j$ again denote the eigenvalues of $S$. Rank zero gives zero on
both sides of the prefix comparison. For $x_k>0$ take $h=x_k$. The right
side equals $K_k(S^4)$. Equality forces equality in (8), so each translated
column kills $Q$ and every other translated column's adjoint kills its image
of $P$. Undoing the scaling and inverting the characters gives $SQ=0$
and $A_iP=SP/n$.

If $x_k=0$, the prefix already sums all fourth powers. Use the positive and
negative spectral tests for the compressed matrix within the support of $S$.
They dominate the original signed trace, with total rank at most the support
rank. Apply (9) with this new rank and the smallest positive eigenvalue as
cutoff, or 1 for empty support. The result is at most the full sum.
Equality forces the new tests together to fill the support. Their negative
part is killed by every column, and every column vanishes off the support.
Consequently the annihilation equations hold for whole columns, giving
$A_i=S/n$ everywhere.

See [SmallCost](Four/SmallCost.lean), [SmallRank](Four/SmallRank.lean),
[SmallTrace](Four/SmallTrace.lean) and [SmallEquality](Four/SmallEquality.lean).

## Returning to the inputs

If $Xv=xv$ for $x>0$ and all nonzero translates kill $v$, character
inversion gives $D^*E_iv=D^*v/n$. Thus $D^*v/\sqrt x$ is an eigenvector
of $S$ on which every input acts by $x/n$. Equivalently, for the translated
columns $C_j=L_jD$, vanishing of $C_j^*C_0P$ at every nonzero frequency
makes all $A_iP$ equal by character inversion. These equations descend to
the base field.

In either size range equality gives common action on the original
$E=P+Q$, already of rank $k$. Indeed $SQ=0$ forces $A_iQ=0$ by positivity,
or else all inputs agree everywhere. In the former case $F_4Q=0$, in the
latter $F_4=cS^4$, so $\operatorname{tr}(QF_4)\ge0$ in either case.
Common action removes the two outside letters in the compression by $E$.
The remaining two-factor sum divided by $(n-1)/n$ equals
$S^2-\frac{n}{n-1}\sum_i(A_i-S/n)^2\le S^2$.
Conjugating by $SE$ and taking traces gives

$$
K_k(S^4)=\operatorname{tr}((P-Q)F_4)/c
\le\operatorname{tr}(EF_4)/c\le\operatorname{tr}(ES^4)\le K_k(S^4).
$$

Thus $E$ maximizes the trace. The spectral threshold condition forces $E$
to contain the eigenspaces above the cutoff and avoid those below it,
so $E$ commutes with $S$ even at ties. Rank zero uses the zero projection.
Conversely on a common maximizing space commuting with $S$ each distinct
word acts by $(S/n)^4$, giving equality by the trace test.
See [SmallCommon](Four/SmallCommon.lean), [SmallTop](Four/SmallTop.lean)
and [Words](UI4/Words.lean).

Finally Ky Fan dominance passes the prefix inequalities to every two-sided
invariant seminorm. Dividing by $n(n-1)(n-2)(n-3)=cn^4$ gives the sampling
form. See [Conclude](Four/Conclude.lean), [Result](Four/Result.lean)
and [Dominance](Norms/Dominance.lean).
