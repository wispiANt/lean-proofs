# Proof guide to noncommutative AM–GM inequalities

The [statements and prior work](README.md#prior-work-and-scope) use $S=\sum_i A_i$, ordered distinct-product sums $F_m$, $W_m=F_m/(n)_m$ and $M=S/n$. In Recht–Ré (8) one averages the words before taking a norm. Replacing each word by its Gram matrix as in (9), or averaging individual norms as in Duchi’s question, changes the problem. Auxiliary symbols are local to each section.

## Zhang’s sharp block and equality coordinates

Zhang’s Conjecture 1 (p. 287) fails on the four rays in Zhao’s Theorem 2.1. For the unnormalized outer products of $e_1,e_2,e_1-e_2,e_1+e_2$, Zhao’s Proposition 3.1 gives equality at weights $\lambda(2,2,1,1)$, $\lambda>0$. He’s two-basis example gives $24/625>(1+\sqrt2)/64$, so even the optimized ray coefficient fails in general. To bound arbitrary quadruples we track both order deficits separately.

Put $P=A+D$, $E=A-D$, $Q=B+C$, $F=B-C$. In `Zhang/Bounds.lean`, a `Cert` combines positivity with the consequences of annihilating a vector. Congruence, addition and positive scaling preserve these certificates. The proofs `Data.fCert`, `Data.deficit`, `Data.couple`, `Data.zCert` and `Data.poly` give the individual square decompositions. Theorems `Data.lower` and `Data.upper` assemble them for the two deficits.

The frames in `Zhang/Frames.lean` specify every action of $P,E,Q,F$ on orthogonal vectors. For the lower endpoint the vectors are $x,y=Ex,z=Fx$. For the upper endpoint they are $x,y=Ex,z=Fy,w=Qx-(11/86)x$. This choice avoids dividing by square roots in the rigidity proof. In `Zhang/Dimension.lean` each frame's `gram` theorem proves orthogonality and gives all squared lengths relative to $x$. Dividing each vector by its length gives the orthonormal coordinates of the extremal models. Each `complement` theorem proves common invariance of the orthogonal complement.

## Four-factor Recht–Ré

Both branches use Zhang's `Cert` to track null vectors through sums and congruences.

* For four inputs, `generate_grams.py` reads the two JSON files in `reproduction/`. It decomposes $100M-I$ for each Gram matrix $M$ into rational rank-one terms. The unused empty word for the positive sign is padded by a zero row and column after decomposition. The kernel checks every entry after clearing denominators in `Gp`, `Hp`, `Gm`, and `Hm`. The generator is outside the trusted proof. `Words` and `Verify` collect all free-word coefficients in a four-way tree. `Evaluation`, `Gram`, and `Four` prove that these computations give the matrix inequalities. The reserved identity terms force the localizers to annihilate every shifted letter applied to an upper equality vector. Since the localizers sum to $4I$, each shifted letter kills that vector. For the lower endpoint the empty word already forces the vector to vanish.
* For five or more inputs, `Kernel` factors both pair kernels explicitly. `Compression` uses a matrix variance identity for the subunital row. `Expansion` counts the shifted products. `Scalar` checks homogeneous Bernstein expansions on the closed intervals, and `Spectral` transfers the scalar gaps by continuous functional calculus. `Analytic` completes the squares. The positive gap forces $Sx=x$, and the variance term then forces equal action on $x$. The negative gap is strict.
* `Norm` joins the two cases, proves sufficiency by counting ordered words, and removes the normalization.

## Cubic variance and pinching

Zhang’s last question places the cube outside the norm. For three identical scalar inputs $1$ and $N(x)=a|x|$, it reduces to $a\le a^3$, false for $0<a<1$. The rank-one normalized estimate $N(W_3)\le N(M)^3$ extends by rescaling to a common rank-one value at least one. Both $\|M\|_{op}^2N(M)$ and $N(M^3)$ scale linearly in $N$. The latter bound uses the separate prefix argument below.

Let F be the ordered distinct triple sum and c=(n−1)(n−2)/n². For S ≤ tI, [Cubic.Order](Cubic/Order.lean) proves −(n−1)t²S/(4n) ≤ F ≤ ct²S. Put

    p = 1/(n−1),   q = (n−1)/n,   Dᵢ = S−Aᵢ,   C = S−tI/2,   L = t²S/4,
    R = Σ Dᵢ Aᵢ Dᵢ,   Z₀ = Σ Aᵢ Dᵢ Aᵢ,   W(a) = Σ (Dᵢ−aC) Aᵢ (Dᵢ−aC).

Expanding the ordered sum gives F=R−Z₀. Cauchy–Schwarz on the n−1 summands of Dᵢ with weight Aᵢ gives Z₀≥pR. A second variance, with weight tI−S, gives

    qL + CSC/n − W(1) − Z₀ = Σ (Aᵢ−S/n)(tI−S)(Aᵢ−S/n) ≥ 0.

Expanding W rewrites this as (1+p)W(q) + Z₀−pR ≤ qL. Thus F≥−qL and W(q)≤q²L. Since L−CSC=S(tI−S)S≥0, we have

    4q²L−R = W(2q) + 2(q²L−W(q)) + 2q²(L−CSC) ≥ 0.

Now F≤(1−p)R≤ct²S, and q/4≤c for n≥3. This includes t=0 without division.

[Cubic.Invariant](Cubic/Invariant.lean) proves the norm step directly. For −B≤F≤B, diagonalize F. The diagonal of B in that basis dominates the absolute eigenvalues of F coordinatewise. Averaging conjugation by a single coordinate sign flip with the identity kills the corresponding off-diagonal entries without increasing N. Repeat for every coordinate. Convex combinations of left sign flips with the identity then contract each diagonal entry to the desired signed eigenvalue. This proves N(F)≤N(B). Applied to diagonalized S, contraction to one coordinate and rank-one normalization give ‖S‖op≤N(S).

For equal rank-one projections all ordered products agree. Counting triples gives equality in all three estimates. Conversely, on three one-dimensional identities the rescaled operator norm with factor $0<a<1$ would require $54a\le54a^3$, which fails.

## Dimension, rigidity and optimal exponent

Zhao’s real rigidity theorem classifies exact equality at the dimension-free endpoint and implies a strict gap for $d<n$. The argument below computes the optimum at fixed dimension over both fields. The stability estimate measures distance from the dimension-free endpoint even when $d<n$.

Assume $n\ge 2$, $d\ge 1$ and $S\le I$. For a unit vector $v$, the loss $L$ is the negative of the quadratic form of $F_2=S^2-\sum_i A_i^2$. Write $c_j=(j-1)/(4j)$ and let $e$ be the flat unit vector.

**Columns.** For each $i$ let $q_i=\|\sqrt{A_i}v\|$ and let $a_i$ be
$\sqrt{A_i}$ applied to the normalized $\sqrt{A_i}v$, using zero if $q_i=0$.
Then $A_i v=q_i a_i$, $\langle a_i,v\rangle=q_i$, and $a_i a_i^*\le A_i$.
The synthesis operator with columns $a_i$ is contractive. Project its columns
onto $v^\perp$ to get $W$. For the real matrices
$B=\operatorname{Re}(W^*W)$ and $J=\operatorname{diag}(q_i^2)-qq^t$,
`Frame.wloss` proves
$L=\langle J,B\rangle_F-\|J\|_F^2$. Parseval gives
$\|B\|_F^2\le\sum_i\|We_i\|^2\le d-1$.

**A second test for the trace.** Let $G=(I-W^*W)^{1/2}$ and let $u$ be
the normalized $Gq$, again using zero at zero. Put
$p_i=\operatorname{Re}\langle u,Ge_i\rangle$ and $D_i=\|Ge_i\|^2-p_i^2$.
Then $D_i\ge0$, $t=\sum_i p_i^2\le1$ and $p^tq=\|Gq\|$.
Consequently `Frame.witness` gives

$$\langle J,B\rangle_F=-\langle J,pp^t\rangle_F-\sum_i q_i^2D_i.$$

With $a=(d-1)/(2d)$ and $b=1/(2d)$, expand
$\|J+a pp^t-bB\|_F^2\ge0$. The mixed product $p^t Bp=\|Wp\|^2$ is
nonnegative, and $2(a+b)=1$. This gives
$L\le a^2+b^2(d-1)=c_d$ in `dim_bound`.

**Stability.** The other square gives the exact identity

$$c_n-L=\|J+pp^t/2-I/(2n)\|_F^2+\sum_i q_i^2 D_i
        +(1-t)(1+t-2/n)/4.$$

All terms are nonnegative, proving the $c_n$ bound. For $0\le\delta\le 1/(8n)$ and deficit at most $\delta^2$, the diagonal gives $|p_i^2-1/n|\le2\delta$. The off-diagonal
entries exclude opposite signs and give $|q_iq_j-1/(2n)|\le2\delta$ for
$i\ne j$. Thus $q_i\ge1/(4n)$ because $q_j\le1$. The scalar estimates
`Near.traceD` and `Near.variance` give
$\sum D_i\le16(n\delta)^2$ and $1-(\sum p_i)^2/n\le8(n\delta)^2$.

Writing $P=I-ee^*$, it follows that $\|We\|\le3n\delta$ and
$\|GP\|_F^2\le24(n\delta)^2$. Correct $X=WP+ve^*$ by its polar factor $T$.
The bound on $GP$ guarantees injectivity, and
$\|Xx-Tx\|^2\le\|x\|^2-\|Xx\|^2$ makes $Te=v$ exact.
Testing differences of basis vectors bounds the spread of the $q_i$.
Together these estimates give $\|a_i-Tu_i\|\le20n\delta$.
The residual $E_i=A_i-a_i a_i^*$ kills $v$ and satisfies $E_i^2\le E_i$.
`Frame.correct` and `Frame.residual` control $\|E_iT\|\le8n\delta$.
The rank-one terms cost at most $40n\delta$, leaving slack in the stated constant.

**Sharpness.** The columns of $I-ee^*+\sqrt z\,ee^*$ have squared norm
$1-(1-z)/n$ and give loss $(1-1/n)z(1-z)$ on $e$. Taking $z=1/2$ on
$r$ coordinates and extending by zeros proves attainment. Varying $z$ on
all $n$ coordinates forces an error of at least $|z-1/2|/n$ by the
reverse triangle inequality for operator norms. The deficit is exactly
$(1-1/n)(z-1/2)^2$.

## Two-factor invariant norms and signed equality

Sorting and trace weights adapt weighted-freewan-hayajneh and the supporting functional adapts bourin-monotone-pair, both in wispiANt/lean-proofs. For $S\ne0$, scaling by $n/\|S\|_{op}$ identifies the negative $k=1$ bound with Lai–Lim’s Theorem 4. The real equality block agrees with Zhao’s model. The higher-prefix argument tracks the cutoff and the $nk$ dimensions required by the equality blocks.

Write $a=1/n$, $c=1-a$, $T=F_2/c$, $B=S^2$, $Z_i=A_i-aS$. Let $K_k$ denote the sum of the first $k$ singular values.

The spectral definition `ky` sorts the absolute eigenvalues. `singular_eq`
and `negative_eq` verify its use and the negative-part formula against the
Gram square root. `TopCommon` uses the variational description of a top
spectral space. In an eigenbasis of $S$ the diagonal weights of $P$ lie in
$[0,1]$ and sum to $k$. Maximizing their pairing with the squared eigenvalues
fills every direction strictly above the cutoff and none strictly below it.
Since $S\ge0$, squaring preserves this ordering. This leaves exactly the
freedom within ties. The matrix equation on $A_iP$ constrains its full image.

Lai–Lim, ICML 2020, Proposition 1 (p. 5610), states $N(AB+BA)\le N(A^2+B^2)$ and $2N(AB+BA)\le N((A+B)^2)$ for every unitarily invariant norm and Hermitian $A,B$. The second inequality fails for the absolute value on scalars. Taking
$A=1$ and $B=-1$ makes its right side zero and its left side four.
The proof here uses PSD throughout and does not invoke that proposition.

The quantifier over norms also matters. [Scope.lean](Norms/Scope.lean) verifies
the scalar obstruction and a failure for unrestricted norms. Take

$$
 A_1=\begin{pmatrix}1&1\\1&1\end{pmatrix},\quad
 A_2=\begin{pmatrix}1&-1\\-1&2\end{pmatrix},\qquad
 N(X)=|x_{11}|+10|x_{12}|+|x_{21}|+|x_{22}|.
$$

Both inputs are PSD. The left average has norm $13/2$ and the right average
has norm $13/4$. No general-degree result or priority claim is intended.

### Channel proof over both fields

For projections $P,Q$ and $R=I-P$, the signed compression bound is

$$
 \operatorname{tr}((P-Q)T)
 \le \operatorname{tr}(PB)+\tfrac14 K_{\operatorname{rank}Q}(RBR).
$$

[Pair.lean](Norms/Pair.lean) stacks the $\sqrt{A_i}$ into a column $D$ and uses
the centered coordinate projections $L_i=\Pi_i-aI$. Then $D^*D=S$,
$D^*L_iD=Z_i$ and $\sum L_i^2=cI$. The map
$\Phi(Y)=c^{-1}\sum_i L_i Y L_i$ works directly over the reals, including odd $n$.

By the variance identity $T=B-c^{-1}\sum_i Z_i^2$, the mixed terms cancel.
The discarded cost is $c^{-1}\sum_i\operatorname{tr}(P Z_i(I-Q)Z_i)\ge0$.
No orthogonality is needed at this step. Put $V=DQD^*$, $W=DRD^*$ and
let $E$ project onto the range of $DQ$. [Channel.lean](Norms/Channel.lean) uses
the exact identity

$$
 c^{-1}\sum_i\|W L_i E-2 L_i V\|_F^2
 =\operatorname{tr}(\Phi(E)W^2)
 -4c^{-1}\sum_i\operatorname{tr}(V L_i W L_i)+4\operatorname{tr}(V^2).
$$

[Polar.lean](Norms/Polar.lean) constructs a partial isometry from the spectral
inverse square root on the support, including the zero case. It transports
the first term to a bound $\operatorname{tr}(CB)$ with $0\le C\le R$ and
$\operatorname{tr} C\le\operatorname{tr} Q$. Also
$\operatorname{tr}(V^2)\le\operatorname{tr}(QB)$, with equality forcing
$SQ=QS$. These facts give `signed_test` and hence the compression bound.

For the absolute prefix choose $P,Q$ from the selected nonnegative and
strictly negative eigenvalues of $T$. The tests $P+C$ and $P+Q$ both cost
at most $K_k(B)$. The coefficient $1/4$ forces $\operatorname{tr}(CB)=0$
at equality and then $\operatorname{tr}(QB)=0$. Thus $SQ=0$ and PSD forces
every $A_iQ=0$. Strict negativity excludes any selected negative direction.
The remaining variance vanishes exactly when all $Z_iP=0$.
[Dominance.lean](Norms/Dominance.lean) transfers weak majorization to the supplied
seminorm via a supporting functional, sign changes, permutations and
summation by parts. This step uses the adaptations from weighted-freewan-hayajneh and bourin-monotone-pair in wispiANt/lean-proofs.

### Reading the signed equality coordinates

For $S\ne0$ and $1\le k\le d$, use $P=0$ for the negative prefix. Equality in the squares gives
$D Z_i Q=2 L_i D S Q$. Compressing by $D^*$ and by $D^*\Pi_j$ yields
$S Z_i Q=2 Z_i S Q$ and the action equation below. Taking adjoints on the
reducing space $Q$ forces $QZ_iQ=0$. Thus one can repeat the estimate
with $R=I-Q$ at no extra cost. If $\operatorname{tr}Q<k$, a small positive
multiple of $Q$ could be added to $C$ while keeping its trace at most $k$
and increasing its score. This proves saturation of the rank without a
full-rank assumption.

The formal criterion `Blocks` is basis-free. It requires a rank-$k$
projection $Q$ reducing $S$, an inverse on its range, and

$$
 Q Z_i Q=0,\qquad A_j Z_i Q=2(\delta_{ji}-a) A_j S Q,\qquad
 4\operatorname{tr}(QB)=K_k(B).
$$

Conversely these equations give $TQ=-BQ$, hence equality. Here is the
translation to orthonormal coordinates. Take a unit
eigenvector $x$ of $S$ in $Q$ of eigenvalue $\alpha>0$. Set
$X_i=A_i x/\alpha$ and
$f_i=(X_i+(\sqrt2-1)a x)/\sqrt{2a}$.
`Model.copies` proves the Gram equations simultaneously on the whole
range of $Q$. Thus the $f_i$ form orthonormal families, mutually orthogonal
for orthogonal eigenvectors, and $x=\sqrt a\sum_i f_i$. The action equation
gives $A_jX_i=(2\delta_{ji}-a)A_jx$, so these spaces reduce every input.
In this basis $S=\alpha(2I-xx^*)$ and
$\sqrt S f_i=\sqrt{\alpha/a}\,X_i$. Substitution gives
$A_i=\sqrt S f_i f_i^*\sqrt S$ on this block. Conversely the displayed
block has these action and mean equations on its uniform direction.

One eigenvalue $2\alpha$ from each block already contributes the required
$4\sum\alpha^2$. The top-sum condition says precisely that no remaining
eigenvalue exceeds $2\min\alpha$, including those of the residual space.
The formal proof uses this top sum directly. The change to an orthonormal basis
and the description of the cutoff in terms of the residual norm explain
the same criterion without making a choice of eigenbasis part of the API.

## Three factors with the cube inside the norm

Use the same $F_3$ and coefficient $c$ as in the cubic argument.
[Count](UI3/Count.lean) uses inclusion–exclusion on the three index
collisions to recover the shared moment polynomial. [Signed](UI3/Signed.lean)
sets $T_3=F_3/c$. It suffices to prove $K_k(T_3)\le K_k(S^3)$.
The two averages are obtained by scaling both matrices by $n^{-3}$.
No normalization of the seminorm enters this step.

1. For orthogonal projections $P,Q$ of combined rank $k$, test $T_3$
   against $P-Q$. [Clip](UI3/Clip.lean), [Lift](UI3/Lift.lean) and
   [Cutoff](UI3/Cutoff.lean) split $S=tI-L+H$ at the spectral cutoff.
   Here $HL=0$ and $0\le L\le tI$. The cross-term estimate in
   [Interaction](UI3/Interaction.lean) allows $t=0$. The rectangular
   Fourier columns satisfy $C_a^*C_a=S$ even for singular inputs.
2. [Base](UI3/Base.lean) and the ten Gram modules check triangular
   decompositions with positive rational pivots. A vanishing sum of squares
   forces every pivot term to vanish. Back substitution gives the kernel
   equations for the original forms. [Rotations](UI3/Rotations.lean)
   uses cyclicity of trace and relabeling to compare expansions. The exact
   [certificate](UI3/Certificate.lean) identifies the sum over six
   permutations with 2000 times the corresponding gap, in the doubled
   score and budget convention of [Slot](UI3/Slot.lean).
3. Character orthogonality gives the convolution of $C_a^*C_b$ in
   [Kernel](UI3/Kernel.lean). [Average](UI3/Average.lean) cancels repeated
   labels, leaving $2n^2F_3$ after compression. [Sum](UI3/Sum.lean) and
   [Bridge](UI3/Bridge.lean) sum the certificate over distinct triples.
   [Embed](UI3/Embed.lean) transports the test to complex matrices while
   keeping the original real projections when the inputs are real.
4. Choose the signed test attaining the prefix. At equality $SQ=0$,
   so every $A_iQ=0$. On the positive side [Recover](UI3/Recover.lean)
   turns the off-diagonal kernel equations into zero centered variance.
   Summing squared column norms gives $(A_i-S/n)P=0$ individually.
   Thus $P+Q$ witnesses common action. Conversely, compressing both ends
   of each word gives the same trace as $S^3$ on any common maximizing
   space. [Subspace](UI3/Subspace.lean) converts the maximum into the
   cutoff description, leaving the tied eigenspace free. At full rank the
   projection must be the identity. [Theorem](UI3/Theorem.lean) applies
   Ky Fan dominance to the inequalities for all prefixes. The shared Ky Fan dominance argument adapts weighted-freewan-hayajneh and bourin-monotone-pair in wispiANt/lean-proofs.

## Four factors with projection sums

The known four-factor operator comparison bounds $W_4$ against the identity when $S\le nI$. Even a sharp scalar lower bound under this cap need not control directions where $S$ is small. The relative comparison below works because a projection acts as the identity on its support. The equality argument also needs the null-vector information.

Set $c=(n)_4/n^4$ and $T=F_4/c$. [First](UI4/First.lean) identifies the
first singular value with the operator norm. Since $S$ is PSD,
$\|S^4\|_{op}=\|S\|_{op}^4$. This transfers the existing operator
theorem and its equality condition without a projection hypothesis.

When $S$ is a projection, positivity gives $A_i(I-S)=0$ for every $i$.
Taking adjoints gives the other support identity, hence $SF_4S=F_4$.
Compress the two normalized certificates by $S$ and divide by $c$.
This gives $S-T\ge0$ and $S+T\ge0$, with $S^4=S$. For a signed
maximizer $P-Q$ of rank sum $k$,

$$
 K_k(T)=\operatorname{tr}((P-Q)T)
 \le \operatorname{tr}((P+Q)S)\le K_k(S^4).
$$

At equality the two nonnegative trace losses vanish separately.
[Projection](UI4/Projection.lean) deduces $(S-T)P=(S+T)Q=0$.
The negative kernel condition gives $SQ=0$. The positive one gives common
action on $SP$. Maximality makes $P+Q$ commute with $S$, even when $k$
exceeds its rank. Conversely [Words](UI4/Words.lean) counts the ordered
products on a commuting common space, where $T$ acts as $S^4$. This
gives the reverse prefix inequality. [Unital](UI4/Unital.lean) also
proves the identity-sum case directly. [Comparison](UI4/Comparison.lean)
uses dominance and the common factor $n^{-4}$ to pass to the averages. The shared Ky Fan dominance argument adapts weighted-freewan-hayajneh and bourin-monotone-pair in wispiANt/lean-proofs.

### Sharpness and the remaining hypotheses

Equal scalar inputs force the upper relative coefficient to be at least
$c$. For the negative side take orthogonal coordinate projections $E_i$
and a flat rank-one projection $Q$ with $QE_iQ=Q/n$. Put
$H=I+(\sqrt{\delta}-1)Q$ and $A_i=HE_iH$. [Sharp](UI4/Sharp.lean)
obtains $S=I-(1-\delta)Q$ and
$QF_4Q=-c(1-\delta)^3\delta Q$. For any $0\le b<c$, choose
$0<\delta<1$ with $b<c(1-\delta)^3$. Since $\|S\|_{op}\le1$ and
$QSQ=\delta Q$, compression contradicts the proposed lower bound with
$b$. Neither obstruction proves validity at $c$.

[Majorant](UI4/Majorant.lean) controls $G=(X-Y)^2+z^2(V-Y^2)$ by
expanding $I-G$ as the sum of $(I-X-Y)^2$, $2(X-X^2)$,
$(2-z^2)(Y-Y^2)$ and $z^2(Y-V)$. For positive contractions and
$V\le Y$, $z^2\le2$, these are positive. A kernel vector fixed by $X$
is killed by $Y$, hence by each positive summand when $Y$ is their average.
[Scalar](UI4/Scalar.lean) interpolates three Bernstein coefficients for
$1\le z\le4/3$. [Cutoff](UI4/Cutoff.lean) bounds the complementary
projection cross term and proves strict weight conditions away from the
cutoff. [Restore](UI4/Restore.lean) adds $\sum_i(f_i-x)_+$ to a scalar
score $g(x)$. Under the stated derivative hypotheses this sum with $g$
is nonincreasing between the finitely many breakpoints and continuous
across them. Endpoint equality forces each derivative bound to be tight
on the open intervals. The variable is the fourth power of the clipping
height.

[Gram](UI4/Gram.lean) checks integer pivots and symmetric entry cancellation.
[Certificates](UI4/Certificates.lean) proves six Boolean identities by
kernel reduction, three for derivative weights and three for sandwich
tables at $n=4,5,6$. The separate [cutoff executable](reproduction/Check.lean)
tests positive blocks, localizers, witnesses and trace orbits for $4\le n\le7$.
It uses the Klein group at four labels. These computations leave open the
translation to trace inequalities, the required Fourier factorization,
matrix derivative and cutoff estimates, and recovery of general equality
spaces. No unconditional general four-factor invariant seminorm estimate
follows from the current library.
