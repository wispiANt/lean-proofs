# Four draws from four positive semidefinite matrices

## Counting the repeated words

Fix an ordering $A,B,C,D$. Write $\tau_w$ for the operator norm of a word
and put $L=\tau_{ABCD}$. The bar operation exchanges $A,D$ and $B,C$ in place.
Define $F=\sum_w c_w(\tau_w+\tau_{\bar w})$ by the following table.

| Word | AAAA | BBBB | AAAB | AABA | AABB | ABBA | ABAB | AABC | AABD | ABBC | ABBD | BABC | ABCA |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Weight | 1 | 1 | 12 | 12 | 6 | 6 | 6 | 16 | 8 | 8 | 4 | 24 | 12 |

It suffices to prove $4F\ge927L+H$ in each ordering. Indeed the average
of $F$ over permutations is $256W-24D$. To check this, group by equalities
between positions and identify a pattern with its reverse, since adjoints
preserve norms. A pattern using $j$ labels has $4!/(4-j)!$ assignments.
Double this if the reversed equality pattern differs. The ten classes
represented by AAAA, AAAB, AABA, AABB, ABBA, ABAB, AABC, ABBC, ABAC and
ABCA have sizes $4,24,24,12,12,12,48,24,48,24$. These are exactly the total
weights by class including barred words. Average.lean expands this identity
on sums over relabelings. Thus $4(256W-24D)\ge927D+H$, as required.

## A hypothetical violation

Restriction of scalars preserves positivity and every ordered product norm,
so work over the reals. The pure words give $F\ge4H$ by self-adjointness.
Thus a strict violation requires $L>0$. Scale all letters by $L^{-1/4}$.
The violation becomes $4F<927+H$, so $15H<927$ and every norm is below 4.

Take a unit vector $y$ attaining the product norm and put $x=ABCDy$.
Then $x$ is unit and $DCBAx=y$ because the latter vector has norm at most
one and inner product one with $y$. The successive images form the cycle

$$
x\xrightarrow A u\xrightarrow B p\xrightarrow C s\xrightarrow D y
\xrightarrow D v\xrightarrow C q\xrightarrow B r\xrightarrow A x .
$$

Moving letters across the inner product gives
$\langle x,x\rangle=\langle u,r\rangle=\langle p,q\rangle
=\langle s,v\rangle=\langle y,y\rangle=1$.
Put $e=\langle u,p\rangle$, $f=\langle v,q\rangle$ and $z=\sqrt{e/f}$.
Both $e,f$ are positive since $Bu,Cv$ are nonzero and the forms are positive.
Reversing the path inverts $z$.

For $T\ge0$, $M=M^*$ and $TM=XY$, factor $T=R^*R$. The self-adjoint
$RMR^*$ has norm equal to its spectral radius, which is unchanged on
cycling factors to $YX$. Consequently

$$
\langle Tw,MTw\rangle\le\|YX\|\langle w,Tw\rangle.
$$

Apply this with $(T,M,w)=(A,ABA,r)$ and $(C,BAB,v)$. Writing
$h=\langle r,x\rangle$, the first gives $e\le h\tau_w$ for
$w=AAAB,AABA$ by choosing $X=AAB,Y=A$ or $X=AABA,Y=I$.
The second gives $h\le f\tau_{BABC}$. Thus each $\tau_w\tau_{BABC}\ge z^2$.
Also $AABCv=u$ and $DDCBu=v$, so $\tau_{AABC}\tau_{DDCB}\ge1$.

## The finite identity

Use the eight cycle vectors and the extra images listed in Values.lean.
A name denotes a vector even when two of the vectors coincide. The 17 basic
forms are their Gram matrix $G$, its cycle restriction $g$ weighted by each
of the 13 word norms and by $z$, and the forms
$\langle Ti,T^2j\rangle$ for $T=A,B$ on the indicated sublists.
Add each form to its counterpart on the reversed path. This sum convention
doubles the usual average. Entries.lean uses symmetry and, for $G$, invariance
under the reflection of names.

Blocks.lean constructs 35 positive semidefinite tests. Positivity can be
checked separately before adding the two orientations.

* Eleven tests use $4\tau_w\le\sum_{T\text{ in }w}\|T\|^4$ with multiplicity,
  by submultiplicativity and scalar AM–GM.
* For a word $IJKL$, on combinations $a,b$ of the endpoint lists the
  two-list test gives $\tau_w(\|a\|^2+\|b\|^2)+2\langle JIa,KLb\rangle$.
  This is nonnegative by the norm bound. For a palindrome $IJJI$ the smaller
  test is $\tau_w\|a\|^2-\|JIa\|^2$. Moving the factors across the inner product
  gives $\|JIa\|^2=\langle a,IJJIa\rangle\le\tau_w\|a\|^2$.
  Together these give 13 tests.
* Each of $A,B$ gives three tests. The first uses $4T-T^2\ge0$.
  The next applies the positive form of $T$ to $a+Tb$.
  The last expands $\|Ta+T^2b\|^2$ and increases the final term to
  $\|T\|^4\|b\|^2$.
* Four two-by-two scalar tests tensored with $g$ use $zz^{-1}=1$ and the
  three product inequalities just proved. Each off-diagonal coefficient
  squared is at most the product of the diagonal coefficients.
* The last test is the Gram matrix weighted by $4(927+H-4F)$, strictly
  positive on the first cycle vector under the assumed violation.

For the exact combination see Identity.lean. Each multiplier pairs with
the corresponding test by summing entrywise products. A centered test
uses vectors minus the first vector before pairing. Signed terms vanish by
the five unit inner products and self-adjointness. There are 17 additional
nonnegative pairings on differences for the basic forms. Divide every entry
of `mF` in Tables.lean by four, exactly. Subtract one from its first diagonal
entry to obtain `smallF`. Write $S$ for the signed sum, $P$ for the sum of
the 35 pairings using `smallF` for the last test, and $b$ for that test's
first diagonal entry. With $R$ the residual sum except for $G$ and $R_G$
its remaining pairing, the identity is

$$
4(S+P+b)+2R+R_G=0.
$$

The different factors account for transpose and reflection. Sparse.lean
accumulates integer coefficients by entry key and proves that zero totals
imply zero evaluation for every assignment. This checks the identity without
assuming any numerical values for the path.

For positivity, Kernel.lean checks the triangular arrays by fraction-free
elimination. With pivot $p>0$, row tail $r$, trailing matrix $C$ and previous
pivot $d>0$ (initially one), the next array is $(pC-rr^t)/d$. All divisions
are exact. Multiplying the pairing by $p$ gives the form on $p x_0+\sum r_i x_i$
plus $d$ times the next pairing. Induction proves nonnegativity for any
positive symmetric bilinear form. The modified last multiplier also passes.
Thus $S=0$, $P,R,R_G\ge0$ and $b>0$, a contradiction.

## Equality

Let $m_i=\|A_i\|$ and $P_0=\prod_i m_i$. Submultiplicativity and AM–GM
give $D\le P_0\le H$. Hence $D\le W$, and equality forces $D=P_0=H$.
Equality in AM–GM forces all four norms to coincide. In dimension zero
both averages vanish. In positive dimension a zero common norm makes
every unit vector a witness. Otherwise divide by the common norm and use
the contraction argument below with zero error to get a common fixed vector.
Conversely a common unit eigenvector at the common norm $a$ gives norm
$a^4$ for every product by evaluating it on that vector and using the upper bound.

## Stability

Assume $H=1$ and $\epsilon=1024(W-D)<1$. Then
$0<1-\epsilon\le D\le P_0\le1$. For each $i$, applying AM–GM with the
other three norms and 1 gives
$\prod_{j\ne i}m_j\le(5-m_i^4)/4\le2-m_i$.
Thus $1-\epsilon\le1-(m_i-1)^2$.

Choose an order of norm at least $D$ and replace each factor by
$B_i=A_i/m_i$. The normalized product has norm at least $1-\epsilon$.
Starting at a unit maximizing vector $y$, apply the four factors right to
left. A positive contraction satisfies
$\|Bx-x\|^2\le\|x\|^2-\|Bx\|^2$. Indeed, test positivity on $x-Bx$
and use $\operatorname{Re}\langle B^2x,Bx\rangle\le\|Bx\|^2$ to obtain
$\|Bx\|^2\le\operatorname{Re}\langle Bx,x\rangle$. Expand the squared distance.
The squared step lengths therefore sum to at most $2\epsilon$ and their
sum is at most $3\sqrt\epsilon$ by Cauchy–Schwarz. Since $I-B_i$ is a
contraction, $\|B_i y-y\|$ is at most the distance traveled before its
step plus that step. Rescaling costs at most another $\sqrt\epsilon$,
giving the claimed simultaneous bound.
