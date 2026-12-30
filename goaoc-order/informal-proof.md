# Counting extensions to compare sampling probabilities

Let $\mu$ be a Borel probability measure on the plane assigning zero mass to every line. Write $p_\mu(T)$ for the probability that $n$ independent samples realize the unlabelled oriented order type $T$. For $n\ge 2^{88}$ we will find distinct realizable types $T,U$ with

$$
p_\mu(T)>F p_\mu(U),\qquad F=n^{n/30}.
$$

The idea is to prescribe the order types of two overlapping parts of the sample. We will count many more ways to complete two different prescriptions than to repeat either one. Independence over the overlap makes such a disparity impossible if all labelled types have comparable probabilities.

## 1. From joint events to counts

Write $[abc]=\det(b-a,c-a)$. A simple drawing has distinct points and no collinear triple. Its *word* records the truth of $[abc]>0$ on all ordered triples of labels. Swapping two arguments recovers negative signs. The cell of a word consists of the simple drawings with that word. The orbit of a simple drawing is the union of the cells obtained by permuting labels.

All these events are Borel. Simplicity uses finitely many inequalities on coordinates and determinants, and even matching an arbitrary drawing involves only finitely many permutations and tests. Points have mass zero because each lies on a line. Split off a fresh coordinate in the finite product law. Almost surely it misses any specified earlier point, and given two distinct earlier points it misses their line. Fubini and finite intersection give almost sure simplicity at every size.

Split the labels into $h$ shared anchors and two ordered blocks of $k$ points. A *flag* prescribes a word on the anchors and one block. For flags $A,B$ let $N(A,B)$ count the realizable simple words on all $n=h+2k$ labels that restrict to $A$ on the first part and $B$ on the second. Both restrictions can be read from the full word. Each word counts once, however many drawings realize it.

For anchor sample $x$ let $a(x),b(x)$ be the probabilities that a fresh block gives $A,B$ respectively. These bounded measurable functions are integrals over sections. The split preserves the product law. Hence the joint probabilities for $(A,A),(A,B),(B,B)$ are

$$
X=\int a^2,\qquad Y=\int ab,\qquad Z=\int b^2
$$

under the anchor law. Integrating $(sa-tb)^2$ gives $s^2X+t^2Z-2stY\ge0$. Taking $(s,t)=(Y,X)$ gives $Y^2\le XZ$ when $X>0$. For $X=0$, taking $(Z+1,Y)$ forces $Y=0$.

Now use almost sure simplicity to express each probability as a sum of cell masses over its extensions. Let $L,U_{\max}$ be the smallest and largest masses among all realizable words. There are finitely many, with total mass one. We have

$$
L N(A,B)\le Y\le U_{\max}\sqrt{N(A,A)N(B,B)}. \tag{1}
$$

If $L=0$, its whole orbit has mass zero by permutation invariance. Some orbit has positive mass, proving the claim. We may assume $L>0$. No lower bound on the mass of a geometric neighborhood is needed.

## 2. Shared anchors and two flags

Set
$$
k=\lfloor(n+1)/10\rfloor,\quad h=n-2k,\quad
m=h-6k,\quad r=\lfloor k/4\rfloor.
$$
Thus $10k-1\le n\le 10k+8$, so $2k-1\le m\le 2k+8\le 3k$. Use the cubic $P(t)=(t,t^3)$, for which

$$
[P(a)P(b)P(c)]=(b-a)(c-a)(c-b)(a+b+c).
$$

For $1\le i,j\le k$ place the two families of sites at $P(a_i),P(b_j)$, where $a_i=10k+i$ and $b_j=30k+j$. Use $m$ anchors $C_\ell=P(-40k-\ell)$ for $2\le\ell\le m+1$. In particular $P(a_i),P(b_j),C_{i+j}$ are collinear. This covers every sum from $2$ through $2k$ and leaves at most nine extra negative anchors.

The remaining $6k$ anchors are the vertices of a small triangle around each site. Flag $A$ uses the anchors with the first family of sites and flag $B$ uses them with the second. For each family require the following strict sign conditions, called `Protected` in [Equal.lean](Equal.lean).

* Every site lies strictly inside its own positively oriented triangle.
* For two distinct sites and any anchor, the line through one of the sites and that anchor has the other site and all vertices of its triangle strictly on one side.
* For three different indices, the line through two sites has the third and all vertices of its triangle strictly on one side.
* At a site of index $i$, the signs towards a vertex of triangle $j$ followed by a vertex of triangle $l$ are uniform over the two vertex choices whenever $i,j,l$ are distinct.

To achieve this, start with offsets $(1,0),(-1,1),(0,-1)$ times a common small positive scale. The triangle surrounds its site. Three distinct positive cubic sites are noncollinear. Two sites in the same family and a negative anchor also have nonzero determinant, since the sum of their parameters is negative for the first family and positive for the second. Thus the strict comparisons needed at distinct limiting sites persist by continuity. For an anchor at a vertex of one of the two triangles, use the line through that vertex and its own site. Its direction is the fixed offset. Every chord joining distinct positive cubic sites has positive finite slope and misses all three offset directions. The other triangle therefore lies strictly to one side for small scale. Finiteness makes one scale suffice.

We still need both flags to be in general position. Keep the sites and negative anchors fixed and interpolate each triangle vertex towards a distinct cubic point of parameter $-(100k+s+1)$, with $s$ its zero-based anchor label. At the far endpoint all parameters in either flag are distinct and no three sum to zero. Indeed a far parameter dominates even two positive ones, and the remaining cases follow from the same parameter ranges above. Along the interpolation, each determinant on distinct labels is a polynomial of degree at most two, nonzero at the far endpoint. Factoring out its first nonvanishing power shows it is nonzero for all sufficiently small positive times. The strict sign conditions persist. This gives both flags with the same anchors.

## 3. Bounding the number of equal extensions

Fix either flag $D$. Choose one realization of each word counted by $N(D,D)$. Write $u_i,v_i$ for the points of index $i$ in the two blocks. Both lie inside triangle $i$ in every realization because the edge tests are prescribed. A sign shared by three vertices of a triangle transfers to its interior. Indeed for a positive triangle $abc$ and interior $x$,

$$
[abc][uvx]=[bcx][uva]+[cax][uvb]+[abx][uvc],
$$

with positive coefficients on the right.

All triples except those containing some pair $u_i,v_i$ have fixed signs. Triples in a single restriction are immediate. For two sites of different indices and one anchor, use the second condition of Section 2. The point in the other triangle can be replaced by either copy without changing the sign. For three distinct indices, two labels are in the same block. Use the third condition to replace the third point by its copy in that block. Repeated labels give determinant zero, and rotation and exchange cover all orderings.

Fix $i$, write $u=u_i,v=v_i$, and choose a reference anchor $z_0$. Record the sign of $[uvz_0]$ and the number of other anchors $z$ with
$$
d(z)=\frac{[uvz]}{[uz_0z]}>0.
$$
There are at most $2h$ such records. To see why the record works even across different realizations, observe that
$$
d(z)-d(w)=\frac{[uvz_0][uzw]}{[uz_0z][uz_0w]}.
$$
The flag and reference bit fix all comparison signs. In the formalization the quotient at the reference is defined to be zero by division by zero, so the positive set has size at most $h-1$. The number of positive values therefore determines exactly which ones are positive. The denominator signs are fixed, so the record recovers the side of every anchor relative to $uv$.

Every other triangle with all three vertices on one side forces both its points to that side. At most one other triangle can have vertices on both sides. Otherwise choose positive and negative vertices $b,d$ of one and $c,e$ of another. Translate the origin to $u$. The two vectors
$$
-[uvd] (b-u)+[uvb] (d-u),\qquad
-[uve] (c-u)+[uvc] (e-u)
$$
are each parallel to $v-u$, so their determinant is zero. Expanding gives a sum of four strictly positive coefficients times determinants all of the same strict sign by the last condition of Section 2. This is impossible.

The anchor signs identify the exceptional triangle if present. Two bits record the sides of its two points, with both bits false in its absence. The $k$ records determine every ordered triple, hence identify each chosen word. This proves
$$
N(A,A), N(B,B)\le (8h)^k. \tag{2}
$$

## 4. Encoding independent choices in mixed extensions

Use $A$ on the first block and $B$ on the second. Shift each site vertically by a common small positive scale $\delta$ times a signed displacement. The first $r$ indices in each family are controls. Give control $j$ displacement $-j$ in the first family and $+j$ in the second. For every remaining site choose an integer $u$ independently in $\{0,\ldots,r\}$.

For a free site with parameter $a$ let $B_0$ be the base of the opposite family, either $30k$ or $10k$. Use displacement magnitude
$$
f(u+1/2),\qquad
f(t)=\frac{t(2a+B_0+t)}{a+2B_0+2t}.
$$
The sign is positive for the first family and negative for the second. This function is strictly increasing for $t\ge0$. Indeed for $0\le s<t$ the numerator after clearing the positive denominators in $f(t)-f(s)$ is
$$
(t-s)\big(pq+q(s+t)+2st\big),\qquad p=2a+B_0,\quad q=a+2B_0.
$$

Pair the free site of index $i$ with opposite control $j$, of parameter $b=B_0+j$, and anchor $C_{i+j}=P(-a-b)$. If the signed displacements are $x,y$ in this order, their determinant with the anchor becomes
$$
\delta\big((2a+b)y-(a+2b)x\big).
$$
For the first family the result is positive precisely when $f(u+1/2)<f(j)$, or $u<j$. For the second family read the negative sign instead. Equality is excluded by the half-integer. As $j$ runs from $1$ to $r$ this recovers $u$, including both endpoints. In zero-based Lean indices the test is $u\le j_{\mathrm{Lean}}$.

There are finitely many choices. Take one positive scale small enough to preserve all strict signs in both flags for every choice. Some unused mixed triples may still be collinear. For each choice interpolate the whole drawing towards distinct positive cubic sites as in Section 2. A sufficiently small positive time gives a simple drawing preserving every previously strict sign, including all tests that recover the choices. The anchors may move in this last step because the extension count specifies only words. Different choices now yield different realizable words, and there are $2(k-r)$ independent choices. Consequently
$$
N(A,B)\ge (r+1)^{2(k-r)}. \tag{3}
$$

## 5. The strict gap and the cost of forgetting labels

Put $M=(8h)^k$ and $R=(r+1)^{2(k-r)}$. The floors give $n\le11k$, $h\le9k$, $k\le4(r+1)$ and $3k\le4(k-r)$. The cutoff implies $11^3\cdot72^8\cdot4^{12}\le k$. Thus
$$
4^{12} n^3(8h)^8
\le (11^3\cdot72^8\cdot4^{12})k^{11}
\le k^{12}\le 4^{12}(r+1)^{12}.
$$
Raise the resulting inequality to the $k$th power to get $n^{3k}M^8\le R^8$. Since $n\ge3000$, we have $2n<n^2$ and $8(2+n/30)\le 3n/11\le 3k$. Taking eighth powers therefore gives
$$
2n F M<R.
$$
Combining (1)–(3) with $L>0$ yields $U_{\max}>2nFL$.

For a simple drawing, choose the lexicographically first point $o$, minimizing the first coordinate and breaking ties by the second. The other points lie to its right or vertically above it. Their rays from $o$ are strictly ordered by $[oab]>0$. For transitivity, if $[oab],[obc]>0$, the middle point has $x_b>x_o$ and
$$
(x_b-x_o)[oac]=(x_a-x_o)[obc]+(x_c-x_o)[oab]>0.
$$
The two coefficients on the right cannot both vanish because a vertical ray is the last possible direction. An orientation-preserving permutation fixing $o$ must fix every point. A moved ray would give a strict comparison, which repeated application would carry around a finite cycle.

Among permutations giving one word, the preimage of $o$ therefore determines the permutation. Each word occurs at most $n$ times. If $d$ is the number of distinct words of a type, then $n!/n\le d\le n!$. Coordinate permutations preserve the independent product measure, so the orbit mass is exactly $d$ times its labelled cell mass. Applying these bounds to the maximizing and minimizing words yields the claimed strict comparison. Since $F\ge1$, the two orbits are distinct. Finally $n\ge 2^{30}$ gives $F\ge 2^n$, so the same pair proves the exponential comparison.

## 6. Two separate extensions

[Extra.lean](Extra.lean) uses the linear consequence $2Y\le X+Z$ of Section 1. For nonnegative word weights with at least one positive realizable entry, suppose this inequality holds for the three extension sums of every pair of flags. Then (2)–(3) give $2LR\le 2U_{\max} M$, hence $U_{\max}>2nFL$, including the case $L=0$. This form is preserved under addition and entrywise limits.

**Allowing a global reversal.** Swapping coordinates negates every determinant and carries a line-null measure to a line-null measure. Add the labelled laws for the original and reflected measure before choosing extrema. For each type, its number of words times this combined weight is the sum of the two orbit probabilities under the original measure, one for each orientation. The union has mass between half that sum and the sum, including when the orbit equals its mirror. The factor $2n$ above pays for both this possible overlap and the loss from forgetting labels.

**Limits of oriented types.** Fix $n$ and take a sequence of simple drawings of sizes $N$ tending to infinity. Assume the densities of every oriented size-$n$ type converge. Use the uniform probability on each drawing. For independent draws with replacement, simplicity means no collision almost surely, and each pair collides with probability $1/N$. Hence the failure probability $\epsilon$ is at most $\binom n2/N$. Conditional on simplicity each ordered tuple of distinct points has the same probability. The density of an orbit is its independent sampling probability divided by the simplicity probability. The latter tends to one, so any initial zero denominators are harmless.

By permutation invariance, each realizable cell mass converges to the limiting orbit density divided by its fixed number of distinct words. Unrealizable cells have zero mass. The limiting cell weights sum to one because the finite sum of the cell masses is the simplicity probability. At finite $N$, each unconditioned joint probability lies between its extension sum and that sum plus $\epsilon$. Apply $2Y\le X+Z$ to the unconditioned draws, then let the errors tend to zero. Only now take extrema of the limiting weights and apply the same counting and unlabelling estimates. This proves the strict comparison for the limiting densities.
