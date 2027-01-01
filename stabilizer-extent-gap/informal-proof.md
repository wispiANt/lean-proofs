# The exponential rate of the stabilizer extent gap

## 1. Definitions and attainment

Use binary strings with XOR addition. On two registers take the Cartesian product, with XOR separately on each factor. Write $D_n=2^n$. In the coordinates of an injective affine map $e$ from $k$ bits, an atom has values

$$D_k^{-1/2}(-1)^{q(x)} i^{l(x)}$$

on $e(x)$ and vanishes elsewhere. The map preserves ternary sums. The bit $l$ is linear and all third differences of $q$ vanish. These are the affine-phase stabilizer representatives. In the usual product of coordinate powers of $i$, the low bit of the exponent is a parity and the second bit contributes quadratic signs. A constant phase can go into the coefficient. A joint atom may use an arbitrary affine support across both registers.

In Binary and Primal, `Bits`, `Affine`, `Quadratic` and `Stabilizer` specify these conventions. The inner product `pairing` conjugates its first argument. The costs in `costs` are $\sum |c_i|$ over arbitrary finite complex decompositions. Put $A=\inf\mathrm{costs}$ and $\xi=A^2$. Representatives may repeat. The computational basis gives a decomposition, and combining repetitions cannot increase cost. The dictionary is finite by the count in Section 3, so restricting the coefficient vector to a closed bounded cost sublevel also shows why the infimum equals the usual minimum.

The Lean proof works directly with the infimum. Sanity gives `basis_stabilizer`, `coordinate_bound` and `basis_extent`. Overlap proves `costs_nonempty`, `stabilizer_unit` by summing over the embedding, and `unit_extent` by Cauchy–Schwarz. In particular the joint cost of unit vectors is positive. Dual proves `cost_add` by concatenation and `cost_scale` by scaling every coefficient. Taking infima gives the triangle and scalar inequalities. Together with the empty decomposition these define `atomicSeminorm`.

Gap defines the ratio $\xi(u)\xi(v)/\xi(u\otimes v)$ and its equal-width supremum $G_n$. Basis pairs give one. In `bounded`, the computational decompositions cost at most the number of coordinates times the largest modulus, and the joint cost dominates the product of those largest moduli. This suffices for the supremum operations. In Maximum, the continuous sum of computational moduli dominates the seminorm, giving continuity at zero and hence everywhere. The unit set is closed inside the compact unit ball for the coordinate maximum norm. The ratio is continuous there on pairs since its denominator is positive. Its compact image contains its supremum. This is `attained`, including zero width.

## 2. A repeated cubic state

Take a binary function $f$ with vanishing fourth differences and put $v_f(x)=D_n^{-1/2}(-1)^{f(x)}$. Its norm is one by `wave_unit`. For each shift $a$, use the atom supported on $(x,x+a)$ with sign $(-1)^{f(x)+f(x+a)}$. The derivative is quadratic by definition. Binary proves `unique_shift`, `fiber_coeff`, `disjoint` and `graph_affine`. Overlap proves `orthogonal`. Every entry lies on exactly one graph, so Primal's `expansion` gives the joint vector as the sum of these $D_n$ atoms with coefficients $D_n^{-1/2}$. Thus `joint_extent` gives $\xi(v_f\otimes v_f)\le D_n$.

If every single overlap has modulus at most $b>0$, pairing with a decomposition shows $1\le b\sum |c_i|$. The infimum gives $\xi(v_f)\ge b^{-2}$. Overlap's `cubic_ratio` and Gap's `gap_lower` therefore give $G_n\ge b^{-4}/D_n$.

## 3. Cubic moments and simultaneous tests

Moments takes the finite uniform sample of all such functions, including lower degrees. For a tuple $X$, `character` is the product of the signs at its entries. Call the tuple balanced if this product is one for every sample. Toggling by any cubic preserves the sample space and is involutive. If the tuple fails a test, toggling by that witness multiplies the character by a factor different from one. Its sum is zero. This proves `orthogonality` and, by expanding the power as an ordered tuple sum, `exact_moment`. Repetitions are allowed.

Write $N(k,2m)$ for `momentCount k m`. Its rows are indexed by two disjoint copies of $m$ positions. In `even_moment` the two halves carry weights and conjugate weights. Applying the triangle inequality after cancellation gives `weighted_moment` for weights of modulus at most one. Restriction translates XOR to vector addition over $\mathbb F_2$. An affine injection has an injective linear part. Extend its inverse linearly, translating the offset back to obtain `affine_inverse`. Differences commute with affine substitution after replacing a shift by its linear image. Thus every cubic on the support extends by composition with this inverse, and every restricted cubic is cubic. In `tuples_restrict` the surviving tests agree exactly.

For a support dimension $k$, Dictionary's `supported_moment` bounds the mean of the $2m$-th power of the overlap modulus by $(D_nD_k)^{-m}N(k,2m)$. The support map is determined by its values at zero and the $k$ coordinate directions. The same holds for the linear parity. The quadratic sign is determined by its initial bit and the affine first differences in each direction, themselves determined by zero and the directions. The proof uses `bits_induct` to reach all inputs by single-bit changes. The resulting code length is
$n+nk+(1+k)+1+k(1+k)\le4n(k+1)$ for $1\le n$ and $k\le n$. Injection of the support gives the latter condition. This counts representatives, with overcounting harmless.

Union sums over all representatives the powers of the overlap moduli divided by $b^{2m}$. By `mean_penalty` the average sum is at most

$$\sum_{k=0}^n 2^{4n(k+1)} (D_nD_k)^{-m}N(k,2m)b^{-2m}.$$

The half-order $m=(k+1)r$ varies with the support width. When this sum is below one some sample has penalty below one. Each term is nonnegative, hence every overlap is at most $b$. This is `uniform_overlap`, followed by `gap_from_count`.

## 4. Closure by affine bisection

Bisect averages the squared sign sum on a finite set $A$ over all affine bits. Two distinct points differ in a coordinate, so flipping a test by that coordinate cancels their contribution. Each diagonal contribution is one. Some test therefore has squared imbalance at most $|A|$. When $|A|\ge4$ both classes have size at least $|A|/4$.

A family labels a set if it realizes every Boolean assignment on that set. For $|A|\ge4^d$, `affine_labels` obtains at least $d+1$ points labeled by affine bits. Start with a singleton. At a split use the induction hypothesis on the zero side and one point from the one side. Adding the splitting bit corrects the new point alone. In `quadratic_labels` use the quadratic induction hypothesis on the zero side and the affine result on the one side. First match the zero side, then multiply an affine correction by the splitting bit. Products of affine bits are quadratic by `AffineBit.product`. Starting with the empty set, this gives at least $d(d+1)/2$ points labeled by quadratics.

The closure of $S$ consists of points annihilated by every quadratic vanishing on $S$. If a labeled set $I$ lies in the closure, choose a realizing quadratic for each assignment. Their restrictions to $S$ must be distinct, since a difference vanishing there vanishes throughout the closure. Hence $2^{|I|}\le2^{|S|}$. Taking $d=2r$ shows in `closure_small` that $|S|\le r^2$ implies closure size at most $2^{4r}$ for $r\ge1$.

## 5. Counting balanced rows

We need the following estimate only at the indicated orders. All divisions of nonnegative integer parameters in this section round down. Set $C=10^{80}$. For $r\ge1$, $k\le r^2$ and $m=(k+1)r$, Envelope proves

$$N=N(k,2m)\le 2^{(k+Cr)m} \qquad (\texttt{moment\_envelope}).$$

If $k<Cr$, count all $2^{2km}$ tuples. Otherwise put

$$s=\lfloor k/10^{20}\rfloor,\quad p=\lfloor m/10^9\rfloor,\quad d=\lfloor m/(10^9(k+1))\rfloor,\quad u=\lfloor m/10^{13}\rfloor.$$

Then $s\ge1$, $m\le s^2$ and $k\le m$ by `scale_cost`. Assume for contradiction that $N>2^{(k+Cr)m}$. Write $B_0=2^{km}$. Use the last $j$ coordinates of each row as the prefix, growing by prepending one coordinate. In Prefix, `pref_cut` and `prefixes_cut` implement deletion, `parts_eq` recovers a row from its two disjoint parts, and `last_fib` bounds a prefix fiber by $2^{k-j}$. Balance survives affine substitution.

### Rank and a preliminary estimate

For a matrix $X$ with $t$ rows let $P$ be the binary span of the all-ones vector and the columns. Products of spaces denote spans of coordinatewise products. Write $W=P^2$ and $q=\dim W$. Code constructs an information set by taking a maximal set of positions admitting arbitrary labels. A vector zero there must vanish everywhere, since otherwise we could extend the set. Thus its size is the dimension.

Rank proves that $P,W$ consist of evaluations of affine bits and quadratics respectively, by induction over spans and products. Eval proves the converse by peeling off the first coordinate. A function is the XOR of its restriction at zero and the leading bit times the first difference restricted at zero. For an affine bit this difference is constant, for a quadratic it is affine. Hence the largest quadratically labeled set of row indices has size $q$ (`low_qr`, `qr_shatter`), and on any subset the evaluation rank is bounded by the dimension of the projected $W$ (`qr_rows`).

If $q\le h\le s^2$, choose a maximal labeled set. Every row is in the quadratic closure of its values, since a quadratic vanishing there but nonzero at a new row would allow an independent correction. Choosing the positions, their values and the remaining rows gives the upper bound $2^{t+4st+jh}$ by Section 4 (`low_general`, `low_image`).

For a fixed prefix and fixed character as a function of the cubic test, at most $2^{t-q}$ next columns are possible. Indeed a quadratic times the new bit is cubic by `cubic_product`. If two columns agree off an information set, test against each quadratic isolating a position inside it. The signs outside cancel, forcing agreement at that position (`column_same`, `next_same`). For balanced tuples these tests say the new column is orthogonal to $W$ (`column_orth`). Rank cannot decrease on extension.

For $t\le 2M$, $M\le s^2$, a family with the same character has size at most $2^{E(j,M)}$, where

$$E(j,M)=jM+4M+8sM+j.$$

At width zero the count is at most one. To extend from width $j$, when $q\le M$ use the low estimate and all $2^t$ next columns. Otherwise each prefix admits at most $2^M$ extensions and the prefixes have equal character by composition. Add the two bounds, using one extra bit for the sum (`same_bound`).

### Exceptional prefixes

Let $a=k-2\lfloor k/8\rfloor$, $b=k-\lfloor k/8\rfloor$ and $a\le j\le b$. Thus $3k\le4j$, $8j\le7k+8$ and $k\le10(b-a)$. We count full balanced tuples exceptional at $j$.

* If $q+u<m$, the prefix costs at most $2m+8sm+j(m-u)$ bits. Its complementary block is balanced and costs at most $E(k-j,m)$ bits. The sum is at most $km$ (`lev_low`, `low_cost`).
* If $q>m+u$, use $E(j,m)$ bits for the prefix and $m-u$ for each subsequent column by rank monotonicity. This also costs at most $km$ bits (`lev_tail`, `high_cost`).
* Suppose a set $R$ of $t\ge m/4$ positions has projected rank at most $m/100$. Encode their prefixes in $t+4st+j\lfloor m/100\rfloor$ bits and remaining coordinates in $(k-j)t$ bits. Once these rows are fixed the complementary rows have a common character by cancellation. They cost at most $E(k,m-\lfloor t/2\rfloor)$ bits. The sum is at most $km-2m$ by `Sparse.exponent`, so even allowing all $2^{2m}$ choices of $R$ gives at most $B_0$ tuples (`sparse_bound`).

The fourth exception, `Crowded`, means that $p$ disjoint pairs of indices have prefix differences in some binary subspace of dimension at most $d$. There are at most $2^{jd}$ subspaces by listing padded generators. Compose prefix restriction with projection having this kernel. Each fiber of the resulting affine map $g$ has size at most $2^D$ with $D=k-j+d$, and $2D+4s\le k$.

First require $m$ ordered pairs with equal images under $g$. Among their $m$ common labels take a maximal quadratically labeled set of indices $I$. Store $I$ and the first endpoint at each index in it. Every remaining pair has common label in the closure of these labels, hence at most $2^{4s+2D}\le 2^k$ possibilities per pair. These data determine the missing endpoints. For each coordinate, multiply that bit by a quadratic in the label isolating a chosen index inside $I$. This is cubic in the endpoint. The balance equation determines the missing bit since all other unknowns have zero coefficient. Thus `Coll.pair_count` gives at most $2^{(k+1)m}$ tuples.

For a cubic sign function $w$, let $X$ be the sum over fibers of their squared sign sums and $Y=(\sum w)^2$. Both are nonnegative. Orthogonality gives the count for $p$ prescribed pairs and $2(m-p)$ unrestricted positions as $\mathbb E[X^pY^{m-p}]$ (`Coll.matched_moment`). The endpoint moments are bounded by $2^{(k+1)m}$ and $N$. The finite Hölder inequality in CollHolder follows by Cauchy–Schwarz on adjacent mixed moments and log convexity after normalization. The constant positive sign function makes both endpoint moments strictly positive. It bounds the $m$-th power of the mixed moment by the product of the endpoint moments to powers $p$ and $m-p$. Allowing $(2m)^{2p}$ choices of positions and the subspace choices, the number $A$ of crowded tuples satisfies

$$A^m\le(2^{jd}(2m)^{2p}2^{(k+1)p})^m N^{m-p}.$$

Here `collision_count` handles the positions and `crowd_count` the projection. Since $2m\le2^{4r}$ and $5r+jd+8rp+(k+1)p\le(k+Cr)p$, the assumed lower bound on $N$ gives $2^{5r}A\le N$ by taking $m$-th powers (`crowd_cost`). Altogether `bad_count` bounds the exceptions at $j$ by $\lfloor N/2^{5r}\rfloor+3B_0$.

### Product growth and the remaining prefixes

Call a prefix regular when none of these four exceptions holds. Consider a balanced extension by a column $z$ that increases the rank by at most $d$. The map from affine coefficients to $zP$ modulo $W$ has rank at most $d$, since the products belong to the extended square. By `Inc.has_tests` one can select a linear map to $d$ bits whose kernel maps under affine evaluation to a space $L$ with $zL\subset W$. Thus for that map $z$ belongs to

$$A_0=\{x\in W^\perp:xL\subset W\}.$$

Two rows agreeing on $L$ have difference annihilating the linear coefficients of the kernel. Those differences lie in a space of dimension at most $d$ by rank-nullity (`Inc.no_pairs`). Greedily erase equal-label pairs until all labels are distinct and then erase any zero label. Since fewer than $p$ pairs are possible, this costs at most $2p$ positions. Shorten $A_0$ to vectors vanishing there. The resulting $B$ loses at most $2p$ dimensions, and the labels of $L$ on its support are nonzero and distinct. Over the binary field each pair can therefore be separated in either order. Also $BL\subset W$ and $BL\perp B$.

Suppose $\dim A_0>m-\lfloor m/10^6\rfloor$. Since $q\le m+u$, we obtain $100000\dim(BL)\le100001\dim B$. The following two steps prove `code_expansion`.

1. In `expand_small` minimize $10000\dim(UL)-10001\dim U$ over $U\subset B$. Comparison with zero bounds the first growth by $10001/10000$. Products with $L$ still label any information set of $U$, so $\dim(UL)\ge\dim U$. Comparison with $B$ gives $2\dim U\ge\dim B$. To iterate, choose a largest $Y\subset UL$ with $10000\dim(YL)\le10001\dim Y$. For $a\in L$ set $X=\{u\in U:au\in Y\}$ and $Z=Y+aU$. Rank-nullity gives $\dim Z-\dim Y=\dim U-\dim X$. Since $aXL\subset YL$, we have $\dim(ZL)-\dim(YL)\le\dim(UL)-\dim(XL)$. Minimality implies $Z$ also qualifies, so $Y=UL$. The two growth bounds give $2000(\dim(UL^2)-\dim U)\le\dim B$.
2. Let $I$ be an information set of $U$ of size $\dim U$, and $R$ its complement within the support of $U$. Restriction to $R$ is injective on $U$. Indeed a vector supported on $I$ is orthogonal to $UL$, which realizes each singleton on $I$. Now put $V=L^2$, containing $L$ since bits square to themselves. The space $D$ of products in $UV$ vanishing on $I$ has dimension $\dim(UV)-\dim U$. Choose a full information set $J$ for $D$. Choose a maximal information set $K\subset R$ for vectors of $V$ vanishing on $J$. For $t\in K$, some pivot vector $x\in U$ at $i\in I$ has $x_t=1$, by expanding any witness in the pivot basis. For $v\in V$ zero on $J$ and at $i$, $xv$ belongs to $D$ and vanishes on $J$, so is zero. Thus the label at $i$ on the shortened space equals the label at $t$ (both nonzero). Any other $s\in K$ with $x_s=1$ would have the same label, impossible. Multiply $x$ by an element of $V$ zero at $i$ and one at $t$. This isolates $t$ on $K$ inside $D$, proving $|K|\le\dim D$. Since $J\cup K$ determines $V$ on $R$, the restricted rank is at most $2\dim D$ (`offPivot_bound`).

Consequently $2|R|\ge\dim B$ and $1000\dim(L^2|_R)\le\dim B$. Restoring at most $d$ generators to reach $P$ increases the restricted square rank by at most $(j+1)d$ (`Inc.drop_le`). This makes $4|R|\ge m$ and $100\dim(W|_R)\le m$, contrary to regularity. Hence `Inc.saving` bounds $\dim A_0$ by $m-\lfloor m/10^6\rfloor$. Allowing $2^{(j+1)d}$ maps still leaves at most $2^{m-v}$ such extensions, where $v=\lfloor m/10^7\rfloor$ (`small_increment`).

### Counting regular paths

For matrices regular throughout $[a,b]$, let $S_j$ be their distinct prefixes. For $z\ge0$, `middle_budget` bounds the number in $S_j$ with $q+u\le m+z(d+1)+d$ by

$$|S_a|\,2^{(j-a)(m-v+1)+z(u+v)}.$$

At $a$ this is immediate. A last step of size at most $d$ uses the same budget and at most $2^{m-v}$ extensions. A larger step requires $z\ge1$ since every preceding rank is at least $m-u$. Its predecessor qualifies with $z-1$ and admits at most $2^{m+u}$ extensions. The two contributions fit by the extra bit per step. At $b$ take $z=\lfloor 2u/(d+1)\rfloor$. The remainder is at most $d$, covering every regular rank. Using $k\le10(b-a)$ and $d+1>m/(10^9(k+1))$ gives an exponent at most $(b-a)(m-\lfloor m/10^8\rfloor)$ (`middle_count`). Adding $E(a,m)$ for the start and $(k-b)(m+u)$ for the end gives at most $km$ by `mid_cost` and `good_count`.

There are at most $k+1$ exceptional widths to consider. Hence

$$N\le B_0+(k+1)(\lfloor N/2^{5r}\rfloor+3B_0).$$

But $4(k+1)\le2^{5r}$ by `width_cost` and $8(k+1)B_0\le N$ under the contradiction assumption. The right side is at most $3N/4$, impossible (`overwhelm`, `large_envelope`).

## 6. Explicit lower bound

Take $r=\lceil\sqrt n\rceil$, $m=(k+1)r$, $L=(C+6)r$ and $b=\sqrt{2^L/2^n}$. For $1\le n$ and $0\le k\le n$, `single_risk` clears the normalizations in Section 3. By Section 5 the base-two exponent of the summand is at most

$$4n(k+1)+(k+Cr)m-km-Lm\le -(n+1)$$

since $n\le r^2$. Thus `sqrt_risk` gives total risk at most $(n+1)2^{-n-1}<1$. The repeated state of Section 2 gives $G_n\ge 2^{n-2L}$ by `sqrt_at`. Using $r\le2\sqrt n$ proves `sqrt_lower` with exponent $n-4(C+6)\sqrt n$.

The witness is existential. For $1\le n\le(4(C+6))^2$ this exponent is nonpositive. A pair of computational basis states already gives $G_n\ge1$ by `basis_ratio` and `gap_ge_one`.

## 7. Dual vectors and the transfer principle

A dual is feasible when all its absolute stabilizer overlaps are at most one. In Dual's `norming`, use the coordinate functional on the complex span of a nonzero input $u$, scaled to have value $A(u)$ on $u$. Absolute homogeneity makes it dominated by the atomic seminorm there. Apply mathlib's complex Hahn–Banach theorem for seminorms. For zero take the zero functional. In Transfer's `norming_vector` the conjugates of its values on computational basis vectors give a feasible vector $y$ with $\langle y,u\rangle=A(u)$. Conversely, pairing any expansion with a vector whose atom overlaps are bounded by $b>0$ gives $|\langle y,u\rangle|\le b A(u)$ by taking the infimum.

For a pair of norming vectors, the pairing of tensor products factors. If all tensor products of feasible duals have joint atom overlaps bounded by $b$, squaring gives a ratio at most $b^2$ by `ratio_transfer`. Division by zero in Lean gives zero and is treated separately for the unrestricted input statement. For units, Section 1 excludes this case.

## 8. How much mass a dual can have

Let $D=2^n$. In Flat, `sum_common` counts ordered pairs in a set $P$ by their difference, giving $\sum_d |P\cap(P+d)|=|P|^2$. Excluding fewer than $|P|/2$ directions leaves one direction with at least $|P|^2/(2D)$ common points. A forbidden direction is a difference of two current flat points. Avoiding them makes the two copies disjoint and doubles the flat by `extend_affine`.

Specifically, if $2D<|A|2^j$ and $(j+2)2^k\le n$, `translated_flat` builds a $k$-flat with a set $P$ of allowed base points satisfying $2D<|P|2^{j2^k}$. Start at the origin with $P=A$. In a step from $k$ to $k+1$ there are at most $2^{2k}$ forbidden differences, fewer than $|P|/2$ by $2k+j2^k\le n$. Intersecting with the selected translate preserves the induction inequality with doubled exponent. A final base point gives `dense_flat`.

For a feasible $y$, computational tests bound each modulus by one. The uniform flat atom gives $|\sum_{x\in E}y_x|\le\sqrt{|E|}$ for every affine flat $E$. Put $a_x=\Re(c y_x)$ with $|c|=1$. In Tail's `tail`, level $j$ consists of positive $a_x$ with $na_x^2>2(j+2)$. A nonempty level forces $n\ge j+2$. Choose $k$ so $(j+2)2^k\le n<2(j+2)2^k$. A flat of size $2^k$ in that level violates the sum bound, since every real part exceeds $2^{-k/2}$. Thus its cardinality is at most $2D/2^j$.

By `layer_sum`, $n\max(a_x,0)^2$ is at most four plus twice the number of qualifying levels $0\le j<n$. This follows by increasing a truncation at $2(j+2)$ in steps of two. Summing and using the geometric series gives $12D$. The rotations $1,-1,-i,i$ give `dual_mass`,

$$n\sum_x|y_x|^2\le48D.$$

As a side result, Fidelity's `fidelity` rescales a hypothetical unit vector with all squared overlaps below $n/(96D)$, contradicting this mass bound for positive width. At zero width a basis atom suffices. The targets use `dual_mass` through `encoded_mass`. They do not use `fidelity`.

## 9. Affine phase sums and encoders

An encoder is a family of columns indexed by $r$ bits such that applying the column matrix to any logical stabilizer yields a physical stabilizer up to a unit scalar. In Fidelity's `restrict_feasible`, pulling a feasible dual back by the conjugate transpose preserves feasibility by this definition. For column overlaps $a_i$ the preceding mass estimate and the separate coordinate bound give

$$(r+1)\sum_i|a_i|^2\le49\cdot2^r.$$

Here is the construction used to justify the encoder property. In Slice, `kernel_param` identifies an affine fiber with a translate of the kernel of its linear part, using a basis over $\mathbb F_2$. A translate changes a linear parity by a constant. The identity $i^{b\oplus c}=i^b(-1)^{bc}i^c$ supplies the sign correction. Phase allows an affine parity in an auxiliary phase $P=(-1)^q i^l$. Products remain phases because the product of two affine bits is quadratic. Affine substitution also preserves phases. A constant factor can be extracted to restore linear parity. In `QPhase.derivative` the ratio $P(x+d)/P(x)$ is $(-1)^{a(x)}i^b$ for an affine bit $a$ and constant bit $b$.

Eliminate's `push_projective` proves that the sums of $P$ over fibers of any affine map form a scalar times a stabilizer. For an injection, divide the embedded phase by the appropriate normalization and global factor. Otherwise choose a nonzero kernel shift $d$ and a coordinate where it is one. Pair terms $x,x+d$ using the representative with zero in this coordinate. A real ratio gives either cancellation or twice the old phase, selected by an affine condition. For an imaginary ratio the sum is $(1+i)P(x)(-1)^{a(x)}i^{a(x)}$. The representative condition and any additional affine condition give an empty set or an affine fiber of strictly smaller dimension. Reparametrize and recurse. This includes the identically zero output.

For an affine projection $A$, linear direction embedding $K$ on $k$ bits and phase $P$, Columns defines

$$C(P,A,K,x)(y)=2^{-k/2}\sum_{i:A(x+Ki)=y} P(x+Ki).$$

When the projection separates the points of each coset the columns have norm one. Encode's `col_projective` combines an input stabilizer on logical coordinates with these columns at $x=Wi$ for linear $W$. Concatenating the free logical bits with the direction bits gives a single phase pushed forward by an affine map. If the columns are orthonormal the output has norm one, so the scalar has modulus one. This proves the encoder property. The same reasoning permits a quadratic phase on the logical indices, including a conjugate phase, by `twist_test` and `twist_encoder`. Orthogonality also gives linear independence, hence `ortho_width` bounds logical width by physical width.

## 10. Linked expansion of a bipartite atom

Write a joint atom in support variables $x$ of width $t$, with injective pair $(A(x),B(x))$ and phase $P(x)$. Use $K$ for the kernel of the linear part of $A$. Inside the corresponding kernel for $B$ take the subspace

$$R=\{d:B(d)=B(0),\ P(x+e+d)/P(x+e)=P(x+d)/P(x)\quad(x\text{ arbitrary},\ e\in K)\}.$$

Radical's `quotient_add` composes translated ratios. The proof of `radical_closed` uses this identity and closure of the kernel of the linear part of $B$ to show that $R$ is a subspace. The joint injection implies $R\cap K=0$. Split chooses binary coordinates on both spaces and a complement $W$ to their sum. Use the same letters for their coordinate maps. Blocks' `bijective` proves directly that $(i,a,b)\mapsto Wi+Ra+Kb$ parametrizes the original variables bijectively. Existence follows from the complement. For uniqueness, equality on the first projection forces equal $i$, then equal $a$ by injectivity on $R$. The second projection separates the remaining $K$ coordinates.

Use left columns $C(P,A,R,Wi)$ and right columns $C(P,B,K,Wi)$. Left supports for different indices are disjoint. For two right columns with common support, a translation of the direction index matches the support points. Write $d=Wi+Wj+Kt$ for this shift in the original variables. It is in the kernel for $B$. For distinct indices it cannot be in $R$, by the complement property. Hence some shift in $K$ changes the phase ratio at some point. Its affine sign then flips under that shift everywhere. Reindexing the inner product by this translation negates it, so it vanishes. These are `quotient_flip`, `col_cancel`, `Blocks.ortho_left` and `Blocks.ortho_right`.

Multiply each left column by $\overline{P(Wi)}$. The defining ratio identity of $R$ gives exactly

$$P(Wi+Ra+Kb)=\overline{P(Wi)}P(Wi+Ra)P(Wi+Kb).$$

The bijection gives the product of the three normalization factors. Thus `Blocks.factor` and Upper's `encoded_form` give the joint atom as $2^{-r/2}\sum_i u_i\otimes v_i$, where $r$ is the dimension of $W$ and both families are encoders as proved in Section 9. This argument includes a singleton logical index at $r=0$.

## 11. The upper estimate and the two limits

Schmidt's `linked_pairing` reduces the overlap to $2^{-r/2}\sum_i a_i b_i$. Cauchy–Schwarz and Section 9 bound its squared modulus by $49^2 2^r/(r+1)^2$. For $k=\min(m,n)\ge r$, put $d=k-r$. The inequalities $k+1\le(r+1)(d+1)$ and $(d+1)^2\le4\cdot2^d$ give the uniform bound $9604\cdot2^k/(k+1)^2$. The latter inequality follows by induction, treating the first two steps separately. Applying Section 7 gives `sharp_ratio_upper` and `sharp_gap_upper`.

In Sharp, `sharp_bounds` pairs this estimate with Section 6. For positive widths replace $(n+1)^2$ by $n^2$ in the upper bound. Applying `limits_of_bounds` squeezes $G_n/2^n$ between zero and $9604/n^2$. Thus eventually $G_n\le2^n$. The positive-width roots are then between $2^{1-4(C+6)/\sqrt n}$ and two. The lower endpoint tends to two by continuity, giving `root_of_normalized` and hence `sharp_limits`. Solution exports `bounds`, `unequalWidths`, `limits` and `maximum`.

**Alternative argument (not formalized)**. For $n\ge116$, Qian’s Theorem 2 (see Section 12) and the elementary slice bound $G_n\le 2^n$ give $2^{1-2d/n}<G_n^{1/n}\le2$, where $d=\lceil(10n^2)^{1/3}\rceil+5$. Since $d/n\to0$, this proves the root limit alone.

To see the slice bound, fix each first-register basis index in a joint atom. Each row is a scalar multiple of a stabilizer, and the squared row norms sum to one. The lemma `slice_stabilizer` records the row factorization. For each row, the modulus of its pairing with the second feasible dual vector is at most the row norm. By Cauchy–Schwarz, the product functional on the atom has modulus at most the Euclidean norm of the first dual vector, at most $2^{n/2}$ by the basis tests. Section 7 gives $G_n\le2^n$. The Lean proof above instead obtains the eventual bound $G_n\le2^n$ from the inverse-square estimate and proves both limits.

## 12. Sources

* [Heimendahl, joint with Montealegre-Mora, Vallentin and Gross, OWR 49/2021, p. 2682](https://ems.press/content/serial-article-files/46927#page=18) asks the gap question. Their [Quantum 5, 400 (2021), Theorem 1](https://arxiv.org/abs/2007.04363v3) proves strict failure with high probability for Haar states paired with their conjugates. Our witness uses the same real cubic state twice.
* [Bravyi, Browne, Calpin, Campbell, Gosset and Howard, Quantum 3, 181 (2019), Proposition 2 and Theorems 4–5](https://arxiv.org/abs/1808.00128v2) give background on stabilizer extent, duality and alignment. [Sinha and Lovitz, §4 and Lemma A.1](https://arxiv.org/abs/2610.06819v1) discuss the affine-phase form.
* [Alrabiah, Goodman, Mosheiff and Ribeiro, Lemma 6](https://arxiv.org/abs/2405.10297v2) credit Ben-Eliezer, Hod and Lovett, Claim 2.1, for the moment method. [Golovnev, Guo, Hatami, Nagargoje and Yan, Theorems 1.2, 1.3 and 1.6](https://arxiv.org/abs/2405.10277v1) give related general closure estimates. Sections 3–5 prove the needed facts directly.
* The penalized dimension argument in ExpandA adapts [Petridis, Proposition 2.1](https://arxiv.org/abs/1101.3507v3). For related product-code growth see [Mirandola and Zémor, Theorem 3.3](https://arxiv.org/abs/1501.06419v2). Expansion proves the required restricted rank estimate directly with binary information sets.
* [Qingyun Qian, PC-004517, Theorem 2](https://github.com/QingyunQian/OpenProblemHunter/blob/2db8f033231fd5b85103f443cc15eb871e1f177a/problems/PC-004517-stabilizer-fidelity-multiplicativity/proof.md) gives $G_n>2^{n-2d}$ for $n\ge116$ and $d=\lceil(10n^2)^{1/3}\rceil+5$ by taking the reciprocal of the extent estimate for two copies of a cubic sign state. See the [solution record](https://github.com/OpenRSI-Foundation/physics-commons/issues/2928).
