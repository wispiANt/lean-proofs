# Comparing the two minima

Write S(A) for the set of sums of distinct members of A in a finite abelian
group G. We prove Plagne's bound for cyclic odd part and reduce the general
case to [Wang v1, Proposition 6.1](https://arxiv.org/pdf/2612.06900v1).

## 1. Ordinary doubling

For 1 ≤ m ≤ n let u(n,m) be the least (2⌈m/d⌉−1)d over positive divisors
d of n. This is the ordinary minimum by [Bajnok v2, Theorem 2](https://arxiv.org/pdf/1305.2141v2#page=2)
with two summands, due to Eliahou, Kervaire and Plagne. We give both bounds.

For nonempty X,Y let k be the order of the stabilizer of X+Y. By Kneser's
theorem, counting cosets gives at least (⌈|X|/k⌉+⌈|Y|/k⌉−1)k sums.
In particular |X+X| ≥ u(n,|X|). Conversely choose a minimizing divisor d
and a subgroup of order d. Such subgroups exist by taking a prime-order
subgroup for a prime dividing d, then lifting a subgroup of the remaining
order from the quotient. Order one starts the induction.

In any finite abelian quotient Q, for 1 ≤ c ≤ |Q| we can choose a c-element set B with |B+B| ≤ 2c−1
and, if c < |Q|, a next point x outside B with |B+(B∪{x})| ≤ 2c. The
one-element group is immediate. Choose a nontrivial cyclic subgroup of order
e and write c = qe+r with 0 ≤ r < e. For q = 0 use a progression and its
next term. Otherwise lift the inductively chosen q points of the smaller
quotient to full cosets. If r = 0 this costs at most (2q−1)e sums, and
adding one point in the next coset on one side costs at most 2qe in total.
If r > 0 use a progression of length r in that next coset. Sums involving
a full coset occupy at most 2q cosets. The progression contributes at most
2r−1 more sums, or 2r with its next term on one side.
Apply this with c = ⌈m/d⌉ in the quotient by the order-d subgroup and take
any m points of the lift. Their doubling has size at most u(n,m).

It remains to prove P(G), the bound u(n,|A|) ≤ |S(A)|+2 for every nonempty
A in G. Apply P to a restricted minimizer and use the ordinary example
above. At m = 1 the two minima are 1 and 0. At m = 2 the restricted minimum
is 1 and the ordinary minimum is at most 3.

## 2. Odd order

If S(A) = A+A use the ordinary lower bound. Otherwise any missing sum z
has only diagonal representations. Doubling is injective in odd order,
so z has multiplicity one. Wang's inequality (1.2) for A,A at z yields
|S(A)| ≥ 2|A|−3, sufficient since d = 1 gives u(n,m) ≤ 2m−1.
The conditional proof assumes (1.2) for every pair in odd order.
For odd cyclic groups transfer to ℤ/n and use the proved Proposition 2.1.

Here is how the imported cyclic proof works. For a sum with t representations
discard t−1 of its first summands. The restricted sumset cannot grow, so
it suffices to bound its size below by a+b−3 when two sets of sizes a,b
have a uniquely represented sum. Suppose the restricted size D ≤ a+b−4.
Weight powers of a faithful character on the two sets to form sequences
U,V vanishing respectively on [2−a,0] and [0,b−2]. Vandermonde interpolation
allows every weight to be nonzero. The differences
Fⱼ(i) = U(i)V(i+j)−U(i+1)V(i+j−1) have only the D restricted frequencies,
as the diagonal cancels. Consecutive zeros force F₁ to vanish identically,
ruling out a unique unequal pair by its nonzero coefficient.

Translate the common summand to zero. Character orthogonality gives a constant
nonzero sum of U(i)V(i+j) over a period, for every j. The first active product
and F₁ = 0 make H(i) = F₂(i−1) nonzero somewhere. Its D−1 consecutive zeros
allow elimination of successive entries of Fⱼ by shifts of H. Vandermonde
then gives the shift expansion. The resulting recurrences either force common
ratios on the active blocks, whose equal lengths contradict the nonzero
period sum, or yield a quadratic constraint on the character values of
diagonal roots of missing sums, possibly after reversal. The latter leaves at
most two missing sums. Yet the ordinary sumset has at least a+b−1 elements
by the unique-representation bound (`Bajnok.ordinary`, induction moving
translated elements of the second set to the first). Thus at least three
sums are missing, a contradiction. See the
[cyclic proof, §5](https://github.com/wispiANt/lean-proofs/blob/1ada99238495910191b7423bcb0954b878486483/cyclic-restricted-doubling/informal-proof.md).

## 3. Powers of two

For a 2-group the least power of two covering m is at most |S(A)|+1.
Induct on n for order 2ⁿ. Sizes one and two are immediate.
For 2ᵃ < m ≤ 2ᵃ⁺¹ split at a subgroup of index two. In a single coset
translate and induct. Otherwise the larger part has more than 2ᵃ⁻¹ points
and supplies at least 2ᵃ−1 restricted sums. Cross sums are disjoint from
these and always restricted. If their stabilizer has size k > 2ᵃ, one
coset suffices. Otherwise k divides 2ᵃ and Kneser's ceiling bound gives
at least (⌈m/k⌉−1)k ≥ 2ᵃ cross sums. The covering power divides the group
order, so this also gives u(n',m) ≤ |S(A)|+1 for n' = 2ⁿ.

## 4. An index-two subgroup

Suppose |G| = 2N. Inductively assume P for smaller subgroups and smaller
subgroups of quotients. A single coset of an index-two subgroup G₀ reduces
to G₀ by translation since u(2N,m) ≤ u(N,m). Otherwise translate if needed
so the larger part U lies in G₀. Write V for the other part and L = u(2N,m).
The |U+V| cross sums are restricted and outside G₀. If
u(N,|U|)+|U+V| ≥ L, induction on U finishes.

In the remaining case let K stabilize U+V. It lies in G₀. Put k = |K|,
write bars for images modulo K and set α = |Ū|, q = α+|V̄|.
Doubling a minimizing divisor gives L ≤ 2u(N,|U|), since m ≤ 2|U|.
Hence (q−1)k ≤ |U+V| < u(N,|U|) by Kneser. If m ≤ (q−1)k, divisor k
gives L ≤ (2q−3)k, impossible. Thus the total deficit E = qk−m across
the q occupied fibres is less than k. Any two distinct fibres have sizes
summing to more than k, so their sums fill the corresponding coset.

Multiplying a divisor by k gives k u(N/k,α) ≥ u(N,kα) ≥ u(N,|U|).
Thus u(N/k,α) ≥ q. In the image of G₀ in G/K, ordinary doubling of Ū has
at least q points and its restricted doubling at least q−2 by induction.
Let T be the union of the ordinary doublings of Ū and V̄, of size q+j.
At most j+2 points of T are absent from the corresponding restricted union.
For each such point choose a root x among the occupied cosets whose double
is that point. These roots are distinct. For the fibre over x of size pₓ,
write λₓ for k minus the number of its internal restricted sums.
The full cosets, the chosen fibres and the cross sums together yield
|S(A)| ≥ (2q−1)k+kj−Σλₓ.

## 5. Bounding the losses

Set σ = (2q−1)k−L ≥ 0. We need Σλₓ ≤ kj+2+σ.
For every fibre size p we have σ ≥ k−u(k,p), by using its minimizing
divisor in L with m ≤ (q−1)k+p. Also σ ≥ 2E+1−k by divisor one.
Whenever p > k/2, u(k,p) = k by the ceiling formula. At most one fibre
has p ≤ k/2 because E < k.

If K is a 2-group, §3 bounds each loss by 1 except possibly that one
fibre, whose loss is at most 1+σ. There are at most j+2 roots.
Otherwise let t count elements killed by two in K. Their subgroup is a
2-group, so t ≤ k/3. For a missing internal sum z after translation into K,
the fibre and its reflected copy under a ↦ z−a intersect only at
solutions of 2a = z, at most t points. Thus each positive loss uses deficit
at least (k−t)/2 ≥ k/3. At most two losses are positive.

Induction on K bounds a loss by k−u(k,p)+2. A single loss is therefore
at most σ+2. For two with both sizes above half the total is at most 4,
while E ≥ k−t gives σ ≥ k−2t+1 ≥ 2. If one has size p ≤ k/2,
the total is at most k−u(k,p)+4. Here E ≥ k−p+(k−t)/2 gives
σ ≥ 2k−2p−t+1. Now u(k,p) ≥ p and p ≤ k−t−1 (use t ≤ k/3 for k ≥ 6,
and t = 1 for k = 3,5), giving the required bound again.

## 6. Closing the induction

The index-two argument reduces P to odd order. The class with all odd-order
subgroups cyclic is inherited by subgroups and quotients. Indeed multiplication
by 2 raised to the group order has odd-order image, hence cyclic, and acts
surjectively on any odd-order subgroup downstairs. Such a subgroup lies in
the image of that cyclic group. Thus the odd base in this class is cyclic,
and §2 gives the unconditional result. Taking all finite abelian groups
instead uses the stated hypothesis in §2. In either case §1 concludes.

The separate odd-order version of Wang's Lemma 5.1 in the library is unused.
It also assumes (1.2). For a restriction excluding x = λ(y), take Z to be
the complement of the negative restricted sumset. If a sum is lost there
is a zero-sum triple in X,Y,Z. The condition on λ forces a fixed pair of
positions to agree in every such triple. Apply (1.2) to those two sets
at a sum from such a triple, of multiplicity one. Their restricted sums
avoid the negative third set, giving |X|+|Y| ≤ |X +λ Y|+3.
