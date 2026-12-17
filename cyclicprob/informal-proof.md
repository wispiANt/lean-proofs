# The cyclic probability spectrum

Let S be the set of probabilities that two independent uniform elements of a finite group generate a cyclic subgroup. We prove that its closure consists of rationals and that its derived set has an isolated point. We also compute the order type of S in decreasing order.

## Why large probabilities have short descriptions

Write ψ(n) = n ∏_{p∣n}(1+1/p), with the product over primes. By Chatterjee–Das, Proposition 2.2,

    |G|² θ(G) = ∑_{x ∈ G} ψ(ord x).

Each cyclic subgroup of order n receives as many generating pairs as there are pairs of residues primitive together modulo n. Dividing this count by the number of generators gives ψ(n) per generator. In particular a cyclic group of order B has total weight B². The formal proof uses the identity from Perrault and Gemini Carbon 4's development.

Take a maximum-order element, let C be its cyclic subgroup, and put m = [G:C]. The kernel A of the action on the cosets of C is cyclic and normal. Write n = |A| and r = [G:A]. The action gives r ∣ m!.

In a fixed coset gA let d be the order of gA in G/A. Conjugation by g⁻¹ acts on A by a power s. Iterating the recurrence K₀ = 0, Kᵢ₊₁ = sKᵢ + 1 gives

    (ga)^d = t a^K,    t = g^d,    K = K_d.

Since t commutes with g, substituting a = t gives t^K = t^d. Projection shows d divides the order of ga, so ord(ga) = d ord(t a^K).

## Local calculation

For a cyclic group A consider

    W = ∑_{a ∈ A} ψ(d ord(t a^K)) / (d n²),    P(d) = ∏_{p∣d}(1+1/p).

Assume only that t^d is a K-th power. We show that W is a sum of at most d unit fractions and that nW ≤ ord(t a^K) P(d) for some a. The weaker power assumption is important when splitting d.

Suppose first that nd is a power of p. Let H be the image of the K-th power map and B = |H|.

* If t belongs to H, the translated map is uniform on H and attains a generator. For d = 1 the cyclic sum gives W = B/n. For d > 1 and any p-power z, ψ(dz)/d equals ψ(z) except for the extra 1/p at z = 1. Thus W = B/n + 1/(pBn). The witness bound follows from 1/B ≤ B.
* Otherwise d > 1. Every element of H has smaller order than T = ord(t), since subgroups of a cyclic p-group form a chain. Multiplication by such an element preserves order T. Thus W = T/n + T/(pn), with equality in the witness bound.

Both B and T divide n. Whenever two terms occur d ≥ 2. This also handles a trivial A and K = 0.

For a coprime split nd = uv, factor n = n₁n₂ and d = d₁d₂ with u = n₁d₁ and v = n₂d₂, then identify A with the corresponding product of cyclic groups. In the first projection, raising t₁^d₁ to d₂ gives a K-th power. Since d₂ is coprime to the order of t₁^d₁, raising to a further power recovers t₁^d₁. The second projection works the same way. Orders multiply across factors, as do ψ on the resulting coprime arguments, W and P. Multiplying lists of fractions pairwise and pairing the witnesses completes induction on nd.

## The index bound

A coset contributes dW/r² to θ. Since d ∣ r this scaling preserves unit fractions and each coset needs at most r terms. In total at most r² ≤ (m!)² terms suffice.

Its mean weight dnW is bounded by (|G|/m) P(d) using the witness and maximality of C. Every prime of d is at most m. For any subset of the odd primes up to m, the squared product is at most (m+1)/2. Remove its largest member j, apply the same bound at j−2 and use ((j+1)/j)² ≤ (j+1)/(j−1). The empty product satisfies the bound for m ≥ 1. Restoring the prime 2 costs at most 9/4. Hence 4P(d)² ≤ 9m. Averaging gives

    4m θ(G)² ≤ 9.

For θ ≥ ε > 0 one may therefore use a common budget k = (⌈9/(4ε²)⌉!)².

## Limits and decreasing order

Let Uₖ contain sums of at most k positive unit fractions, including zero as the empty sum. Lean also permits zero padding via 1/0 = 0. Near each real x, every y in Uₖ satisfies y ≥ x and x ∈ Uₖ. If y differs from x then k is positive and x ∈ Uₖ₋₁.

To see this, start with U₀ = {0}. Write y = y′ + 1/n. For all sufficiently large n and y close enough to x, y′ lies in the inductive neighborhood of x, so y ≥ y′ ≥ x and x already uses one fewer term. For the finitely many other n use the inductive neighborhoods at x − 1/n and add back the term. In the unequal case the translated points are unequal too, saving a term.

At x > 0 use the budget for ε = x/2. Thus each positive closure point is rational and has a gap immediately below it. Positivity handles x ≤ 0. Every open interval contains an irrational, answering the density question. The gap property passes to the derived set by taking closures locally. Once an accumulation point b exists, the derived points below b+1 have a supremum. Its left gap forces attainment, and this maximum is isolated by the same gap and the upper cutoff.

An increasing sequence of values would be bounded by the budget for its first term and would violate the gap at its supremum. Thus decreasing order is a well-order. A decreasing copy of ω^(k+1) in Uₖ would consist of ω^k successive infinite blocks of type ω. Taking the infimum of each block gives a strictly decreasing copy of ω^k in Uₖ₋₁ by the saved term property. Indeed every block infimum lies strictly below all its entries and at least as high as every entry of each later block. Induction rules this out, starting with the singleton U₀. If S had type greater than ω^ω, the values preceding the entry at rank ω^ω would share its positive threshold and violate this bound.

## Sharpness from abelian groups

For prime p and a ≥ 0,

    θ(C_(p^a) × C_p) = 1/p + (p−1)/p^(2a+1).

Over a nonidentity first coordinate all p orders equal the first order. Over the identity the sum is p² instead of p. Divide the corrected sum by the square of the group order. This gives strictly decreasing values tending to 1/p, in particular the accumulation point needed above. The p = 2 case and isolation of 1/2 follow already from the source paper as explained in the README.

Probabilities multiply for coprime group orders. For any k one can take k distinct primes, even avoiding all prime factors of a prescribed positive integer. Products of the corresponding families are therefore attained by abelian groups.

For each such product the product of the limits is a positive center. Every interval starting at that center, including its left endpoint and extending any positive distance to the right, carries a block of type at least ω^k. For zero factors use the single value 1. For the induction step vary the first factor. The scaled centers of the remaining factors strictly decrease to the new center. Start far enough down this sequence and use the inductive result from each scaled center up to but excluding the previous one. Arbitrarily many successive blocks of type ω^k give the lower bound ω^(k+1). The formal proof measures these blocks by differences in the sense of ordinal addition between lower and upper rank bounds. Taking the supremum over k gives ω^ω already for abelian groups.
