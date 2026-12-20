# Selecting the extremal trees

Fix an integer k ≥ 2. For all sufficiently large n depending on k, put m = n−1. Write d for a hub's number of neighbors outside the hubs. Each connector is a fresh vertex adjacent to the two indicated hubs. Supply private leaves to reach each d.

## Even k = 2h

Write m = hq+t with 0 ≤ t < h. On h vertices take a tree T and mark t vertices. Put L equal to its adjacency matrix plus the diagonal of marks. Keep every pair with lexicographically largest list of (−1)^(j−1) tr(L^j) for j from 2 through h. Subdivide every edge once and set dᵢ = q plus its mark. There are dᵢ−deg_T(i) private leaves. With one hub the list is empty and the result is the star. With two hubs the degrees differ by at most one.

**(1)** The maximum is twice the sum of √(q+η) over all eigenvalues η of L with multiplicity. The maximizing trees are precisely the isomorphic copies of these constructions. Tied pairs need not be distinguished by the value.

## Odd k = 2s+1

Put q = ⌊4m/(4s+1)⌋ = 4a+ℓ with 0 ≤ ℓ < 4, c = m−sq−a and b equal to 1 if ℓ > 0 and 0 otherwise. Join a center to b of the s high hubs directly and to each remaining high hub through its own connector. Give the center d₀ = a+b, each direct high hub q−1, another c−b high hubs q+1 and the rest q. The center has a+b−(s−b) leaves. Each indirect high hub spends one unit of d on its connector. The floor inequalities give b ≤ c ≤ s, and m ≥ (s+1)(4s+1) suffices for positive leaves. This feasibility bound alone says nothing about optimality.

**(2)** There is just one maximizing isomorphism class. Its s+1 hubs cover every edge and match distinct private leaves. If λ₁ ≥ … ≥ λₛ₊₁ are the positive adjacency eigenvalues counted with multiplicity, the maximum is 2(λ₁+…+λₛ)+λₛ₊₁.

## Why a bounded comparison suffices

Bipartition writes adjacency in off-diagonal blocks B and its transpose. Squaring and changing sign on one part give paired nonzero eigenvalues with positive half the square roots of the positive Gram roots. Their squares sum to m. Thus maximizing the norm minimizes squared distance of the positive list, padded with zeros, to h copies of √(m/h) in the even case or s copies of 2w followed by w in the odd case, where w² = m/(4s+1).

Round the squared targets to integers summing to m and use a common outside neighbor of all hubs with private leaves. The Gram entries differ from the target diagonal by bounded amounts. Ordered eigenvalue perturbation gives squared distance O(1/m). Every matching of fixed size r gives a binary r by r minor of determinant ±1, since two perfect matchings would yield a cycle. The finite collection of such invertible matrices bounds the r-th positive eigenvalue away from zero. Hence an optimizer has exactly the target number of positive entries and a matching and cover of that size by the bipartite matching theorem and the cover rank bound.

Let F be adjacency inside the cover and D the incidence block to the outside. For x positive, the number of eigenvalues above x equals the negative index of x²I−xF−DDᵀ by block elimination. The diagonal of DDᵀ is d and distinct rows share at most one neighbor. Squared positive eigenvalues differ from their squared targets by bounded amounts. In the even case the residual just above the upper endpoint is positive semidefinite with bounded trace by edge counting. Its bounded entries force F = 0 and bounded dᵢ−q. The second moment of DDᵀ−qI is minimized by balancing the integer diagonal and minimizing shared pairs. An outside vertex of degree r contributes r choose 2 pairs, at least r−1. Equality forces degree at most two and hence a subdivided hub tree. The resulting Gram matrix is qI+L.

On the finite set of bounded offsets, compare sums of √(1+ηx) near x = 0 from the right. The first differing derivative has the sign of the signed moment difference. Repeated mean value arguments preserve that sign for small positive x. The linear moments agree. Equality through order h fixes the characteristic polynomial by Newton identities, so ties persist. Taking x = 1/q gives a common eventual comparison.

In the odd case at x² = 2w² the residual cannot be negative definite. Its off-diagonal entries are O(w), so some center has d₀ ≤ 5w²/2 eventually. Eliminate that center at x² = 4w² ± K for a sufficiently large fixed K. The correction is bounded since the pivot is of order w². The upper and lower inertia bounds confine the high diagonal to 4w²+O(1) and rule out direct high-high edges. Edge counting then bounds d₀−a.

## Odd selection

Pass to a recurring pattern of bounded integer offsets and fractional part t = 4w²−q. Write z = d₀−a, uᵢ = dᵢ−q, fᵢ for direct flags, H for shared outside counts between distinct high hubs with diagonal zero, and r = Σfᵢ. At x² = 4w²+y the center correction in the shifted high matrix tends to 4ffᵀ/3. Thus the high squared shifts converge in order to the eigenvalues of P = diag(u−t)+H+4ffᵀ/3. Indeed, compare the inertia at fixed y on either side of each ordered eigenvalue using continuity. This permits repeated roots. The remaining squared shift tends to −tr(P) by total mass.

Multiplying the squared distance by 16w² gives the limiting cost

    (3)  C = tr(P²)+4 tr(P)².

Separate the common term from the part D that depends on the pattern.

    (4)  C = s t(1−t)−(1−2t)²/16 + D.

Using Σuᵢ+r+z = st+(ℓ+t)/4 gives the following expression for 144D.

    (24z−6ℓ−3−8r)²
    + Σᵢ 16(3uᵢ+4fᵢ)(3uᵢ+4fᵢ−3)
    + Σᵢ≠ⱼ 16(3Hᵢⱼ+4fᵢfⱼ)².

The two sums are bounded below by −32r and 256r(r−1). The resulting expression is minimized only at r = z = b, by excluding r ≥ 2 and checking the nearest integer z for r = 0,1 and each ℓ. The proposed model attains the bound. Equality requires no high-high sharing and forces u = −1 on direct hubs and 0 or 1 elsewhere. Connectivity and acyclicity now force the prescribed center links, with the counts fixed by mass. Any unbounded sequence of exceptions would have a subsequence with fixed candidate and model patterns. Optimality would make the candidate limiting cost at most the model cost, forcing that same isomorphism class.

Both constructions have m edges and m+1 vertices. Transport along a bijection to Fin n preserves the spectrum. Existence of an optimizer on that finite domain and the comparisons above give attainment and both directions of classification.
