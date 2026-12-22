# Edge products without a rainbow path on four vertices

We use the notation and ranges of the [statements](README.md). All vertex counts below are unnormalized. Fix n > 0 and m ≥ 2 until we take limits.

## 1. Counting edges by palette

In each color i, discard edges with an endpoint of degree at most two in that color. There are at most 2n such edges, hence at most 4n lost ordered pairs. A vertex's palette records all colors of original degree at least three. If a retained i-edge uv has different additional colors j at u and k at v, choose a j-neighbor of u avoiding v and then a k-neighbor of v avoiding u and the first neighbor. Looplessness and the degree threshold give four distinct vertices, a contradiction. Thus if both palettes contain extra colors they must be the same pair.

Let Xᵢ count singleton palettes {i}, Bᵢ count pairs containing i, and A count palettes of size at least three. Put Zᵢ = Xᵢ + Bᵢ/2. Each nonempty palette contributes one to A + ∑Zᵢ, so this sum is at most n. An edge meeting a large palette must have a singleton at its other end if retained. If Cᵢ counts ordered i-edges with both palettes of size at most two containing i, then

    2eᵢ ≤ Cᵢ + 2AXᵢ + 4n,      Cᵢ ≤ (Xᵢ + Bᵢ)².

These are the counts in `edgesCore` and `edges`.

## 2. A common quadratic bound

Drop subscripts. The quadratic (2Z−X)² + 2AX is bounded by the larger of its endpoint values 4Z² and Z² + 2AZ on [0,Z]. With r = max(4/m², 1/(2m−1)), both are bounded by r(mZ+A)². The second follows from

    (mZ+A)² − (2m−1)(Z²+2AZ) = ((m−1)Z−A)².

The numbers (mZᵢ+A)/n have sum at most m. Multiplying t ≤ exp(t−1) bounds their product by one. Thus the product of the quadratic bounds divided by n² per factor is at most r^m. To restore 4/n per factor, use `telescope`. Given 0 ≤ Dᵢ ≤ 1, bᵢ ≥ 0, ε ≥ 0 and Dᵢ ≤ bᵢ + ε, induct on the set of factors. If bᵢ ≤ 1, multiply the previous error by bᵢ and use that the remaining density product is at most one for the new ε term. If bᵢ ≥ 1, use Dᵢ ≤ 1 ≤ bᵢ directly. This gives ∏ Dᵢ ≤ ∏ bᵢ + mε and hence `product_upper`.

## 3. The seven-color correction

Here r = 4/49 exceeds 1/13. Let Fᵢ² = Cᵢ + 2AXᵢ with Fᵢ nonnegative. In the seven-color comment in `Product.lean`, A counts palettes with at least three colors and x, b, z, f denote Xᵢ, Bᵢ, Zᵢ, Fᵢ. By `weighted`, it suffices to find positive wᵢ such that

    ∑ Fᵢ/wᵢ ≤ 2n,      (∏ wᵢ)² ≤ (49/52)⁷.

Indeed applying the previous product estimate to 7Fᵢ/(2nwᵢ) bounds ∏(Fᵢ²/n²) by (1/13)⁷. The same telescoping step then costs 28/n.

Let s count indices with Fᵢ > 2Zᵢ. For these the endpoint bound forces Fᵢ² ≤ Zᵢ²+2AZᵢ. For s positive use the following w on those indices and one elsewhere.

| s | w | h |
|---|---|---|
| 1 or 2 | 4/5 | 1 |
| 3 through 6 | 11/12 | 1/3 |
| 7 | 7/(2√13) | 2/7 |

In each row Fᵢ ≤ w(2Zᵢ+hA). Write Z = Zᵢ and bound Z²+2AZ by the square of the right side. In the first row the difference has nonnegative coefficients. In the middle row use (91Z−18A)² ≥ 0 and AZ ≥ 0. Indeed ((109Z+18A)/60)² − (Z²+2AZ) = (91Z−18A)²/3600 and (109Z+18A)/60 ≤ (11/12)(2Z+A/3). In the last row the difference is (6Z−A)²/13. We have sh ≤ 2. Check s = 1 and 2 directly, bound (11/12)^(2s) by (11/12)^6 for 3 ≤ s ≤ 6, and use equality at s = 7 to obtain w^(2s) ≤ (49/52)⁷.

If s = 0, choose for each i a different color j = r(i) maximizing the count Uᵢ of palettes {i,j}. Write Rᵢ = Bᵢ−Uᵢ. A vertex with a pair palette can meet within the core only a singleton or its own pair. Thus `refined` gives

    C ≤ X(X+B) + B(X+U) = (X+B)² − BR.

Squaring the nonnegative right side in the following bound proves `linear` using 0 ≤ R ≤ B and the preceding estimate for C.

    F ≤ B − R/3 + 3X/2 + 4A/5.

There must be i with r(r(i)) ≠ i, since seven indices cannot split into disjoint pairs. For j = r(i), the mass Uᵢ lies in Rⱼ. Apply the linear bound with coefficients 5/4 and 1. Since Bᵢ = Rᵢ + Uᵢ and Uᵢ ≤ Rⱼ, this gives

    5Fᵢ/4 + Fⱼ ≤ 2Zᵢ + 2Zⱼ + 2A.

Take wᵢ = 4/5 and all other weights one. The other five F values are at most twice their Z values, and (4/5)² ≤ (49/52)⁷. This completes `sevenAnalytic` and `seven_upper`.

## 4. Rounded lower bounds and maxima

For m = 2, 4, 6 use m/2 blocks, each a clique in two private colors. No path can use three colors. For m ≥ 7 use m blocks with one color each, joining each block to a common independent set in that color. A middle edge touches a vertex incident only to its color, ruling out a rainbow path.

More precisely use b blocks of size q = ⌊n/(b+t)⌋ and an independent set of tq vertices, with unused vertices isolated. The pairs (b,t) are (m/2,0) and (m,m−1), respectively. Each ordered edge count is (1+2t)q²−q. Write ℓ = b+t and a = 1+2t ≤ ℓ. Since 0 ≤ n−ℓq < ℓ, the square term divided by n² differs from a/ℓ² by at most 2/n, and q/n² ≤ 1/n. Thus each density differs from d = a/ℓ² by at most 3/n. The finite admissible family contains this witness, so a maximizer exists. For the witness W, weaken the per-color bound to d ≤ Dᵢ(W) + 4/n. Applying `telescope` with constant factors d gives d^m ≤ ∏ᵢ Dᵢ(W) + 4m/n. Maximality transfers this lower bound to the maximizer. The upper estimates give the other direction in `product_theorem` and `seven`.

## 5. Comparing the proposal

For positive n the density product equals 2^m times the edge product divided by n^(2m). The finite error tends to zero, proving `maxEdgeProduct_tendsto`. The actual `proposed` construction puts all n−mq remaining vertices in the independent set, q = ⌊n/(2m−1)⌋. The middle-edge argument still applies, including when the cliques are empty. For zero colors admissibility is vacuous. Each color has q(q−1)+2q(n−mq) ordered edges. As q/n tends to 1/(2m−1), its density tends to the same value.

The normalized maximum has a positive limit. Dividing the limits gives the ratio limit (1/((2m−1)d))^m. For m = 2, 4, 6 this is strictly below one. For every even m ≥ 8 it is one, proving `question`. The conclusion concerns the limiting ratio only.
