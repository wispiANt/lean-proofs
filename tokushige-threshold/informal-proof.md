# The two endpoint families

Use the notation of the [statement](README.md). For the source implication we take R, F₁ and F₂ as separate entries in the maximum. Version 3 omits a separator after R.

## Examples and short dimensions

At most 3i block labels can be lost from a triple in Fᵢ. For R, if two members contain the core they keep at least t common core labels with the third. Otherwise two are co-singletons and the third has size at least t+2. All examples contain every co-singleton. The mass of R counts the core event minus the bare core, then adds precisely t+1 co-singletons missing a core point. The zero and one omission events in F₁ give p^(t+3)+(t+3)qp^(t+2).

A pair meeting in exactly t forces every member to contain its intersection. Repetitions therefore force each pair to meet in at least t+1 in any eligible family. A member of size t+1 would be common to all. Thus each member has size at least t+2. For t ≤ n < t+3 the family is contained in a star, even when empty.

## Two comparisons

In an increasing pairwise s-intersecting family on m labels, the number at level k is at most that at m+s−k when s ≤ k and 2k ≤ m+s. Complement the k-sets. These l=m−k element sets meet in at least l−d where d=k−s. Their d-shadow has at least as many members. To see this, suppose weights on the l-sets sum to zero on the supersets of each d-set. Summing over one-point extensions proves the same for smaller sets. For a fixed member A multiply the weight of B successively by |A∩B|−j for j=l−d through l−1. Each step uses up one degree of vanishing moments, by summing over labels in A. The total remains zero and only the weight of A can survive, multiplied by d!. This proves injectivity of the incidence map. Complementing the shadow now gives the level comparison.

Pairing reflected levels exchanges the factors in u^(k−s)(1−u)^(m−k). For u ≤ 1/2 the larger count receives the smaller weight, so reflecting the bias increases the normalized mass. At half bias the same pairing gives a nonnegative sum of 2|X|−m−s over the family. For a nonempty family this gives mean size at least (m+s)/2. Both sum comparisons hold inside any restriction U with m replaced by |U|.

Choose U with bias 2u and then X uniformly inside U. Each joint atom for X contained in U weighs u^|U| (1−2u)^(m−|U|). Summing first over U gives bias u on X and conditional mean |U| equal to |X|+(m−|X|)u/(1−u). Averaging the half-bias estimate gives a nonnegative weighted sum over members of |X|−mu−s(1−u). Dividing that sum by u^s u(1−u) gives the derivative of the normalized mass. This proves interpolation without conditioning on a possibly empty family.

## Reduction and sections

Take increasing closure and shift left. On complements the simultaneous EF shifts preserve the union budget, downward closure and level sizes. The count of singleton omissions stays above n−t, excluding a star. A decreasing sum of member labels gives termination. Write b for the critical bias. The EF diagonal bound gives mass at most u^d for triple intersection d at u ≤ 1/2 with d ≤ u⁻²+u⁻¹−2. Indeed radius zero optimizes there, and it is the only possible radius in dimensions below d+3. We use d=t at b and d=2 at p. Since b⁻²=t+3−(t+2)b, interpolation with s=t+2 gives the F₁ bound if all pairs meet that strongly.

Otherwise minimize the sum of labels in a tight intersection. A missing earlier label could replace a common later one in each member lacking the earlier label. Thus the intersection is the initial core C of size t+1. Triple intersection forces every member to miss at most one core label. Write D for the full-core section, Bᵢ for the section missing i and B for the last such section. Their core coordinates are free. Shifting nests the Bᵢ in increasing order. At least two holes occur because there is no common t-set. Hence the last two sections contain the full tail and x=μₚ(B) ≥ p^L.

A tail from D and one from B must meet, by the pair bound. Thus μₚ(D) ≤ 1−μ_q(B). Filling a hole by deleting any tail point shows B is pairwise 2-intersecting. For an earlier hole, shift the first of three members into the last hole, keep the second, and fill the third hole from a unique common tail point if there is one. Without two common tail points this leaves fewer than t common labels. Thus each earlier hole has mass at most p². Decomposing by the core pattern bounds the normalized total by

$$1-\mu_q(B)+\lambda(x+t\min(x,p^2)),\qquad \lambda=q/p.$$

Reflection gives μ_q(B) ≥ λ²x. This proves the section bound and, for x ≥ p², the F₁ bound since λ−λ² ≤ 0.

## The finite correction

For x ≤ p² put a=log(q)/log(p), so 0 < a ≤ 1. For any increasing event the q-mass is at least the p-mass raised to a. Induct over coordinates. For ordered section masses v ≤ w put d=qv+pw. At fixed positive d, the pair (v,w) is a convex combination of (d,d) and (0,d/p), with first coefficient v/d. Concavity gives pv^a+qw^a ≥ d^a because equality holds at both endpoints. Zero d is immediate.

Thus the normalized bound is at most 1−x^a+(t+1)λx. Convexity places its maximum at p^L or p², giving exactly the two claimed masses after rescaling. Both examples are eligible. Exceeding all three competitors therefore implies containment in a t-star.
