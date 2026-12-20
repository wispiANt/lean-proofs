# Cancellative five-uniform families

A family H of five-element subsets of an n-set is cancellative if A ∪ B = A ∪ C implies B = C for all A, B, C in H. Let ex₅(n) be the largest size of such a family and P(n) = ⌊n/5⌋⌊(n+1)/5⌋⌊(n+2)/5⌋⌊(n+3)/5⌋⌊(n+4)/5⌋, the size of the complete balanced five-partite family. The Lean statements are:

* `sharp`: 3125·ex₅(n) ≤ n⁵ for every n.
* `multiples`: ex₅(n) = P(n) whenever 5 divides n.
* `eventual`: there is N with ex₅(n) = P(n) for all n ≥ N. No value of N is given.
* `density`: ex₅(n)/C(n,5) → 120/3125.

Uniqueness of the extremal family is not claimed.

## Weighted inequality

For x in the standard simplex put λ(x) = ∑_{E∈H} ∏_{i∈E} xᵢ. The main step is 3125·λ(x) ≤ 1 for every cancellative H. The case of zero maximum is immediate. Otherwise take a maximiser x with support S of minimum size t. Restrict to the edges contained in S. This preserves the maximum since the discarded terms vanish at x and are nonnegative throughout the simplex. If some pair in S lay in no retained edge, moving mass between those vertices would preserve the maximum and allow a smaller support. Thus every pair in S is covered, so cancellation forces distinct retained edges to share at most three vertices. Stationarity gives ∂ᵢλ = 5λ on S, and xᵢ∂ᵢλ ≤ λ together with positivity of λ gives xᵢ ≤ 1/5.

Assume 3125λ ≥ 1. Counting four-shadows against the Maclaurin bound gives t ≤ 18. A Hessian estimate on four-sets and common links excludes t = 18 and t = 17. For t ≤ 14 a moment inequality forces all weights on S equal to 1/5, so the support is one edge. With u = tx − 1 the remaining cases t = 15, 16 are handled by an exact expansion t⁵λ = m + H₁/2 − H₃/2 − H₄ − 3H₅/2, where m is the number of edges and Hⱼ are layer sums of products of the uⱼ. Two moment tables bound the variance w = ∑u². For t = 15 an incidence variance bound and an integer table of edge counts give a contradiction. For t = 16 the tables force w > 0.78. A light-vertex identity then writes the polynomial through the triple defects 6 − D(T), and a charging argument with two explicit real inequalities, the light-triple and light-cost bounds, gives a contradiction.

The certificates behind the tables and the two real inequalities are finite rational checks over boxes. Lean checks them by kernel reduction and proves separately that each passing check implies the real inequality on its box: exact decoding, coverage of every interval including closed endpoints, permutations and empty tuples, chord and tangent error terms, and upward square roots.

## From weights to families

For n = 0 the family is empty. For n > 0 uniform weights 1/n give `sharp`. With 5 ∣ n this meets the balanced construction, giving `multiples`. For n ≥ 5 we have (n−4)⁵/3125 ≤ P(n) ≤ ex₅(n) ≤ n⁵/3125 and (n−4)⁵ ≤ 120·C(n,5) ≤ n⁵. Dividing the bounds and taking limits gives `density`.

For `eventual`, consider cancellative families on 6 to 30 vertices in which no two distinct edges share four vertices. By induction on the support size using mergers of uncovered pairs, a maximiser with 3125λ ≥ 1 is uniform on one edge. Every derivative outside that edge vanishes, and at least one such vertex exists. Compactness of the closed simplex and finiteness up to relabelling give a common ε > 0. At any simplex point where all derivatives are at least 1/625 − ε, we have λ ≤ 1/3125 − ε.

For large n, maximise ∑_{E∈B} ∏_{i∈E} aᵢ over all cancellative bases B on n vertices and nonnegative integer weights a summing to n. Among the optima choose one with the fewest positive weights. An extremal family with all weights one is feasible, so the optimum is at least ex₅(n) ≥ P(n) ≥ (n−4)⁵/3125. Integer transfers show that every pair of positive classes lies in an edge and that each support derivative at x = a/n is at least 5λ/(1 + 4/n). With at most five positive classes, at most one product contributes and it is bounded by P(n). Otherwise restrict to the support. The retained edges share no four-set, and the restriction preserves λ and the support derivatives. These derivatives are all at least 1/625 − min(ε, 1/6250) for sufficiently large n. Their sum is at most 1/24, so for sufficiently large n the support has at most 30 vertices. The uniform gap now contradicts λ ≥ (n−4)⁵/(3125n⁵) for large n.
