# Balancing and completion for Schatten norms

Write E(G) for the sum of |λ|ᵖ over the adjacency spectrum, with multiplicity.
Taking the p-th root preserves comparisons and equality. We prove that for
n ≥ r ≥ 2 and p > 2, E(G) on r-colorable n-vertex simple graphs is uniquely
maximized up to isomorphism by the Turán graph.

First balance a complete multipartite graph. The compressed matrix has zero
diagonal and off-diagonal entries √(sᵢsⱼ) for class sizes sᵢ. Its nonzero
spectrum agrees with that of the adjacency matrix. Transfer mass from a
larger class to a smaller one until the sizes meet. The key sign is the
directional derivative along this path, evaluated via spectral weights.
For 2 < p < 4 we adapt Omar's determinant method (§6, Theorem 4(c), cited in
the [metadata](formalization.yaml)) by integrating a rank-one resolvent
comparison. For p ≥ 4 use a secant bound and fourth moments. Strict improvement
for a unit move when the sizes differ by at least two forces balance.

For p ≥ 3 maximize over the larger class excluding (r+1)-cliques. Copying
either of two nonadjacent vertices onto the other preserves this condition.
If the two neighborhoods differ, the two supporting inequalities below
force a strict improvement in one direction. Thus nonadjacency at a maximum
is an equivalence relation and there are at most r classes. For smaller p
we use the bipartite calculation or compare to the completion of a coloring
at the Turán threshold. This last comparison gives no general edge-addition
monotonicity.

## Proof map

All names below are in namespace Nikiforov.
* [Norm](Nikiforov/Norm.lean) proves singularValues_eq by diagonalizing
  the Gram matrix and comparing root multisets. schatten_eq_matrix identifies
  the spectral formula with the p-root of the sum of singular-value powers.
  norm_iff_energy transports inequalities and equality. energy_iso uses
  characteristic polynomials under reindexing.
* [Bipartite](Nikiforov/Bipartite.lean) proves the trace moment identity.
  For two colors the third moment vanishes. At a largest absolute eigenvalue
  L, its cube in absolute value is at most L times the sum of the other
  squares. Thus each square is at most half the second moment, the edge count.
  A factorization through Fin 2 bounds the rank of the Turán matrix by two,
  forcing every nonzero square to attain the bound. Mathlib's sharp edge
  theorem supplies strictness off the isomorphism class, also for odd n.
* [Indicators](Nikiforov/Indicators.lean) proves complete_energy using the
  rectangular characteristic polynomial identity and normalized indicators,
  even with unused colors. [Compression](Nikiforov/Compression.lean)
  proves coordinate, repeated, power_entry and weight_sum in the actual
  orthonormal eigenbasis. The diagonal second moment gives the weight sum 1.
* [Balanced](Nikiforov/Balanced.lean) proves poles, away and
  determinant_margin. The pole tests quantify over arbitrary eigenvector
  coordinates satisfying the two rank-one equations. No simplicity assumption
  is needed. [Integral](Nikiforov/Integral.lean) uses F. Dupuis's Mathlib
  representation to prove kernel and transfer_of_resolvent with signed
  weights, a positive constant and integrability on the open half-line.
  [Secant](Nikiforov/Secant.lean) handles the signed convex comparison
  for p ≥ 4 given the moment, support and sign conditions.
* [Fourth](Nikiforov/Fourth.lean) computes the fourth moment directly
  from entries of the squared matrix. [Perron](Nikiforov/Perron.lean)
  proves existence and uniqueness of the positive eigenvalue under the
  transfer hypotheses and bounds all moduli by it. [HighTransfer](Nikiforov/HighTransfer.lean)
  combines these with the secant comparison. [Resolvent](Nikiforov/Resolvent.lean)
  derives the rank-one resolvent formula from the eigenbasis at scale r = √t,
  avoiding log-determinant differentiation. [ResolventBound](Nikiforov/ResolventBound.lean)
  proves the signed resolvent sum is positive. [Balanced.transfer](Nikiforov/Transfer.lean)
  proves strict positivity of the normalized spectral sum for every real p > 2,
  all nonnegative sizes and every pair x > y > 0. The next step links this
  to variation of the objective.
* [Support](Nikiforov/Support.lean) proves continuity via matrix continuous
  functional calculus and a scalar supporting inequality summed over squared
  eigenbasis overlaps. [Path](Nikiforov/Path.lean) differentiates the fixed
  basis lower bound. [Move](Nikiforov/Move.lean) proves strict improvement
  for any balancing distance up to half the difference, including an initially
  empty receiving class, by maximizing on compact subintervals.
  [Classes](Nikiforov/Classes.lean) represents equivalence classes of
  nonadjacency by at most r colors. Balanced sizes minimize the squared size
  sum by an integer tangent bound at the minimum size. Hence the graph is
  edge maximal, giving the isomorphism by Mathlib. [Balance](Nikiforov/Balance.lean)
  applies a single-vertex move at any unbalanced finite maximizer.
* [Cloning](Nikiforov/Cloning.lean) proves the reduced finite supporting
  coefficient and residual inequalities, including opposite signs at p = 3.
  [Graph](Nikiforov/Graph.lean) proves cliqueFree_of_steps by maximizing
  on a finite set, using CliqueFree.replaceVertex in both directions.
* [CloneScalar](Nikiforov/CloneScalar.lean), [CloneMatrix](Nikiforov/CloneMatrix.lean)
  and [CloneSupport](Nikiforov/CloneSupport.lean) give a finite argument
  that works even when the copy matrix C is singular. In the two
  eigenbases write X and Y for the diagonal matrices of A and CᵀAC, R for C
  in these bases, and H for CCᵀ−I in the first basis. The equalities
  RRᵀ = I+H, RᵀXR = Y and HXH = 0 imply L = XR−RY = −HXR and LᵀXL = 0.
  The column sum with weights x(x−y)² therefore vanishes. The scalar comparison
  for g = p−2 is ((g+1)xy−gx²)|x|^g ≤ (2x²−x³/y)|y|^g with division totalized
  at zero in Lean. For x ≠ 0 and xy ≤ 0 this is strict, including y = 0.
  If no such pair has nonzero overlap, the vanishing column sums force XL = 0,
  contradicting XHX ≠ 0. Summing against Rᵢⱼ² gives strict support.
  [Replace](Nikiforov/Replace.lean) verifies the hypotheses directly
  for the copy maps and adds the opposite supporting inequalities.
* [Partition](Nikiforov/Partition.lean) proves refine_coloring by maximizing
  the number of occupied colors. colorable_of_completion compares against
  the complete graph of that actual partition.
  [Completion](Nikiforov/Completion.lean) proves curvature for the quartic.
  [Quartic](Nikiforov/Quartic.lean) proves trace_remainder for symmetric
  matrices with 0 ≤ D ≤ T entrywise, by expanding all cyclic words and
  using the squared Frobenius norm of the commutator.
* [Density](Nikiforov/Density.lean) proves the four cleared endpoint
  comparisons for real j ≥ 0. [Margin](Nikiforov/Margin.lean) defines
  the entry polynomial. [Certificate](Nikiforov/Certificate.lean) proves
  margin_pos for both slopes and both intervals throughout the box by
  separate affine interpolation. The substitution h = f m² includes m = 0.
  [Corners](Nikiforov/Corners.lean) contains 64 exact identities.
  Degrees (4,3) suffice. Each identity splits off 1/1000 and writes the
  rest as a nonnegative sum of products of s, 1−s, q and 1−q with rational
  coefficients. Lean checks the equality by ring and the sign by positivity.
  [generate.py](generate.py) only proposes witnesses.

### Closing the colorable case for 2 < p < 3

Write q = p−2. For a surjective coloring c let T be the complete graph of
that partition, ρ its positive eigenvalue and N = n/ρ. Only G strictly
contained in T with energy at least Turán's needs consideration.

1. [Secular](Nikiforov/Secular.lean) derives the equation
   ∑ sᵢ/(ρ+sᵢ) = 1 for the part sizes sᵢ. It gives both the average degree
   bound and the scaling sᵢ/ρ with top eigenvalue one. [Radius](Nikiforov/Radius.lean)
   sums the absolute eigenvector inequalities for G against the positive
   weights 1/(ρ+sᵢ). All eigenvalue moduli are at most ρ. The missing edge
   saves two in the second moment.
2. [Rounding](Nikiforov/Rounding.lean) bounds the sum of balanced squared
   sizes by n²/r + r/4, sharpening it to n when r = n. A supporting inequality
   averaged over the r−1 other eigenvalues gives a lower bound in terms of
   the balanced positive eigenvalue. [Lower](Nikiforov/Lower.lean) uses
   the first term of Mathlib's logarithmic series bound and Bernoulli's
   inequality. [DensityInterpolation](Nikiforov/DensityInterpolation.lean)
   extends the four rational checks by affine interpolation in w (zero when
   n = r, otherwise 1/n²), then weighted geometric means in q.
   [dense](Nikiforov/Fill.lean) concludes N ≤ r/(r−1) + 1/5.
3. [Overlaps](Nikiforov/Overlaps.lean) proves the total and inverse
   spectral sums for the vector of square roots of the normalized sizes.
   [Slopes](Nikiforov/Slopes.lean) and [Interpolation](Nikiforov/Interpolation.lean)
   use concavity of t^q for the divided differences, with a separate value
   at coincident nodes. [Moments](Nikiforov/Moments.lean) keeps the
   coordinate equations in multiplied form at poles. It bounds the cubic
   moment above and the signed fractional moment below.
   [EntryMargin](Nikiforov/EntryMargin.lean) applies the polynomial
   certificate, choosing the slope according to the sign of its multiplier.
4. [Intertwine](Nikiforov/Intertwine.lean) proves the rectangular
   functional calculus identity by comparing eigenbases, including zero
   eigenvalues. [Entries](Nikiforov/Entries.lean) transfers the strict
   margin to every cross entry of T.
5. [Majorant](Nikiforov/Majorant.lean) proves the quartic support bound.
   [TraceSupport](Nikiforov/TraceSupport.lean) and
   [Taylor](Nikiforov/Taylor.lean) lift it by squared overlaps and use
   the commutator estimate. [EntryStep](Nikiforov/EntryStep.lean) sums
   the strict entry estimates over missing edges. This proves strict energy
   improvement to T under the density hypothesis. Combining with the
   complete multipartite theorem rules out such a G.


Claude Opus 5.5, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon collaborated on the mathematical research, formalization, and verification.
