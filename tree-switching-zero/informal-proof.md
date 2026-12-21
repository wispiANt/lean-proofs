# One switching for every eigenvalue

Let A be the adjacency matrix of a tree on n ≥ 3 vertices. For a vector s of signs put D = diag(s). Since D² = I, switching carries a λ-eigenvector x to Dx and preserves the eigenvalues. The sum of the coordinates of Dx is the inner product of s and x. Thus we seek one s whose projection to every eigenspace is nonzero.

## Group the conditions

Group the real eigenvalues by their monic minimal polynomials over the rationals. Write F for this set of polynomials, M for its size and Δ = 2M − n. A rational s meets either all or none of the eigenspaces in a group. To see this, compare A with A + ssᵀ. At λ, the vectors in the original eigenspace perpendicular to s remain eigenvectors. If s meets the eigenspace, taking inner products with an eigenvector that detects s shows that every λ-eigenvector of the perturbed matrix must be perpendicular to s. Thus the multiplicity drops exactly when s meets the eigenspace. Both matrices are rational. The orders of vanishing of their characteristic polynomials agree at conjugate roots of each polynomial, since vanishing of each derivative is determined by divisibility by the minimal polynomial. The multiplicity drop therefore transfers to every conjugate.

The same argument with coordinate vectors shows that conjugate eigenvalues have identical support, where support means the union of the supports of vectors in the eigenspace. For each group choose a real eigenvector nonzero on this entire support by adding eigenvectors one coordinate at a time, avoiding the finitely many scalar coefficients that would cancel a required coordinate. We need a sign vector for which none of the corresponding row forms vanishes. The formal argument uses [conjugacy](TreeSwitchZero/TreeSwitch/Conjugacy.lean) and [signing](TreeSwitchZero/Signing.lean).

## A finite exception and a local bound

For a tree H and vertex v let Dᵥ list its groups having a simple eigenvalue supported at v. We use

    2M(H) ≤ |H| + |Dᵥ| + 1.

In equality the polynomial X−1 occurs but is absent from Dᵥ. If Δ ≤ 1, the Perron eigenvalue gives a visible simple group, so the inequality is strict. A singleton is immediate. For the two-vertex tree both eigenvalues are simple and visible. For Δ ≥ 2 and order at least three we verify both this bound and the signing directly.

Here is why the verification is finite. Charge each group the sum E of the squares of its distinct roots. Each E is an integer since the polynomial is monic integral. The total is at most the trace of A², namely 2(n−1). A group with E below 6 has degree at most three. Away from 0 and ±1 the product of α²(α²−1) over conjugates is a nonzero integer. Apply

    760000 |y(y−1)| ≤ (4y + 10)⁵

at y = α², multiply and use the arithmetic-geometric mean inequality. Since 15⁵ < 760000, the average square exceeds 5/4. Integrality now excludes degree four or more. The omitted roots give linear factors. Checking the bounded integer coefficients in degrees one to three gives the ten possibilities in [Classification.small](TreeSwitchZero/Classification.lean). Their deficits below 6 sum to 30, each available only once. Thus 6M ≤ 2(n−1)+30. Together with 2M ≥ n+2 this gives n ≤ 22.

[EnumerationList](TreeSwitchZero/EnumerationList.lean) roots every tree at a centroid, recursively sorts the branches and orients a possible tie across a central edge. The construction proves coverage by producing a realization. It does not require uniqueness. For larger orders the remaining energy forces specific factors. Evaluation of the characteristic polynomial by the rooted tree recurrence then gives necessary divisibilities. Splitting at a branch allows the two sides to be joined by modular residues. The inverse tests are checked and the exceptional cases retain all pairs needed for coverage. Remaining polynomial products are checked by interpolation, with irreducibility tests and explicit relabelings. [Solution](Solution.lean) combines the cases through order 22.

The 25 representatives carry two kinds of certificates.

* [Visibility](TreeSwitchZero/VisibilityTable.lean) uses integral vectors killed by the indicated irreducible polynomials. Polynomial combinations reconstruct a common nonzero multiple of every coordinate vector. Thus they span. A label used once with a nonzero reduced contribution at v certifies a visible simple group whenever the label occurs in the spectrum. A label absent from the spectrum reduces the upper bound on M instead. The checked counts include the equality condition.
* [Signing certificates](TreeSwitchZero/CensusExamples.lean) supply a sign vector, an annihilating polynomial and a left inverse modulo 1009 for selected rows of its Krylov matrix. Taking determinants shows that the selected integer minor is nonzero modulo 1009. It remains nonzero over the reals, proving independence of the columns. For a root λ write the monic annihilator as q = (X−λ)p. Since p has smaller degree, y = p(A)s is nonzero by independence. The vector p(A)y satisfies the eigenvector equation because (A−λI)p(A) = 0. Its inner product with s equals ‖y‖² by symmetry, giving the required witness.

Lean checks the tables, their application to arbitrary labelings and the coverage of the search. Python serves only to suggest data.

## Expand the supports

Suppose now that Δ ≤ 1. For a nonempty subset I of the groups let X be the union of their supports. We claim |X| ≥ 2|I|−1. This holds immediately if X is the whole tree. Otherwise choose in each component C of the induced forest an edge vw leaving X, with v in C.

A group touching C restricts to a local group since its eigenvectors vanish outside X. If it is visible and simple at v locally, a nonzero restriction spans the corresponding local eigenline. The eigenvector equation at w then requires another nonzero neighbor in X. Acyclicity puts that neighbor in another component. Call such a group shared.

Let m count the touching groups of I at C, P the shared ones among these, and O the other local groups outside the touching list. Then Dᵥ lies in the disjoint union of O and P. Consequently

    2m − |C| − |P| ≤ 1 − |O|.

A positive contribution forces equality throughout, O empty and P = Dᵥ. The equality condition makes X−1 an unshared touching group, possible at only one component. Summing, a group touching one component contributes two to the sum of 2m−|P|. One touching j ≥ 2 contributes j. This proves the claim. The empty subset satisfies the truncated natural-number inequality directly. See [Expansion](TreeSwitchZero/Expansion.lean).

## From supports to signs

[Wu and Yang, Theorem 5.2](https://arxiv.org/pdf/2612.29378v1#page=12) gives a nonzero permanent minor using every row under exactly this support bound. We use the real case. Here is the route through the formal proof.

1. With the stronger bound 2k, Hall's theorem assigns two different columns per row, all disjoint. On these paired columns let P be the product of row forms. The paired coefficient identity gives a polynomial H such that HP has coefficient one on the product of all column variables. In the quotient by the squares of the variables this forces P to be nonzero. Expanding P there kills assignments that repeat a column. Averaging over row permutations groups the remaining terms by permanent, so some minor has nonzero permanent.
2. The identity follows by specializing the period argument of Wu and Yang, Theorem 2.4. The [exchange proof](TreeSwitchZero/ExchangeFlatInduction.lean) works with fractions indexed by labeled bases, reducing along proper flats. The [parameter argument](TreeSwitchZero/ParamResult.lean) iterates shifted replacements beginning with a denominator-free one, clears denominators and compares orders before specializing at zero. The resulting identity expresses 1 minus HP divided by the coordinate product as a sum of logarithmic derivatives. To show that this sum has zero constant coefficient, [Residue](TreeSwitchZero/Residue.lean) clears a common denominator, isolates its lowest monomial by a weight and multiplies by a polynomial that moves the other terms above the coefficient being tested. The logarithmic derivative contributes zero there. This gives the required coefficient without assuming a power series expansion.
3. For the sharp bound take two disjoint copies and add two common columns, giving shifts u+v and u−v on the two sets of rows. Every nonempty selection now meets at least twice as many columns as rows. Work with square-zero variables. If all original permanents vanished, each unshifted product would be zero. The shifted products would be divisible respectively by u+v and u−v, whose product is zero. This contradicts the stronger result. See [TwoCopy](TreeSwitchZero/TwoCopy.lean).

Finally multiply the product of row forms on the sign cube by the product of signs in the selected columns and sum over all signings. In the expansion, an assignment missing a selected column cancels by flipping that sign. The surviving assignments use every selected column exactly once and are permutations. The sum is the size of the cube times the nonzero permanent. Thus the product of row forms is nonzero somewhere. The resulting s hits every group, hence every eigenvalue. Switching by this one s proves the tree clause of [Problem 1.6](https://arxiv.org/pdf/2609.27046v1#page=5).
