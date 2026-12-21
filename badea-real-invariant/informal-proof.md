# Badea's real invariant-subspace question

[`Badea.badea`](Solution.lean) proves the existence assertion in [Remark 4.4, page 18](https://arxiv.org/pdf/2612.11974v1#page=18), with quasinilpotence. The theorem takes no hypotheses. Its witnesses are a complete separable infinite-dimensional real inner product space H and a continuous real linear endomorphism T.

* Every closed real T-invariant submodule is zero or all of H.
* No continuous real linear S commutes with T and satisfies S² = −I.
* The complexification A has a nonzero proper closed complex invariant submodule.
* The real operator satisfies ‖Tⁿ‖^(1/n) → 0. The complex spectrum of A is exactly {0}.

## Reading the statement

Lean's continuous linear maps on normed spaces are bounded. The theorem fixes A(x,y) = (Tx,Ty) on H × H. [Pair](Badea/Pair.lean) defines scalar multiplication by a+ib as (ax−by,bx+ay), exactly as in [Challenge](Challenge.lean). The product topology is the Hilbert direct sum topology since the maximum norm and the square-sum norm differ by a factor of at most √2. Continuity, closedness and existence of a continuous inverse are unchanged. [Spectral](Badea/Spectral.lean) works with the product topology and proves the spectral statement directly. The complex action on this pair is separate from algebraic multiplication by i inside the finite construction.

## Distorting the finite blocks

Use auxiliary complex coordinates on each finite stage. Given a cyclic nilpotent operator t, choose a complex functional φ killing its range, and b with φ(b) = i. Add L²(Re φ(v))² to the old squared real norm in one middle copy of the stage. This term vanishes on b and becomes L² on ib. Thus multiplication by i can stretch vectors arbitrarily far. Every polynomial in t with zero constant term still lands in the kernel of φ, even after complex scaling. Its outputs pay no extra cost. This distinction allows t and it to stay bounded through the construction.

The embedding places equal copies scaled by 1/√2 at the two undistorted ends. In the auxiliary complex norm use the multipliers and chain in Lemmas 3.1 and 3.2 of [Claude (Anthropic)](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/paper.pdf). The change of norm costs a constant independent of the number of copies, so the multiplier radius can be chosen before the chain length. In the spirit of Badea's Theorem B, take the connector a(1+i) with a real and nonzero. Squaring it gives 2ia², so a real multiple of a power recovers the imaginary multiple of the square of the auxiliary shift. Perturbations can be made small simultaneously on finitely many tests.

## Finite estimates and their Lean modules

* Distortion realizes the real graph norm and its iterated orthogonal sums by injective real linear maps. Nilpotence on a nonzero block supplies the functional and test vector. Every zero-constant complex polynomial repeats contractively.
* Endpoints proves the middle-slot lower bound for multiplication by i, the normalized two-end isometry and a bound for independent diagonal contractions supported on undistorted slots. Realize conjugates the complex-coordinate algebra into real continuous endomorphisms of the range and proves the operator norm inequality for repetition.
* Chain constructs the long auxiliary chain using the multiplier and chain lemmas. It reaches an arbitrary exact last-slot vector from any input with nonzero first slot.
* Perturb selects a sufficiently small nonzero connector for any finite family of polynomial tests while preserving strict contraction. Using the phase factor 1+i gives the exact real coefficient 1/(2a²) for the monomial producing iY².
* Reach proves the common positive pairing margin on the full set of norm-bounded pairs with the required end coordinates, in the distorted real geometry.
* Step combines the chain, finite test transfer, phase identity and uniform real reach for the same operator. Comparison bounds every distorted operator norm by a fixed multiple of its auxiliary norm independent of the slot count, and selects a radius for the signed diagonal approximation.
* Placement proves a simultaneous normalized placement estimate in a real normed operator algebra, uniform before choosing the dimension. It includes the real phase monomial estimate, a uniform coefficient bound given a linearly independent orbit, and coefficient control from a bound on J.
* Transfer constructs strong limits on a common completion from nested dense-stage estimates. It proves power transfer, the fast-tower root criterion, a bound on pair powers and the averaging inequality.
* Obstruction deduces injectivity and transitivity from separation and monomial convergence. It proves the closed complex invariant submodule for the usual scalar action on pairs and excludes bounded commuting square roots of minus identity under the limit identities and unbounded quotient witnesses. The pair topology is the product topology.

## Connecting the modules

1. [Canonical](Badea/Canonical.lean) bounds coefficients of truncated tails using cyclicity. [Concrete](Badea/Concrete.lean) applies simultaneous endpoint placement in a real algebra to the image of X² times a polynomial. [Finite](Badea/Finite.lean) and [Assemble](Badea/Assemble.lean) supply the full step, including its tolerances, for the recursion.
2. [Tower](Badea/Tower.lean) starts with the zero operator in complex dimension one. At stage n of order q, the rate is the minimum of the inherited cap, 1 and 2^(−nq). The error is 2^(−n−1) times the rate. The next cap is at most the rate and at most 1/32 of the new pairing margin. The finite list retains earlier tests, including the varying real monomials. A finite 2^(−n)-net suffices for each new unit ball of polynomial tests.
3. [Completion](Badea/Completion.lean) embeds the stages compatibly in real ℓ² and closes their union. Unbounded dimensions give infinite dimension. [StageTransfer](Badea/StageTransfer.lean) and [Bridge](Badea/Bridge.lean) give strong limits T and C for the generator and its imaginary multiple. Nilpotence at the tracked orders and the tail bounds imply quasinilpotence. Products pass to the limit, so TC = CT and C² = −T². The varying real monomials converge strongly to CT.
4. [Averaging](Badea/Averaging.lean) recursively combines two endpoint tests, controlling the mean square error through orthogonal copies. [Passage](Badea/Passage.lean) uses the net and summable transfer errors to obtain positive real pairing for every pair of nonzero vectors. [Obstruction](Badea/Obstruction.lean) deduces injectivity and real transitivity.
5. [Witness](Badea/Witness.lean) supplies pairs u,v with Tv = Cu and arbitrarily large norm ratio. The complex kernel argument gives the invariant space. A commuting S must commute with CT by strong approximation. Factoring with ST² and using injectivity of every nonzero operator in the commutant forces a global sign, contradicting the witnesses.

## Why the limit works

For any nonzero x,y the separation estimate produces a vector in the real span of the forward orbits of T²x and CTx with strictly positive inner product with y. A nonzero x in the kernel of T would make the entire span vanish. Also, every closed real invariant space containing x contains CTx by strong approximation and therefore the whole span. A nonzero y orthogonal to that space would contradict separation.

If S commuted with T and S² = −I, it would commute with B = TC by the same strong approximation. Put D = T²S. Then D and B commute and both square to −T⁴. Thus (D−B)(D+B) = 0. A nonzero operator commuting with T has zero kernel by real transitivity. Consequently D = B or D = −B. Whenever Tv = Cu, injectivity of T² then implies Su = v or Su = −v, impossible for the ratios produced by distortion.

## Additional result for this example

[`Badea.badea_extended`](Solution.lean) includes all the conclusions above and proves that A has exactly two minimal nonzero closed complex invariant subspaces. [Minimality](Badea/Minimality.lean) uses the smallest closed invariant spaces containing (Tx,Cx) and (Tx,−Cx) respectively, with x ranging over H. Strong approximation by real monomials forces every nonzero closed invariant space to contain a nonzero generator of one sign. Applying real transitivity to the preimage yields all generators of that sign. The two resulting spaces are incomparable, which proves both minimality and exhaustion. This statement concerns the constructed example. It does not settle the general minimality question.

To see the two signs directly, take a nonzero pair (x,y) in a closed complex invariant space W. Both (T²x,T²y) and i(CTx,CTy) belong to W. Their sum and difference are the generators (Tz,Cz) for z = Tx−Cy and (Tw,−Cw) for w = Tx+Cy. At least one input is nonzero since T and C are injective. For each sign the preimage of W is closed, real linear and T-invariant. The nonzero preimage is therefore all of H. The positive generators satisfy Cu = Tv and Cv = −Tu in coordinates (u,v). These equations define a closed invariant complex subspace and exclude each negative generator with nonzero input. Reversing the signs proves the other noninclusion. Thus the two generated spaces are nonzero, proper and incomparable. Since every nonzero W contains one of them, they are precisely the minimal ones.

Claude Opus 5.5, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon collaborated on the mathematical research, formalization, and verification.

Two independent AI reviews of the Lean statements and proofs are complete. No human mathematical review.
