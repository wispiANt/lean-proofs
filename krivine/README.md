# The minimum normalized Krivine parameter

For a,b in [0,1] set x = 1−a and y = 1−b. Let f have zero even coefficients and
coefficient ∏_{0≤j<i}(x+2j)(y+2j)/(2i+1)! in degree 2i+1.
Take the unique formal inverse c with zero constant term.
The absolute series ∑_{k≥1}|cₖ|rᵏ converges to 1 at exactly one nonnegative r.

**Krivine.minimum** proves r ≥ arsinh(1), with equality exactly at a=b=0.
It includes c₁=1, c₃=−xy/6 and the identity and sine cases at xy=0 and 1.
**Krivine.uniform_saving** bounds the sum at arsinh(1) by 1−0.052(1−xy).
See the [proof](informal-proof.md), [statement](Challenge.lean) and [solution](Solution.lean).

Bhattiprolu, Ghosh, Guruswami, Lee and Tulsiani pose the lower bound in
[§4, printed p. 18](https://arxiv.org/pdf/1804.03644v2#page=20).
We take the normalized series from §2.4 (p. 10) and Theorem 3.18 (p. 18).
The hypergeometric coefficients resolve a repeated Gaussian subscript in
the expectation formula. The sign case a=b=0 gives the classical Krivine
endpoint. Characterizing all minimizers and proving the uniform saving
strengthen the question. Matrix rounding, coefficient sign conjectures and
algorithmic optimality are outside this result.

The authors report finite checks through degree 29 and give an approximate
bound in Theorem 4.2. The last comparison on printed p. 20 has a numerical
gap. In fact, arsinh(0.974202) ≈ 0.86301349 is **less** than
arsinh(1)/1.00863 ≈ 0.87383241. This concerns the argument for the bound.
The Lean proof derives the sharp bound independently.

## Verify

Use Lean v4.36.0 with mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
Run `lake build` here. Only the independent Challenge target has a placeholder.
From the [repository root](https://github.com/wispiANt/lean-proofs) run

```sh
python3 -I scripts/check-lean-sources.py krivine
scripts/verify-comparator.sh krivine
```

## Provenance

The project builds on our earlier Lean development. All code below uses
Apache 2.0. See the [root license](../LICENSE) and [retained notices](notices).
File names omit .lean. We moved imports into a serial public module chain,
made section visibility explicit and removed diagnostic commands from our work.

| Files under Krivine | Source at commit | Use and changes |
|---|---|---|
| HermiteLagrangeSeries | [facebookresearch/atlas-lean • 67f2f4431126d3494d4b5dbd40240dbebf47b57b](https://github.com/facebookresearch/atlas-lean/blob/67f2f4431126d3494d4b5dbd40240dbebf47b57b/MathlibExt/RingTheory/PowerSeries/HermiteLagrangeSeries.lean) | MetaMathlibExt.hermite_lagrange_inversion by @toskua and Meta Muse. Full file. See notices/Atlas-LICENSE including the ML-use notice. |
| Order, ExtractZeros, Basic, TaylorSeries | [TauCetiProject/TauCeti • aa3cfad1274c06cff25f2b58848498b3c3f68d0f](https://github.com/TauCetiProject/TauCeti/blob/aa3cfad1274c06cff25f2b58848498b3c3f68d0f/TauCeti/Analysis/Analytic/TaylorSeries.lean) | HasFPowerSeriesAt.coeff_taylorSeries. Full files from TauCeti/Analysis/Analytic and Calculus/DSlope/Basic. |
| Identities, Vandermonde | [LeanPool/lean-pool • 62166401702a90f12b421650580426be6f393f8f](https://github.com/LeanPool/lean-pool/blob/62166401702a90f12b421650580426be6f393f8f/LeanPool/CarlsonFunctions/Pochhammer/Vandermonde.lean) | ascPochhammer_eval_add_sum_range and ascPochhammer_add_eval. Both Pochhammer files, omitting a maintenance reminder. |
| Power | [LeanPool/lean-pool • 62166401702a90f12b421650580426be6f393f8f](https://github.com/LeanPool/lean-pool/blob/62166401702a90f12b421650580426be6f393f8f/LeanPool/SuzukiCancellation/Analysis/Normed/Algebra/Power.lean) | FQFP.norm_pow_sub_pow_le_of_common_bound. Full file. |
| Identities, Vandermonde | [bjbraams/lean-codes • fcc2be9a086c1bdd572db91f005e868b80a8d644](https://github.com/bjbraams/lean-codes/blob/fcc2be9a086c1bdd572db91f005e868b80a8d644/Pochhammer/Vandermonde.lean) | Bastiaan J Braams, ascPochhammer_eval_add_sum_range. Lean Pool added expose annotations to both files and normalized prose spacing. |
| Power | [BryceT233/Foresight-Quantum-Formalization-Projects • 40b042ff69f569bbc8d94273620ee0b59d272455](https://github.com/BryceT233/Foresight-Quantum-Formalization-Projects/blob/40b042ff69f569bbc8d94273620ee0b59d272455/FQFP/Analysis/Normed/Algebra/Power.lean) | Foresight Quantum, FQFP.norm_pow_sub_pow_le_of_common_bound. Lean Pool added a change comment only. |
| AnalyticProbe | [google-deepmind/formal-papers-2021 • 44d59df0aa601f2129f6a1eab8d44caedfddbccc](https://github.com/google-deepmind/formal-papers-2021/blob/44d59df0aa601f2129f6a1eab8d44caedfddbccc/arxiv/2104.02812/Papers/arxiv_2104_02812/AnalyticGenerating.lean) | taylorSeries_comp and helpers, lines 155–161 and 168–209. Changed namespace and imports, added jet and binomial results. Retained the CC BY 4.0 paper credit in the file. |
| Decode | [lean-dojo/SymLean • f68874c0f3dbce56ddde42578cc9fe14a69f2a34](https://github.com/lean-dojo/SymLean/blob/f68874c0f3dbce56ddde42578cc9fe14a69f2a34/CAS/Numerics/SignedPolynomial.lean) | CAS.Numerics.intPolynomial_eq_of_eval_eq and helper, lines 64–95. Combined excerpts and narrowed imports. |
| Decode | [lean-dojo/PDEAtlas • 902b8e4fbff7ce413c51bf2c4f26c0b7cf3784de](https://github.com/lean-dojo/PDEAtlas/blob/902b8e4fbff7ce413c51bf2c4f26c0b7cf3784de/PDE/Numerics/Certificates/TrigPoly2Product.lean) | CAS.Numerics.kroneckerSubstitution_injective and helpers, lines 65–153. Removed PDE.Analysis opening and added specialization. Outside the Analysis exception. |
| Order | [CBirkbeck/mathlib4 • 3cde04bc067bdd92636768743a34ca473f252b67](https://github.com/CBirkbeck/mathlib4/blob/3cde04bc067bdd92636768743a34ca473f252b67/Mathlib/Analysis/Analytic/Order.lean) | Chris Birkbeck, mathlib PR 39083. Tau Ceti credits an earlier version for order lemmas including analyticOrderAt_prod and analyticOrderAt_comp_pow_zero. This pin identifies the compared PR head. |

The six Cert witness files from Small through Sixteen contain generated
nonnegative coefficient tables. See [the recurrence](informal-proof.md).
Every identity, size bound and connection to the inverse is checked in Lean.
No generator is needed for verification.

**AI contributions**

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

**Independent review**

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Independent review covered the Lean formalization.

No human mathematical review is claimed.
