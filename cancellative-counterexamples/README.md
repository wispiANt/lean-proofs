# Counterexamples to the balanced bound for cancellative families

On 30 points there is a cancellative family of **37,500 eight-sets**, more than the
36,864 transversals of a balanced partition into eight parts. The example
extends to every rank at least eight.

A family is cancellative if fixing any member A makes the map B ↦ A ∪ B
injective on the family. Write P(r,n) for the product of ⌊(n+j)/r⌋ over
0 ≤ j < r. This counts the transversals of a balanced r-partition.
[Bollobás (1974), p. 24](https://doi.org/10.1016/0012-365X%2874%2990105-8)
conjectured that every cancellative family of r-sets on n points has at most
P(r,n) members, with equality precisely for all transversals of a balanced partition.

| Declaration in `CancellableExamples` | Result |
|---|---|
| `counterexample` | For every r ≥ 8, some cancellative family of r-sets on n = 4r−2 points has more than P(r,n) members. |
| `eventual` | For each fixed r ≥ 9 there is a threshold N such that for every n ≥ N some such family exceeds P(r,n). |

The proofs leave the maximum size, equality cases and eventual behavior
at rank eight undetermined. See the [proof guide](informal-proof.md),
[challenge](Challenge.lean), [solution](Solution.lean) and [metadata](formalization.yaml).
Only the challenge has placeholders, one for each target.

## Mathematical sources

[Shearer (1996), equation (4) and p. 3](https://doi.org/10.37236/1239)
already disproved the bound. His construction on 3r−6 points works for
every r ≥ 10. He suggests using larger groups. Here we use groups of
five and a signed checksum. Priority for this specialization is unknown.

[Füredi (2011), §11, p. 16](https://arxiv.org/abs/1103.1934v1) records
eventual failure from rank eleven. For the related binary code method,
we rely on Füredi's Theorem 11.1 and Tolhuizen's ISIT 2000 summary
(p. 37), which describes cosets of binary linear codes with many information
sets. The [journal article](https://doi.org/10.1109/18.841182) was unavailable
in full. Neither proof here uses the binary method.

## Related formalizations

[Truth Mines, `uniform_lower`](https://github.com/tomato414941/truth-mines/blob/c0fec180f00a5dddc2b9bdec6d96183f64277c17/TruthMines/CancellativeDensity/Construction.lean#L81)
gives a cancellative family of r-sets of size at least binom(n,r)/(4·2ʳ).
This implies part of each result by arithmetic. At r = 22 and n = 86 the
bound exceeds 9·4²⁰. Appending a four-point part multiplies both the family
size and the balanced count by four, giving the first conclusion for r ≥ 22.
For the second, the ratio of this lower bound to P(r,n) tends to
rʳ/(4·2ʳ·r!) as n grows. This exceeds one at r = 12 and increases thereafter
by a factor (1+1/r)ʳ/2 per rank. These are deductions from the statement.
We inspected the source without independently building it.

[PaperLib](https://github.com/google-deepmind/formal-papers/blob/a83cc06f548cf3e81555fba2de928e8d66fbe8e5/PaperLib/Combinatorics/ExtremalGraphTheory/CancellativeTuran.lean)
proves the upper bound at rank three and provides
[products of cancellative pairs](https://github.com/google-deepmind/formal-papers/blob/a83cc06f548cf3e81555fba2de928e8d66fbe8e5/PaperLib/Combinatorics/SetFamily/CancellativePairs.lean).
The metadata also links a related uniform hypergraph definition.
No code from these projects is used here.

## Provenance

| Files | Origin and changes |
|---|---|
| [CancellableExamples.lean](CancellableExamples.lean) and Challenge.lean | Generalize `CancellativeFive.Valid` and `P` from the [rank-five challenge](https://github.com/wispiANt/lean-proofs/blob/52c464d724b3a280b8df9ef1b246b602466b0471/cancellative-five/Challenge.lean) to variable rank. Apache-2.0. The challenge repeats these definitions for isolated checking. |
| Solution.lean and informal-proof.md | Project proofs and exposition. The two statements are reproduced with proofs in Solution.lean. |
| README.md and formalization.yaml | Project text. Verification instructions, credits and metadata follow our rank-five exact project, which uses the [earlier rank-five package](https://github.com/wispiANt/lean-proofs/tree/52c464d724b3a280b8df9ef1b246b602466b0471/cancellative-five) format under Apache-2.0. |
| lakefile.toml and comparator.json | Adapt our rank-five exact layout, following the [public package format](https://github.com/wispiANt/lean-proofs/tree/1ada99238495910191b7423bcb0954b878486483/perfect-matching-diameter) under Apache-2.0 with this library and its two targets. |
| lean-toolchain and lake-manifest.json | Project pins for Lean and [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). No vendored dependencies. |

## Verify

Use Lean 4.36.0 and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 as pinned. From this directory run `lake exe cache get` and `lake build`. From the [repository root](https://github.com/wispiANt/lean-proofs) with Python 3, PyYAML, Ruby and bubblewrap installed, run the checks below. The comparator uses Lean and the bundled independent kernels.

```sh
FOLDER=cancellative-counterexamples
ruby scripts/validate-formalization.rb "$FOLDER/formalization.yaml"
python3 -I scripts/check-lean-sources.py
(cd "$FOLDER" && lake exe cache get) && scripts/check-challenge.sh "$FOLDER"
(cd "$FOLDER" && lake build)
python3 -I scripts/axiom-probe.py "$FOLDER"
scripts/verify-comparator.sh "$FOLDER"
```

## AI contributions

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

## Independent review

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Independent review covered the submitted Lean statements, definitions, proofs, and build configuration, including the standalone Challenge file. Reviews were conducted in separate sessions from development.

No human mathematical review is claimed.
