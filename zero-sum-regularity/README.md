# Zero-sum regularity of homogeneous linear equations

For each arity k ≥ 3, write Fᵣ for the equations with finite r-color Rado number and Zₖ for those with finite zero-sum Rado number modulo k. The equations have k nonzero integer coefficients and positive integer variables. Coordinates may repeat and colors may go unused.

**Fₖ ⊊ Zₖ = F₂.** Finiteness agrees even when the least bounds differ.

Mario Huicochea and Amanda Montejano posed Problems 1–3 in [§4 of the preprint](https://arxiv.org/pdf/2109.07539v1#page=9) and [the journal article](https://ajc.maths.uq.edu.au/pdf/86/ajc_v86_p430.pdf#page=10). We restrict Fᵣ to the same k variables as Zₖ, as required for the comparison in (1). A literal reading of Fᵣ across all arities would settle Problems 1 and 2 just by admitting equations of other arities, such as x = y. The table gives the declarations in namespace `ZeroSum`.

| Question | Answer | Lean |
|---|---|---|
| 1. Is Z₃ properly contained in F₂? | No. Equality holds at every arity under consideration. | `problemOne`, `classification`, `finite_iff` |
| 2. Is Fₖ properly contained in Zₖ for all k ≥ 3? | Yes. | `problemTwo` |
| 3, preprint. Is Zₖ contained in Fₖ₋₁ for all k ≥ 3? | No. Exactly k = 3 works. | `preprintThree`, `weak_iff` |
| 3, journal. Is the containment strict? | Never. At k ≥ 4 the reverse inclusion is strict. | `journalThree`, `reverseStrict` |

See the [proof](informal-proof.md) for the two-color profile argument and the separating equation. Equation (1) gives only the weak inclusions Fₖ ⊆ Zₖ ⊆ F₂, despite the strict sign in the preprint discussion before Problem 2.

## Prior results

Huicochea and Montejano already settle Problem 2 at k = 3. For x + 2y = 4z, §4 and Proposition 4.1 give a finite zero-sum bound of 8 and a three-color obstruction using the exponent of 2 modulo 3. The binary Rado number is 4. Our proof of strictness uses a different equation, x + y = 4z at k = 3, as part of a single construction for every k.

## Provenance

| Files | Source and use |
|---|---|
| `PaperLib/Combinatorics/Ramsey/{VanDerWaerden,PartitionRegular,RadoNumber,HomogeneousRegularity}.lean` | [Google DeepMind PaperLib](https://github.com/google-deepmind/formal-papers/tree/6fbdced1be1cb1154052f19f5ca64052e32dc819/PaperLib/Combinatorics/Ramsey), [Apache-2.0](PaperLib/LICENSE). Progressions, Brauer bound, Rado predicates, compactness, weak inclusions and question statements. Only RadoNumber.lean changed. Three `@[expose]` attributes preserve the interval map’s auxiliary proof name and definition heights across the module boundary for Comparator. |
| `Challenge.lean` | Extracts thirteen definition bodies verbatim from the last two files above to state the targets using only Mathlib imports. Exposes `toPNatVec` to match the auxiliary proof name. |
| `ZeroSum/*.lean`, `Solution.lean` | Proofs for this package. Solution uses the original PaperLib declarations. |
| `lake-manifest.json` | Lake dependency resolution from `lakefile.toml` via `lake update`. |

[OtherDirections.lean](https://github.com/google-deepmind/formal-papers-2021/blob/44d59df0aa601f2129f6a1eab8d44caedfddbccc/arxiv/2109.07539/Papers/arxiv_2109_07539/OtherDirections.lean) formalizes the paper’s ternary separation in `homogRegularFamily_three_ssubset_homogZeroSumRegularFamily`, proves the weak inclusion at three in `homogZeroSumRegularFamily_three_subset_pred` and reduces the two universal preprint questions to k ≥ 4. No code from that file is used here.

## Verify

Use Lean 4.36.0 and Mathlib [fc4f59e5](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). In this folder run

```sh
lake exe cache get
lake build
```

From the [repository root](https://github.com/wispiANt/lean-proofs), with PyYAML and Bubblewrap available, run

```sh
python3 -I scripts/check-lean-sources.py
python3 -I scripts/axiom-probe.py zero-sum-regularity
scripts/verify-comparator.sh zero-sum-regularity
```

All eight targets use only the standard Lean axioms `propext`, `Classical.choice` and `Quot.sound`. The eight deliberate placeholders belong to Challenge alone.

**AI contributions**

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

**Independent review**

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Independent review covered the Lean formalization.

No human mathematical review is claimed.
