# Largest symmetric intersecting word families need not come from one letter

For every alphabet of size at least three, **some largest symmetric intersecting family of words of length eight is not set-intersecting**. This answers the universal reading of a possibility raised by Sean Eberhard, Jeff Kahn, Bhargav Narayanan and Sophie Spirkl in [On symmetric intersecting families of vectors, v4, §4, p. 5](https://arxiv.org/pdf/1909.11578v4#page=5). They pose the question. This project supplies the disproof. Priority is unknown.

Two words intersect if they agree somewhere. A family is symmetric if coordinate permutations preserving it act transitively on positions. These permutations leave letters fixed. A family is set-intersecting in the authors’ sense if there is a letter and a symmetric intersecting family of sets of positions such that a word belongs exactly when it has that letter throughout one of the sets.

* `EKNS.eight` gives the length-eight result for every k ≥ 3. Size is compared with every symmetric intersecting family, including those with different symmetries.
* `EKNS.disproof` negates the assertion that for all n ≥ 1 and k ≥ 3 every largest such family is set-intersecting.

The [proof](informal-proof.md) gives an upper bound for set-intersecting families and constructs a symmetric intersecting family of that size which is not set-intersecting. If the maximum equals the bound, the construction is a maximizer. If the maximum is larger, no set-intersecting family attains it. Whether some set-intersecting maximizer always exists remains open here. The proof treats length eight only and leaves the question for all sufficiently large lengths unanswered.

## Earlier work

Eberhard, Kahn, Narayanan and Spirkl already asked the ternary question in [v1, §4, p. 7](https://arxiv.org/pdf/1909.11578v1#page=7) and [v2, §4, p. 5](https://arxiv.org/pdf/1909.11578v2#page=5). Their example requires two of three letters to occupy cyclic translates of prescribed sets. They exhibit a larger family using one letter. Those versions ask whether a single letter can witness all pairwise agreements. At a maximum this suffices for the v4 representation. Indeed, the realized supports of that letter form a symmetric intersecting family, and taking its lift preserves admissibility and includes every original word. Maximal size forces equality.

The exclusion of three-element supports has a precedent in [Ihringer and Kupavskii, Theorem 7](https://arxiv.org/pdf/1709.10462v3), attributed there to Füredi. A transitive orbit of intersecting triples would be regular, so that theorem allows at most seven positions. The Lean proof derives its support restrictions directly from the group action.

## Verify

Use Lean 4.36.0 and [Mathlib at fc4f59e](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842). From the [repository root](https://github.com/wispiANt/lean-proofs), with the repository CI prerequisites installed, run

```sh
(cd ekns && lake exe cache get)
scripts/check-challenge.sh ekns
(cd ekns && lake build)
python3 -I scripts/axiom-probe.py ekns
scripts/verify-comparator.sh ekns
```

[Challenge.lean](Challenge.lean) is the independent statement with two intentional placeholders. [Solution.lean](Solution.lean) proves both targets from the library in [Ekns](Ekns). The finite checks use kernel reduction. The allowed axioms are propositional extensionality, classical choice and quotient soundness.

## Provenance

| Paths | Origin and changes |
| --- | --- |
| Challenge.lean, Solution.lean, Ekns/*.lean | This project's Lean development, with module headers and public exports added for this package. No third-party proof source copied or adapted. |
| lean-toolchain, lakefile.toml, lake-manifest.json, comparator.json | Project configuration and Lake dependency pins. The default build includes both statement and solution. |
| README.md, informal-proof.md, formalization.yaml | Written for this package. The paper supplies the definitions on pp. 1–2 and 5 and the structural suggestion on p. 5. |

[Lean](https://github.com/leanprover/lean4/tree/v4.36.0) and Mathlib are external dependencies under Apache 2.0. The package uses the [repository license](https://github.com/wispiANt/lean-proofs/blob/main/LICENSE).

## AI contributions

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

## Independent review

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Independent review covered the submitted Lean statements, definitions, proofs, and build configuration, including the standalone Challenge file. Reviews were conducted in separate sessions from development.

No human mathematical review is claimed.
