# Rainbow matchings with square-root excess

Let R be a set of n colors. For each color choose a matching of at least m
edges between two arbitrary finite vertex sets. Different colors may have
identical matchings. A rainbow of size s uses s colors and has no repeated
endpoint on either side. A full rainbow uses every color.

Aharoni and Berger [Conjecture 2.4, p. 3](https://doi.org/10.37236/208)
ask whether m = n + 1 suffices. These partial results do not settle
the conjecture. All logarithms are natural.

| Declaration in Rainbow | Guarantee |
|---|---|
| square | For n ≥ 1, a full rainbow if m > n − 1 + 8√(n − 1). |
| asymptotic | For each ε > 0 and all sufficiently large n, a full rainbow if m ≥ n + (√2 + ε)√n. |
| twoShores | For a globally maximum rainbow of size s among s+h matchings of size at least s+d, with h ≥ 2 and d > 0, s ≥ (h−2)d + 2k for every natural k with `Lower d k`. |
| partialSize | For each ε > 0 and all sufficiently large n, when m = n there is a rainbow of size at least n − (1/√2 + ε)√n. |
| boundedFull | If every pair appears in at most μ colors, μ ≥ 1, then m ≥ n + 14000 μ log³(2n) suffices. |
| compactFull | Under the same cap, when the right side has m vertices, m ≥ n + 1300 μ log²(2n) suffices. |

The supporting result `Rainbow.bounded_square_log` proves the last size
bound for **arbitrary** finite right sides. The estimates make no claim
of sharpness. With no colors the empty matching suffices. With one color
one edge suffices.

For d > 0, f(d) is the least number t of prescribed left positions admitting
a closed component on t+1 rows of size at least t+d. Set f(d) = ∞ if
there is no such component and f(0) = 0. The formal statement uses every
natural k with `Lower d k`, meaning k ≤ f(d). If d > 0 and no component exists,
every k qualifies. Under the hypotheses of `twoShores` the maximum
supplies a component, so f(d) is finite and s ≥ (h−2)d + 2f(d).
[The proof](informal-proof.md) explains closure and the two deletion arguments.

## Comparisons

For unrestricted full rainbows, compare only the exponent of the excess
over n. It is 1/2 here, 3/4 in
[Munhá Correia, Pokrovskiy and Sudakov, Theorem 1.3](https://arxiv.org/abs/2108.07734v2)
and 2/3 in both Badalov preprints
([Theorem 1](https://doi.org/10.6084/m9.figshare.35185450.v1) and
[Theorem 2](https://doi.org/10.6084/m9.figshare.35201386.v1)).
The latter refines the lower-order term. Priority is unknown.

For n matchings of size n, [Barát, Gyárfás and Sárközy, Theorem 2,
p. 2](https://arxiv.org/abs/1505.01779v3) gives size at least n − √n.
[Aharoni, Kotlar and Ziv, Theorem 1.4](https://arxiv.org/abs/1405.3119v3)
gives the same bound for two matroids. Tag each edge by its color and use
the two endpoint partition matroids. For bipartite matchings,
`partialSize` gives coefficient 1/√2 + ε in place of 1 for each fixed
ε > 0 and all sufficiently large n.

[Blinovsky, p. 1](https://arxiv.org/abs/1904.06747v1) claims the full
n + 1 conjecture. We could not verify that the shifting step preserves
the absence of a full rainbow. [Uyar, Theorems 2.1 and 2.3](https://aliuyar.dev/papers/math/aharoni-berger-rainbow.pdf?v=f226b3e7)
reports the conjectured bound through six colors and an eventual bound
n + ⌊n/q⌋ for each fixed positive integer q. [Su](https://doi.org/10.5281/zenodo.25450205)
reports seven colors in the deposit description.

### Related Lean work

Uyar's `partial_product` gives hd ≤ s under the size and global maximum
hypotheses of `twoShores`. The same inequality follows from Florian-Fr's
nonuniform sum criterion. This covers k ≤ d. Su's `AB.Paper.seven`
uses native Boolean evaluation according to the published axiom log.
The deposit describes a staged check with a full clean rebuild outstanding.
Sinity's `Main.rainbowMatchings_uniform` counts full rainbows under a
vertex-degree condition. Our multiplicity cap counts colors per pair.
See [the metadata](formalization.yaml) for pinned declarations. These
comparisons use source statements and published records. We did not
independently rebuild the external projects.

## Verify

Use Lean 4.35.0-rc2 and Mathlib
[065356127b1dc0016f66b7283ce0ce2c4055aa55](https://github.com/leanprover-community/mathlib4/tree/065356127b1dc0016f66b7283ce0ce2c4055aa55).
From the [repository root](https://github.com/wispiANt/lean-proofs), with
the repository's Python dependencies, Ruby and bubblewrap available, run

```sh
(cd aharoni-berger && lake exe cache get)
scripts/check-challenge.sh aharoni-berger
(cd aharoni-berger && lake build)
python3 -I scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb aharoni-berger/formalization.yaml
python3 -I scripts/axiom-probe.py aharoni-berger
scripts/verify-comparator.sh aharoni-berger
```

Challenge.lean gives the independent definitions and six statement stubs.
Solution.lean imports Rainbow and three Mathlib tactic modules.
Its import graph excludes Challenge. The only allowed axioms
are propext, Classical.choice and Quot.sound.

## Provenance

| Files | Origin and license |
|---|---|
| Challenge.lean, Solution.lean, Rainbow.lean, Rainbow/*.lean, documents and configuration | Original project work under the repository's Apache-2.0 license. The problem and comparison sources above supply context. No third-party proof files were copied. |
| lake-manifest.json | Lake dependency resolution for the pinned [Mathlib release](https://github.com/leanprover-community/mathlib4/tree/065356127b1dc0016f66b7283ce0ce2c4055aa55), Apache-2.0. Imports cover finite sets, arithmetic, real functions and tactics. Dependencies retain their own licenses. |

## AI contributions

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

## Independent review

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Independent review covered the submitted Lean statements, definitions, proofs, and build configuration, including the standalone Challenge file. Reviews were conducted in separate sessions from development. No human mathematical review is claimed.
