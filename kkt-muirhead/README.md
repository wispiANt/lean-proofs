# Kato–Kosuda–Tokushige Conjecture 2

For every $r\ge3$, the polynomial difference $F-G$ in
[Extending Muirhead’s inequality](https://n-tokushige.github.io/x/MI_final.pdf)
(pp. 4–5, equations (5)–(8)) is nonnegative on the entire nonnegative
orthant. Equality holds exactly when all inputs are equal.

For example, at rank three the difference reduces to
$\sum_i x_i^2-\sum_{i<j}x_i x_j$, half the sum of the three squared
pairwise differences. The proof uses the same argument for every rank
$r\ge3$. For positive inputs it uses concavity after a logarithmic change
of variables, treating product one separately. A separate argument covers
zero entries.

[Challenge.lean](Challenge.lean) states the question with one deliberate
placeholder. [Solution.lean](Solution.lean) proves the same theorem
`kato_kosuda_tokushige` using the [KKT library](KKT/).
The [informal proof](informal-proof.md) gives the formulas and argument.

## Sources and scope

Mitsuo Kato, Masashi Kosuda and Norihide Tokushige posed Conjecture 2
in [Extending Muirhead’s inequality](https://doi.org/10.1007/s00373-021-02356-z).
In the author PDF they state the conjecture on p. 5 and report computer
verification for $3\le r\le11$ on p. 11.

Toshihiro Shimizu and Norihide Tokushige proved Conjecture 1 for inputs
in $(0,1)^r$ ([version 1](https://arxiv.org/abs/2609.33187v1), Theorem 1,
p. 1). We adapt their logarithmic normalization, curvature argument,
reduction to one negative argument and balancing step (pp. 2–5).
For the comparison corresponding to Lemma 2, we use a different proof
by cross multiplication and induction.

Priority for the general case is unsettled. The theorem makes no claim
about coefficientwise inequalities or the existence of a flow.

## Verify

Use Lean 4.36.0 and mathlib at
[fc4f59e577feb1a4956671bc04ac18aaaf8cd842](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842).
From the [repository root](https://github.com/wispiANt/lean-proofs),
with the metadata dependencies and sandbox tools from the CI workflow, run

```sh
(cd kkt-muirhead && lake exe cache get)
scripts/check-challenge.sh kkt-muirhead
(cd kkt-muirhead && lake build)
python3 -I scripts/axiom-probe.py kkt-muirhead
scripts/verify-comparator.sh kkt-muirhead
```

## Provenance

| Files | Origin and changes |
|---|---|
| KKT.lean, KKT/*.lean, Solution.lean and Challenge.lean | Project proof and statement, adapted to Lean modules. No vendored proof code. |
| lean-toolchain, lakefile.toml, lake-manifest.json and comparator.json | [Repository layout example](https://github.com/wispiANt/lean-proofs/tree/1ada99238495910191b7423bcb0954b878486483/perfect-matching-diameter), Apache-2.0. Same toolchain and dependencies, renamed project and replaced target list. |
| Markdown and formalization.yaml | Written for this proof. |

The [repository license](../LICENSE) is Apache-2.0. Mathlib is an imported
[Apache-2.0 dependency](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/LICENSE).

## AI contributions

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon. AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

## Independent review

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Independent review covered the submitted Lean statements, definitions, proofs, and build configuration, including the standalone Challenge file. Reviews were conducted in separate sessions from development.

No human mathematical review is claimed.
