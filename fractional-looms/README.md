# Fractional covering numbers of looms

The answer to both Conjectures 4.1 and 4.2 in [*Looms*, arXiv v2, p. 8](https://arxiv.org/pdf/2309.03735v2#page=8) is negative. Conjecture 4.1 predicts that the fractional covering number of the union equals the larger rank. Conjecture 4.2 predicts that each side has fractional covering number equal to the opposite rank.

Maksim Sekletsov had already answered both questions in [*Fractional counterexamples for looms*](https://doi.org/10.5281/zenodo.22945080) (3 September 2026). Theorem 1.1 uses binary marginals and cloning to construct a (12,32)-loom. Theorem 1.2 gives equal ranks with all three fractional optima divided by the rank tending to zero. For the individual sides, fractional matching and covering have the same optimum by linear programming duality.

Here we formalize a different construction based on a doubled pentagon. It starts at equal ranks (8,8) on 65 vertices and gives exact integral and fractional minima for every positive power. The Lean theorems assert existence. In `Loom.eight`, the same weight covers the union and each side for a total of 15/2, below the predicted 8 in all three cases. The lower bounds show that this cost is optimal. For every positive integer t, the ratio of the optimum to the predicted value is (15/16)^t < 1.

| Lean theorem | Order | Both ranks | Integral minimum on each side | Integral minimum on union | Fractional minimum on each side and union |
|---|---:|---:|---:|---:|---:|
| `Loom.eight` | 65 | 8 | 8 | 15 | 15/2 |
| `Loom.powers` for t ≥ 1 | 65^t | 8^t | 8^t | 2·8^t − 1 | (15/2)^t |

Every vertex occurs on both sides. Every opposite pair meets exactly once. Each family consists of **all** minimum-cardinality covers of the other. A common nonnegative weight gives every edge total weight one. A pin would have to be a set, with indicator weights. These theorems concern fractional covers and make no claim about the pinnability conjectures.

[Challenge.lean](Challenge.lean) gives the definitions and statements. [Solution.lean](Solution.lean) assembles the proofs. The [informal proof](informal-proof.md) explains the construction, both finite distributions and the induction.

## Provenance

Ron Aharoni, Eli Berger, Joseph Briggs and He Guo posed both conjectures in [*Looms* v1](https://arxiv.org/pdf/2309.03735v1). We use the numbering of [v2](https://arxiv.org/pdf/2309.03735v2), coauthored with Shira Zerbib.

Corollary 2.5 gives the union upper bound. The paper also settles special cases, including rank two on one side (Theorem 7.3) and ranks (3,3) (Theorem 8.1 and Corollary 8.2). Our construction starts with the doubled pentagon. The powers follow by adapting the blow-up in §5.2 with identical inner looms. We prove the product bounds directly.

[formalization.yaml](formalization.yaml) identifies related fractional cover definitions and inequalities in PaperLib and Tau Ceti.

| Files | Origin and use |
|---|---|
| Challenge, Solution and FractionalLooms Lean sources | Written for this proof. No external Lean proof files copied or adapted. |
| FractionalLooms/Masks.lean | Generated from the five cyclic boundary pairs and five diagonals by `python3 generate_masks.py > FractionalLooms/Masks.lean`. The generator is optional. Lean checks the file directly. |
| Library dependency | [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842), Apache-2.0, unmodified. The Lake manifest pins the transitive dependencies. |

The [repository root](https://github.com/wispiANt/lean-proofs) supplies the Apache-2.0 license and checking scripts.

## Verify

Use Lean `leanprover/lean4:v4.36.0` and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. From this folder run

```sh
lake exe cache get
lake build
```

From the repository root run

```sh
python3 -I scripts/check-lean-sources.py
python3 -I scripts/axiom-probe.py fractional-looms
bash scripts/verify-comparator.sh fractional-looms
```

Only Challenge contains deliberate placeholders. The two Solution theorems use only `propext`, `Classical.choice` and `Quot.sound`.

**AI contributions**

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

**Independent review**

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Independent review covered the Lean formalization.

No human mathematical review is claimed.
