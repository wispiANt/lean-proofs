# The Turán graph maximizes the Schatten p-norm among r-partite graphs

Let n ≥ r ≥ 2 be integers and let p > 2 be real. Among simple r-colorable
graphs on n vertices, the balanced complete r-partite graph Tᵣ(n) uniquely
maximizes the Schatten p-norm of the adjacency matrix up to isomorphism.
This answers [V. Nikiforov's Conjecture 4.48](https://arxiv.org/pdf/1510.02850v2#page=50).
The [published article](https://doi.org/10.1016/j.laa.2016.05.011) states the same conjecture in §4.5.2 on page 135.
At p = 2 the square of the norm is twice the number of edges, so the classical
Turán theorem suffices.

The [challenge](Challenge.lean) and [solution](Solution.lean) share the
[definitions](Nikiforov/Statement.lean). The target is `Nikiforov.conjecture448`.
The norm is the p-th root of the sum of the absolute adjacency eigenvalues
raised to p, counting multiplicities. The library proves the singular-value
interpretation in [Norm](Nikiforov/Norm.lean). Unused colors can be made
nonempty by splitting color classes. The library also handles the trivial
one-color case and establishes the same maximum when p ≥ 3 and only cliques
of size r+1 are forbidden.

## Proof and credit

Two earlier results cover boundary cases. For r = 2, [G. Arizmendi and O. Arizmendi, Proposition 4.7(ii)](https://arxiv.org/pdf/2012.14114v2) bound the p-energy by 2m^(p/2) for m edges. The balanced complete bipartite graph attains this bound and uniquely maximizes m up to isomorphism. For r = n, [Božin and Lazarević, Theorem 3](https://doi.org/10.2298/AADM241111013B) give the strict complete-graph bound.

The [proof guide](informal-proof.md) explains why completing a coloring
requires a separate argument below p = 3. It also describes the use of
[Omar's determinant method](https://github.com/omar7550/ml-optimization-frontiers/blob/8ee3a3105c91b115d3b2c46d43fc8ad528ded6a0/rpartite-schatten-norms-nikiforov/proof.pdf)
for complete multipartite graphs when 2 < p < 4. At p = 4 the Lean proof uses the fourth-moment argument. Both Omar and
[Eriksson](https://github.com/lluiseriksson/nikiforov-schatten-norm-conjectures/tree/86a07ab1d20fa061e1e8555a546764aa12f2b21f)
report bipartite and even-exponent cases. Eriksson's
[integer transfer lemma](https://github.com/lluiseriksson/nikiforov-schatten-norm-conjectures/blob/86a07ab1d20fa061e1e8555a546764aa12f2b21f/lean/NikiforovSchatten.lean#L524)
is related formal work. See [metadata](formalization.yaml) for scope and references.

| Files | Origin and changes | License |
|---|---|---|
| Challenge.lean, Solution.lean, Nikiforov.lean, Nikiforov/*.lean except Corners | wispiANt, proof and definitions split into library and target | Apache-2.0 |
| generate.py, Nikiforov/Corners.lean | wispiANt, run `python3 generate.py` with SymPy 1.14 from this folder. Inputs are the formula and six binary choices in the script. | Apache-2.0 |
| Lake files, comparator.json, documentation | wispiANt, [project layout](https://github.com/wispiANt/lean-proofs/tree/a6f66a6b8734f76c9ba1ebd01f55f0ba5c4d55b8/perfect-matching-diameter) with this package's targets | Apache-2.0 |
| [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) | imported dependency, unchanged | Apache-2.0 |

## Verify

In this folder with Lean `v4.36.0` and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` run

```sh
lake exe cache get
lake build
```

From the [repository root](https://github.com/wispiANt/lean-proofs), with
PyYAML, Ruby and bubblewrap available as in CI, run

```sh
ruby scripts/validate-formalization.rb nikiforov-448/formalization.yaml
python3 -I scripts/check-lean-sources.py
python3 -I scripts/axiom-probe.py nikiforov-448
./scripts/verify-comparator.sh nikiforov-448
```

Challenge contains one deliberate placeholder. The permitted axioms are
`propext`, `Classical.choice` and `Quot.sound`.

**AI contributions**

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

**Independent review**

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Independent review covered the Lean formalization.

No human mathematical review is claimed.
