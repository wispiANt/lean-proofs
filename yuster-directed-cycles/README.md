# Counterexamples to Yuster’s directed cycle bound for every k ≥ 4

For a digraph $D$, let $\tau_k(D)$ be the minimum number of arcs meeting all directed $k$-cycles. Let $\nu_k(D)$ be the maximum number of pairwise arc-disjoint directed $k$-cycles. Each cycle uses $k$ distinct vertices. Opposite arcs are allowed. We use loopless graphs with at most one arc per ordered pair.

Raphael Yuster, [*Packing and covering a given directed graph in a directed graph*](https://arxiv.org/abs/2312.01901v1), Conjecture 1.5, p. 3, states that for fixed $k\ge3$ every sufficiently large digraph satisfies $2\tau_k\le k\nu_k$. This package disproves it for every $k\ge4$.

**For each fixed $k\ge4$ there is a real $c>0$ such that for every sufficiently large $n$, some $n$-vertex digraph satisfies**
$$2\tau_k(D)\ge k\nu_k(D)+cn^2.$$
Thus even an additive $o(n^2)$ error cannot restore the bound. The construction uses opposite arcs. The case $k=3$ and the restriction to orientations are outside this result.

Yuster’s Corollary 1.4 gives a larger coefficient with an additive $o(n^2)$ error. Theorem 1.6 gives examples approaching the coefficient $k/2$. The strict quadratic excess above goes further. For $k=3$, McDonald, Puleo and Tennenhouse had already conjectured the corresponding bound even for directed multigraphs ([Conjecture 1.2, p. 2](https://arxiv.org/abs/1806.08809v2)).

## Proof and files

[The construction](informal-proof.md) uses two kinds of finite-field translations. Every closed walk of length $k$ has high weight. Meanwhile, deleting a cover leaves paths that force specific return arcs into that cover. Blowing up a finite example converts the strict gap into a quadratic one.

[Challenge.lean](Challenge.lean) has three deliberate placeholders. [Solution.lean](Solution.lean) proves all three results in namespace `YusterAllK`, using [YAK.lean](YAK.lean) and [YAK/](YAK/). The library repeats the definitions in [Statement.lean](YAK/Statement.lean).

| Declaration | Conclusion for each fixed $k\ge4$ |
|---|---|
| `quadratic_gap` | The displayed inequality |
| `fails_for_large_orders` | Strict counterexample at each sufficiently large order |
| `fails_for_all_k` | A finite strict counterexample |

## Provenance

The [earlier case k = 4](https://github.com/wispiANt/lean-proofs/tree/1ada99238495910191b7423bcb0954b878486483/yuster-directed-c4) proves `YusterC4.disproof`, the finite case for length four. Adding isolated vertices preserves both optima and gives arbitrarily large examples, but this alone gives no quadratic gap. The same authors also developed a large-length argument. This package extends the range and formalizes the quadratic gap. Novelty is unknown.

| Files here | Origin and changes | Licence |
|---|---|---|
| `YAK/Mixing.lean`, `Field.lean`, `Statement.lean`, `Challenge.lean` | Earlier package above, `YC4/Mixing.lean`, `Field.lean`, `Statement.lean` via our large-length development. General field and dimension, two generator types, variable cycle length and new targets. | Apache-2.0 |
| `YAK/Cluster.lean`, `Layer.lean`, `Cover.lean` | Reworked arguments from the same package’s `YC4/Internal.lean`, `Charging.lean` and `Layer.lean` for longer paths and bounded multiplicities. | Apache-2.0 |
| `YAK/Host.lean`, `Blowup.lean`, `Main.lean`, `YAK.lean`, `Solution.lean` | Our work, reusing our large-length weight and isolated-vertex arguments. New host, closed-walk estimate, blow-up and assembly. | Apache-2.0 |
| Lake files, toolchain and Comparator configuration | Adapted from the same earlier package for YAK and its three targets. | Apache-2.0 |

Claude Opus 5.5, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon collaborated on the mathematical research, formalization, and verification.

Claude Opus (version 5.6) and GPT-6.3 Astra independently reviewed the Lean formalization.

Review basis: The two reviews used separate sessions. Each reviewer recorded the expected statement from the sources before seeing the Lean files. Opus reviewed an earlier revision. The closing review checked the subsequent changes to the formalization inputs. Astra reviewed an earlier revision. The closing review checked the subsequent changes to the formalization inputs. Only comments changed in the Lean files. They clarify the heavy step in two-step paths, arc weights, the looplessness condition for independent fibres, provenance and mixing notation. The statements, proofs and build inputs stayed the same. Development checks were separate. No human review is claimed.

## Verify

Use `leanprover/lean4:v4.35.0-rc2` and Mathlib `v4.35.0-rc2` at `065356127b1dc0016f66b7283ce0ce2c4055aa55`. From this folder run

```sh
lake exe cache get
lake build
```

From the [repository root](https://github.com/wispiANt/lean-proofs) with the CI prerequisites installed, run the isolated check after fetching the cache and before building. Run the final two checks after building.

```sh
python3 -I scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb yuster-directed-cycles/formalization.yaml
scripts/check-challenge.sh yuster-directed-cycles
python3 -I scripts/axiom-probe.py yuster-directed-cycles
scripts/verify-comparator.sh yuster-directed-cycles
```
