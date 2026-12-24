# A real operator with two minimal complex invariant subspaces

[Catalin Badea, Remark 4.4, p. 18](https://arxiv.org/pdf/2612.11974v1#page=18) asks whether a bounded real Hilbert space operator with only trivial closed invariant subspaces can acquire a nontrivial closed invariant subspace on complexification while commuting with no bounded real square root of −I.

**Yes.** In [Solution.lean](Solution.lean), `Badea.badea` gives such an operator T on a separable infinite-dimensional real Hilbert space. It satisfies ‖Tⁿ‖^(1/n) → 0 and its complexification has spectrum {0}. The stronger `Badea.badea_extended` proves that this example has exactly two minimal nonzero closed complex invariant subspaces. This counts the minimal ones only. The general minimality question mentioned earlier in the remark remains outside the result.

[Challenge.lean](Challenge.lean) uses pairs (x,y) for x + iy. Multiplication by a + ib sends (x,y) to (ax − by,bx + ay), and the complexified operator sends it to (Tx,Ty). The maximum norm gives the Hilbert sum topology since the square-sum norm lies between it and √2 times it. See the [informal proof](informal-proof.md) and [metadata](formalization.yaml).

## Earlier results

Abramovich, Aliprantis, Sirotkin and Troitsky study complexification on real Banach spaces in [*Some open problems and conjectures associated with the invariant subspace problem*](https://doi.org/10.1007/s11117-004-3786-9). In the author manuscript, Problem I asks whether a minimal nonzero closed invariant subspace always exists. Theorem 12 describes proper nonzero invariant graphs and proves minimality for a bounded commuting square root of −I. A closed graph can also have a proper dense domain. Finding one such graph would still leave the possibility of a different, bounded square root. Here the argument excludes every bounded commuting square root.

Badea's Theorem A gives examples with only trivial complex invariant subspaces. Proposition 1.2 and Theorem B give examples with two minimal graphs, but multiplication by i supplies a bounded commuting square root of −I. The same obstruction applies whenever one simply regards a complex linear operator as real linear. The [metadata](formalization.yaml) lists related complex Lean statements examined in a bounded source comparison on 17 December 2026. That comparison establishes no priority.

## Provenance

Badea's normalized endpoints and phase argument motivate the construction. It also adapts Lemmas 3.1 and 3.2 of [Claude (Anthropic), *A counterexample to the invariant subspace problem on ℓ²*](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces/paper.pdf). Upstream paths below are relative to [Anthropic's project at 6bb031d7ecd6f25331359cd20e5d4333f389da9b](https://github.com/anthropics/formal-math/tree/6bb031d7ecd6f25331359cd20e5d4333f389da9b/isp-hilbert-spaces), Apache-2.0.

| Local files | Upstream | Changes |
|---|---|---|
| [LICENSE](LICENSE), [NOTICE](NOTICE) | Same paths | Unchanged. The notice describes the full upstream distribution. |
| Minimal/{Blocks,Slots,Lemma1,Lemma2Setup}.lean | Same paths | Lean 4.36 module headers and visibility. Adjusted the off-diagonal coefficient proof in Blocks. |
| Badea/{Canonical,Endpoints}.lean | Minimal/{Blocks,Slots}.lean | Truncation and endpoint estimates in the real geometry. |
| Badea/{Chain,Reach,Comparison}.lean | Minimal/{Lemma2Reach,Lemma2Split}.lean | Exact reach, uniform real pairing and signed diagonal estimates. |
| Badea/{Completion,Transfer}.lean | Minimal/Limit.lean | Real basis extensions, closure of the union and strong convergence. |
| Other Badea modules, Challenge and Solution | This package | Real distortion, tower, spectral and invariant subspace arguments and theorem statements. |

The nested Mathlib adaptations in Slots, Lemma1 and Completion trace to [Mathlib at d13f23b723b8a846827a245b89c10fc7d3f11612](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612), Apache-2.0. NOTICE and the source comments list paths and credits.

## Verify

Lean `leanprover/lean4:v4.36.0` and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` are pinned. In this directory run

```sh
lake exe cache get
lake build
```

From the [repository root](https://github.com/wispiANt/lean-proofs) run

```sh
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb badea-real-invariant/formalization.yaml
python3 -I scripts/axiom-probe.py badea-real-invariant
./scripts/verify-comparator.sh badea-real-invariant
```

The two deliberate placeholders are in Challenge. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.

**AI contributions**

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

**Independent review**

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Independent review covered the Lean formalization.

No human mathematical review is claimed.
