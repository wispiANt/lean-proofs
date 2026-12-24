# Spanning biclique colorings that require 2k − 4 components

For each positive integer k there is a finite complete bipartite graph with both sides nonempty and a k-edge-coloring in which every vertex sees every color. Every monochromatic component cover of this example has size at least **2k − 4**. Thus the universal covering number cov(2,k) is at least 2k − 4√k, as conjectured by Zoltán Király in [Gyárfás–Király, arXiv:1604.02791v1, §4, p. 13, second paragraph](https://arxiv.org/pdf/1604.02791v1#page=13).

For k ≥ 4 the displayed construction has minimum exactly 2k − 4. This equality holds under every choice of an agreeing coordinate on each edge. The canonical choice guarantees spanning. Determining the universal covering number in [Hawranick–Luo, Question 1.9](https://arxiv.org/pdf/2603.04704v1#page=3) remains outside the result.

## What the cyclic example gives

[Hawranick and Luo, §1.1, p. 3](https://arxiv.org/pdf/2603.04704v1#page=3) describe a cyclic coloring of the complete bipartite graph with k vertices on each side. Each color forms a perfect matching. Each component therefore covers just one left vertex, and one whole matching covers both sides. The minimum for this example is k. Theorem 1.8 also gives the universal value k for k = 2, 3.

It follows that the cyclic example already proves Király’s inequality for 1 ≤ k ≤ 16, since k ≥ 2k − 4√k exactly in that range among positive integers. At k = 17 the conjecture requires at least 18 components. The stronger bound 2k − 4 exceeds k starting at k = 5.

## Statements

[Challenge.lean](Challenge.lean) specifies the graph, cover predicate, words and canonical coloring. [Solution.lean](Solution.lean) proves five statements in namespace `Kiraly`. Read the [proof](informal-proof.md) for the counting and connectivity arguments.

| Declaration | Conclusion |
|---|---|
| `canonical_spanning` | With n ordinary letters the canonical rule agrees and spans all n + 3 colors, including n = 0. |
| `agreeing_exact` | For n ≥ 1 every agreeing rule on these vertices has minimum 2(n + 3) − 4. |
| `canonical_exact` | For k ≥ 4 the same canonical coloring with n = k − 3 spans k colors and has minimum 2k − 4. |
| `constant_gap` | For k ≥ 1 there is a spanning witness for the real bound 2k − 4. |
| `kiraly_lower_bound` | For k ≥ 1 there is a spanning witness for 2k − 4√k. |

A component carries its color and its Mathlib connected component. The cover predicate allows intersecting supports and multiple components of one color. A repeated copy of the same component can be discarded.

## Provenance

**AI contributions**

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

**Independent review**

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Independent review covered the Lean formalization.

No human mathematical review is claimed.

The source and proof history are summarized in [formalization.yaml](formalization.yaml). The package uses the Apache-2.0 license at the [repository root](https://github.com/wispiANt/lean-proofs).

| Files | Origin and changes |
|---|---|
| Challenge.lean, Kiraly/Defs.lean, Kiraly/Lower.lean, Solution.lean | Adapted from the authors' earlier Lean proof of the spanning lower bound. The word types and canonical rule are now public. The obstruction and spanning lemmas apply before existential packaging. |
| Kiraly/Stars.lean, Kiraly/Cover.lean, Kiraly.lean | Proofs for this construction, including arbitrary agreement choices. |
| Component and Covers | The representation follows [Google DeepMind's formalization of Liu–Yang](https://github.com/google-deepmind/formal-papers-2026/blob/704d409a167f1834d9c4b31e8c03bba27373ed83/arxiv/2609.17567/Papers/arxiv_2609_17567/MonochromaticCover.lean#L95-L104), whose source header records CC0 1.0. We use arbitrary colors, a cross-pair function and a Finset. No external proof code is vendored. |
| Lake files and comparator.json | Adapted from [perfect-matching-diameter](https://github.com/wispiANt/lean-proofs/tree/38d67714853f76063e81831c9ba1c70c79833a7e/perfect-matching-diameter), Apache-2.0, with package and target names changed. |
| Imports | [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842), Apache-2.0, including Hall's theorem and graph connectivity. |

## Verify

Use Lean v4.36.0 and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. From this folder run

```sh
lake exe cache get
lake build
```

From the repository root on Linux with Bubblewrap, Python with PyYAML, and Ruby run

```sh
python3 -I scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb kiraly/formalization.yaml
python3 -I scripts/axiom-probe.py kiraly
scripts/verify-comparator.sh kiraly
```
