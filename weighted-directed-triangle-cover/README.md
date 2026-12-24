# Weighted directed-triangle covering: the 7/4 bound

**Theorem.** In every finite loopless directed multigraph with nonnegative real arc weights, the minimum weight of an arc set meeting every directed triangle is at most **7/4** times the maximum fractional packing of directed triangles with those weights as arc capacities. Parallel and opposite arcs are allowed. The Lean statement supplies both a minimum cover and a maximum packing.

**Source.** See the [companion informal proof](informal-proof.md). Theorem 2 of Cooper–Grzesik–Kabela–Král', [*Packing and covering directed triangles asymptotically*](https://arxiv.org/abs/1909.07120), Eur. J. Combin. 101 (2022), 103462, gives **9/5** in the same setting. We reuse their Lemma 4 bipartition rounding idea and change the threshold mixture. As of 2026-12-07, we found no published result or preprint with a smaller constant for this inequality over all nonnegatively arc-weighted directed multigraphs; this is not a claim of priority.

**Proof idea.** Round an optimal fractional cover with a random bipartition and a mixture of 77 threshold choices. Complementary slackness charges the expected cover cost to packed triangles whose fractional cover values sum to one. An exact affine bound on the mixture's deletion probabilities limits each such charge to 7/4.

**Files.**
- `Challenge.lean`: the self-contained statement `Tuza.weighted_cover_le`, with a deliberate proof placeholder.
- `Solution.lean`: the proved theorem, using the same definitions in `Tuza/Basic.lean` without importing the challenge.
- `Tuza/`: the rounding, exact mixture certificate, and linear-programming proof.

**Scope.** This package formalizes the weighted 7/4 bound. It compares the cover to a fractional packing, not to an integral packing.

## Verify

From this folder, using the pinned Lean toolchain:

```sh
lake exe cache get
lake build
```

The build prints the solution theorem's axioms: `propext`, `Classical.choice`, and `Quot.sound`. The deliberate `sorry` warning is confined to `Challenge.lean`. The publishing repository's Comparator check compares the two statements and replays the solution with Lean, NanoDa, and con-ron.

**AI contributions**

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

**Independent review**

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

Independent review covered the Lean statement and proof of the 7/4 bound and included a separate build.

No human mathematical review is claimed.

[Repository root](../)
