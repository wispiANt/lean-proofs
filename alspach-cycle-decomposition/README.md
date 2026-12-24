# Alspach's cycle decomposition problem

**Lean proof of the Bryant–Horsley–Pettersson theorem (Alspach's problem).** For n odd, K_n
decomposes into cycles of lengths m₁, …, m_t if and only if 3 ≤ mᵢ ≤ n and ∑ mᵢ = n(n − 1)/2; for
n even, K_n minus a perfect matching decomposes into such cycles if and only if 3 ≤ mᵢ ≤ n and
∑ mᵢ = n(n − 2)/2.

## The two theorems

Both are in `Challenge.lean`, namespace `Alspach`. A cycle is a list of at least three distinct
vertices of `Fin n`; a cycle decomposition of a graph uses only its edges and covers every edge
exactly once (`IsCycleDecomp`).

- `Alspach.alspach_odd`: for odd `n` and any list `ms`, some cycle decomposition of
  `completeGraph (Fin n)` has cycle lengths exactly `ms` if and only if every entry lies in
  `[3, n]` and `ms.sum = n * (n - 1) / 2`.
- `Alspach.alspach_even`: for even `n` and any list `ms`, some perfect matching `I` of
  `completeGraph (Fin n)` and some cycle decomposition of `completeGraph (Fin n) \ I.spanningCoe`
  have cycle lengths exactly `ms` if and only if every entry lies in `[3, n]` and
  `ms.sum = n * (n - 2) / 2`.

## Source and proof

- D. Bryant, D. Horsley, W. Pettersson, [*Cycle decompositions V: Complete graphs into cycles of
  arbitrary lengths*](https://doi.org/10.1112/plms/pdt051), *Proc. London Math. Soc.* **108**(5)
  (2014), 1153–1192 ([arXiv:1204.3709](https://arxiv.org/abs/1204.3709)), Theorem 1.1. The Lean
  follows its proof: a joint induction on n for both parities, a reduction to "ancestor" lists, and
  three cases by the number of Hamilton cycles.
- The reduction and switching lemmas are from D. Bryant, D. Horsley,
  [*An asymptotic solution to the cycle decomposition problem for complete graphs*](https://doi.org/10.1016/j.jcta.2010.03.015),
  *J. Combin. Theory Ser. A* **117** (2010), and
  [*Decompositions of complete graphs into long cycles*](https://doi.org/10.1112/blms/bdp069),
  *Bull. London Math. Soc.* **41** (2009), with Thomason's theorem on Hamilton pairs.
- The circulant and triangle constructions draw on Bermond–Favaron–Mahéo (1989), Dean (2006), Bryant
  (2004), Bryant–Maenhaut (2004), Bryant–Chang–Rodger–Wei (2002) and Colbourn–Rosa (1986). The
  Langford constructions adapt Simpson (1983) and independently prove the extended-sequence instances
  needed from Linek–Mor (2004).

The small cases, which the paper takes from Balister's computer check, are kernel-checked
certificates here. Where the printed tables or proofs have misprints or missing cases, the Lean
repairs them and says so in the module comments. See [the proof outline](informal-proof.md) for the
route, the module for each step, and the main departures from the printed proofs.

## Prior formalizations

In searches of the Palomar registry, GitHub, Reservoir and Isabelle/Coq/HOL libraries between
2026-12-07 and 2026-12-12, we found no other completed machine-checked proof of either full parity
case. A separate Lean 4 effort
([compendium, p. 4](https://aliuyar.dev/papers/math/lean4-landmark-compendium.pdf#page=4)) proved
the odd-order long-cycle special case and formalized the ancestor-list reduction (V Theorem 3); it
did not complete either full parity case as of its December 2026 report. The
`google-deepmind/formal-conjectures` repository has a file
`FormalConjectures/Wikipedia/AlspachConjecture.lean` stating the problem; it is a statement, not a
proof, and we did not read or use it. This is a disclosure, not a claim of priority: the theorem is
Bryant, Horsley and Pettersson's.

## Build and check

```sh
lake exe cache get
lake build
```

`Challenge.lean` is the Comparator challenge and imports only Mathlib. It
contains the sole placeholders. `Solution.lean` proves the same two declarations
from the `Alspach` library (548 modules, about 89,000 lines including generated
certificate data); it does not import the challenge. From the containing
repository, run `bash scripts/verify-comparator.sh alspach-cycle-decomposition`
to check with Lean and the bundled NanoDa and con-ron kernels, using the supplied
`comparator.json`. The package pins Lean and Mathlib at `v4.35.0-rc2`. A full
build takes about an hour on a few cores; Comparator took about 80 minutes with
a peak of about 13 GB of memory.

Author and maintainer: `wispiANt`. See [formalization.yaml](formalization.yaml)
for the role of AI assistance. License: [Apache-2.0](../LICENSE).

**AI contributions**

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

**Independent review**

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

AI review covered the Lean statements and proofs.

No human mathematical review is claimed.

[Repository root](../)
