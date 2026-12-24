# Baranyai's theorem with prescribed class sizes

**Theorem (Baranyai 1975).** Let a₁ + ⋯ + a_t = C(n, k). The k-subsets of an n-set can be
split into t classes of sizes a₁, …, a_t so that, for n > 0, in class i every
vertex lies in ⌊k aᵢ/n⌋ or ⌈k aᵢ/n⌉ sets. When n = 0 there is no degree condition.

This is Theorem 4 of Brouwer and Schrijver, [*Uniform hypergraphs*](https://ir.cwi.nl/pub/10105/10105D.pdf),
in A. Schrijver (ed.), *Packing and Covering in Combinatorics*, Mathematical Centre Tracts 106, Mathematisch Centrum, Amsterdam, 1979, pp. 39–73, with multiplicity s = 1. Classes may be empty.
For 0 < k and 0 < n with k dividing n, taking all class sizes equal to n/k gives a factorization into perfect matchings. This is the classical factorization of the complete k-uniform hypergraph.

**Relation to earlier Lean work.** Earlier Lean proofs of the divisible perfect-matching case include
[Traverso's](https://github.com/jtraverso/baranyai-theorem/tree/0ff6d6f4005b0b68114e0b99e6d342742918b629)
(Palomar PALOMAR-2026-11-06-000003), [ATLAS's](https://github.com/facebookresearch/atlas-lean),
[Bald's](https://github.com/jpbald93/baranyai/tree/1ab21623da9572cb10a8630a086c010b9e554269) and
[Leung's](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-03-000039&version=1) (in an Erdős 643
development, Palomar PALOMAR-2026-12-03-000039). Bald also states the prescribed-size form without
proving it. This package proves that form, using Traverso's matrix-rounding formalization. We found
no earlier public machine-checked proof of it in a search through 2026-12-07; the result is classical
and this is not a claim of priority.

**Proof idea.** Add the vertices one at a time. At each stage, a table records how many members of each
class hold each partial set. A real matrix rounding chooses which members gain the next vertex, keeping
every degree and the remaining average degree between floor and ceiling. See `informal-proof.md`.

**Files.**
- `Challenge.lean`: the statement (`Baranyai.baranyai`).
- `Solution.lean`: the statement proved by the library.
- `Baranyai/Rounding.lean`: the matrix rounding lemma, adapted from Traverso (below).
- `Baranyai/Step.lean`: the stage invariant and the inductive step.
- `Baranyai/Final.lean`: the theorem from the last stage.

**Code adapted from Traverso.** `Baranyai/Rounding.lean` is Juan Pablo Traverso Gianini's Apache-2.0
code, assembled into one file from `LeanPool/MaxFlowMinCut.lean` of
[dross-fractional-triangle-decomposition @7720b7b](https://github.com/jtraverso/dross-fractional-triangle-decomposition/tree/7720b7b591e606d5a56f1d935d8be650dcbf6c6f)
(with the real-valued maximum-flow existence and max-flow/min-cut results omitted;
that file is from Traverso's Palomar entry PALOMAR-2026-10-15-000008) and `BaranyaiLib/IntegralFlow.lean` and
`BaranyaiLib/Rounding.lean` of [baranyai-theorem @0ff6d6f](https://github.com/jtraverso/baranyai-theorem/tree/0ff6d6f4005b0b68114e0b99e6d342742918b629),
and ported from Lean v4.35.0-rc3 to v4.35.0-rc2. Its copyright header is kept, with a line marking the
changes (assembly, omitted parts, the namespace renamed from `Contrib.MaxFlowMinCut` to
`Baranyai.MaxFlowMinCut`, and the port). It is under Apache-2.0, the same licence as this repository (root `LICENSE`). `Baranyai/Step.lean` follows the shape of Traverso's
k | n induction but is new code.

**AI contributions**

Claude Opus 5.5/5.6, Claude Fable 5.2, GPT-6.2 Sol, GPT-6.2/6.3 Astra, and Gemini 4 Neon.

AI assistance encompassed mathematical research, proof development, Lean formalization, documentation, and verification.

**Independent review**

Claude Opus 5.5/5.6 and GPT-6.2/6.3 Astra.

AI review covered the Lean statements and proofs.

No human mathematical review is claimed.

[Repository root](../)
