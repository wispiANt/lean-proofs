# Baranyai's theorem with prescribed class sizes

**Theorem (Baranyai 1975).** Let a₁ + ⋯ + a_t = C(n, k). The k-subsets of an n-set can be
split into t classes of sizes a₁, …, a_t so that in class i every vertex lies in
⌊k aᵢ/n⌋ or ⌈k aᵢ/n⌉ sets.

This is Theorem 4 of Brouwer and Schrijver, [*Uniform hypergraphs*](https://ir.cwi.nl/pub/10105/10105D.pdf)
(CWI), with multiplicity s = 1. Classes may be empty. When k divides n and every aᵢ = n/k, each class
is a perfect matching: the classical factorization of the complete k-uniform hypergraph.

**What is new here.** Earlier Lean formalizations prove the k | n case
([Traverso](https://github.com/jtraverso/baranyai-theorem/tree/0ff6d6f4005b0b68114e0b99e6d342742918b629),
Palomar PALOMAR-2026-11-06-000003; [ATLAS](https://github.com/facebookresearch/atlas-lean))
or state the general case without a proof ([Bald](https://github.com/jpbald93/baranyai/tree/1ab21623da9572cb10a8630a086c010b9e554269)).
This package proves the general prescribed-size form.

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
(only the parts the rounding lemma uses) and `BaranyaiLib/IntegralFlow.lean` and
`BaranyaiLib/Rounding.lean` of [baranyai-theorem @0ff6d6f](https://github.com/jtraverso/baranyai-theorem/tree/0ff6d6f4005b0b68114e0b99e6d342742918b629),
and ported from Lean v4.35.0-rc3 to v4.35.0-rc2. Its copyright header is kept, with a line marking the
changes. It is under Apache-2.0, the same licence as this repository (root `LICENSE`). `Baranyai/Step.lean` follows the shape of Traverso's
k | n induction but is new code.

**AI disclosure.** AI agent sessions (Claude Opus 5.5 coordinating GPT-6.2 Sol)
planned the proof and wrote this formalization, under human direction. Separate AI agents reviewed the
statement and the Lean proof. See `formalization.yaml`.
